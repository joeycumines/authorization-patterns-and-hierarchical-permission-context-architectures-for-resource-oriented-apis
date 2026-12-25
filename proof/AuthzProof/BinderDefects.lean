module
public import AuthzProof.BinderDuplicates
public import AuthzProof.BinderChecks

/-! §4.3. A batch defect is discovered from the original item addresses
    and request data. Updating a diagnostic or filling a chosen ID does
    not change which concrete item belongs under the batch parent. -/

@[expose] public section
open Aeneas.Bounded authz
open scoped Classical
namespace AuthzProof.Binder
open Gives

def DirectParent (d : descriptor.Method) (n out : name.Name) : Prop :=
  Pick (Standard d .BatchCreate) (· = n)
    (fun p => Canonical p ∧ p.segments.val = Hierarchy.above n.segments.val) out

theorem direct_parent (d : descriptor.Method) (n : name.Name) (canonical : Canonical n) :
    Gives Eq (request.direct_parent d n) (DirectParent d n) := by
  obtain ⟨yes, _, test, rfl, rule⟩ := standard d .BatchCreate
  unfold request.direct_parent DirectParent
  rw [test, bind_ok]
  refine pick_iff ((rule yes).mpr rfl) (fun _ => ?_) (fun _ => ?_)
  · rw [nameClone]
    exact ret rfl
  · obtain ⟨p, read, valid, parts⟩ := NameBytes.parent_closed canonical
    refine ⟨p, p, read, rfl, fun q => ?_⟩
    exact ⟨fun ⟨v, e⟩ => (NameBytes.components_equal v valid).mp (e.trans parts.symm),
      fun h => h.symm ▸ ⟨valid, parts⟩⟩

def HoldsItem (parent : request.Address) (n : name.Name) : Prop :=
  match parent with
  | .Concrete p => n.path = p.path
  | .Wildcard q => Hierarchy.Binds q n
  | _ => False

private theorem holds_item (p : request.Address) (n : name.Name) :
    Gives Eq (request.holds_item p n) (fun b => b = true ↔ HoldsItem p n) := by
  have exactBool {f : Result Bool} {P : Prop} {b : Bool}
      (run : f = .ok b) (meaning : b = true ↔ P) :
      Gives Eq f (fun b' => b' = true ↔ P) :=
    ⟨b, b, run, rfl, fun b' => ⟨fun h => Bool.eq_iff_iff.mpr (h.trans meaning.symm), fun h => h.symm ▸ meaning⟩⟩
  cases p with
  | Unbound | Missing _ | Unknown => exact exactBool rfl (by simp [HoldsItem])
  | Concrete top => exact exactBool (nameEquality n top) decide_eq_true_iff
  | Wildcard q =>
    obtain ⟨_, run, meaning⟩ := Hierarchy.pattern_matches q n
    exact exactBool run meaning

def Outside (d : descriptor.Method) (parent : request.Address) (item : request.Item) : Prop :=
  parent = .Unbound ∨ ∃ n p, item.address = some (.Concrete n) ∧ DirectParent d n p ∧ ¬ HoldsItem parent p

theorem outside_parent (d : descriptor.Method) (parent : request.Address) (item : request.Item)
    (real : ∀ n, item.address = some (.Concrete n) → Canonical n) :
    Gives Eq (request.outside_parent d parent item) (fun b => b = true ↔ Outside d parent item) := by
  cases top : parent with
  | Unbound => exact (ret (V := Eq) (b := true) rfl).same (fun b => by cases b <;> simp [Outside])
  | Concrete _ | Wildcard _ | Missing _ | Unknown =>
    unfold request.outside_parent
    simp only [request.Address.is_unbound, bind_ok, Bool.false_eq_true, ite_false]
    rcases own : item.address with _ | (_ | n | _ | _ | _) <;>
      try (exact (ret (V := Eq) (b := false) rfl).same (fun b => by cases b <;> simp [Outside, own]); done)
    all_goals
      have recognized := direct_parent d n (real n own)
      obtain ⟨p, _, run, rfl, law⟩ := recognized
      dsimp only
      rw [run, bind_ok]
      obtain ⟨holds, _, read, rfl, rule⟩ := holds_item _ p
      refine known read ((ret rfl).same fun b => ?_)
      have outside : Outside d parent item ↔ ¬ HoldsItem parent p := by
        rw [top]
        simp only [Outside, own, Option.some.injEq, request.Address.Concrete.injEq]
        constructor
        · rintro (h | ⟨n', p', eq, chosen, blocked⟩)
          · cases h
          · cases eq; cases (law p').mp chosen; exact blocked
        · exact fun h => .inr ⟨n, p, rfl, (law p).mpr rfl, h⟩
      rw [← top] at rule ⊢
      have isHeld : holds = true ↔ HoldsItem parent p := (rule holds).mpr rfl
      rw [outside, ← isHeld]
      cases b <;> cases holds <;> decide

def ItemDefect (hoist : descriptor.Batch → Std.Usize → Prop) (m : request.Message) (d : descriptor.Method)
    (parent : Option request.Check) (items : List request.Item) (isPartial : Bool) (i : Std.Usize) : Prop :=
  ∃ batch, d.batch = some batch ∧
    (hoist batch i ∨ d.address.isSome = true ∧
      ((∃ p it, parent = some p ∧ items[i.val]? = some it ∧ Outside d p.address it) ∨ Duplicate m d batch items isPartial i))

theorem item_invalid (m : request.Message) (d : descriptor.Method) (parent : Option request.Check)
    (items : Slice request.Item) (isPartial : Bool) (index : Std.Usize) (inside : index.val < items.val.length)
    (canonical : ∀ it n, items.val[index.val]? = some it → it.address = some (.Concrete n) → Canonical n)
    (hoist : descriptor.Batch → Std.Usize → Prop)
    (hoisted : ∀ batch, d.batch = some batch →
      Gives Eq (request.hoisted_conflict m batch index) (fun b => b = true ↔ hoist batch index))
    (chosen : ∀ batch, d.batch = some batch → ∀ k,
      Gives Eq (request.chosen_id m batch k) (ItemChosen m batch k))
    (ids : ∀ batch, d.batch = some batch → Identified m batch items.val) :
    Gives Eq (request.item_invalid m d parent items isPartial index)
      (fun b => b = true ↔ ItemDefect hoist m d parent items.val isPartial index) := by
  unfold request.item_invalid ItemDefect
  cases batch : d.batch with
  | none => exact (ret (V := Eq) (b := false) rfl).same (fun b => by cases b <;> simp)
  | some cfg =>
    simp only [Option.some.injEq, exists_eq_left']
    obtain ⟨conflict, _, tested, rfl, meaning⟩ := hoisted cfg batch
    rw [tested, bind_ok]
    cases conflict with
    | true =>
      have yes : hoist cfg index := ((meaning true).mpr rfl).mp rfl
      simp only [ite_true]
      exact (ret (V := Eq) (b := true) rfl).same (fun b => by cases b <;> simp [yes])
    | false =>
      have no := mt ((meaning false).mpr rfl).mpr Bool.false_ne_true
      simp only [Bool.false_eq_true, ite_false, no, false_or]
      cases address : d.address with
      | none =>
        simp only [core.option.Option.is_none]
        exact (ret (V := Eq) (b := false) rfl).same (fun b => by cases b <;> simp)
      | some a =>
        simp only [core.option.Option.is_none, Option.isSome_some, true_and]
        have duplicateCheck := duplicate m d cfg items isPartial index inside (chosen cfg batch) (ids cfg batch)
        cases parent with
        | none => simpa using duplicateCheck
        | some p =>
          let it := items.val[index.val]
          have atI : items.val[index.val]? = some it := List.getElem?_eq_getElem inside
          have load : items.index_usize index = .ok it := Slice.index_usize_of_lt _ _ inside
          obtain ⟨outside, _, run, rfl, rule⟩ := outside_parent d p.address it (fun n h => canonical it n atI h)
          simp only [load, bind_ok, run, atI, Option.some.injEq]
          cases outside with
          | false =>
            have no := mt ((rule false).mpr rfl).mpr Bool.false_ne_true
            simp only [Bool.false_eq_true, ite_false]
            exact duplicateCheck.same fun b => by simp [no]
          | true =>
            have yes : Outside d p.address it := ((rule true).mpr rfl).mp rfl
            simp only [ite_true]
            exact (ret (V := Eq) (b := true) rfl).same (fun b => by cases b <;> simp [yes])

#print axioms outside_parent
#print axioms item_invalid

end AuthzProof.Binder
