module
public import AuthzProof.BinderDefects
public import AuthzProof.BinderWriterLaw
public import AuthzProof.BinderItems
public import AuthzProof.BinderFlags

/-! The final item walk writes a chosen ID, whether the resource may be gone
    already, and a validation bit for each original slot. It keeps the checks
    and addresses in their original order. -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
set_option linter.deprecated.syntax false
namespace AuthzProof.Binder
open Gives Triple
open BindingReads (Sound)

abbrev ItemVector := alloc.vec.Vec request.Item

/-- The place that each item names, and whether the caller may not see what that name led to. -/
def Addresses (xs : List request.Item) : List (Option request.Address × Bool) :=
  xs.map fun it => (it.address, it.hidden)

def IdAfter (m : request.Message) (d : descriptor.Method) (i : Std.Usize) (old : request.Item)
    (id : Str) : Prop :=
  match d.batch with
  | none => id = old.chosen_id
  | some batch => ItemChosen m batch i id

/-- An item of a batch delete may find its resource gone if its own request says so. What the batch says counts if the
    child request declares the field too, or if the item is a bare name (§4.3, AIP-235). -/
def MayBeGone (m : request.Message) (d : descriptor.Method) (batch : descriptor.Batch) (i : Std.Usize) : Prop :=
  Standard d .BatchDelete ∧ (ItemChildAllowMissingOf m batch.items i (some true) ∨
    (IsHoisted d (pb%"allow_missing").bytes.val ∨ ItemAt m batch.items i none) ∧ Flag m (pb%"allow_missing").bytes.val)

theorem deletes_missing (m : request.Message) (d : descriptor.Method) (batch : descriptor.Batch) (i : Std.Usize) (sound : Sound m)
    (valid : Utf8Valid batch.items.bytes.val) (room : batch.items.bytes.val.length + 2 < UScalarTy.Usize.size) :
    Gives Eq (request.deletes_missing m d batch i) (fun b => b = true ↔ MayBeGone m d batch i) := by
  refine of_total ?_ fun _ _ h k => Bool.eq_iff_iff.mpr (h.trans k.symm)
  let text := Array.to_slice (Array.make (⟨13, by decide⟩ : Std.Usize)
    [(⟨97, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8), (⟨108, by decide⟩ : Std.U8),
     (⟨111, by decide⟩ : Std.U8), (⟨119, by decide⟩ : Std.U8), (⟨95, by decide⟩ : Std.U8),
     (⟨109, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨115, by decide⟩ : Std.U8),
     (⟨115, by decide⟩ : Std.U8), (⟨105, by decide⟩ : Std.U8), (⟨110, by decide⟩ : Std.U8),
     (⟨103, by decide⟩ : Std.U8)])
  obtain ⟨del, _, standard_, rfl, isDel⟩ := standard d .BatchDelete
  have isDel : del = true ↔ Standard d .BatchDelete := (isDel del).mpr rfl
  obtain ⟨own, _, owns, rfl, isOwn⟩ := item_child_allow_missing_exact m sound batch.items i valid room
  have own_ (o) : ItemChildAllowMissingOf m batch.items i o ↔ own = o := (isOwn o).trans eq_comm
  obtain ⟨row, _, rows, rfl, isRow⟩ := item_at m sound.tree batch.items i valid room
  have row_ (o) : ItemAt m batch.items i o ↔ row = o := (isRow o).trans eq_comm
  obtain ⟨up, _, ups, rfl, isUp⟩ := is_hoisted_exact d text
  have isUp : up = true ↔ IsHoisted d (pb%"allow_missing").bytes.val := (isUp up).mpr rfl
  obtain ⟨on, _, ons, rfl, isOn⟩ := flag m sound.tree text
  have isOn : on = true ↔ Flag m (pb%"allow_missing").bytes.val := (isOn on).mpr rfl
  have shared : (do
      let b ← request.is_hoisted d text
      let shared ← if b then .ok true else do
        let o ← request.item_row m batch.items i
        .ok (core.option.Option.is_none o)
      if shared then request.flag m text else .ok false) = .ok ((up || row.isNone) && on) := by
    rw [ups, bind_ok]
    cases up <;> simp only [Bool.false_eq_true, ite_false, ite_true, rows, bind_ok, ons, Bool.true_or, Bool.true_and,
      core.option.Option.is_none, Bool.false_or]
    cases row.isNone <;> simp
  refine ⟨del && (own == some true || (up || row.isNone) && on), ?_, ?_⟩
  · unfold request.deletes_missing
    rw [standard_, bind_ok]
    cases del with
    | false => rfl
    | true =>
      simp only [ite_true, owns, bind_ok, Bool.true_and]
      rcases own with _ | _ | _
      · exact shared
      · exact shared
      · rfl
  · unfold MayBeGone
    rw [own_, row_, ← isDel, ← isUp, ← isOn]
    simp

def GoneAfter (m : request.Message) (d : descriptor.Method) (i : Std.Usize) (old : request.Item) (gone : Bool) : Prop :=
  match d.batch with
  | none => gone = old.allow_missing
  | some batch => gone = true ↔ MayBeGone m d batch i

structure FinalItem (m : request.Message) (d : descriptor.Method) (defect : Std.Usize → Prop)
    (i : Std.Usize) (old out : request.Item) : Prop where
  checks : out.checks = old.checks
  address : out.address = old.address
  hidden : out.hidden = old.hidden
  id : IdAfter m d i old out.chosen_id
  gone : GoneAfter m d i old out.allow_missing
  invalid : out.invalid = true ↔ old.invalid = true ∨ defect i

structure FinalItems (m : request.Message) (d : descriptor.Method) (defect : Std.Usize → Prop)
    (before : List request.Item) (isPartial initial : Bool) (out : ItemVector × Bool) : Prop where
  count : out.1.val.length = before.length
  items : ∀ (i : Std.Usize) old new, before[i.val]? = some old → out.1.val[i.val]? = some new →
    FinalItem m d defect i old new
  invalid : out.2 = true ↔ initial = true ∨ isPartial = false ∧ ∃ item ∈ out.1.val, item.invalid = true

private theorem same_slot {xs : List α} {i : Nat} {item : α}
    (atI : xs[i]? = some item) : xs.set i item = xs := by
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp atI
  rw [← value, List.set_getElem_self]

theorem addresses_set {xs : List request.Item} {i : Nat} {old new : request.Item}
    (atI : xs[i]? = some old) (same : new.address = old.address) (hides : new.hidden = old.hidden) :
    Addresses (xs.set i new) = Addresses xs := by
  unfold Addresses
  rw [List.map_set, same, hides]
  exact same_slot (xs := xs.map fun it => (it.address, it.hidden)) (i := i) (by rw [List.getElem?_map, atI]; rfl)

/-- An item with what its request says of it. Nothing else about the item changes. -/
structure CompleteItem (m : request.Message) (d : descriptor.Method) (i : Std.Usize) (old new : request.Item) : Prop where
  same : new = { old with chosen_id := new.chosen_id, allow_missing := new.allow_missing }
  id : IdAfter m d i old new.chosen_id
  gone : GoneAfter m d i old new.allow_missing

structure CompleteItems (m : request.Message) (d : descriptor.Method) (before out : List request.Item) : Prop where
  count : out.length = before.length
  items : ∀ (i : Std.Usize) old new, before[i.val]? = some old → out[i.val]? = some new → CompleteItem m d i old new

theorem CompleteItems.addresses {m d before out} (h : CompleteItems m d before out) (small : before.length < UScalarTy.Usize.size) :
    Addresses out = Addresses before := by
  refine List.ext_getElem? fun k => ?_
  simp only [Addresses, List.getElem?_map]
  by_cases lt : k < before.length
  · have lt' : k < out.length := h.count ▸ lt
    have one := (h.items ⟨k, Nat.lt_trans lt small⟩ _ _ (List.getElem?_eq_getElem lt) (List.getElem?_eq_getElem lt')).same
    rw [List.getElem?_eq_getElem lt, List.getElem?_eq_getElem lt', Option.map_some, Option.map_some, one]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt lt), List.getElem?_eq_none (h.count ▸ Nat.le_of_not_lt lt)]

theorem CompleteItems.identified {m d before out batch} (h : CompleteItems m d before out) (some_batch : d.batch = some batch) :
    Identified m batch out := by
  intro i item here
  have lt : i.val < before.length := h.count ▸ (List.getElem?_eq_some_iff.mp here).1
  simpa only [IdAfter, some_batch] using (h.items i _ item (List.getElem?_eq_getElem lt) here).id

/-- **Every item of a batch gets what its request says of it**, before any two items are compared. -/
theorem complete_items (m : request.Message) (d : descriptor.Method) (items : ItemVector)
    (choose : ∀ b, d.batch = some b → ∀ i, Gives Eq (request.chosen_id m b i) (ItemChosen m b i))
    (spare : ∀ b, d.batch = some b → ∀ i, Gives Eq (request.deletes_missing m d b i) (fun x => x = true ↔ MayBeGone m d b i)) :
    ∃ out, request.complete_items m d items = .ok out ∧ CompleteItems m d items.val out.val := by
  cases batch : d.batch with
  | none =>
    refine ⟨items, by simp [request.complete_items, batch, core.option.Option.is_none], rfl, fun i old new ho hn => ?_⟩
    cases ho.symm.trans hn
    exact ⟨rfl, by simp [IdAfter, batch], by simp [GoneAfter, batch]⟩
  | some b =>
    have one (i : Std.Usize) : ⦃⌜True⌝⦄ request.chosen_id m b i ⦃⇓ id => ⌜ItemChosen m b i id⌝⦄ :=
      total_iff.mpr fun _ => let ⟨id, _, run, same, law⟩ := choose b batch i; ⟨id, run, (law id).mpr same⟩
    have two (i : Std.Usize) : ⦃⌜True⌝⦄ request.deletes_missing m d b i ⦃⇓ x => ⌜x = true ↔ MayBeGone m d b i⌝⦄ :=
      total_iff.mpr fun _ => let ⟨x, _, run, same, law⟩ := spare b batch i; ⟨x, run, (law x).mpr same⟩
    have eta : (⟨d.rpc, d.input, d.disposition, d.effect, d.requirements, d.address, some b, d.item_filter, d.server_streaming,
        d.writer⟩ : descriptor.Method) = d := by rw [← batch]
    have len := items.bound
    have walk := loop_total
      (body := fun (s : ItemVector × Std.Usize) => request.complete_items_loop.body m d.rpc d.input d.disposition d.effect
        d.requirements d.address (some b) d.item_filter d.server_streaming d.writer s.1 s.2)
      (fun s => s.2.val ≤ items.val.length ∧ s.1.val.length = items.val.length ∧
        (∀ (i : Std.Usize) old new, i.val < s.2.val → items.val[i.val]? = some old → s.1.val[i.val]? = some new →
          CompleteItem m d i old new) ∧
        ∀ k, s.2.val ≤ k → s.1.val[k]? = items.val[k]?)
      (fun s => items.val.length - s.2.val)
      (fun out => CompleteItems m d items.val out.val)
      (by
        rintro ⟨cur, idx⟩ ⟨le, count, done, rest⟩
        dsimp only at le count done rest ⊢
        have at_len : cur.len.val = items.val.length := by rw [cur.len_val, count]
        unfold request.complete_items_loop.body
        simp only [eta]
        mvcgen [one, two]
        case vc5.isFalse stop =>
          have stop : ¬ idx.val < items.val.length := at_len ▸ stop
          refine ⟨count, fun i old new ho hn => ?_⟩
          have lt := (List.getElem?_eq_some_iff.mp ho).1
          exact done i old new (by omega) ho hn
        all_goals have more : idx.val < items.val.length := at_len ▸ (show idx.val < cur.len.val from by assumption)
        · exact count ▸ more
        · rename_i id chosen first cell gone may
          rw [cell.2, List.length_set]
          exact count ▸ more
        · show idx.val + 1 < _
          exact Nat.lt_of_le_of_lt more len
        · rename_i id chosen first cell gone may second again next inc
          obtain ⟨found, puts⟩ := cell
          obtain ⟨here, writes⟩ := again
          have mid : second.1 = { first.1 with chosen_id := id } := by
            rw [puts, List.getElem?_set_self (count ▸ more)] at here
            exact (Option.some.inj here).symm
          have all : (second.2 { second.1 with allow_missing := gone }).val =
              cur.val.set idx.val { first.1 with chosen_id := id, allow_missing := gone } := by
            rw [writes, puts, List.set_set, mid]
          refine ⟨⟨by omega, ?_, ?_, ?_⟩, by omega⟩
          · rw [all, List.length_set, count]
          · intro i old new lt ho hn
            rw [all] at hn
            by_cases same : i.val = idx.val
            · rw [same, List.getElem?_set_self (by omega)] at hn
              cases Option.some.inj hn
              rw [same] at ho
              cases Option.some.inj (found.symm.trans ((rest idx.val (Nat.le_refl _)).trans ho))
              cases UScalar.val_inj same
              exact ⟨rfl, by simpa only [IdAfter, batch] using chosen, by simpa only [GoneAfter, batch] using may⟩
            · rw [List.getElem?_set_ne (Ne.symm same)] at hn
              exact done i old new (by omega) ho hn
          · intro k hk
            rw [all, List.getElem?_set_ne (by omega)]
            exact rest k (by omega))
      (items, ⟨0, by decide⟩) ⟨Nat.zero_le _, rfl, fun _ _ _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
      (by simpa [LoopBound.steps] using len)
    obtain ⟨out, run, law⟩ := total walk trivial
    refine ⟨out, ?_, law⟩
    unfold request.complete_items
    simp only [batch, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ite_false]
    exact run

private theorem write_invalid (xs : ItemVector) (i : Std.Usize) (bad : Bool) {old : request.Item}
    (atI : xs.val[i.val]? = some old) :
    ∃ ys,
      (if bad then do
        let (item, put) ← alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice request.Item) xs i
        .ok (put { item with invalid := true })
      else .ok xs) = .ok ys ∧
      ys.val = xs.val.set i.val { old with invalid := old.invalid || bad } := by
  cases bad with
  | false =>
    refine ⟨xs, rfl, ?_⟩
    simp only [Bool.or_false]
    exact (same_slot atI).symm
  | true =>
    obtain ⟨⟨item, put⟩, edit, found, writes⟩ := total (vec_index_mut_spec xs i)
      (List.getElem?_eq_some_iff.mp atI).1
    have same : item = old := Option.some.inj (found.symm.trans atI)
    subst item
    exact ⟨put { old with invalid := true }, by simp only [ite_true, edit, bind_ok],
      by simpa only [Bool.or_true] using writes { old with invalid := true }⟩

abbrev FinalCursor := ItemVector × Bool × Std.Usize

def finalizeBody (m : request.Message) (d : descriptor.Method) (parent : Option request.Check)
    (isPartial : Bool) (s : FinalCursor) :=
  request.bind_message_with_aliases_loop1.body d.rpc d.input d.disposition d.effect d.requirements
    d.address d.batch d.item_filter d.server_streaming d.writer m parent isPartial s.1 s.2.1 s.2.2

#print axioms addresses_set
#print axioms deletes_missing
#print axioms complete_items
#print axioms write_invalid

end AuthzProof.Binder
