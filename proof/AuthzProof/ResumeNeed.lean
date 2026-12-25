module
public import AuthzProof.ResumePolicy
public import AuthzProof.Provisional

/-! §4.3. What one row settles for one of the requirements that wait for it. -/
@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Grants Gives

/-- The write names a resource that it creates if there is none. -/
def Upserts (p : Pending) (item : Option Std.Usize) : Prop :=
  p.kind = .Write ∧ match item with
  | none => p.allow_missing = true
  | some i => ∃ plan, p.plan = some plan ∧
      Pick (∃ it, plan.items.val[i.val]? = some it ∧ it.address = none)
        (fun _ => ∃ it, plan.items.val[i.val]? = some it ∧ DeclaresUpsert it.checks)
        (fun _ => ∃ write, plan.writes.val[i.val]? = some write ∧ write.upsert = true) ()

private theorem not_write (k : server.ReadKind) :
    core.cmp.PartialEq.ne.trait_default server.ReadKind.Insts.CoreCmpPartialEqReadKind k .Write =
      .ok (match k with | .Write => false | _ => true) := by cases k <;> rfl

theorem upserts (p : Pending) (item : Option Std.Usize) :
    Tests (Pending.upsert p item) (Upserts p item) := by
  unfold Pending.upsert Upserts
  rw [not_write, bind_ok]
  cases kind : p.kind <;> first | exact ⟨false, rfl, by simp⟩ | skip
  cases item with
  | none => exact ⟨p.allow_missing, rfl, by simp⟩
  | some i =>
    cases selected : p.plan with
    | none => exact ⟨false, rfl, by simp⟩
    | some plan =>
      have write : Tests (do
          let writes ← request.Plan.impl.writes plan
          let n := Slice.len writes
          if i < n then do
            let ws ← Slice.index_usize writes i
            request.WriteSelection.impl.upsert ws
          else Result.ok false) (∃ write, plan.writes.val[i.val]? = some write ∧ write.upsert = true) := by
        by_cases lt : i.val < plan.writes.val.length
        · have more : i < Slice.len plan.writes := by change i.val < (Slice.len plan.writes).val; simpa
          simp [Tests, request.Plan.impl.writes, Vec.deref_eq, request.WriteSelection.impl.upsert,
            more, Slice.index_usize_of_lt plan.writes i lt, List.getElem?_eq_getElem lt]
        · have stop : ¬ i < Slice.len plan.writes := by
            change ¬ i.val < (Slice.len plan.writes).val
            simpa only [Slice.len_val] using lt
          simp [Tests, request.Plan.impl.writes, Vec.deref_eq, stop,
            List.getElem?_eq_none (Nat.le_of_not_gt lt)]
      by_cases here : i.val < plan.items.val.length
      · have more : i < Vec.len plan.items := by change i.val < (Vec.len plan.items).val; simpa
        simp only [Bool.false_eq_true, ite_false, more, ite_true, Vec.index_usize_eq, Vec.deref_eq,
          Slice.index_usize_of_lt plan.items i here, bind_ok]
        cases address : plan.items.val[i.val].address with
        | none =>
          obtain ⟨b, run, means⟩ := declares_upsert plan.items.val[i.val].checks
          exact ⟨b, by simpa [address, core.option.Option.is_none] using run, by
            simp [means, Pick, List.getElem?_eq_getElem here, address]⟩
        | some a =>
          obtain ⟨b, run, means⟩ := write
          exact ⟨b, by simpa [address, core.option.Option.is_none] using run, by
            simp [means, Pick, List.getElem?_eq_getElem here, address]⟩
      · have stop : ¬ i < Vec.len plan.items := by
          change ¬ i.val < (Vec.len plan.items).val; simpa using here
        obtain ⟨b, run, means⟩ := write
        refine ⟨b, by simpa [stop] using run, ?_⟩
        simp [means, Pick, List.getElem?_eq_none (Nat.le_of_not_gt here)]

/-- The denial of a requirement, in its own place. -/
def Noted (p : Pending) (n : Need) : Pending := Explained p n.item n.group n.order n.denial

/-- A row read only to explain a refusal never causes one. It shows that the name led somewhere. -/
def Denies (p : Pending) (n : Need) : Pending :=
  if n.witness then ConcealNow (Noted p n) n.item else RefuseNow (Noted p n) n.item

/-- An absence that the requirement lets the caller learn of. On another field it still explains a refusal that has
    some other cause. -/
def Absents (p : Pending) (n : Need) : Pending → Prop :=
  Loses (if n.addressed = false ∧ n.group = INDEPENDENT then Noted p n else p) n.item n.addressed

def ObservesNeed (row : server.Observation) (absent : Bool) (n : Need) (p : Pending) : Pending → Prop :=
  Pick (Passes p n.key row) (· = p)
    (Pick (absent = true ∧ n.disclose = true ∧ (n.witness = true ∨ ¬ Upserts p n.item))
      (Pick (n.witness = true) (· = p) (Absents p n)) (· = Denies p n))

theorem noted_judged (p n) : Judged p (Noted p n) := explained_judged ..

theorem denies_judged (p n) : Judged p (Denies p n) := by
  unfold Denies; split
  · exact (noted_judged p n).trans (decided_judged ..)
  · exact (noted_judged p n).trans (refused_judged ..)

theorem ObservesNeed.frame {row absent n p q} (h : ObservesNeed row absent n p q) : ResumeFrame p q := by
  rcases h with ⟨_,rfl⟩ | ⟨_,⟨_,⟨_,rfl⟩ | ⟨_,h⟩⟩ | ⟨_,rfl⟩⟩
  · exact .refl _
  · exact .refl _
  · refine .trans ?_ (Loses.frame h)
    split
    · exact (noted_judged p n).frame
    · exact .refl _
  · exact (denies_judged p n).frame

theorem is_independent (n : Need) :
    Tests (server.flow.is_independent n) (n.addressed = false ∧ n.group = INDEPENDENT) := by
  unfold server.flow.is_independent
  cases n.addressed with
  | true => exact ⟨false, rfl, by simp⟩
  | false => exact ⟨decide (n.group = INDEPENDENT), rfl, by simp⟩

/-- The requirement lets the caller learn that the row is absent, and the write does not create it. -/
theorem may_lose (p : Pending) (n : Need) :
    Tests (Pending.may_lose p n) (n.disclose = true ∧ (n.witness = true ∨ ¬ Upserts p n.item)) := by
  unfold Pending.may_lose
  cases n.disclose with
  | false => exact ⟨false, rfl, by simp⟩
  | true =>
    cases n.witness with
    | true => exact ⟨true, rfl, by simp⟩
    | false =>
      obtain ⟨u, run, means⟩ := upserts p n.item
      exact ⟨!u, by simp [run], by cases u <;> simp [← means]⟩

section
variable {p : Pending} {t : Task} {n : Need} {i : Std.Usize}

theorem lose_need (taskAt : p.tasks.val[p.cursor.val]? = some t) (needAt : t.needs.val[i.val]? = some n)
    (at_ : Placed p n.item) :
    Gives Eq (Pending.lose_need p i) (Pick (n.witness = true) (· = p) (Absents p n)) := by
  obtain ⟨b, run, means⟩ := is_independent n
  simp only [Pending.lose_need, SchemaRules.index_known taskAt, SchemaRules.index_known needAt, bind_ok]
  cases w : n.witness with
  | true => exact (ret rfl).same fun q => by simp [Pick]
  | false =>
    simp only [Bool.false_eq_true, ite_false, run, Handler.statusClone, explain_if at_, bind_ok]
    have goes : ∀ q, Placed q n.item → Gives Eq (Pending.lose q n.item n.addressed) (Loses q n.item n.addressed) :=
      fun q h => lose h _
    cases b
    · have no : ¬ (n.addressed = false ∧ n.group = INDEPENDENT) := fun h => Bool.false_ne_true (means.mpr h)
      exact (goes p at_).same fun q => by simp [Pick, Absents, no]
    · have yes := means.mp rfl
      exact (goes (Noted p n) ((noted_judged p n).placed at_)).same fun q => by simp [Pick, Absents, yes]

theorem deny_need (taskAt : p.tasks.val[p.cursor.val]? = some t) (needAt : t.needs.val[i.val]? = some n)
    (at_ : Placed p n.item) : Pending.deny_need p i = .ok (Denies p n) := by
  have noted : Placed (Noted p n) n.item := (noted_judged p n).placed at_
  simp only [Pending.deny_need, SchemaRules.index_known taskAt, SchemaRules.index_known needAt, bind_ok,
    Handler.statusClone, explain at_]
  unfold Denies
  cases n.witness
  · exact refuse noted
  · exact conceal noted
end

theorem observe_requirement_exact {p : Pending} (state : Resumable p)
    {t : Task} (taskAt : p.tasks.val[p.cursor.val]? = some t)
    (row : server.Observation) (absent : Bool) (i : Std.Usize) {n : Need}
    (needAt : t.needs.val[i.val]? = some n) :
    Gives Eq (Pending.observe_requirement p row i absent) (ObservesNeed row absent n p) := by
  obtain ⟨b, pass, passed⟩ := passes_exact p n.key row
  obtain ⟨l, may, means⟩ := may_lose p n
  have slot := (state.aligned.tasks t (List.mem_of_getElem? taskAt)).needs n (List.mem_of_getElem? needAt)
  have at_ : Placed p n.item := state.aligned.placed slot
  have denied : Gives Eq (Pending.deny_need p i) (· = Denies p n) := deny_need taskAt needAt at_ ▸ ret rfl
  simp only [Pending.observe_requirement, SchemaRules.index_known taskAt, SchemaRules.index_known needAt, bind_ok, pass]
  unfold ObservesNeed
  refine pick_iff passed (fun _ => ret rfl) fun _ => ?_
  cases absent with
  | false => exact denied.same fun q => by simp [Pick]
  | true =>
    simp only [ite_true, may, bind_ok, true_and]
    exact pick_iff means (fun _ => lose_need taskAt needAt at_) fun _ => denied

#print axioms observe_requirement_exact
end AuthzProof.Enforcement
