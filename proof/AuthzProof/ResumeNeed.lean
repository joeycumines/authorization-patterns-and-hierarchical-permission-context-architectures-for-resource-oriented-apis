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
  if n.role = .Witness then ConcealNow (Noted p n) n.item else RefuseNow (Noted p n) n.item

/-- The requirement lets the caller learn that the row is absent, and the write does not create it. -/
def MayLose (p : Pending) (n : Need) : Prop := n.disclose = true ∧ ¬ Upserts p n.item

/-- An independent requirement explains a refusal that has some other cause. -/
def Kept (p : Pending) (n : Need) : Pending := if n.addressed = false ∧ n.group = INDEPENDENT then Noted p n else p

/-- An absence that the requirement lets the caller learn of. A row read only to explain a refusal loses nothing. -/
def Absents (p : Pending) (n : Need) : Pending → Prop :=
  Pick (n.role = .Witness) (· = Kept p n) (Loses (Kept p n) n.item n.addressed)

/-- What one row does for one requirement. Behind a name that led where the caller may not see, a row that does not pass
    counts as no row, whether it exists or not. -/
def ObservesNeed (row : server.Observation) (absent : Bool) (n : Need) (p : Pending) : Pending → Prop :=
  Pick (Passes p n.key row) (· = p)
    (Pick (n.role = .Hidden) (Loses p n.item n.addressed)
      (Pick (absent = true ∧ MayLose p n) (Absents p n) (· = Denies p n)))

theorem noted_judged (p n) : Judged p (Noted p n) := explained_judged ..

theorem denies_judged (p n) : Judged p (Denies p n) := by
  unfold Denies; split
  · exact (noted_judged p n).trans (decided_judged ..)
  · exact (noted_judged p n).trans (refused_judged ..)

theorem kept_judged (p n) : Judged p (Kept p n) := by
  unfold Kept; split
  · exact noted_judged p n
  · exact .refl p

theorem Absents.reported {p n q} (h : Absents p n q) : Reported p q := by
  rcases h with ⟨_,rfl⟩ | ⟨_,h⟩
  · exact (kept_judged p n).reported
  · exact (kept_judged p n).reported.trans h.reported

theorem ObservesNeed.reported {row absent n p q} (h : ObservesNeed row absent n p q) : Reported p q := by
  rcases h with ⟨_,rfl⟩ | ⟨_,⟨_,h⟩ | ⟨_,⟨_,h⟩ | ⟨_,rfl⟩⟩⟩
  · exact .refl _
  · exact h.reported
  · exact h.reported
  · exact (denies_judged p n).reported

theorem ObservesNeed.frame {row absent n p q} (h : ObservesNeed row absent n p q) : ResumeFrame p q := h.reported.frame

theorem is_independent (n : Need) :
    Tests (server.flow.is_independent n) (n.addressed = false ∧ n.group = INDEPENDENT) := by
  unfold server.flow.is_independent
  cases n.addressed with
  | true => exact ⟨false, rfl, by simp⟩
  | false => exact ⟨decide (n.group = INDEPENDENT), rfl, by simp⟩

theorem may_lose (p : Pending) (n : Need) : Tests (Pending.may_lose p n) (MayLose p n) := by
  unfold Pending.may_lose MayLose
  cases n.disclose with
  | false => exact ⟨false, rfl, by simp⟩
  | true =>
    obtain ⟨u, run, means⟩ := upserts p n.item
    exact ⟨!u, by simp [run], by cases u <;> simp [← means]⟩

theorem role_test (r s : Role) : Tests (Role.Insts.CoreCmpPartialEqRole.eq r s) (r = s) := by
  cases r <;> cases s <;> first | exact ⟨true, rfl, by simp⟩ | exact ⟨false, rfl, by simp⟩

section
variable {p : Pending} {t : Task} {n : Need} {i : Std.Usize}

theorem lose_need (taskAt : p.tasks.val[p.cursor.val]? = some t) (needAt : t.needs.val[i.val]? = some n)
    (at_ : Placed p n.item) :
    Gives Eq (Pending.lose_need p i) (Absents p n) := by
  obtain ⟨b, run, means⟩ := is_independent n
  obtain ⟨w, test, witness⟩ := role_test n.role .Witness
  have kept : (if b = true then Explained p n.item n.group n.order n.denial else p) = Kept p n := by
    unfold Kept Noted; simp only [means]
  simp only [Pending.lose_need, SchemaRules.index_known taskAt, SchemaRules.index_known needAt, bind_ok, test, run,
    Handler.statusClone, explain_if at_, kept]
  exact pick_iff witness (fun _ => ret rfl) fun _ => lose ((kept_judged p n).placed at_) _

theorem deny_need (taskAt : p.tasks.val[p.cursor.val]? = some t) (needAt : t.needs.val[i.val]? = some n)
    (at_ : Placed p n.item) : Pending.deny_need p i = .ok (Denies p n) := by
  have noted : Placed (Noted p n) n.item := (noted_judged p n).placed at_
  obtain ⟨w, test, witness⟩ := role_test n.role .Witness
  simp only [Pending.deny_need, SchemaRules.index_known taskAt, SchemaRules.index_known needAt, bind_ok,
    Handler.statusClone, explain at_, test]
  unfold Denies
  simp only [← witness]
  cases w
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
  obtain ⟨h, test, hides⟩ := role_test n.role .Hidden
  rw [test, bind_ok]
  refine pick_iff hides (fun _ => lose at_ _) fun _ => ?_
  cases absent with
  | false => exact denied.same fun q => by simp [Pick]
  | true =>
    simp only [ite_true, may, bind_ok, true_and]
    exact pick_iff means (fun _ => lose_need taskAt needAt at_) fun _ => denied

#print axioms observe_requirement_exact
end AuthzProof.Enforcement
