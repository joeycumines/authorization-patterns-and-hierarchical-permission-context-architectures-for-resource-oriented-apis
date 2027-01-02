module
public import AuthzProof.ResumePolicy
public import AuthzProof.Provisional

/-! §4.3. What one row settles for one of the requirements that wait for it. -/
@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
open alloc.vec (Vec)
namespace AuthzProof.Enforcement
open Grants Gives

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
def JudgesNeed (row : server.Observation) (absent : Bool) (n : Need) (p : Pending) : Pending → Prop :=
  Pick (Passes p n.key row) (· = p)
    (Pick (n.role = .Hidden) (Loses p n.item n.addressed)
      (Pick (absent = true ∧ MayLose p n) (Absents p n) (· = Denies p n)))

/-- The call or the item is refused already. -/
def Stopped (p : Pending) (item : Option Std.Usize) : Prop := (VerdictOf p item).refused = true

/-- What one row does for what waits for it. A row that only has to be there is no requirement, so what it says does not
    matter, nor does its absence after a refusal. -/
def ObservesNeed (row : server.Observation) (absent : Bool) (n : Need) (p : Pending) : Pending → Prop :=
  Pick (n.role = .Subject) (Pick (absent = true ∧ ¬ Stopped p n.item) (Lacks p n.item n.addressed) (· = p)) (JudgesNeed row absent n p)

/-- What one row does for a requirement. -/
theorem ObservesNeed.judges {row absent n p q} (h : ObservesNeed row absent n p q) (role : n.role ≠ .Subject) : JudgesNeed row absent n p q :=
  h.elim (fun h => (role h.1).elim) (·.2)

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

theorem JudgesNeed.reported {row absent n p q} (h : JudgesNeed row absent n p q) : Reported p q := by
  rcases h with ⟨_,rfl⟩ | ⟨_,⟨_,h⟩ | ⟨_,⟨_,h⟩ | ⟨_,rfl⟩⟩⟩
  · exact .refl _
  · exact h.reported
  · exact h.reported
  · exact (denies_judged p n).reported

theorem ObservesNeed.reported {row absent n p q} (h : ObservesNeed row absent n p q) : Reported p q := by
  rcases h with ⟨_,⟨_,h⟩ | ⟨_,rfl⟩⟩ | ⟨_,h⟩
  · exact h.reported
  · exact .refl _
  · exact h.reported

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

theorem stopped {p : Pending} {item} (at_ : Placed p item) : Tests (Pending.is_refused p item) (Stopped p item) := by
  refine ⟨(VerdictOf p item).refused, ?_, Iff.rfl⟩
  unfold Pending.is_refused
  cases item with
  | none => simp only [verdict_is_refused]; rfl
  | some i =>
    have read := List.getElem?_eq_getElem (at_.verdict i rfl)
    simp only [SchemaRules.index_known read, bind_ok, verdict_is_refused, VerdictOf, read, Option.getD_some]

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
  obtain ⟨s, kind, subject⟩ := role_test n.role .Subject
  simp only [Pending.observe_requirement, SchemaRules.index_known taskAt, SchemaRules.index_known needAt, bind_ok, pass, kind]
  unfold ObservesNeed JudgesNeed
  refine pick_iff subject (fun _ => ?_) fun _ => ?_
  · obtain ⟨r, run, refused⟩ := stopped at_
    cases absent with
    | false => exact (ret rfl).same fun q => by simp [Pick]
    | true =>
      simp only [ite_true, run, bind_ok, true_and]
      cases r with
      | false => exact (lack at_ _).same fun q => by simp [Pick, ← refused]
      | true => exact (ret rfl).same fun q => by simp [Pick, ← refused]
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
