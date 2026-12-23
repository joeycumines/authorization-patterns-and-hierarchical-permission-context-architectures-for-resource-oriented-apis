module
public import AuthzProof.PendingNames
public import AuthzProof.Execution

/-! §4.3. For every call served from descriptor bytes, and after any run of
    host observations, the facts announced before fetching rows include every
    fact a row then asks for. -/
@[expose] public section
open Aeneas.Bounded authz server.flow
set_option linter.deprecated.syntax false
namespace AuthzProof.Enforcement
open Gives SchemaRules Grants Publication FromDescriptors

/-- The policy fits in memory, and every chosen parent is a real name. -/
structure Truthful (p : Pending) : Prop where
  rules : p.rules.val.length ≤ Storage.userEnd
  parents : KnownParents p.parents

theorem Truthful.fits {p} (h : Truthful p) : RulesFit p := by
  have cap : Storage.userEnd + Storage.userEnd < UScalarTy.Usize.size := by decide
  have := h.rules
  unfold RulesFit; omega

theorem Advances.truthful {p next} (h : Advances p (.Ok (.Pending next))) (t : Truthful p) : Truthful next := by
  obtain ⟨i, _, _, _, rfl⟩ := h
  exact ⟨t.rules, t.parents⟩

theorem Launch.truthful {s a plan p next} (h : Launch s a plan p (.Ok (.Pending next))) (f : Framed p) (fit : AuthorityFits a) : Truthful next := by
  rcases h with ⟨idle, step⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, step⟩⟩
  · obtain ⟨i, _, _, live, _⟩ := step
    change i.val < p.tasks.val.length at live
    rw [idle] at live; exact (Nat.not_lt_zero _ live).elim
  · cases bad
  · exact step.truthful ⟨fit.rules, f.parents⟩

theorem Prepare.truthful {s a m plan next} (h : Prepare s a m plan (.Ok (.Pending next))) (inputs : PreparedInputs a m plan) : Truthful next := by
  obtain ⟨_, _, _, _, _, _, ⟨_, _, _, _, _, bad⟩ | ⟨_, (_ | _), _, step⟩⟩ := h
  case inl => cases bad
  case some => cases step
  obtain ⟨p, schedule, work⟩ := Follow.accepted step
  have base : BeforeEffects a plan.operation.val.length p := schedule.outer inputs.authority
  rcases work with ⟨_, absent⟩ | ⟨_, ⟨_, _, built, done⟩ | ⟨_, one⟩⟩
  · rcases absent with ⟨_, step⟩ | ⟨_, step⟩ <;> exact step.truthful (base.miss _) inputs.authority
  · exact done.truthful (built.framed (inputs.batch base)) inputs.authority
  · obtain ⟨_, singular, launch⟩ := Follow.accepted one
    exact launch.truthful (singular.framed base inputs.operation inputs.target) inputs.authority

def TruthfulReply : Reply → Prop
  | .Ok (.Pending p) => Truthful p
  | _ => True

theorem Answer.truthful {bind call aliases pin reply} (answer : Answer bind call aliases pin reply)
    (law : BindingLaw bind pin.server.store.catalog call aliases) (ready : Serving pin.server) (fit : AuthorityFits pin.authority) : TruthfulReply reply := by
  obtain ⟨raw, dispatch, rfl⟩ := answer
  suffices live : TruthfulReply raw by cases raw <;> exact live
  rcases dispatch with ⟨valid, method, lookup, route⟩ | ⟨_, rfl⟩
  case inr => trivial
  cases method with
  | none => obtain ⟨_, _, rfl⟩ := route; trivial
  | some m =>
    have found : Scan.First (fun d => d.rpc = call.rpc) pin.server.store.catalog.methods.val m := lookup
    dsimp only [Route] at route
    have named {work domain} (h : Named pin.authority domain work raw) : TruthfulReply raw := by
      obtain ⟨_, _, rfl⟩ := h; exact ⟨Nat.zero_le _, nofun⟩
    cases declared : m.disposition <;> rw [declared] at route <;> dsimp only at route
    case Undeclared => exact named route
    case HandlerPolicy => exact named route
    case Unimplemented => subst raw; trivial
    obtain ⟨_, _, ⟨_, _, _, rfl⟩ | ⟨ne, result, decoded, h⟩⟩ := route
    · trivial
    cases result with
    | none => obtain ⟨_, _, rfl⟩ := h; trivial
    | some p =>
      have data := law.inputs ready fit valid found.mem found.1 declared ne decoded
      cases raw with
      | Err _ => trivial
      | Ok step =>
        cases step with
        | Ready _ => trivial
        | Pending _ => exact Prepare.truthful h data

/-- Parents the host reports are real names, as every `Name` is. -/
def RealParents : Evidence → Prop
  | .Parents _ rows => ∀ row ∈ rows.val, Canonical row.name
  | _ => True

/-- The policy and the chosen parents are untouched. -/
def Steady (p q : Pending) : Prop := q.rules = p.rules ∧ q.parents = p.parents

private theorem denying_steady {p n s hidden out} (h : DenyingNeed p n s hidden out) : Steady p out.2 := by
  unfold DenyingNeed at h
  cases item : n.item <;> rw [item] at h
  · subst out; exact ⟨rfl, rfl⟩
  · rcases h with ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩

private theorem need_steady {t row absent n p out} (h : ObservesNeed t row absent n p out) : Steady p out.2 := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩⟩
  · exact ⟨rfl, rfl⟩
  · exact denying_steady h
  · unfold ExposesAbsence at h
    cases item : n.item <;> rw [item] at h <;> rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨rfl, rfl⟩
  · exact denying_steady h

private theorem walk_steady {t row absent i ns p out} (h : Walk (fun _ => ObservesNeed t row absent) i ns p out) : Steady p out.2 := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | more _ step _ ih => have := need_steady step; exact ⟨ih.1.trans this.1, ih.2.trans this.2⟩
  | stop _ step => exact need_steady step

private theorem row_steady {t row p out} (h : ObservesRow t row p out) : Steady p out.2 := by
  rcases h with ⟨_, ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ | ⟨_, h⟩
  iterate 3 exact ⟨rfl, rfl⟩
  exact walk_steady h

private theorem match_steady {t p key range rows q} (h : ResolvesMatches t p key range rows (.Ok (), q)) : Steady p q := by
  cases rows with
  | nil => rcases h with ⟨_, eq⟩ | ⟨_, eq⟩ <;> cases eq; exact ⟨rfl, rfl⟩
  | cons row tail =>
    cases tail with
    | cons second rest => obtain ⟨_, _, eq⟩ := h; cases eq
    | nil => rcases h with ⟨_, ⟨_, ⟨_, ⟨_, eq⟩ | ⟨_, eq⟩⟩ | ⟨_, eq⟩⟩ | ⟨_, eq⟩⟩ | ⟨_, eq⟩ <;> cases eq <;> exact ⟨rfl, rfl⟩

private theorem destination_steady {t p parent id ranges item row q} (h : DestinationUpdate t p parent id ranges item row (.Ok (), q)) : Steady p q := by
  rcases h with ⟨_, h⟩ | ⟨_, err⟩
  · cases presence : row.row <;> simp only [presence] at h
    case Member _ =>
      obtain ⟨s, _, updated⟩ := h
      cases item
      · cases updated
      · rcases updated with ⟨_, e⟩ | ⟨_, e⟩ <;> cases e; exact ⟨rfl, rfl⟩
    all_goals
      obtain ⟨_, result, _, _, eq⟩ := h
      cases result <;> cases eq; exact ⟨rfl, rfl⟩
  · cases err

private theorem policy_steady {p t expected supplied revision allowed q} (h : PolicyReport p t expected supplied revision allowed (.Ok (), q)) : Steady p q := by
  rcases h with ⟨_, ⟨_, eq⟩ | ⟨_, eq⟩⟩ | ⟨_, eq⟩ <;> cases eq; exact ⟨rfl, rfl⟩

private theorem selected_from {valid visible xs ns} (h : SelectedRows valid visible xs ns) : ∀ n ∈ ns, ∃ row ∈ xs, n = row.name := by
  induction h with
  | nil => simp
  | kept _ _ _ ih =>
    intro n m
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨row, mr, e⟩ := ih n m; exact ⟨row, List.mem_cons_of_mem _ mr, e⟩
  | dropped _ _ _ ih => intro n m; obtain ⟨row, mr, e⟩ := ih n m; exact ⟨row, List.mem_cons_of_mem _ mr, e⟩

/-- A report changes no policy, and brings in no parent but one it names. -/
theorem AppliesEvidence.truthful {p evidence q} (law : AppliesEvidence p evidence (.Ok (), q)) (real : RealParents evidence) (t : Truthful p) : Truthful q := by
  have keep {q} (s : Steady p q) : Truthful q := ⟨s.1 ▸ t.rules, by rw [s.2]; exact t.parents⟩
  obtain ⟨task, _, h⟩ := law
  cases work : task.work <;> cases evidence <;> simp only [AppliesFor, work] at h <;>
    first | (solve | cases h) | exact keep (policy_steady h) | exact keep (destination_steady h) | skip
  all_goals
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals first
    | (solve | cases h)
    | exact keep (row_steady h)
    | exact keep (match_steady h)
    | obtain ⟨r, statuses, _, eq⟩ := h
      cases eq
      exact keep ⟨rfl, rfl⟩
    | obtain ⟨r, picked, eq⟩ := h
      cases r with
      | Err _ => cases eq
      | Ok names =>
        cases eq
        first
          | exact keep ⟨rfl, rfl⟩
          | refine ⟨t.rules, fun ns e n m => ?_⟩
            cases e
            obtain ⟨row, mr, rfl⟩ := selected_from picked n m
            exact real row mr

theorem Resumes.truthful {p evidence next} (law : Resumes p evidence (.Ok (.Pending next))) (real : RealParents evidence) (t : Truthful p) : Truthful next := by
  obtain ⟨⟨r, current⟩, applied, continuation⟩ := law
  cases r with
  | Err _ => cases continuation
  | Ok u =>
    cases u
    obtain ⟨i, _, adv⟩ := continuation
    have := applied.truthful real t
    exact adv.truthful ⟨this.rules, this.parents⟩

theorem Histories.truthful {p evidence reply remaining} (trace : Histories p evidence reply remaining) (real : ∀ e ∈ evidence, RealParents e) (t : Truthful p) : TruthfulReply reply := by
  induction trace with
  | waiting => exact t
  | released _ => trivial
  | refused _ => trivial
  | advanced call _ ih => exact ih (fun e m => real e (.tail _ m)) (call.truthful (real _ List.mem_cons_self) t)

/-- **Announced in full, for every live call.** No premise is left about the policy, the plan or the tasks. -/
theorem live_covers {p : Pending} (live : Resumable p) (known_ : Truthful p) (t : name.Name) (canonical : Canonical t)
    {d : server.point.Demand} (asked : Pending.demand_for p t = .ok (some d)) :
    ∃ out, Pending.impl.predicates p = .ok out ∧ ∀ x ∈ d.predicates.val, x ∈ out.val := by
  have at_ := List.getElem?_eq_getElem live.live
  exact announced_covers p known_.fits _ at_ known_.parents
    (fun q id ps i work => (live.aligned.tasks _ (List.getElem_mem live.live)).named q id ps i work) t canonical asked

/-- What a handler can rely on in whatever pending step it holds. -/
def Informed (p : Pending) : Prop :=
  ∀ t, Canonical t → ∃ d announced, Pending.demand_for p t = .ok d ∧ Demanded p t d ∧
    Pending.impl.predicates p = .ok announced ∧ Announced p announced.val ∧
    ∀ asked, d = some asked → ∀ x ∈ asked.predicates.val, x ∈ announced.val

theorem informed {p : Pending} (live : Resumable p) (known_ : Truthful p) : Informed p := by
  intro t canonical
  obtain ⟨d, run, law⟩ := demand_for p known_.fits t (represented canonical)
  obtain ⟨out, go, says_⟩ := predicates p
  refine ⟨d, out, run, law, go, says_, ?_⟩
  rintro asked rfl
  obtain ⟨out', go', cover⟩ := live_covers live known_ t canonical run
  cases Result.ok.inj (go.symm.trans go'); exact cover

theorem served_truthful {i caller bind call aliases revision pin reply} (inputs : Inputs i caller) (read : BoundOn i bind call aliases)
    (answer : Served i caller revision (Answer bind call aliases) (.served pin reply)) : TruthfulReply reply := by
  rcases answer with ⟨_, _, bad⟩ | ⟨c, desc, stage⟩
  · cases bad
  rcases stage with ⟨_, _, bad⟩ | ⟨db, created, stage⟩
  · cases bad
  rcases stage with ⟨_, _, bad⟩ | ⟨s, installed, stage⟩
  · cases bad
  rcases stage with ⟨_, _, bad⟩ | ⟨p, checked, _, answer, eq⟩
  · cases bad
  cases eq
  have ready := serving (started (SchemaRules.catalog_facts desc).2.2.2 (inputs.live c desc) inputs.policy created) installed
  obtain ⟨origin, inv⟩ := invocation inputs desc created installed
  have srv : Serving pin.server := (pinned_fields checked).2.1.symm ▸ ready
  have source : Interpreted i (.Ok pin.server.store.catalog) := by rw [(pinned_fields checked).2.1]; exact origin
  exact answer.truthful (read _ source srv.store.live) srv (pinned_fits ready inv checked)

/-- **From descriptor bytes to every fact a handler is asked for**: whatever the call, and whatever the host has
    reported so far, a step that still waits asks for exactly the facts that matter to each row, and announced them all. -/
theorem from_descriptors_informed {i caller bind call aliases} (inputs : Inputs i caller) (revision : Str) (read : BoundOn i bind call aliases)
    {observations} (rep : HistoryRepresentation observations) (real : ∀ e ∈ observations, RealParents e) :
    ∃ initial, PublicCall i caller revision call aliases = .ok initial ∧
      ∀ pin reply, initial = .served pin reply → ∃ final remaining, ObservationCalls observations reply final remaining ∧
        ∀ p, final = .Ok (.Pending p) → Informed p := by
  obtain ⟨initial, run, only, more⟩ := from_descriptors_history inputs revision read rep
  refine ⟨initial, run, fun pin reply same => ?_⟩
  obtain ⟨final, remaining, calls, live, _, law⟩ := more pin reply same
  refine ⟨final, remaining, calls, ?_⟩
  rintro p rfl
  have start := served_truthful inputs read ((only _).mpr same.symm)
  have trace := (law _ _).mpr ⟨rfl, rfl⟩
  suffices known_ : TruthfulReply (.Ok (.Pending p)) from informed live known_
  match reply, start, trace with
  | .Err _, _, trace => rw [trace.1]; trivial
  | .Ok (.Ready _), _, trace => rw [trace.1]; trivial
  | .Ok (.Pending _), start, trace => exact Histories.truthful trace real start

#print axioms from_descriptors_informed
end AuthzProof.Enforcement
