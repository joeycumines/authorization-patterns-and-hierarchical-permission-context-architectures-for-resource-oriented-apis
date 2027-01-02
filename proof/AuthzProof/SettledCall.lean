module
public import AuthzProof.HiddenRow
public import AuthzProof.Released
public import AuthzProof.ResumeHistory

/-! §4.3. **What a refusal says is settled before any row is read**, wherever a requirement keeps absence from the
    caller. The verdict then has its cause already. Whatever the lookups find, in whatever number, a refusal names that
    cause, so a hidden row, a row of another collection, several matches and nothing at all read the same. -/

@[expose] public section
open Aeneas.Bounded authz server.flow server.verdict
namespace AuthzProof.Enforcement
open Gives Grants

/-- The call has this cause to report, and nothing still to be read can come before it. -/
structure Settled (p : Pending) (c : Cause) : Prop where
  first : p.verdict.first = some c
  own : c.group = UNDISCLOSED
  ahead : ∀ t ∈ p.tasks.val, ∀ n ∈ t.needs.val, n.item = none → n.group = UNDISCLOSED → c.order.val ≤ n.order.val

/-- A step that only adds later causes. -/
structure Keeps (p q : Pending) (c : Cause) : Prop where
  first : p.verdict.first = some c → q.verdict.first = some c
  tasks : q.tasks = p.tasks
  batch : q.batch_denial = p.batch_denial
  slots : q.statuses.val.length = p.statuses.val.length
  domain : q.domain = p.domain

theorem Keeps.refl (p c) : Keeps p p c := ⟨id, rfl, rfl, rfl, rfl⟩
theorem Keeps.trans {p q r c} (a : Keeps p q c) (b : Keeps q r c) : Keeps p r c :=
  ⟨fun h => b.first (a.first h), b.tasks.trans a.tasks, b.batch.trans a.batch, b.slots.trans a.slots, b.domain.trans a.domain⟩
theorem Settled.keeps {p q c} (h : Settled p c) (k : Keeps p q c) : Settled q c := ⟨k.first h.first, h.own, k.tasks ▸ h.ahead⟩

private theorem with_first {v : Verdict} {c : Cause} (own : c.group = UNDISCLOSED) {group : Std.U8} {order : Std.Usize}
    (late : group = UNDISCLOSED → c.order.val ≤ order.val) (denial) (h : v.first = some c) : (v.with group order denial).first = some c := by
  unfold Verdict.with
  split
  · rename_i yields
    unfold Yields at yields
    rw [h] at yields
    rcases yields with lt | ⟨same, lt⟩
    · rw [own] at lt; exact (Nat.not_lt_zero _ lt).elim
    · exact absurd lt (Nat.not_lt.mpr (late (same.trans own)))
  · exact h

private theorem verdict_none (p : Pending) (i : Std.Usize) (v) : (WithVerdict p v (some i)).verdict = p.verdict := by
  unfold WithVerdict Shown; dsimp only; split <;> rfl

theorem explained_keeps {p : Pending} {c : Cause} (own : c.group = UNDISCLOSED) {item} {group : Std.U8} {order : Std.Usize}
    (late : item = none → group = UNDISCLOSED → c.order.val ≤ order.val) (denial) : Keeps p (Explained p item group order denial) c := by
  refine ⟨fun h => ?_, by rw [(explained_judged ..).same], by rw [(explained_judged ..).same], (explained_judged ..).statuses, by rw [(explained_judged ..).same]⟩
  cases item with
  | none => exact with_first own (late rfl) denial h
  | some i => unfold Explained; rw [verdict_none]; exact h

theorem refused_keeps (p : Pending) (item) (c : Cause) : Keeps p (RefuseNow p item) c := by
  refine ⟨fun h => ?_, by rw [(refused_judged ..).same], by rw [(refused_judged ..).same], (refused_judged ..).statuses, by rw [(refused_judged ..).same]⟩
  cases item with
  | none => exact h
  | some i =>
    unfold RefuseNow; rw [verdict_none]
    unfold Deferring; dsimp only; split <;> exact h

theorem decided_keeps (p : Pending) {v : Verdict} (item) (c : Cause) (same : v.first = (VerdictOf p item).first) : Keeps p (Decided p v item) c := by
  refine ⟨fun h => ?_, by rw [(decided_judged ..).same], by rw [(decided_judged ..).same], (decided_judged ..).statuses, by rw [(decided_judged ..).same]⟩
  rcases decided_of p v item none with e | ⟨rfl, e⟩
  · exact (congrArg _ e).trans h
  · exact ((congrArg _ e).trans same).trans h

private theorem lacked_keeps {p : Pending} {item addressed q} (h : Lacks p item addressed q) (c) : Keeps p q c := by
  refine Keeps.trans (q := MissNow p item) (decided_keeps p item c rfl) ?_
  unfold Lacks at h
  generalize MissNow p item = r at h
  cases item with
  | none =>
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨id, rfl, rfl, rfl, rfl⟩
    · exact ⟨id, rfl, rfl, rfl, rfl⟩
  | some i =>
    unfold AbsentAt AbsentItem at h
    cases hfb : OperationFallback r <;> rw [hfb] at h
    · rcases h with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ <;> exact ⟨id, rfl, rfl, by first | rfl | simp, rfl⟩
    · subst h; exact ⟨id, rfl, rfl, by simp, rfl⟩

private theorem lost_keeps {p : Pending} {item addressed q} (h : Loses p item addressed q) (c) : Keeps p q c := by
  rcases h with ⟨_, rfl⟩ | ⟨_, h⟩
  · exact refused_keeps ..
  · exact lacked_keeps h c

private theorem need_keeps {row absent n p q c} (own : c.group = UNDISCLOSED) (late : n.item = none → n.group = UNDISCLOSED → c.order.val ≤ n.order.val)
    (h : ObservesNeed row absent n p q) : Keeps p q c := by
  rcases h with ⟨_, ⟨_, h⟩ | ⟨_, rfl⟩⟩ | ⟨_, h⟩
  · exact lacked_keeps h c
  · exact .refl ..
  have noted : Keeps p (Noted p n) c := explained_keeps own late _
  have kept : Keeps p (Kept p n) c := by
    unfold Kept; split
    · exact noted
    · exact .refl ..
  rcases h with ⟨_, rfl⟩ | ⟨_, ⟨_, h⟩ | ⟨_, ⟨_, ⟨_, rfl⟩ | ⟨_, h⟩⟩ | ⟨_, rfl⟩⟩⟩
  · exact .refl ..
  · exact lost_keeps h c
  · exact kept
  · exact kept.trans (lost_keeps h c)
  · unfold Denies; split
    · exact noted.trans (decided_keeps _ _ _ rfl)
    · exact noted.trans (refused_keeps ..)

private theorem shared_keeps {c : Cause} (own : c.group = UNDISCLOSED) (item p ns) : Keeps p (SharedDenials item p ns) c := by
  unfold SharedDenials
  induction ns generalizing p with
  | nil => exact .refl ..
  | cons n ns ih =>
    refine .trans ?_ (ih _)
    dsimp only
    split
    · exact explained_keeps own (fun _ e => absurd e (by decide)) _
    · exact .refl ..

private theorem explains_keeps {c : Cause} (own : c.group = UNDISCLOSED) {item n p q} (h : ExplainsShared item n p q) : Keeps p q c := by
  obtain ⟨i, _, rfl⟩ := h
  split
  · exact shared_keeps own ..
  · exact .refl ..

private theorem other {item : Option Std.Usize} {group : Std.U8} {c : Cause} {order : Std.Usize} (ne : group ≠ UNDISCLOSED) :
    item = none → group = UNDISCLOSED → c.order.val ≤ order.val := fun _ e => (ne e).elim

private theorem filled_keeps {t p n q} (h : Fills t p n (.Ok (),q)) (c) : Keeps p q c := by
  rcases h with ⟨_, ⟨_, eq⟩ | ⟨_, eq⟩⟩ | ⟨_, eq⟩ <;> cases eq <;> exact ⟨id, rfl, rfl, rfl, rfl⟩

private theorem search_keeps {c : Cause} (own : c.group = UNDISCLOSED) {t p key range rows q} (h : ResolvesMatches t p key range rows (.Ok (),q)) :
    Keeps p q c := by
  have first (n : Need) : Keeps p (if n.addressed then p else Explained p n.item INDEPENDENT n.order n.denial) c := by
    split
    · exact .refl ..
    · exact explained_keeps own (other (by decide)) _
  have start (alerts) : Keeps p {p with alerts} c := ⟨id, rfl, rfl, rfl, rfl⟩
  unfold ResolvesMatches at h
  cases needs : t.needs.val with
  | nil => rw [needs] at h; cases h
  | cons n ns =>
    rw [needs] at h
    dsimp only at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases h with ⟨_, h⟩ | ⟨_, bad⟩
      case inr => cases bad
      match rows, h with
      | [], ⟨_, h, eq⟩ => cases eq; exact lost_keeps h c
      | [_], .inl ⟨_, h⟩ => exact filled_keeps h c
      | [_], .inr ⟨_, _, h, eq⟩ => cases eq; exact lost_keeps h c
      | _ :: _ :: _, ⟨alerts, _, _, h, eq⟩ => cases eq; exact (start alerts).trans (lost_keeps h c)
    unfold KnownMatches at h
    match rows, h with
    | [], ⟨r, h, eq⟩ =>
      cases eq
      rcases h with ⟨_, h⟩ | ⟨_, rfl⟩
      · exact (first n).trans (lost_keeps h c)
      · exact (first n).trans (refused_keeps ..)
    | [row], h =>
      rcases h with ⟨_, r, seen, h⟩ | ⟨_, bad⟩
      case inr => cases bad
      have seen : Keeps p r c := by
        split at seen
        · exact explains_keeps own seen
        · exact seen ▸ .refl ..
      rcases h with ⟨_, h⟩ | ⟨_, eq⟩
      · exact seen.trans (filled_keeps h c)
      · cases eq
        refine (seen.trans (explained_keeps own (other ?_) _)).trans (refused_keeps ..)
        split <;> decide
    | _ :: _ :: _, h =>
      rcases h with ⟨_, r, ⟨alerts, _, h⟩, eq⟩ | ⟨_, bad⟩
      case inr => cases bad
      cases eq
      split at h
      · obtain ⟨r, seen, rfl⟩ := h
        exact (((start alerts).trans (seen.rel (R := fun a b => Keeps a b c) (fun s => .refl s c) .trans (explains_keeps own))).trans
          (explained_keeps own (other (by decide)) _)).trans (refused_keeps ..)
      · subst h
        exact ((start alerts).trans (explained_keeps own (other (by decide)) _)).trans (refused_keeps ..)

private theorem walk_keeps {c : Cause} (own : c.group = UNDISCLOSED) {row absent k ns p q} (h : Through (fun _ => ObservesNeed row absent) k ns p q)
    (late : ∀ n ∈ ns, n.item = none → n.group = UNDISCLOSED → c.order.val ≤ n.order.val) : Keeps p q c := by
  induction h with
  | nil => exact .refl ..
  | cons _ step _ ih => exact (need_keeps own (late _ List.mem_cons_self) step).trans (ih fun n mem => late n (List.mem_cons_of_mem _ mem))

/-- One piece of evidence leaves the cause where it is, whatever it says. -/
theorem applied_keeps {p t e q c} (h : AppliesFor p t e (.Ok (),q)) (here : t ∈ p.tasks.val) (s : Settled p c) : Keeps p q c := by
  have placed {item} {row : server.Observation} (h : (match row.row with
      | .Member facts => fun r => ∃ s, CollisionStatus t p row.name facts s ∧ CollisionUpdate p item s r
      | _ => InstallsDestination t p (item.getD FirstSlot) row.name) (.Ok (),q)) : Keeps p q c := by
    cases present : row.row <;> rw [present] at h <;> dsimp only at h
    case Member =>
      obtain ⟨s, _, h⟩ := h
      unfold CollisionUpdate at h
      cases item with
      | none => cases h
      | some i => rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h; exact ⟨id, rfl, rfl, by first | rfl | simp [WithFinding], rfl⟩
    all_goals
      obtain ⟨_, result, _, _, h⟩ := h
      cases result <;> cases h
      exact ⟨id, rfl, rfl, by first | rfl | simp [WithFinding], rfl⟩
  unfold AppliesFor at h
  cases work : t.work <;> cases e <;> simp only [work] at h
  case Read.Row d row =>
    rcases h with ⟨_, r, walk, eq⟩ | ⟨_, h⟩
    · cases eq; exact walk_keeps s.own walk (s.ahead t here)
    · cases h
  case HandlerPolicy.Policy | DeploymentPolicy.Policy =>
    rw [PolicyReport.passed h |>.2.2.2]; exact .refl ..
  case Resolve.Matches =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact search_keeps s.own h
    · cases h
  case FilterParents.Parents | FilterItems.Items =>
    rcases h with ⟨_, r, _, h⟩ | ⟨_, h⟩
    · cases r <;> cases h; exact ⟨id, rfl, rfl, by first | rfl | simp [WithFinding], rfl⟩
    · cases h
  case Destination.Destination =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact placed h
    · cases h
  case PartialBatch.Batch =>
    rcases h with ⟨_, r, statuses, records, eq⟩ | ⟨_, h⟩
    · cases eq; exact ⟨id, rfl, rfl, records.length, rfl⟩
    · cases h
  all_goals cases h

/-- Nothing still to be read can improve on the cause, so a refusal ends the call. -/
theorem Settled.ends {p : Pending} {c : Cause} (s : Settled p c) (refused : p.verdict.refused = true) {reply} (h : Advances p reply) :
    reply = .Err {c.denial with alerts := p.alerts} := by
  have dull : ∀ t ∈ p.tasks.val, Skippable p t := fun t mt => by
    unfold Skippable
    rw [ite_eq_left refused]
    rintro ⟨n, mn, none_, better⟩
    have never {group order} (late : group = UNDISCLOSED → c.order.val ≤ order.val) (yields : Yields p.verdict group order) : False := by
      unfold Yields at yields
      rw [s.first] at yields
      rcases yields with lt | ⟨same, lt⟩
      · rw [s.own] at lt; exact Nat.not_lt_zero _ lt
      · exact absurd lt (Nat.not_lt.mpr (late (same.trans s.own)))
    rcases better with ⟨_, yields⟩ | ⟨_, yields⟩
    · exact never (fun e => absurd e (by decide)) yields
    · exact never (s.ahead t mt n mn none_) yields
  obtain ⟨i, next, h⟩ := h
  have over : p.tasks.val.length ≤ i.val := by
    refine Nat.le_of_not_lt fun lt => ?_
    obtain ⟨t, at_, live⟩ := next.live lt
    exact live (dull t (List.mem_of_getElem? at_))
  have said : FinalRefusal {p with cursor := i} c.denial := ⟨over, by
    change (if p.verdict.refused then p.verdict.first.map (·.denial) else none) = _
    rw [refused, s.first]; rfl⟩
  have only {r} (pre : Preflights {p with cursor := i} r) : r = .Err c.denial := by
    rcases pre with ⟨_, s', ⟨_, e⟩, rfl⟩ | ⟨no, _⟩
    · exact congrArg _ (Option.some.inj (e.symm.trans said.2))
    · exact (no ⟨_, said⟩).elim
  match reply, h with
  | .Err _, ⟨s', pre, e⟩ => cases only pre; exact congrArg _ e
  | .Ok (.Pending _), ⟨pre, _⟩ => cases only pre
  | .Ok (.Ready _), ⟨pre, _⟩ => cases only pre

/-- **The first refusal ends the call, and says what was settled before it.** -/
theorem settled_refusal {p : Pending} {c : Cause} (s : Settled p c) {e : Evidence} {q : Pending} (h : AppliesEvidence p e (.Ok (),q))
    (refused : q.verdict.refused = true) {i : Std.Usize} {reply} (go : Advances {q with cursor := i} reply) :
    reply = .Err {c.denial with alerts := q.alerts} := by
  obtain ⟨t, at_, h⟩ := h
  have k := applied_keeps h (List.mem_of_getElem? at_) s
  have next := s.keeps k
  exact Settled.ends (p := {q with cursor := i}) ⟨next.first, next.own, next.ahead⟩ refused go

/-! ## Which requirement settles it -/

/-- What one requirement adds: causes and questions at its own place in the declared order, in the groups allowed to it. -/
structure Causes (i : Std.Usize) (c : request.Check) (G : Std.U8 → Prop) (p q : Pending) : Prop where
  first : q.verdict.first = p.verdict.first ∨
    ∃ g d, G g ∧ Denial.ForCheck p.domain c d ∧ Yields p.verdict g i ∧ q.verdict.first = some ⟨g, i, d⟩
  needs : ∀ t ∈ q.tasks.val, ∀ n ∈ t.needs.val, n.item = none → (∃ u ∈ p.tasks.val, n ∈ u.needs.val) ∨ G n.group ∧ n.order = i
  domain : q.domain = p.domain
  errors : q.errors = p.errors

section
variable {i : Std.Usize} {c : request.Check} {G : Std.U8 → Prop} {p q r : Pending}

theorem Causes.refl : Causes i c G p p := ⟨.inl rfl, fun t mt _ mn _ => .inl ⟨t, mt, mn⟩, rfl, rfl⟩

theorem Causes.trans (a : Causes i c G p q) (b : Causes i c G q r) : Causes i c G p r := by
  refine ⟨?_, fun t mt n mn none_ => ?_, b.domain.trans a.domain, b.errors.trans a.errors⟩
  · rcases b.first with same | ⟨g, d, ok, denial, yields, eq⟩
    · rw [same]; exact a.first
    · refine .inr ⟨g, d, ok, a.domain ▸ denial, ?_, eq⟩
      rcases a.first with same | ⟨g', d', _, _, yields', eq'⟩
      · unfold Yields at yields ⊢; rw [← same]; exact yields
      · unfold Yields at yields yields' ⊢
        rw [eq'] at yields
        cases was : p.verdict.first with
        | none => trivial
        | some x => rw [was] at yields'; exact Before.trans (b := ⟨g', i, d'⟩) (a := ⟨g, i, d⟩) yields yields'
  · rcases b.needs t mt n mn none_ with ⟨u, mu, mn⟩ | new
    · exact a.needs u mu n mn none_
    · exact .inr new

theorem Causes.same (verdict : q.verdict.first = p.verdict.first) (tasks : q.tasks = p.tasks) (domain : q.domain = p.domain)
    (errors : q.errors = p.errors) : Causes i c G p q := ⟨.inl verdict, fun t mt _ mn _ => .inl ⟨t, tasks ▸ mt, mn⟩, domain, errors⟩

private theorem explains {g d} (ok : G g) (denial : Denial.ForCheck p.domain c d) : Causes i c G p (Explained p none g i d) := by
  refine ⟨?_, fun t mt _ mn _ => .inl ⟨t, mt, mn⟩, rfl, rfl⟩
  change (p.verdict.with g i d).first = _ ∨ ∃ _ _, _ ∧ _ ∧ _ ∧ (p.verdict.with g i d).first = _
  unfold Verdict.with
  split
  · exact .inr ⟨g, d, ok, denial, ‹_›, rfl⟩
  · exact .inl rfl

private theorem explains_if {P : Prop} [Decidable P] {g d} (ok : P → G g) (denial : Denial.ForCheck p.domain c d) :
    Causes i c G p (if P then Explained p none g i d else p) := by
  split
  · exact explains (ok ‹_›) denial
  · exact .refl

private theorem refuses : Causes i c G p (RefuseNow p none) := .same rfl rfl rfl rfl
private theorem conceals : Causes i c G p (ConcealNow p none) := by unfold ConcealNow; rw [decided_call]; exact .same rfl rfl rfl rfl
private theorem loses {addressed} (h : Loses p none addressed q) : Causes i c G p q := by
  rcases h with ⟨_, rfl⟩ | ⟨_, h⟩
  · exact refuses
  unfold Lacks MissNow at h
  rw [decided_call] at h
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact .same rfl rfl rfl rfl
  · exact .same rfl rfl rfl rfl

private theorem row_causes {a n} {need : Need} (h : ReadRow a n need p q) (ok : G need.group) (place : need.order = i) : Causes i c G p q := by
  obtain ⟨⟨k, r⟩, place', t, atT, d, _, demand, _, needs, add, rfl⟩ := h
  have first : Causes i c G p r := by
    rcases place'.2 with ⟨_, e⟩ | ⟨_, ts, e, eq⟩
    · dsimp only at e; exact e ▸ .refl
    · dsimp only at eq
      refine eq ▸ ⟨.inl rfl, fun u mu _ mn _ => ?_, rfl, rfl⟩
      change u ∈ ts.val at mu
      rw [e] at mu
      rcases List.mem_append.mp mu with mu | mu
      · exact .inl ⟨u, mu, mn⟩
      · cases List.mem_singleton.mp mu; exact absurd mn List.not_mem_nil
  refine first.trans ⟨.inl rfl, fun u mu n mn _ => ?_, rfl, rfl⟩
  change u ∈ (r.tasks.set k _).val at mu
  rw [Slice.set_val] at mu
  rcases List.mem_or_eq_of_mem_set mu with mu | rfl
  · exact .inl ⟨u, mu, mn⟩
  · change n ∈ needs.val at mn
    rw [add] at mn
    rcases List.mem_append.mp mn with mn | mn
    · exact .inl ⟨t, List.mem_of_getElem? atT, mn⟩
    · cases List.mem_singleton.mp mn; exact .inr ⟨ok, place⟩

private theorem adds_task {t} (h : AddTask p t q) (new : ∀ n ∈ t.needs.val, G n.group ∧ n.order = i) : Causes i c G p q := by
  obtain ⟨ts, e, rfl⟩ := h
  refine ⟨.inl rfl, fun u mu n mn _ => ?_, rfl, rfl⟩
  change u ∈ ts.val at mu
  rw [e] at mu
  rcases List.mem_append.mp mu with mu | mu
  · exact .inl ⟨u, mu, mn⟩
  · cases List.mem_singleton.mp mu; exact .inr (new n mn)

/-- A cause that keeps absence is never displaced by one that does not. -/
theorem Causes.undisclosed (h : Causes i c G p q) (u : Undisclosed p.verdict) : Undisclosed q.verdict := by
  rcases h.first with same | ⟨g, d, _, _, yields, eq⟩
  · obtain ⟨x, first, own⟩ := u; exact ⟨x, same.trans first, own⟩
  · refine ⟨_, eq, ?_⟩
    obtain ⟨x, first, own⟩ := u
    unfold Yields at yields
    rw [first] at yields
    rcases yields with lt | ⟨same, _⟩
    · rw [own] at lt; exact (Nat.not_lt_zero _ lt).elim
    · exact same.trans own
end

private theorem own_undisclosed (v : Verdict) (order denial) : Undisclosed (v.with UNDISCLOSED order denial) := by
  unfold Verdict.with
  split
  · exact ⟨_, rfl, rfl⟩
  · rename_i no
    unfold Yields at no
    cases first : v.first with
    | none => rw [first] at no; exact (no trivial).elim
    | some c =>
      rw [first] at no
      refine ⟨c, first, UScalar.val_inj ?_⟩
      have : ¬ (0 : Nat) < c.group.val := fun lt => no (.inl lt)
      exact Nat.eq_zero_of_not_pos this

section
variable {s : server.Server} {a : server.Authority} {m : descriptor.Method} {cs : Checks} {place : Option name.Name} {i : Std.Usize}
  {c : request.Check} {p q : Pending}

/-- The caller may not learn that what this requirement names on the addressed field is missing. A name that led where the caller may not
see is judged as if it led nowhere. -/
def Concealed (s : server.Server) (a : server.Authority) (m : descriptor.Method) (errors : policy.ErrorPolicy) (c : request.Check) : Prop :=
  Addressed m c ∧ match Absent c with
    | .Missing rs => ¬ DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key rs
    | .Concrete n => PreviewAt m c (.Concrete n) a.rules.val errors .Pending ∧ (∀ path, c.target ≠ .ParentOf path) ∧ ¬ ReportsMissing s a.rules.val n
    | .Wildcard q => c.hidden = none ∧ PreviewAt m c (.Wildcard q) a.rules.val errors .Pending ∧ ResourceTarget c.target ∧
        ¬ DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key (singleton q)
    | _ => False

/-- This requirement is on a parent derived from the name. -/
def Derived (c : request.Check) : Prop := ∃ path, c.target = .ParentOf path

/-- The groups in which a requirement can add a cause. Only one that keeps absence, or a derived parent, is in the first. -/
def Allowed (s : server.Server) (a : server.Authority) (m : descriptor.Method) (errors : policy.ErrorPolicy) (c : request.Check) (g : Std.U8) : Prop :=
  g = UNDISCLOSED → Concealed s a m errors c ∨ Derived c

private theorem late {errors} : Allowed s a m errors c INDEPENDENT := fun e => absurd e (by decide)

private theorem grouped {errors addressed role} : Allowed s a m errors c (Group c addressed role) := by
  intro own
  unfold Group at own
  split at own
  · cases own
  · split at own
    · exact .inr (‹_ ∧ _›).2
    · cases own

/-- A requirement on the addressed row itself is in the second group. -/
private theorem on_row {role} (plain : ∀ path, c.target ≠ .ParentOf path) : Group c true role = MATCHED := by
  unfold Group; rw [ite_eq_right (by decide), ite_eq_right fun ⟨_, path, e⟩ => plain path e]

private theorem matched {addressed role} (open_ : role ≠ .Hidden) (h : Group c addressed role = MATCHED) : addressed = true ∧ ∀ path, c.target ≠ .ParentOf path := by
  unfold Group at h
  split at h
  · cases h
  · rename_i on
    split at h
    · cases h
    · rename_i whole
      exact ⟨by cases addressed <;> simp_all, fun path e => whole ⟨open_, path, e⟩⟩

private theorem reads_causes {n addressed role} (own : addressed = true ↔ Addressed m c) (h : ReadsConcrete s a c none i n addressed place role p q)
    (row : role ≠ .Hidden → Absent c = .Concrete n ∧ PreviewAt m c (.Concrete n) a.rules.val p.errors .Pending) :
    Causes i c (Allowed s a m p.errors c) p q ∧
      (role ≠ .Hidden → Concealed s a m p.errors c → Undisclosed q.verdict) := by
  obtain ⟨d, denial, disclose, visible, shared, near, read⟩ := h
  dsimp only at read
  have kept : role ≠ .Hidden ∧ Group c addressed role = MATCHED ∧ disclose = false → Concealed s a m p.errors c := by
    rintro ⟨open_, group, shy⟩
    obtain ⟨on, plain⟩ := matched open_ group
    obtain ⟨at_, pending⟩ := row open_
    refine ⟨own.mp on, ?_⟩
    rw [at_]
    exact ⟨pending, plain, fun yes => by rw [visible.mpr yes] at shy; cases shy⟩
  have before := explains_if (i := i) (p := p) (G := Allowed s a m p.errors c) (P := role ≠ .Hidden ∧ Group c addressed role = MATCHED ∧ disclose = false) (g := UNDISCLOSED)
    (fun h _ => .inl (kept h)) denial
  have rest := (explains_if (G := Allowed s a m p.errors c) (P := role ≠ .Hidden ∧ shared = true) (fun _ => late) (before.domain ▸ denial)).trans (row_causes read grouped rfl)
  refine ⟨before.trans rest, fun open_ ⟨on, shy⟩ => rest.undisclosed ?_⟩
  rw [(row open_).1] at shy
  cases own.mpr on
  rw [ite_eq_left ⟨open_, on_row shy.2.1, Bool.eq_false_iff.mpr fun yes => shy.2.2 (visible.mp yes)⟩]
  exact own_undisclosed ..

private theorem absence_causes {addressed : Bool} (own : addressed = true ↔ Addressed m c) (h : ExplainsAbsence s a c none i addressed place p q) :
    Causes i c (Allowed s a m p.errors c) p q ∧
      (Concealed s a m p.errors c → (c.hidden ≠ none ∨ ∃ rs, c.address = .Missing rs) → Undisclosed q.verdict) := by
  obtain ⟨d, denial, h⟩ := h
  dsimp only at h
  cases away : Absent c <;> rw [away] at h <;> dsimp only at h
  case Missing rs =>
    rcases h with ⟨yes, rfl⟩ | ⟨no, rfl⟩
    · refine ⟨?_, fun ⟨_, shy⟩ _ => by rw [away] at shy; exact (shy yes).elim⟩
      split
      · rename_i free; rw [free]; exact explains late denial
      · exact .refl
    · have ok : Allowed s a m p.errors c (if addressed then UNDISCLOSED else INDEPENDENT) := by
        split
        · exact fun _ => .inl ⟨own.mp ‹_›, by rw [away]; exact no⟩
        · exact late
      refine ⟨?_, fun yes _ => ?_⟩
      · split
        · exact (explains ok denial).trans refuses
        · exact (explains ok denial).trans conceals
      · rw [own.mpr yes.1, ite_eq_left rfl]
        have := own_undisclosed p.verdict i d
        split
        · exact this
        · unfold ConcealNow; rw [decided_call]; exact this
  case Concrete parent =>
    rcases h with ⟨⟨_, pending⟩, h⟩ | ⟨no, rfl⟩
    · obtain ⟨causes, shows⟩ := reads_causes own h fun _ => ⟨away, pending⟩
      exact ⟨causes, fun yes _ => shows nofun yes⟩
    · refine ⟨.refl, fun ⟨_, shy⟩ which => ?_⟩
      rw [away] at shy
      rcases which with veiled | ⟨_, e⟩
      · exact (no ⟨veiled, shy.1⟩).elim
      · unfold Absent at away
        cases seen : c.hidden with
        | none => rw [seen, e] at away; cases away
        | some _ => exact (no ⟨by rw [seen]; nofun, shy.1⟩).elim
  case Wildcard range =>
    refine ⟨h ▸ .refl, fun ⟨_, shy⟩ which => ?_⟩
    rw [away] at shy
    rcases which with veiled | ⟨_, e⟩
    · exact (veiled shy.1).elim
    · rw [Absent.plain shy.1, e] at away; cases away
  all_goals exact ⟨h ▸ .refl, fun ⟨_, shy⟩ _ => by rw [away] at shy; exact shy.elim⟩

/-- The evidence that one requirement asks for. -/
private theorem obliged_causes {out : Update Pending} (h : ObligationFor s a m c none i cs place p out) (pending : MethodPreview m c a.rules.val p.errors .Pending) :
    Causes i c (Allowed s a m p.errors c) p out.2 ∧
      (out.1 = .Ok () → c.hidden = none → Concealed s a m p.errors c → Undisclosed out.2.verdict) := by
  obtain ⟨addressed, own, d, denial, work⟩ := h
  unfold MethodPreview at pending
  cases addr : c.address <;> rw [addr] at work pending <;> dsimp only at work
  case Concrete n =>
    rcases work with ⟨_, rfl⟩ | ⟨_, w, reads, rfl⟩
    · exact ⟨.refl, nofun⟩
    · obtain ⟨causes, shows⟩ := reads_causes own reads fun open_ => by
        have seen : c.hidden = none := Classical.byContradiction fun no => open_ (RoleOf.hidden no)
        exact ⟨(Absent.plain seen).trans addr, pending⟩
      exact ⟨causes, fun _ seen yes => shows (by rw [RoleOf.known seen]; nofun) yes⟩
  case Wildcard range =>
    rcases work with ⟨res, disclose, visible, primary, _, _, _, w, add, rfl⟩ | ⟨other, ⟨_, w, add, rfl⟩ | ⟨_, rfl⟩⟩
    · unfold AddRange at add
      dsimp only at add
      have before := explains_if (i := i) (p := p) (G := Allowed s a m p.errors c) (P := addressed = true ∧ disclose = false ∧ RoleOf c = .Known) (g := UNDISCLOSED) (fun ⟨on, shy, known⟩ _ => .inl ⟨own.mp on, by
        have seen : c.hidden = none := Classical.byContradiction fun no => by rw [RoleOf.hidden no] at known; cases known
        rw [Absent.plain seen, addr]
        exact ⟨seen, pending, res, fun yes => by rw [visible.mpr yes] at shy; cases shy⟩⟩) denial
      have rest := adds_task (c := c) (i := i) (G := Allowed s a m p.errors c) add fun n mn => by
        cases List.mem_singleton.mp (show n ∈ [_] from mn)
        exact ⟨by dsimp only; split <;> exact fun e => absurd e (by decide), rfl⟩
      refine ⟨before.trans rest, fun _ seen ⟨on, shy⟩ => rest.undisclosed ?_⟩
      rw [Absent.plain seen, addr] at shy
      cases own.mpr on
      rw [ite_eq_left ⟨rfl, Bool.eq_false_iff.mpr fun yes => shy.2.2.2 (visible.mp yes), RoleOf.known seen⟩]
      exact own_undisclosed ..
    · refine ⟨adds_task add fun _ mn => absurd mn List.not_mem_nil, fun _ seen ⟨_, shy⟩ => ?_⟩
      rw [Absent.plain seen, addr] at shy
      exact (other shy.2.2.1).elim
    · exact ⟨.refl, nofun⟩
  all_goals subst work; exact ⟨.refl, nofun⟩

/-- **What one requirement can say.** Only one that keeps absence, or a derived parent, adds a cause of the first group. -/
theorem one_causes (h : ScheduleOne s a m c none i cs place p (.Ok (),q)) : Causes i c (Allowed s a m p.errors c) p q ∧
    (Concealed s a m p.errors c → Undisclosed q.verdict) := by
  obtain ⟨addressed, own, r, first, view, preview, h⟩ := h
  obtain ⟨start, away⟩ := absence_causes (p := p) own first
  rw [start.errors] at preview
  rcases h with ⟨seen, h⟩ | ⟨veiled, ⟨holds, u⟩, pursued, w, last, eq⟩
  · have settled (yes : Concealed s a m p.errors c) (no : view ≠ .Pending) : Undisclosed r.verdict := by
      refine away yes (.inr ?_)
      have shy := yes.2
      rw [Absent.plain seen] at shy
      have only (w : MethodPreview m c a.rules.val p.errors .Pending) : False :=
        no ((method_check_preview m c c.address a.rules p.errors).unique preview w)
      unfold MethodPreview at only
      cases addr : c.address <;> rw [addr] at shy only <;> dsimp only at shy
      · exact (only shy.1).elim
      · exact (only shy.2.1).elim
      all_goals first | exact ⟨_, rfl⟩ | exact shy.elim
    cases view with
    | Allowed | Refuse => cases h; exact ⟨start, fun yes => settled yes nofun⟩
    | Pending =>
      obtain ⟨more, shows⟩ := obliged_causes h (by rw [start.errors]; exact preview)
      rw [start.errors] at more shows
      exact ⟨start.trans more, shows rfl seen⟩
  · cases eq
    have more : Causes i c (Allowed s a m p.errors c) r u := by
      rcases pursued with ⟨_, e⟩ | ⟨_, h⟩
      · cases e; exact .refl
      cases view with
      | Pending =>
        obtain ⟨r', h, e⟩ := h; cases e
        have := (obliged_causes h (by rw [start.errors]; exact preview)).1
        rwa [start.errors] at this
      | _ => cases h; exact .refl
    have rest : Causes i c (Allowed s a m p.errors c) r q := more.trans (by
      rcases last with ⟨_, rfl⟩ | ⟨_, lost⟩
      · exact .refl
      · exact loses lost)
    exact ⟨start.trans rest, fun yes => rest.undisclosed (away yes (.inl veiled))⟩

/-- What comes later in the declared order changes nothing. -/
private theorem Settled.later {x : Cause} (h : Settled p x) (late : x.order.val ≤ i.val) {G} (k : Causes i c G p q) : Settled q x := by
  refine ⟨?_, h.own, fun t mt n mn none_ own => ?_⟩
  · rcases k.first with same | ⟨g, d, _, _, yields, _⟩
    · exact same.trans h.first
    · unfold Yields at yields
      rw [h.first] at yields
      rcases yields with lt | ⟨_, lt⟩
      · rw [h.own] at lt; exact (Nat.not_lt_zero _ lt).elim
      · exact absurd lt (Nat.not_lt.mpr late)
  · rcases k.needs t mt n mn none_ with ⟨u, mu, mn⟩ | ⟨_, e⟩
    · exact h.ahead u mu n mn none_ own
    · rw [e]; exact late

private theorem rest_settles {x : Cause} : ∀ {n xs p out}, Walk (fun i c => ScheduleOne s a m c none i cs place) n xs p out → out.1 = .Ok () → x.order.val ≤ n →
    Settled p x → Settled out.2 x := by
  intro n xs p out walk
  induction walk with
  | nil => exact fun _ _ h => h
  | @more i n c xs p t out at_ head _ ih => exact fun ok le h => ih ok (Nat.le_succ_of_le le) (h.later (by rw [at_]; exact le) (one_causes head).1)
  | stop => nofun

/-- Nothing so far keeps an absence from the caller. -/
private structure Open (p : Pending) : Prop where
  first : ∀ x, p.verdict.first = some x → x.group ≠ UNDISCLOSED
  needs : ∀ t ∈ p.tasks.val, ∀ n ∈ t.needs.val, n.item = none → n.group ≠ UNDISCLOSED

/-- **Which requirement settles it.** Take the first requirement, in declared order, that keeps from the caller that the
addressed name is missing, where none before it is on a derived parent. Once the checks are scheduled, and before any row is
read, its denial is the call's cause and nothing still to be read can come before it. -/
theorem scheduled_settles {target : Option request.Address} {hidden : Bool} (h : Scheduled s a m target hidden cs none p (.Ok (),q)) (fresh : p.verdict.first = none)
    (empty : p.tasks.val = []) {k : Std.Usize} (at_ : cs.val[k.val]? = some c) (kept : Concealed s a m p.errors c)
    (sole : ∀ (j : Nat) x, j < k.val → cs.val[j]? = some x → ¬ Concealed s a m p.errors x ∧ ¬ Derived x) :
    ∃ d, Denial.ForCheck p.domain c d ∧ Settled q ⟨UNDISCLOSED, k, d⟩ := by
  obtain ⟨place, _, b, marks, h⟩ := h
  obtain ⟨first, tasks, domain, errors⟩ : b.verdict.first = none ∧ b.tasks.val = [] ∧ b.domain = p.domain ∧ b.errors = p.errors := by
    rcases marks with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · unfold MissNow; rw [decided_call]; exact ⟨fresh, empty, rfl, rfl⟩
    · exact ⟨fresh, empty, rfl, rfl⟩
  have start : Open b := ⟨fun x e => (by rw [first] at e; cases e), fun t mt => (by rw [tasks] at mt; cases mt)⟩
  suffices go : ∀ {n xs r out}, Walk (fun i c => ScheduleOne s a m c none i cs place) n xs r out → out.1 = .Ok () → n ≤ k.val →
      (∀ j : Nat, xs[j]? = cs.val[n + j]?) → r.domain = p.domain → r.errors = p.errors → Open r →
      ∃ d, Denial.ForCheck p.domain c d ∧ Settled out.2 ⟨UNDISCLOSED, k, d⟩ from
    go h rfl (Nat.zero_le _) (fun j => by rw [Nat.zero_add]) domain errors start
  intro n xs r out walk
  induction walk with
  | @nil n _ =>
    intro _ le same
    have := same (k.val - n)
    rw [Nat.add_sub_cancel' le, at_] at this
    cases this
  | @more i n x xs r t out here head rest ih =>
    intro ok le same dom err open_
    have mine : cs.val[n]? = some x := (same 0).symm
    obtain ⟨causes, keeps⟩ := one_causes head
    rw [err] at causes keeps
    by_cases last : n = k.val
    · subst last
      cases at_.symm.trans mine
      cases UScalar.val_inj here
      obtain ⟨y, first, own⟩ := keeps kept
      have new : ∃ d, Denial.ForCheck p.domain c d ∧ t.verdict.first = some ⟨UNDISCLOSED, k, d⟩ := by
        rcases causes.first with old | ⟨g, d, _, denial, _, e⟩
        · exact (open_.first y (old ▸ first) own).elim
        · cases first.symm.trans e; cases own; exact ⟨d, dom ▸ denial, e⟩
      obtain ⟨d, denial, new⟩ := new
      refine ⟨d, denial, rest_settles rest ok (Nat.le_succ _) ⟨new, rfl, fun u mu z mz none_ own => ?_⟩⟩
      rcases causes.needs u mu z mz none_ with ⟨w, mw, mz⟩ | ⟨_, e⟩
      · exact (open_.needs w mw z mz none_ own).elim
      · rw [e]; exact Nat.le_refl _
    · have lt : n < k.val := Nat.lt_of_le_of_ne le last
      have ⟨no, whole⟩ := sole n x lt mine
      have never {g} (h : Allowed s a m p.errors x g) : g ≠ UNDISCLOSED := fun e => (h e).elim no whole
      refine ih ok lt (fun j => ?_) (causes.domain.trans dom) (causes.errors.trans err) ⟨fun y e => ?_, fun u mu z mz none_ => ?_⟩
      · have := same (j + 1); rw [List.getElem?_cons_succ] at this; rw [this]; congr 1; omega
      · rcases causes.first with old | ⟨g, d, ok, _, _, e'⟩
        · exact open_.first y (old ▸ e)
        · cases e.symm.trans e'; exact never ok
      · rcases causes.needs u mu z mz none_ with ⟨w, mw, mz⟩ | ⟨ok, _⟩
        · exact open_.needs w mw z mz none_
        · exact never ok
  | stop => nofun
end

/-! ## Every denial of one call -/

/-- The call is not a batch. -/
structure Single (p : Pending) : Prop where
  batch : p.batch_denial = none
  slots : p.statuses.val = []

theorem Single.keeps {p q c} (h : Single p) (k : Keeps p q c) : Single q :=
  ⟨k.batch.trans h.batch, List.eq_nil_of_length_eq_zero (k.slots.trans (by rw [h.slots]; rfl))⟩

private theorem denied_at_end {p : Pending} {c : Cause} (settled : p.verdict.first = some c) (single : Single p) {st} (h : Advances p (.Err st)) (denial : IsDenial (some st)) :
    st = {c.denial with alerts := p.alerts} := by
  obtain ⟨i, _, s, pre, rfl⟩ := h
  have batch {s'} (h : BatchRefusal {p with cursor := i} s') : ({s' with alerts := p.alerts} : server.Status) = {c.denial with alerts := p.alerts} := by
    rcases h with ⟨_, said⟩ | ⟨_, bad⟩
    · change p.verdict.first.map (·.denial) = _ at said
      rw [settled] at said; cases said; rfl
    · exact absurd (bad.symm.trans single.batch) nofun
  obtain ⟨message, key, resource, failure⟩ := denial
  change Handler.reason s.failure = _ at failure
  rcases pre with ⟨_, s', ⟨_, said⟩, e⟩ | ⟨_, ⟨_, s', ⟨_, _, _, bad⟩, e⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, ⟨_, s', bad, e⟩ | ⟨_, rest⟩⟩⟩⟩
  · cases e
    change (if p.verdict.refused then p.verdict.first.map (·.denial) else none) = _ at said
    split at said
    · rw [settled] at said; cases said; rfl
    · cases said
  · cases e
    exact batch bad
  · cases bad
  · cases e
    exact batch bad
  · rcases rest with ⟨_, e⟩ | ⟨_, ⟨_, ⟨all, _⟩ | ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩⟩ | ⟨_, ⟨_, e⟩ | ⟨_, first⟩⟩⟩
    · cases e; cases failure
    · exact (all.1 single.slots).elim
    · cases e; cases failure
    · cases e
    · cases e; cases failure
    · have here : some s ∈ p.statuses.val := Scan.First.mem (P := (· ≠ none)) first
      rw [single.slots] at here; cases here

/-- What refuses the call beside its requirements: a policy, which writes its own denial, or the name of a new resource that is taken. -/
def Beyond (domain : Str) (t : server.flow.Task) (s : server.Status) : Prop :=
  match t.work with
  | .HandlerPolicy _ | .DeploymentPolicy _ => ∃ key shown, Denial.Issued domain key shown s
  | .Destination .. => s = t.denial
  | _ => False

private theorem _root_.AuthzProof.Enforcement.RecordsFailures.fault {domain slots fs out} (h : RecordsFailures domain slots fs out) {st} (e : out.1 = .Err st) :
    st = Handler.unavailable domain := by
  induction h with
  | nil => cases e
  | accepted _ _ ih => exact ih e
  | refused => cases e; rfl

/-- An answer fails by itself only when a policy refuses, a name is taken, or the host's answer is not one the question allows. -/
private theorem fails_alone {p : Pending} {t e q st} (h : AppliesFor p t e (.Err st,q)) (denial : IsDenial (some st)) : Beyond p.domain t st := by
  have fault {domain} (e : st = Handler.unavailable domain) : False := by
    subst e; obtain ⟨_, _, _, e⟩ := denial; cases e
  unfold AppliesFor at h
  unfold Beyond
  cases work : t.work <;> cases e <;> simp only [work] at h
  all_goals try solve | cases h; exact (fault rfl).elim
  case HandlerPolicy.Policy | DeploymentPolicy.Policy => exact h.refused.2.resolve_right fault
  all_goals rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> try solve | cases h; exact (fault rfl).elim
  case Read.Row => obtain ⟨_, _, h⟩ := h; cases h
  case Resolve.Matches => obtain ⟨_, e⟩ := h.faulted; exact (fault e).elim
  case FilterParents.Parents | FilterItems.Items =>
    obtain ⟨r, filters, h⟩ := h
    cases r <;> cases h
    exact (fault filters.1).elim
  case Destination.Destination =>
    rename_i row _
    cases present : row.row <;> rw [present] at h <;> dsimp only at h
    case Member =>
      obtain ⟨s, taken, h⟩ := h
      have mine : st = s := by
        unfold CollisionUpdate at h
        split at h
        · cases h; rfl
        · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h; rfl
      rw [mine] at denial ⊢
      rcases taken with ⟨_, e⟩ | ⟨_, e⟩
      · rw [e] at denial; obtain ⟨_, _, _, e⟩ := denial; cases e
      · exact e
    all_goals
      obtain ⟨_, result, _, _, h⟩ := h
      cases result <;> cases h; exact (fault rfl).elim
  case PartialBatch.Batch =>
    obtain ⟨r, statuses, records, h⟩ := h
    cases h
    exact (fault (records.fault rfl)).elim

/-- **Every denial of the call says the same.** Whatever a host reports, in whatever order and number, a PERMISSION_DENIED about what the caller named
is the settled one: for a row that is hidden, one of another collection, several matches or none. The others are written by a policy, or are that of a
name for a new resource, and by `settled_refusal` neither comes after a refusal. -/
theorem settled_denial {p : Pending} {c : Cause} (s : Settled p c) (single : Single p) {E rest reply} (h : Histories p E reply rest) :
    ∀ {st}, reply = .Err st → IsDenial (some st) → ∃ alerts, st = {c.denial with alerts := alerts} ∨ ∃ t ∈ p.tasks.val, ∃ own, Beyond p.domain t own ∧ st = {own with alerts := alerts} := by
  induction h with
  | waiting | released => nofun
  | @advanced p e next E reply rest use _ ih =>
    intro st eq denial
    obtain ⟨⟨r, q⟩, ⟨t, at_, ap⟩, go⟩ := use
    cases r with
    | Err => cases go
    | Ok u =>
      cases u
      obtain ⟨i, _, ⟨j, _, _, _, rfl⟩⟩ := go
      have k := applied_keeps ap (List.mem_of_getElem? at_) s
      have next := s.keeps k
      have single' := single.keeps k
      have := ih ⟨next.first, next.own, next.ahead⟩ ⟨single'.batch, single'.slots⟩ eq denial
      change ∃ _, _ ∨ ∃ t ∈ q.tasks.val, ∃ own, Beyond q.domain t own ∧ _ at this
      rwa [k.tasks, k.domain] at this
  | @refused p e st E use =>
    intro st' eq denial
    cases eq
    obtain ⟨⟨r, q⟩, ⟨t, at_, ap⟩, go⟩ := use
    cases r with
    | Ok u =>
      cases u
      obtain ⟨i, _, adv⟩ := go
      have k := applied_keeps ap (List.mem_of_getElem? at_) s
      have single' := single.keeps k
      exact ⟨_, .inl (denied_at_end (p := {q with cursor := i}) (k.first s.first) ⟨single'.batch, single'.slots⟩ adv denial)⟩
    | Err s' =>
      cases go
      exact ⟨_, .inr ⟨t, List.mem_of_getElem? at_, _, fails_alone ap denial, rfl⟩⟩

/-! ## The prepared call -/

/-- What follows the scheduling of the operation's own checks gives no cause and takes no question back. It asks for rows that have to be there, and the
absence of one never explains a refusal. -/
structure Quiet (p q : Pending) : Prop where
  verdict : q.verdict = p.verdict
  tasks : ∀ t ∈ q.tasks.val, ∀ n ∈ t.needs.val, (∃ u ∈ p.tasks.val, n ∈ u.needs.val) ∨ n.group ≠ UNDISCLOSED
  batch : q.batch_denial = p.batch_denial
  slots : q.statuses = p.statuses

private theorem same_tasks {p : Pending} (t) (mt : t ∈ p.tasks.val) (n) (mn : n ∈ t.needs.val) :
    (∃ u ∈ p.tasks.val, n ∈ u.needs.val) ∨ n.group ≠ UNDISCLOSED := .inl ⟨t, mt, mn⟩

theorem Quiet.refl (p : Pending) : Quiet p p := ⟨rfl, same_tasks, rfl, rfl⟩
theorem Quiet.trans {p q r : Pending} (a : Quiet p q) (b : Quiet q r) : Quiet p r :=
  ⟨b.verdict.trans a.verdict, fun t mt n mn => (b.tasks t mt n mn).elim (fun ⟨u, mu, mn⟩ => a.tasks u mu n mn) .inr, b.batch.trans a.batch, b.slots.trans a.slots⟩
theorem Quiet.settled {p q c} (h : Quiet p q) (s : Settled p c) : Settled q c :=
  ⟨by rw [h.verdict]; exact s.first, s.own, fun t mt n mn none_ own => (h.tasks t mt n mn).elim (fun ⟨u, mu, mn⟩ => s.ahead u mu n mn none_ own) fun other => (other own).elim⟩
theorem Quiet.single {p q} (h : Quiet p q) (s : Single p) : Single q := ⟨h.batch.trans s.batch, by rw [h.slots]; exact s.slots⟩

private theorem Quiet.append {p : Pending} {ts : Tasks} {t} (e : ts.val = p.tasks.val ++ [t]) (free : t.needs.val = []) : Quiet p {p with tasks := ts} :=
  ⟨rfl, fun x mx n mn => (List.mem_append.mp (e ▸ mx)).imp (fun mx => ⟨x, mx, mn⟩) fun mx => by
    (cases List.mem_singleton.mp mx; rw [free] at mn; cases mn), rfl, rfl⟩

private theorem places {p n diag out} (h : Placement p n diag out) : Quiet p out.2 := by
  rcases h.2 with ⟨_, same⟩ | ⟨_, ts, e, same⟩
  · rw [same]; exact .refl _
  · rw [same]; exact .append e rfl

private theorem requests {p n diag item addressed q} (h : RequestsPresence p n diag item addressed q) : Quiet p q := by
  obtain ⟨⟨i, r⟩, place, t, at_, needs, add, rfl⟩ := h
  refine (places place).trans ⟨rfl, fun u mu n mn => ?_, rfl, rfl⟩
  change u ∈ (r.tasks.set i _).val at mu
  rw [Slice.set_val] at mu
  rcases List.mem_or_eq_of_mem_set mu with old | rfl
  · exact .inl ⟨u, old, mn⟩
  change n ∈ needs.val at mn
  rw [add] at mn
  refine (List.mem_append.mp mn).imp (fun mn => ⟨t, List.mem_of_getElem? at_, mn⟩) fun mn => ?_
  cases List.mem_singleton.mp mn; exact (by decide : server.verdict.UNEXPLAINED ≠ UNDISCLOSED)

private theorem surveys {cat m plan p q} (h : Survey cat m plan p q) : Quiet p q := by
  rcases h with ⟨_, _, _, rows⟩ | ⟨_, rfl⟩
  · exact rows.rel Quiet.refl .trans fun _ => requests
  · exact .refl _

private theorem collides {p c ty parent name item diag moving out} (h : Collision p c ty parent name item diag moving out) : Quiet p out.2 := by
  obtain ⟨ps, _, h⟩ := h
  cases ps with
  | none => cases h; exact .refl p
  | some => obtain ⟨_, _, _, ⟨ts, e, rfl⟩, rfl⟩ := h; exact .append e rfl

private theorem heads {p cat m target cs id item out} (h : Destination p cat m target cs id item out) : Quiet p out.2 := by
  unfold Destination at h
  cases addr : m.address <;> rw [addr] at h <;> dsimp only at h
  · rcases h with ⟨c, _, n, _, src, _, ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩⟩ | ⟨_, h⟩
    · rcases h with ⟨_, _, _, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, _, _, _, _, _, _, _, _, _, h⟩⟩
      · cases h; exact ⟨rfl, same_tasks, rfl, rfl⟩
      · cases h; exact .refl p
      · exact collides h
    · exact collides h
    · cases h; exact .refl p
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases target <;> dsimp only at h
      case Concrete => obtain ⟨_, _, h⟩ := h; exact collides h
      all_goals obtain ⟨_, _, _, _, h⟩ := h; cases h; exact .refl p
    · cases h; exact .refl p

private theorem aims {p cat m plan out} (h : Singular p cat m plan out) : Quiet p out.2 := by
  have sole (e) : Quiet p (Sole p e) := ⟨rfl, same_tasks, rfl, rfl⟩
  obtain ⟨first, _, lead, _, diag, _, h⟩ := h
  unfold AtTarget at h
  cases listing : m.item_filter <;> rw [listing] at h <;> dsimp only at h
  case some =>
    obtain ⟨key, _, h⟩ := h
    cases key with
    | none => cases h; exact .refl p
    | some k =>
      obtain ⟨ts, e, rfl⟩ := h
      have := Quiet.append e rfl
      exact ⟨rfl, this.tasks, rfl, rfl⟩
  case none =>
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact (sole _).trans (heads h)
    generalize plan.target.getD lead.address = target at h
    cases target <;> dsimp only at h
    case Concrete n =>
      rcases h with ⟨_, h⟩ | ⟨_, state, member, h⟩
      · cases h; exact sole _
      refine ((sole (Proposed n p.kind)).trans ?_).trans (heads h)
      rcases member with ⟨_, rfl⟩ | ⟨_, ⟨_, _, place⟩ | ⟨_, row⟩⟩
      · exact .refl _
      · exact places place
      · exact requests row
    case Wildcard => rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h <;> exact sole _
    all_goals cases h; exact ⟨rfl, same_tasks, rfl, rfl⟩

/-- **A refusal is settled by the request and the rules.** Of a call on one resource, take the first requirement that keeps from the caller that the addressed name
is missing, where none before it is on a derived parent. Its denial names what the caller wrote and the requirement's own key. It is already the call's
cause when the host is first asked for a row, so by `settled_refusal` and `settled_denial` no row can change what a refusal says. -/
theorem begun_settles {s a m plan p} (h : Released.Begun s a m plan p) (single : ¬ IsBatch m plan) {k : Std.Usize} {c : request.Check}
    (at_ : plan.operation.val[k.val]? = some c) (kept : Concealed s a m s.errors c)
    (sole : ∀ (j : Nat) x, j < k.val → plan.operation.val[j]? = some x → ¬ Concealed s a m s.errors x ∧ ¬ Derived x) :
    ∃ d, Denial.ForCheck (Domain s) c d ∧ Settled p ⟨UNDISCLOSED, k, d⟩ ∧ Single p := by
  obtain ⟨_, _, _, _, q, r, _, _, sch, aim, rfl⟩ := h
  obtain ⟨d, denial, settled⟩ := scheduled_settles sch rfl rfl at_ kept sole
  have quiet : Quiet q r := by
    obtain ⟨r0, told, aim⟩ := aim
    have qtold : Quiet q r0 := by obtain ⟨_, _, _, _, rfl⟩ := told; exact ⟨rfl, same_tasks, rfl, rfl⟩
    rcases aim with ⟨batch, _⟩ | ⟨_, t, survey, ⟨_, e⟩ | ⟨_, one⟩⟩
    · exact (single batch).elim
    · cases e; exact (qtold.trans (surveys survey)).trans ⟨rfl, same_tasks, rfl, rfl⟩
    · exact (qtold.trans (surveys survey)).trans (aims one)
  have firm := (Released.all_asked sch (Released.unplaced _) nofun).1.firm
  have alone : Single r := quiet.single ⟨firm.batch, List.eq_nil_of_length_eq_zero firm.slots⟩
  have there := quiet.settled settled
  exact ⟨d, denial, ⟨there.first, there.own, there.ahead⟩, alone.batch, alone.slots⟩

/-- **What a name led to is no part of its denial.** An unknown alias and one whose target the caller may not see are refused in the same words. -/
theorem denial_of_name {domain : Str} {c : request.Check} {d : server.Status} (address : request.Address) (hidden : Option request.Address) :
    Denial.ForCheck domain {c with address, hidden} d ↔ Denial.ForCheck domain c d := Iff.rfl

#print axioms settled_refusal
#print axioms scheduled_settles
#print axioms settled_denial
#print axioms begun_settles
end AuthzProof.Enforcement
