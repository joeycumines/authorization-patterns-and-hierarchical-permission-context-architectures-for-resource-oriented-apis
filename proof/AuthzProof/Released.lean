module
public import AuthzProof.ReleasedHistory
public import AuthzProof.EffectOf
public import AuthzProof.Worded

/-! §4.3. **Nothing is released without its permissions.** The laws of preparing, resuming and releasing a call say what
    each step does. This is what they add up to: when a call is released, each check of its plan passed, on the rules
    alone or on a row the host supplied for this call. -/

@[expose] public section
open Aeneas.Bounded authz server.flow
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.Released
open Enforcement Gives Grants
open SchemaRules hiding Placed Settle

/-- A row of the pinned revision on which the caller's rules allow `key`. -/
def Shown (s : server.Server) (a : server.Authority) (key : Str) (row : server.Observation) : Prop :=
  row.revision = a.revision ∧ ∃ facts, row.row = .Member facts ∧ Decision.Allows a.rules.val key row.name facts s.errors a.subject a.revision

/-- The caller may do what check `c` asks: the credential permits it, and so do the rules, alone or with the evidence `E`. A search
    over a wildcard is not one question. It is answered with the parents that pass, and only what lies below them is listed. -/
def Granted (s : server.Server) (a : server.Authority) (m : descriptor.Method) (E : List Evidence) (c : request.Check) : Prop :=
  Selectors.Permits a.credential c.permission ∧
    match c.address with
    | .Concrete n => Decision.Established a.rules.val c.permission.key n ∨
        ∃ row, .Row row ∈ E ∧ row.name.path = n.path ∧ Shown s a c.permission.key row
    | .Wildcard q => Universal a.rules.val c.permission.key q ∨
        (ResourceTarget c.target ∧ ∃ rows row, .Matches a.revision rows ∈ E ∧ rows.val = [row] ∧ Hierarchy.Binds q row.name ∧ Shown s a c.permission.key row) ∨
        (SearchCheck m c ∧ ∃ rows, .Parents a.revision rows ∈ E)
    | _ => False

/-- What check `c` names is not there, and the caller may learn that. The host reported it, or no resource can have the name. A name whose target the
    caller may not see counts as not there unless the check is granted. -/
def Vanished (s : server.Server) (a : server.Authority) (E : List Evidence) (c : request.Check) : Prop :=
  Selectors.Permits a.credential c.permission ∧ (c.hidden ≠ none ∨
    match c.address with
    | .Concrete n => ReportsMissing s a.rules.val n ∧ ∃ row, .Row row ∈ E ∧ row.name.path = n.path ∧ row.revision = a.revision ∧ AbsentRow row = true
    | .Wildcard q => ResourceTarget c.target ∧ DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key (singleton q) ∧
        ∃ rows, .Matches a.revision rows ∈ E ∧ rows.val = []
    | .Missing ps => DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key ps
    | _ => False)

/-- Check `c` is about the resource that the call is addressed to. -/
def Owned (m : descriptor.Method) (target : Option request.Address) (cs : Checks) (c : request.Check) : Prop :=
  match c.address with
  | .Concrete n => OnTarget m target cs c n
  | _ => Enforcement.Addressed m c

theorem Owned.addressed {m target cs c} (h : Enforcement.Addressed m c) : Owned m target cs c := by
  unfold Owned; split
  · exact .inl h
  · exact h

/-- Every check whose name cannot exist is marked as missing. -/
def Marked (cs : List request.Check) : Prop := ∀ c ∈ cs, ∀ ps, c.address = .Missing ps → c.missing = true
/-- The checks of a plan are marked, as they are in every plan that binding gives. Only a request of a BatchDelete allows a missing resource. -/
structure MarkedPlan (m : descriptor.Method) (plan : request.Plan) : Prop where
  operation : Marked plan.operation.val
  items : ∀ it ∈ plan.items.val, Marked it.checks.val
  allows : ∀ it ∈ plan.items.val, it.allow_missing = true → Shaped m .BatchDelete

/-- The one thing released without its permission: deleting, when missing resources are allowed, what is not there. Nothing is changed. -/
def Gone (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (E : List Evidence) (ready : Ready)
    (c : request.Check) : Prop :=
  (∀ e ∈ ready.effects.val, e = .NoChange) ∧ Idempotent m plan ∧ Kind m plan.operation .Delete ∧ Owned m plan.target plan.operation c ∧ Vanished s a E c

/-- The same of request `i` of a BatchDelete. -/
def GoneItem (s : server.Server) (a : server.Authority) (m : descriptor.Method) (E : List Evidence) (ready : Ready) (i : Std.Usize) (it : request.Item)
    (c : request.Check) : Prop :=
  (∃ e, Ready.effect_of ready i = .ok (some e) ∧ Quiet e) ∧ it.allow_missing = true ∧ Shaped m .BatchDelete ∧ Owned m it.address it.checks c ∧ Vanished s a E c

/-! ## What a released call was told -/

theorem Final.at_end {f ready} (h : Final f ready) : ¬ AwaitingPolicy f := fun ⟨_, at_, _⟩ =>
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 h.over)

theorem Final.validates {f ready} (h : Final f ready) : (¬ ∃ s, FinalRefusal f s) ∧ (¬ ∃ s, DeferredRefusal f s) ∧ Validates f (.Ok ()) := by
  rcases h.passed with ⟨_, _, _, bad⟩ | ⟨final, ⟨_, _, _, bad⟩ | ⟨deferred, ⟨wait, _⟩ | ⟨_, ⟨_, _, _, bad⟩ | ⟨_, rest⟩⟩⟩⟩
  · cases bad
  · cases bad
  · exact (h.at_end wait).elim
  · cases bad
  · exact ⟨final, deferred, rest⟩

theorem Final.granted {f ready} (h : Final f ready) : ¬ Turned f none := fun ⟨refused, cause⟩ => by
  obtain ⟨c, first⟩ := Option.ne_none_iff_exists'.mp cause
  refine h.validates.1 ⟨c.denial, h.over, ?_⟩
  unfold server.verdict.Verdict.said server.verdict.Verdict.reason
  rw [refused, show f.verdict.first = some c from first]; rfl

theorem Final.going {f ready} (h : Final f ready) (batch : f.batch_denial ≠ none) : ¬ Stopped f := fun ⟨o, stop, le⟩ => by
  obtain ⟨s, d⟩ := BatchRefusal.some batch
  exact h.validates.2.1 ⟨s, o, stop, Nat.le_trans le h.over, d⟩

theorem Final.present {f ready} (h : Final f ready) : f.missing ≠ true := fun gone => by
  rcases h.validates.2.2 with ⟨_, bad⟩ | ⟨no, _⟩
  · cases bad
  · exact no (.inl (.inl gone))

theorem Final.valid {f ready} (h : Final f ready) : f.invalid ≠ true := fun bad => by
  rcases h.validates.2.2 with ⟨_, e⟩ | ⟨_, ⟨_, ⟨_, ⟨_, _, _, e⟩ | ⟨_, _, _, e⟩⟩ | ⟨_, ⟨_, e⟩ | ⟨no, _⟩⟩⟩ | ⟨_, ⟨_, e⟩ | ⟨no, _⟩⟩⟩
  · cases e
  · cases e
  · cases e
  · cases e
  · exact no bad
  · cases e
  · exact no bad

/-- Nothing refuses the call. If the question is about an item, the batch is not refused for one either. -/
structure Unrefused (f : Pending) (item : Option Std.Usize) : Prop where
  granted : ¬ Turned f none
  going : item ≠ none → ¬ Stopped f

theorem Final.unrefused {f ready item} (h : Final f ready) (batch : item ≠ none → f.batch_denial ≠ none) : Unrefused f item :=
  ⟨h.granted, fun ne => h.going (batch ne)⟩

/-- **What was refused does not pass.** Only a batch with partial results holds back just the request that failed. -/
theorem Unrefused.held {f item} (h : Unrefused f item) (t : Turned f item) : ∃ i, item = some i ∧ f.partial = true ∧ Failed f i.val := by
  cases item with
  | none => exact (h.granted t).elim
  | some i => exact ⟨i, rfl, t.resolve_right (h.going nofun)⟩

/-- Without partial results, no request starts out with a denial of its own. -/
def Even (p : Pending) : Prop := Handled p ∧ (p.partial = false → ∀ i : Nat, Review (p.statuses.val[i]?.join))

theorem Even.later {p q} (h : Even p) (l : Later p q) (m : q.partial = false) (i : Nat) : ¬ DeniedSlot (q.statuses.val[i]?.join) := fun ⟨st, _, _, _, at_, bad⟩ => by
  have m := l.mode.symm.trans m
  have fine := (l.spares h.1).review m i (h.2 m i)
  rw [at_] at fine
  have fine : Handler.reason st.failure = .InvalidArgument ∨ Handler.reason st.failure = .NotFound := fine
  rw [bad] at fine
  rcases fine with e | e <;> cases e

/-- Without partial results no request has failed, for a call that is released. -/
theorem Final.even {f ready} (h : Final f ready) (m : f.partial = false) (i : Nat) : ¬ Failed f i := fun ⟨st, at_⟩ => by
  rcases h.validates.2.2 with ⟨_, e⟩ | ⟨_, ⟨yes, _⟩ | ⟨_, ⟨_, e⟩ | ⟨_, all⟩⟩⟩
  · cases e
  · exact Bool.noConfusion (yes.symm.trans m)
  · cases e
  · cases all _ (List.mem_of_getElem? at_)

/-- What the launched call shares with the plan it was made from. -/
structure Launched (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (p : Pending) : Prop where
  start : p.cursor.val = 0
  rules : p.tasks.val = [] ∨ p.rules = a.rules
  errors : p.errors = s.errors
  subject : p.subject = a.subject
  revision : p.revision = a.revision
  kind : Kind m plan.operation p.kind
  allow : p.allow_missing = true → Idempotent m plan
  reasoned : Reasoned p

theorem shown_row {s a m plan p q} (l : Launched s a m plan p) (some_ : p.tasks.val ≠ []) (later : Later p q) {key row} (rev : row.revision = q.revision)
    (h : Passes q key row) : Shown s a key row := by
  obtain ⟨facts, member, ok⟩ := h
  have rules : q.rules = a.rules := later.rules.trans (l.rules.resolve_left some_)
  refine ⟨rev.trans (later.revision.trans l.revision), facts, member, ?_⟩
  unfold Authorizes at ok
  rw [rules, later.errors.trans l.errors, later.subject.trans l.subject, later.revision.trans l.revision] at ok
  exact ok.elim (fun e => e.implies_allow ..) fun h => h.2.2

theorem hidden_role {c : request.Check} (h : RoleOf c = .Hidden) : c.hidden ≠ none := fun plain => by
  rw [RoleOf.known plain] at h; cases h

/-- **A question that was asked was answered**, and the answer let the call go on: the check passed, or its resource is not there and the caller may know
    that. In a batch with partial results the request may have failed instead. -/
theorem answered {s a m plan p f E target cs item c t} (l : Launched s a m plan p) (mem : t ∈ p.tasks.val) (asks : Asks s a m target cs item c t)
    (v : Visited p f E t) (fin : Unrefused f item) (batch : item ≠ none → OuterFirst p ∧ (Even p ∨ (f.partial = false → ∀ i, ¬ Failed f i)))
    (permits : Selectors.Permits a.credential c.permission) :
    Granted s a m E c ∨ (∃ i, item = some i ∧ f.partial = true ∧ Failed f i.val) ∨
      Vanished s a E c ∧ ((∃ i, item = some i ∧ Without f i (Owned m target cs c)) ∨
        item = none ∧ f.verdict.absent = true ∧ (f.missing = true ∨ Idempotent m plan ∧ Kind m plan.operation .Delete ∧ Owned m target cs c)) := by
  have some_ : p.tasks.val ≠ [] := List.ne_nil_of_mem mem
  have held {q} (before : Later p q) (after : Later q f) (h : Turned q item) : ∃ i, item = some i ∧ f.partial = true ∧ Failed f i.val :=
    fin.held (after.turned (fun ne => before.ordered (batch ne).1) h)
  -- A lost row is reported, unless the call is a delete that may find nothing.
  have away {q} {own : Bool} (later : Later p q) {r} (after : Later q r) (end_ : Later r f) (mine : own = true → Owned m target cs c) (h : Lost q r item own) :
      (∃ i, item = some i ∧ Without f i (Owned m target cs c)) ∨
        item = none ∧ f.verdict.absent = true ∧ (f.missing = true ∨ Idempotent m plan ∧ Kind m plan.operation .Delete ∧ Owned m target cs c) := by
    refine h.imp (fun ⟨i, e, bad⟩ => ⟨i, e, bad.imp (end_.failed _) (.imp mine end_.forgiven)⟩) (.imp_right fun ⟨gone, how⟩ => ⟨(end_.astray True ⟨gone, .inr trivial⟩).1, how.imp end_.missing fun ⟨own, allow, delete⟩ =>
      ⟨l.allow (later.allow.symm.trans allow), later.kind.symm.trans delete ▸ l.kind, mine own⟩⟩)
  have skipped {q} (before : Later p q) (after : Later q f) (skip : Skippable q t) :
      (∃ d, t.work = .Read d) ∨ (∃ k r, t.work = .Resolve k r) ∨ (∃ k r, t.work = .FilterParents k r) →
      t.needs.val ≠ [] ∧ ∀ need ∈ t.needs.val, need.item = item → ∃ i, item = some i ∧ f.partial = true ∧ Failed f i.val := fun kinds => by
    unfold Skippable at skip
    by_cases refused : q.verdict.refused = true
    · exact (fin.granted (after.turned nofun ⟨refused, (before.sound l.reasoned).1 refused⟩)).elim
    · rw [ite_eq_right refused] at skip
      have all : t.needs.val ≠ [] ∧ ∀ need ∈ t.needs.val, SettledNeed q t need := by
        rcases kinds with ⟨_, w⟩ | ⟨_, _, w⟩ | ⟨_, _, w⟩ <;> rw [w] at skip <;> exact skip
      refine ⟨all.1, fun need mn on => ?_⟩
      obtain ⟨i, it, denied, _⟩ := all.2 need mn
      have it := on.symm.trans it
      have bad : Failed f i.val := by obtain ⟨st, _, _, _, at_, _⟩ := denied; exact after.failed _ ⟨st, Option.join_eq_some_iff.mp at_⟩
      exact ⟨i, it, (Bool.eq_false_or_eq_true _).resolve_right fun m => (batch (by rw [it]; nofun)).2.elim
        (·.later before (after.mode.symm.trans m) i.val denied) (· m i.val bad), bad⟩
  unfold Asks at asks
  cases addr : c.address <;> rw [addr] at asks <;> dsimp only at asks
  case Concrete n =>
    obtain ⟨⟨d, work, path⟩, need, mn, key, on, role, discloses, addressed⟩ := asks
    rcases v with ⟨q, before, after, skip⟩ | ⟨e, me, q, q', before, after, h⟩
    · exact .inr (.inl ((skipped before after skip (.inl ⟨d, work⟩)).2 need mn on))
    · unfold AppliesFor at h
      cases e <;> simp only [work] at h
      case Row row =>
        rcases h with ⟨⟨same, rev⟩, _, h, eq⟩ | ⟨_, h⟩
        case inr => cases h
        cases eq
        have sound := (before.sound l.reasoned).needs t (by rw [before.tasks]; exact mem)
        obtain ⟨_, all⟩ := row_seen h sound
        obtain ⟨r, r', to, from_, observed⟩ := all need mn
        have way := before.trans to
        have end_ := from_.trans after
        have named : row.name.path = n.path := same.trans path
        have rev' : row.revision = r.revision := rev.trans to.revision.symm
        obtain ⟨step, ends⟩ := need_judged (observed.judges (role ▸ RoleOf.not_subject c)) (to.placed (sound need mn).place) fun ne => to.ordered ((sound need mn).outer ne)
        rcases ends with bad | passes | turned | ⟨why, rest⟩
        · exact (RoleOf.not_witness c (role.symm.trans bad)).elim
        · refine .inl ⟨permits, ?_⟩
          rw [addr]
          exact .inr ⟨row, me, named, by rw [← key]; exact shown_row l some_ way rev' passes⟩
        · rw [on] at turned
          exact .inr (.inl (held (way.trans step) end_ turned))
        · rw [on] at rest
          have own_ (own : need.addressed = true) : Owned m target cs c := by unfold Owned; rw [addr]; exact addressed own
          refine .inr (.inr ⟨⟨permits, why.imp (fun veiled => hidden_role (role.symm.trans veiled)) fun ⟨gone, tell⟩ => ?_⟩, away way step end_ own_ rest⟩)
          rw [addr]; exact ⟨discloses tell, row, me, named, rev'.trans (way.revision.trans l.revision), gone⟩
      all_goals cases h
  case Wildcard pat =>
    rcases asks with ⟨res, work, need, only, on, role, discloses, addressed⟩ | ⟨search, work, none_⟩
    · have mn : need ∈ t.needs.val := by rw [only]; exact List.mem_cons_self
      rcases v with ⟨q, before, after, skip⟩ | ⟨e, me, q, q', before, after, h⟩
      · exact .inr (.inl ((skipped before after skip (.inr (.inl ⟨_, _, work⟩))).2 need mn on))
      unfold AppliesFor at h
      cases e <;> simp only [work] at h
      case Matches rev rows =>
        rcases h with ⟨same, h⟩ | ⟨_, h⟩
        case inr => cases h
        have rev' : rev = a.revision := same.trans (before.revision.trans l.revision)
        obtain ⟨step, ends⟩ := searched h only work ((before.sound l.reasoned).needs t (by rw [before.tasks]; exact mem) need mn)
        rcases ends with ⟨row, all, ⟨here, binds⟩, passes⟩ | turned | ⟨why, rest⟩
        · refine .inl ⟨permits, ?_⟩
          rw [addr]
          exact .inr (.inl ⟨res, rows, row, rev' ▸ me, all, binds, shown_row l some_ before here passes⟩)
        · rw [on] at turned
          exact .inr (.inl (held (before.trans step) after turned))
        · rw [on] at rest
          refine .inr (.inr ⟨⟨permits, why.imp (fun veiled => hidden_role (role.symm.trans veiled)) fun ⟨all, tell⟩ => ?_⟩, away before step after (fun own => .addressed (addressed own)) rest⟩)
          rw [addr]; exact ⟨res, discloses tell, rows, rev' ▸ me, all⟩
      all_goals cases h
    · refine .inl ⟨permits, ?_⟩
      rw [addr]
      rcases v with ⟨q, before, after, skip⟩ | ⟨e, me, q, q', before, after, h⟩
      · exact ((skipped before after skip (.inr (.inr ⟨_, _, work⟩))).1 none_).elim
      unfold AppliesFor at h
      cases e <;> simp only [work] at h
      case Parents rev rows =>
        rcases h with ⟨same, h⟩ | ⟨_, h⟩
        · exact .inr (.inr ⟨search, rows, same.trans (before.revision.trans l.revision) ▸ me⟩)
        · cases h
      all_goals cases h

/-! ## What a launched call asks -/

/-- Every task of `p` is still there, and nothing that decides a check has changed. -/
structure Same (p q : Pending) : Prop where
  start : q.cursor = p.cursor
  errors : q.errors = p.errors
  subject : q.subject = p.subject
  revision : q.revision = p.revision
  kind : q.kind = p.kind
  allow : q.allow_missing = p.allow_missing
  selected : q.selected = p.selected
  grown : Grown p.tasks q.tasks
  verdict : Turned p none → Turned q none
  lost : ∀ own, Astray p own → Astray q own
  shy : Veiled p.verdict → Veiled q.verdict

/-- Nor has anything decided been taken back. -/
structure Follows (p q : Pending) : Prop extends Same p q, Firm p q where
  plain : NoItems p.tasks → NoItems q.tasks

theorem Same.refl (p : Pending) : Same p p := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id, fun _ => id, id⟩
theorem Same.trans {p q r : Pending} (a : Same p q) (b : Same q r) : Same p r :=
  ⟨b.start.trans a.start, b.errors.trans a.errors, b.subject.trans a.subject, b.revision.trans a.revision, b.kind.trans a.kind, b.allow.trans a.allow,
    b.selected.trans a.selected, a.grown.trans b.grown, fun h => b.verdict (a.verdict h), fun o h => b.lost o (a.lost o h), fun h => b.shy (a.shy h)⟩
theorem Follows.refl (p : Pending) : Follows p p := ⟨.refl p, .refl p, id⟩
theorem Follows.trans {p q r : Pending} (a : Follows p q) (b : Follows q r) : Follows p r :=
  ⟨a.toSame.trans b.toSame, a.toFirm.trans b.toFirm, fun h => b.plain (a.plain h)⟩
theorem Follows.append {p : Pending} {ts : Tasks} {t} (e : ts.val = p.tasks.val ++ [t]) (no : ∀ a b, t.work ≠ .FilterItems a b) (free : t.needs.val = []) :
    Follows p {p with tasks := ts} :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .append e, id, fun _ => id, id⟩, .pushed e fun _ m => (List.not_mem_nil (free ▸ m)).elim,
    fun old x mx => (appended (P := fun t => ∀ a b, t.work ≠ .FilterItems a b) e no x mx).elim (old x) id⟩
theorem Adds.follows {m cs} {p q : Pending} (h : Adds m cs p q) : Follows p q := by
  have same := h.reported.same
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h.grown, h.firm.turned nofun, h.firm.astray, h.firm.veiled⟩, h.firm, h.no_items⟩ <;> rw [same]
theorem Follows.mark (p : Pending) (i : Std.Usize) (e : server.Status) : Follows p (MarkItem p i e) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id, fun _ => id, id⟩, failed_firm p i e, id⟩
theorem Follows.effect (p : Pending) (i : Std.Usize) (e : server.Effect)
    (quiet : NoDestination p.tasks → (∃ old, p.effects.val[i.val]? = some old ∧ Quiet old) → Quiet e) : Follows p (WithEffect p i e) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id, fun _ => id, id⟩, effect_firm p i e quiet, id⟩
theorem Follows.deferred (b : BatchSetup) {p : Pending} (le : b.initial.tasks.val.length ≤ p.tasks.val.length) : Follows p (b.deferred p) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id, fun _ => id, id⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id,
    fun _ _ => ⟨_, rfl, by rw [alloc.vec.Vec.len_val]; exact le⟩, id, fun _ => id, fun _ => id, id, fun h => h.moved rfl rfl rfl rfl rfl (Nat.le_refl _), fun _ => rfl, fun _ => id, fun _ => id⟩, id⟩

/-! ### Proposing new resources adds tasks, and never drops one -/

theorem collided {p c ty parent name item diag moving out} (h : Collision p c ty parent name item diag moving out) : Follows p out.2 := by
  obtain ⟨ps, _, h⟩ := h
  cases ps with
  | none => cases h; exact .refl p
  | some ranges => obtain ⟨_, _, _, ⟨ts, e, rfl⟩, rfl⟩ := h; exact .append e nofun rfl

/-- What acts on the name that it creates changes nothing if nothing was changed there before. -/
theorem replacing_quiet {n e} (h : Quiet e) : Quiet (Replacing n e) := by rcases h with rfl | ⟨_, rfl⟩ <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩

theorem destined {p c m target cs id item out} (h : Destination p c m target cs id item out) : Follows p out.2 := by
  unfold Destination at h
  cases at_ : m.address <;> rw [at_] at h <;> dsimp only at h
  · rcases h with ⟨x, _, _, _, _, _, step⟩ | ⟨_, h⟩
    · rcases step with ⟨_, step⟩ | ⟨_, _, _, _, _, check⟩
      · rcases step with ⟨_, prior, at', rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, check⟩⟩
        · exact .effect _ _ _ fun _ ⟨_, same, still⟩ => by cases at'.symm.trans same; exact replacing_quiet still
        · exact .refl p
        · exact collided check
      · exact collided check
    · cases h; exact .refl p
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases target <;> dsimp only at h
      case Concrete => obtain ⟨_, _, h⟩ := h; exact collided h
      all_goals obtain ⟨_, _, _, _, rfl⟩ := h; exact .refl p
    · cases h; exact .refl p

theorem settle_follows {p : Pending} {i : Std.Usize} {u : Update Pending} (h : Follows p u.2) : Follows p (Settle i u) := by
  unfold Settle
  split
  · exact h
  · exact h.trans (.mark ..)

theorem destination_turn {c m i it p q} (step : DestinationTurn c m i it p (.inl q)) : Follows p q := by
  rcases step with ⟨_, r, h, e⟩ | ⟨_, e⟩ <;> cases e
  · unfold ItemDestination at h
    cases at_ : it.address <;> rw [at_] at h <;> dsimp only at h
    · rcases h with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, _, h, rfl⟩⟩
      · exact .mark ..
      · exact .refl _
      · exact settle_follows (destined h)
    · obtain ⟨_, h, rfl⟩ := h
      exact settle_follows (destined h)
  · exact .refl _

theorem destinations {c m n xs p q} (h : Pass (DestinationTurn c m) (fun q => (· = q)) n xs p q) : Follows p q := by
  induction h with
  | endAt e => cases e; exact .refl _
  | stop _ step => rcases step with ⟨_, _, _, bad⟩ | ⟨_, bad⟩ <;> cases bad
  | more _ step _ ih => exact (destination_turn step).trans ih

/-- Where a request creates a resource, the catalog knows the type, and the request names no more than one parent. Every method that a catalog
    holds creates in this way. -/
def Sited (cat : descriptor.Catalog) (m : descriptor.Method) (it : request.Item) : Prop :=
  ∀ addr, m.address = some addr → addr.operation = .Create ∨ addr.operation = .BatchCreate →
    ¬ Resources addr.resource_type cat.resources.val none ∧ ∀ t, it.address = some t → t ≠ .Unknown ∧ ∀ q, t ≠ .Wildcard q

/-- What the request names can exist, if it names anything. -/
def CanExist (it : request.Item) : Prop := it.address ≠ some .Unbound ∧ ∀ ps, it.address ≠ some (.Missing ps)

theorem known_type {ty rs} {ps qs : Option Patterns} (a : Resources ty rs ps) (b : Resources ty rs qs) : ps = qs := by
  obtain ⟨_, a, rfl⟩ := a; obtain ⟨_, b, rfl⟩ := b
  rw [a.unique b]

theorem collided_spares {p c ty parent name item diag moving out} (h : Collision p c ty parent name item diag moving out) (known : ¬ Resources ty c.resources.val none) :
    Spares p out.2 ∧ out.1 = .Ok () := by
  obtain ⟨ps, at_, h⟩ := h
  cases ps with
  | none => exact (known at_).elim
  | some ranges => obtain ⟨_, _, _, ⟨ts, e, rfl⟩, rfl⟩ := h; exact ⟨.pushed e nofun, rfl⟩

/-- A request that creates where it says asks about its new name, and is not refused for that. -/
theorem destined_spares {p c m it target id item out} (h : Destination p c m target it.checks id item out) (sited : Sited c m it)
    (placed : CanExist it) (mine : ∀ addr, m.address = some addr → it.address = some target) : Spares p out.2 ∧ out.1 = .Ok () := by
  have still : Spares p p := .refl p
  unfold Destination at h
  cases at_ : m.address <;> rw [at_] at h <;> dsimp only at h
  · rcases h with ⟨x, first, _, _, _, _, step⟩ | ⟨_, h⟩
    · obtain ⟨_, _, _, _, ps, known, _⟩ := first.1
      have known : ¬ Resources x.permission.resource_type c.resources.val none := fun no => by cases known_type no known
      rcases step with ⟨_, step⟩ | ⟨_, _, _, _, _, check⟩
      · rcases step with ⟨_, _, _, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, check⟩⟩
        · exact ⟨.same rfl rfl rfl, rfl⟩
        · exact ⟨still, rfl⟩
        · exact collided_spares check known
      · exact collided_spares check known
    · cases h; exact ⟨still, rfl⟩
  · rename_i addr
    rcases h with ⟨creates, h⟩ | ⟨_, h⟩
    · obtain ⟨known, one⟩ := sited addr at_ creates
      have mine := mine addr at_
      cases target <;> dsimp only at h
      case Concrete => obtain ⟨_, _, h⟩ := h; exact collided_spares h known
      case Unbound => exact (placed.1 mine).elim
      case Missing => exact (placed.2 _ mine).elim
      case Unknown => exact ((one _ mine).1 rfl).elim
      case Wildcard => exact ((one _ mine).2 _ rfl).elim
    · cases h; exact ⟨still, rfl⟩

/-- What a step leaves without a refusal had none before it. -/
theorem Follows.still {p q : Pending} (h : Follows p q) {k : Nat} (at_ : q.statuses.val[k]? = some none) : p.statuses.val[k]? = some none := by
  have lt : k < p.statuses.val.length := by rw [← h.slots]; exact (List.getElem?_eq_some_iff.mp at_).1
  cases old : p.statuses.val[k]? with
  | none => rw [List.getElem?_eq_getElem lt] at old; cases old
  | some st =>
    cases st with
    | none => rfl
    | some st => obtain ⟨_, new⟩ := h.failed k ⟨st, old⟩; rw [at_] at new; cases new

theorem destinations_spare {c m n xs p q} (h : Pass (DestinationTurn c m) (fun q => (· = q)) n xs p q) (sited : ∀ it ∈ xs, Sited c m it)
    (placed : ∀ (k : Nat) it, xs[k]? = some it → p.statuses.val[n + k]? = some none → CanExist it) : Spares p q := by
  induction h with
  | endAt e => cases e; exact .refl _
  | stop _ step => rcases step with ⟨_, _, _, bad⟩ | ⟨_, bad⟩ <;> cases bad
  | @more n it p t xs q i _ step _ ih =>
    refine .trans ?_ (ih (fun x mx => sited x (List.mem_cons_of_mem _ mx)) fun k x at_ none_ => placed (k + 1) x (by simpa using at_)
      (by rw [show n + (k + 1) = n + 1 + k by omega]; exact (destination_turn step).still none_))
    have here := sited it List.mem_cons_self
    have settles {u : Update Pending} (h : Spares p u.2 ∧ u.1 = .Ok ()) : Spares p (Settle i u) := by unfold Settle; rw [h.2]; exact h.1
    rcases step with ⟨free, r, h, e⟩ | ⟨_, e⟩ <;> cases e
    · have there : CanExist it := placed 0 it rfl (by rw [Nat.add_zero, ← ‹i.val = n›]; exact free)
      unfold ItemDestination at h
      cases at_ : it.address <;> rw [at_] at h <;> dsimp only at h
      · rcases h with ⟨_, rfl⟩ | ⟨custom, ⟨_, rfl⟩ | ⟨_, _, _, _, h, rfl⟩⟩
        · exact .set _ _ fun _ => .inl rfl
        · exact .refl _
        · exact settles (destined_spares h here there fun addr e => (custom (by rw [e]; nofun)).elim)
      · obtain ⟨_, h, rfl⟩ := h
        exact settles (destined_spares h here there fun _ _ => at_)
    · exact .refl _

/-! ### The items of a batch -/

/-- The first look at an item refuses none of its checks. If one of them names nothing, the item has failed, and that is told only to a caller who may
    know it. It has failed too if one of them names what cannot exist, unless it deletes that and allows a missing resource. -/
def Open (s : server.Server) (m : descriptor.Method) (a : server.Authority) (it : request.Item) (told failed : Prop) : Prop :=
  ∀ c ∈ it.checks.val, ¬ CheckBlocked s m a true c ∧ (c.address = .Unbound → failed ∧ told) ∧
    ∀ ps, c.address = .Missing ps → failed ∨ it.allow_missing = true ∧ c.missing = true ∧ Enforcement.Addressed m c

theorem opened {s m region it a domain key st} (h : ItemStatus s m region it a domain key st) (marked : Marked it.checks.val) : IsDenial st ∨
    Review st ∧ Open s m a it (ReportsUnbindable region it a.rules.val (Boundaries s)) (st ≠ none) ∧ (st = none → it.allow_missing = true ∨ CanExist it) := by
  rcases h with ⟨status, ⟨_, _, denial⟩, rfl⟩ | ⟨clear, h⟩
  · exact .inl (check_denial denial)
  rcases h with ⟨_, _, denial, rfl⟩ | ⟨known, h⟩
  · exact .inl (by
      rcases denial with ⟨_, _, denial⟩ | ⟨_, denial⟩
      · exact check_denial denial
      · exact issued_denial denial)
  have told (c) (mc : c ∈ it.checks.val) (e : c.address = .Unbound) : ReportsUnbindable region it a.rules.val (Boundaries s) :=
    Classical.byContradiction fun no => known ⟨.inr ⟨c, mc, e⟩, no⟩
  rcases h with ⟨_, rfl⟩ | ⟨here, ⟨_, rfl⟩ | ⟨fine, rfl⟩⟩
  · exact .inr ⟨.inr rfl, fun c mc => ⟨clear c mc, fun e => ⟨nofun, told c mc e⟩, fun _ _ => .inl nofun⟩, nofun⟩
  · exact .inr ⟨.inl rfl, fun c mc => ⟨clear c mc, fun e => ⟨nofun, told c mc e⟩, fun _ _ => .inl nofun⟩, nofun⟩
  · have bound : ¬ ItemUnbound it := fun h => fine (.inr h)
    have review : Review none := trivial
    unfold ItemMissing at here
    by_cases allow : it.allow_missing = true
    · rw [ite_eq_left allow] at here
      exact .inr ⟨review, fun c mc => ⟨clear c mc, fun e => (bound (.inr ⟨c, mc, e⟩)).elim, fun ps e => .inr ⟨allow, marked c mc ps e,
        Classical.byContradiction fun other => here ⟨c, mc, marked c mc ps e, other⟩⟩⟩, fun _ => .inl allow⟩
    · rw [ite_eq_right allow] at here
      exact .inr ⟨review, fun c mc => ⟨clear c mc, fun e => (bound (.inr ⟨c, mc, e⟩)).elim, fun ps e => (here (.inr ⟨c, mc, marked c mc ps e⟩)).elim⟩,
        fun _ => .inr ⟨fun e => bound (.inl e), fun ps e => here (.inl ⟨ps, e⟩)⟩⟩

/-- No request of the batch has a verdict yet. -/
def Unjudged (v : BatchSetup.Slots) : Prop := ∀ x ∈ v.2.2.1.val, ∃ spares, x = Unheard spares

/-- What the first look leaves of item `k`. -/
structure LookedAt (b : BatchSetup) (w : BatchSetup.Slots) (k : Nat) (it : request.Item) : Prop where
  status : ∃ st, w.2.1.val[k]? = some st ∧ (b.partialMode = true ∧ st ≠ none ∨ Review st ∧
    Open b.server b.method b.authority it (ReportsUnbindable b.region it b.authority.rules.val (Boundaries b.server)) (st ≠ none) ∧ (st = none → it.allow_missing = true ∨ CanExist it))
  verdict : w.2.2.1.val[k]? = some (Unheard it.allow_missing)
  effect : ∃ e, w.1.val[k]? = some e ∧ ItemEffect b.method it e

/-- Every item gets a slot, unless the first look already refuses the whole batch. Slots that are there stay as they are. -/
theorem first_look {b : BatchSetup} {n xs v q} (h : Pass b.Turn b.Finish n xs v q) (sized : BatchSetup.Sized n v) (clean : Unjudged v)
    (marked : ∀ it ∈ xs, Marked it.checks.val) :
    (∃ w, Unjudged w ∧ q = b.deferred (b.frame w)) ∨ ∃ w : BatchSetup.Slots, Unjudged w ∧ BatchSetup.Sized (n + xs.length) w ∧
      (v.1.val <+: w.1.val ∧ v.2.1.val <+: w.2.1.val ∧ v.2.2.1.val <+: w.2.2.1.val) ∧
      (∀ (k : Nat) it, xs[k]? = some it → LookedAt b w (n + k) it) ∧ b.Finish w q := by
  induction h with
  | endAt fin => exact .inr ⟨_, clean, by simpa using sized, ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _⟩, by simp, fin⟩
  | @stop _ _ s0 _ _ _ _ step =>
    obtain ⟨_, _, hd, _, _, _, ⟨_, e⟩ | ⟨_, _, _, _, _, _, _, _, _, e⟩⟩ := step
    · cases e; exact .inl ⟨(s0.1, s0.2.1, s0.2.2.1, s0.2.2.2.1, hd || s0.2.2.2.2), clean, rfl⟩
    · cases e
  | @more n x v t xs q i _ step _ ih =>
    obtain ⟨u, _, hd, _, st, status, ⟨_, e⟩ | ⟨kept, sts, es, order, eo, e, proposed, effects, ee, eq⟩⟩ := step
    · cases e
    cases eq
    have sized' : BatchSetup.Sized (n + 1) (effects, sts, order, u || v.2.2.2.1, hd || v.2.2.2.2) := by
      constructor
      · change effects.val.length = _; rw [ee, List.length_append, sized.effects]; rfl
      · change sts.val.length = _; rw [es, List.length_append, sized.status]; rfl
      · change order.val.length = _; rw [eo, List.length_append, sized.order]; rfl
    have clean' : Unjudged (effects, sts, order, u || v.2.2.2.1, hd || v.2.2.2.2) := fun x mx => by
      change x ∈ order.val at mx
      rw [eo] at mx
      exact (List.mem_append.mp mx).elim (clean x) fun mx => ⟨_, List.mem_singleton.mp mx⟩
    rcases ih sized' clean' (fun it mt => marked it (List.mem_cons_of_mem _ mt)) with h | ⟨w, fresh, sizes, ⟨we, ws, wo⟩, all, fin⟩
    · exact .inl h
    dsimp only at we ws wo
    refine .inr ⟨w, fresh, ?_, ⟨(ee ▸ List.prefix_append ..).trans we, (es ▸ List.prefix_append ..).trans ws, (eo ▸ List.prefix_append ..).trans wo⟩, fun k it at_ => ?_, fin⟩
    · rw [List.length_cons, show n + (xs.length + 1) = n + 1 + xs.length by omega]; exact sizes
    · cases k with
      | zero =>
        cases Option.some.inj at_
        have last {α : Type} {old new all : List α} {y : α} (e : new = old ++ [y]) (size : old.length = n) (pre : new <+: all) : all[n + 0]? = some y := by
          obtain ⟨_, rfl⟩ := pre
          rw [e, Nat.add_zero, ← size, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        have stOk : b.partialMode = true ∧ ItemFallback b.opFallback st x u ≠ none ∨ Review (ItemFallback b.opFallback st x u) ∧
            Open b.server b.method b.authority x (ReportsUnbindable b.region x b.authority.rules.val (Boundaries b.server)) (ItemFallback b.opFallback st x u ≠ none) ∧
            (ItemFallback b.opFallback st x u = none → x.allow_missing = true ∨ CanExist x) := by
          have orig := opened status (marked _ List.mem_cons_self)
          unfold ItemFallback
          cases hfb : b.opFallback with
          | none =>
            dsimp only
            exact orig.imp_left fun denial =>
              ⟨(Bool.eq_false_or_eq_true _).resolve_right fun m => kept ⟨m, denial⟩, fun h => by rw [h] at denial; exact denial⟩
          | some fb =>
            have part : b.partialMode = true := by
              unfold BatchSetup.opFallback OperationFallback at hfb
              cases hp : b.partialMode with
              | true => rfl
              | false => simp [BatchSetup.frame, hp] at hfb
            dsimp only
            rcases Classical.em _ with hc | hc
            · rw [ite_eq_left hc]; exact .inl ⟨part, nofun⟩
            · rw [ite_eq_right hc]; exact orig.imp_left fun denial => ⟨part, fun h => by rw [h] at denial; exact denial⟩
        exact ⟨⟨ItemFallback b.opFallback st x u, last es sized.status ws, stOk⟩, last eo sized.order wo, e, last ee sized.effects we, proposed⟩
      | succ k => rw [show n + (k + 1) = n + 1 + k by omega]; exact all k it (by simpa using at_)

/-- What scheduling owes item `i`: every check settled, and a name that leads nowhere known, unless partial results let the item fail alone. -/
def Owes (s : server.Server) (a : server.Authority) (m : descriptor.Method) (errors : policy.ErrorPolicy) (q : Pending) (i : Nat) (it : request.Item) : Prop :=
  q.partial = true ∧ Failed q i ∨ ∃ j : Std.Usize, j.val = i ∧ (NamesNothing it.address it.checks.val → (VerdictOf q (some j)).absent = true) ∧
    ∀ c ∈ it.checks.val, Settled s a m it.address it.checks (some j) errors c q

theorem Owes.follows {s a m errors p q i it} (h : Owes s a m errors p i it) (f : Follows p q) (o : OuterFirst p) : Owes s a m errors q i it :=
  h.imp (fun ⟨m, bad⟩ => ⟨f.mode.trans m, f.failed i bad⟩) fun ⟨j, e, gone, all⟩ => ⟨j, e, fun no => f.gone _ (gone no), fun c mc => (all c mc).kept f.grown f.toFirm fun _ => o⟩

/-- The slot of item `i` says whether the item allows a missing resource. An item with a name that leads nowhere changes nothing. -/
def Knows (q : Pending) (i : Nat) (it : request.Item) : Prop :=
  (∀ j : Std.Usize, j.val = i → (VerdictOf q (some j)).spares = it.allow_missing) ∧ (NamesNothing it.address it.checks.val → Idle q i)

theorem Knows.follows {p q i it} (h : Knows p i it) (f : Follows p q) : Knows q i it :=
  ⟨fun j e => (f.allows _).trans (h.1 j e), fun no => f.idle i (h.2 no)⟩

theorem items_asked {s a m n xs p} {out : Decisions} (h : Pass (ScheduleItem s a m) (fun q => (· = (true,q))) n xs p out) (o : OuterFirst p)
    (places : p.verdicts.val.length = p.statuses.val.length) (slots : p.effects.val.length = p.statuses.val.length) (len : n + xs.length ≤ p.statuses.val.length)
    (fine : p.partial = false → ∀ i : Nat, Review (p.statuses.val[i]?.join)) : Follows p out.2 ∧ Spares p out.2 ∧ (NoDestination p.tasks → NoDestination out.2.tasks) ∧
    (out.1 = true → ∀ (k : Nat) it, xs[k]? = some it → Owes s a m p.errors out.2 (n + k) it) := by
  have put {p : Pending} {i : Std.Usize} (places : p.verdicts.val.length = p.statuses.val.length) (slots : p.effects.val.length = p.statuses.val.length)
      (lt : i.val < p.statuses.val.length) : Placed p (some i) :=
    ⟨fun _ e => by cases e; rw [places]; exact lt, fun _ e => by cases e; exact lt, fun _ e => by cases e; rw [slots]; exact lt⟩
  induction h with
  | endAt e => cases e; exact ⟨.refl _, .refl _, id, fun _ k it at_ => by simp at at_⟩
  | stop at_ step =>
    rw [List.length_cons] at len
    obtain ⟨_, _, ⟨_, ⟨u, r⟩, sch, e⟩ | ⟨_, e⟩⟩ := step
    · cases u with
      | Ok _ => cases e
      | Err d =>
        dsimp only at e
        split at e <;> cases e
        have adds := (all_asked sch (put places slots (by omega)) fun _ => o).1
        exact ⟨adds.follows, adds.spares, adds.no_destination, nofun⟩
    · cases e
  | @more n x p t xs out i at_ step _ ih =>
    rw [List.length_cons] at len
    obtain ⟨status, slot, step⟩ := step
    have here : Follows p t ∧ Spares p t ∧ (NoDestination p.tasks → NoDestination t.tasks) ∧ Owes s a m p.errors t n x := by
      rcases step with ⟨_, ⟨u, r⟩, sch, e⟩ | ⟨no, e⟩
      · obtain ⟨adds, asked, noted, _⟩ := all_asked sch (put places slots (by omega)) fun _ => o
        cases u with
        | Ok _ => cases e; exact ⟨adds.follows, adds.spares, adds.no_destination, .inr ⟨i, at_, noted, asked rfl⟩⟩
        | Err d =>
          dsimp only at e
          split at e <;> cases e
          rename_i mode _
          refine ⟨adds.follows.trans (.mark r i ((OperationFallback r).getD d)), adds.spares.trans (.set i ((OperationFallback r).getD d) fun no => Bool.noConfusion (mode.symm.trans no)), adds.no_destination, .inl ⟨mode, (OperationFallback r).getD d, ?_⟩⟩
          change (r.statuses.set i _).val[n]? = _
          rw [Slice.set_val, at_]; exact List.getElem?_set_self (by rw [adds.follows.slots]; omega)
      · cases e
        refine ⟨.refl _, .refl _, id, .inl ⟨(Bool.eq_false_or_eq_true _).resolve_right fun m => no ?_, ?_⟩⟩
        · have := fine m i.val; rw [slot] at this; exact this
        · cases status with
          | none => exact (no trivial).elim
          | some st => exact ⟨st, at_ ▸ slot⟩
    obtain ⟨more, spares, still, rest⟩ := ih (here.1.ordered o) (by rw [here.1.places, here.1.slots]; exact places) (by rw [here.1.proposals, here.1.slots]; exact slots)
      (by rw [here.1.slots]; omega)
      fun m i => here.2.1.review (here.2.1.mode.symm.trans m) i (fine (here.2.1.mode.symm.trans m) i)
    refine ⟨here.1.trans more, here.2.1.trans spares, still ∘ here.2.2.1, fun ok k it atk => ?_⟩
    cases k with
    | zero => cases Option.some.inj atk; exact here.2.2.2.follows more (here.1.ordered o)
    | succ k =>
      have e : n + (k + 1) = n + 1 + k := by omega
      rw [e, ← here.1.errors]; exact rest ok k it (by simpa using atk)

/-- What the batch passes leave of the plan's items: either the batch is refused, or every check of each item is settled. With partial results an
    item may have failed instead. Without, no item has a denial of its own. -/
def Itemized (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (errors : policy.ErrorPolicy) (q : Pending) : Prop :=
  q.batch_denial ≠ none ∧ OuterFirst q ∧ (Stopped q ∨ plan.items.val ≠ [] ∧ q.statuses.val.length = plan.items.val.length ∧ q.effects.val.length = plan.items.val.length ∧
    (∀ (i : Nat) it, plan.items.val[i]? = some it → q.partial = true ∧ Failed q i ∨ Open s m a it (Told s a m plan it) (Failed q i) ∧ Owes s a m errors q i it ∧ Knows q i it) ∧
    (q.partial = true → IsPartial m plan) ∧ (Shaped m .BatchDelete → NoDestination q.tasks) ∧ ((∀ it ∈ plan.items.val, Sited s.store.catalog m it) → Even q))

theorem Itemized.stopped {s a m plan errors} {b : BatchSetup} {v p} (f : Follows (b.frame v) p) : Itemized s a m plan errors (b.deferred p) := by
  have le : b.initial.tasks.len.val ≤ p.tasks.val.length := by rw [alloc.vec.Vec.len_val]; exact f.grown.length
  have outer : p.outer = b.initial.tasks.len := f.outer
  refine ⟨by change p.batch_denial ≠ none; rw [f.batch]; exact nofun, ?_, .inl ⟨_, rfl, le⟩⟩
  change p.outer.val ≤ p.tasks.val.length
  rw [outer]; exact le

/-- Before a batch looks at its items, no requirement belongs to one. -/
theorem Reasoned.bare {p q : Pending} (h : Reasoned p) (bare : p.verdicts.val = []) (tasks : q.tasks = p.tasks) (verdict : q.verdict = p.verdict)
    (fresh : ∀ v ∈ q.verdicts.val, v.concealed = false) : Reasoned q := by
  have same : VerdictOf q none = VerdictOf p none := verdict
  refine ⟨fun yes => ?_, fun item yes => ?_, fun t mt n mn => ?_⟩
  · unfold Caused; rw [same]; exact h.refused (verdict ▸ yes)
  · cases item with
    | none => unfold Caused; rw [same] at yes ⊢; exact h.veiled none yes
    | some i =>
      unfold VerdictOf at yes
      dsimp only at yes
      cases at_ : q.verdicts.val[i.val]? with
      | none => rw [at_] at yes; cases yes
      | some v => rw [at_] at yes; exact Bool.noConfusion ((fresh v (List.mem_of_getElem? at_)).symm.trans yes)
  · obtain ⟨place, _, excuse⟩ := h.needs t (tasks ▸ mt) n mn
    have none_ : n.item = none := Option.eq_none_iff_forall_ne_some.mpr fun i e => by
      have := place.verdict i e; rw [bare] at this; exact absurd this (Nat.not_lt_zero _)
    refine ⟨by rw [none_]; exact unplaced q, fun ne => (ne none_).elim, fun a b c => ?_⟩
    have := excuse a b c
    unfold Caused at this ⊢
    rw [none_] at this ⊢; rw [same]; exact this

/-- A row that has to be there is one more that the host is asked for. Nothing is taken back. -/
theorem requested_row {m cs p n diag item addressed q} (h : RequestsPresence p n diag item addressed q) (at_ : Placed p item)
    (o : item ≠ none → OuterFirst p) : Adds m cs p q := by
  obtain ⟨⟨i, r⟩, place, t, there, needs, add, rfl⟩ := h
  have first : Adds m cs p r := placed place
  obtain ⟨t', d, at', read, _⟩ := place.read
  cases there.symm.trans at'
  refine first.trans (reread there read read rfl (fun x mx => ?_) fun old x mx => ?_)
  · change x ∈ needs.val; rw [add]; exact List.mem_append_left _ mx
  · change x ∈ needs.val at mx
    rw [add] at mx
    rcases List.mem_append.mp mx with mx | mx
    · have := old.needs t (List.mem_of_getElem? there) x mx; exact ⟨this.place, this.outer⟩
    · cases List.mem_singleton.mp mx; exact ⟨first.firm.placed at_, fun ne => first.firm.ordered (o ne)⟩

theorem requested_named {cat m U item address cs' diag cs p q} (h : RequestsNamed cat m U item address cs' diag p q) (at_ : Placed p item)
    (o : item ≠ none → OuterFirst p) : Adds m cs p q :=
  h.rel (R := fun p q => Placed p item → (item ≠ none → OuterFirst p) → Adds m cs p q) (fun _ _ _ => .refl _)
    (fun f g at_ o => (f at_ o).trans (g ((f at_ o).firm.placed at_) fun ne => (f at_ o).firm.ordered (o ne))) (fun _ h at_ o => requested_row h at_ o) at_ o

theorem requested_operation {cs cat p m plan q} (h : RequestsByOperation cat m plan p q) : Adds m cs p q := by
  obtain ⟨_, _, h⟩ := h; exact requested_named h (unplaced _) nofun

theorem requested_parent {m cs p cat plan diag q} (h : RequestsParent p cat plan diag q) : Adds m cs p q := by
  unfold RequestsParent at h
  repeat' split at h
  all_goals first
    | exact h.elim (fun h => requested_row h.2 (unplaced _) nofun) (fun h => h.2 ▸ .refl _)
    | (subst h; exact .refl _)

theorem requested {cs s a m plan region diag p q} (h : RequestsResources s a m plan region diag p q) (o : OuterFirst p)
    (at_ : ∀ i : Std.Usize, i.val < plan.items.val.length → Placed p (some i)) : Adds m cs p q := by
  rcases h with ⟨_, rfl⟩ | ⟨_, whole, _, r, op, t, items, last⟩
  · exact .refl _
  have first : Adds m cs p r := op.elim (fun h => requested_operation h.2) (fun h => h.2 ▸ .refl _)
  refine (first.trans (?_ : Adds m cs r t)).trans (last.elim (fun h => requested_parent h.2) fun h => h.2 ▸ .refl _)
  suffices all : ∀ {n xs y x}, Pass (ItemRowTurn s.store.catalog m plan whole (OperationFallback p).isSome diag) (fun x y => y = x) n xs y x → OuterFirst y →
      (∀ i : Std.Usize, i.val < n + xs.length → Placed y (some i)) → Adds m cs y x from
    all items (first.firm.ordered o) fun i lt => first.firm.placed (at_ i (by omega))
  intro n xs y x h
  induction h with
  | endAt e => cases e; exact fun _ _ => .refl _
  | stop _ step => obtain ⟨_, _, bad⟩ := step; cases bad
  | more at_ step _ ih =>
    obtain ⟨r, row, e⟩ := step
    cases e
    intro o places
    have one := row.elim (fun h => requested_named (cs := cs) h.2 (places _ (by rw [at_, List.length_cons]; omega)) fun _ => o) (fun h => h.2 ▸ .refl _)
    exact one.trans (ih (one.firm.ordered o) fun i lt => one.firm.placed (places i (by rw [List.length_cons]; omega)))

/-- So does what a call asks about the resource that it is for. -/
theorem requested_member {cs p m n act diag q} (h : Membership p m n act diag q) : Adds m cs p q := by
  rcases h with ⟨_, rfl⟩ | ⟨_, ⟨_, _, place⟩ | ⟨_, h⟩⟩
  · exact .refl _
  · exact placed place
  · exact requested_row h (unplaced _) nofun

theorem batched {p s a m plan q} (h : Batch p s a m plan q) (handled : ∀ t ∈ p.tasks.val, t.work ≠ .PartialBatch) (effects : p.effects.val = []) (statuses : p.statuses.val = []) (order : p.verdicts.val = [])
    (still : NoDestination p.tasks) (marked : MarkedPlan m plan) : Same p q ∧ (Reasoned p → Reasoned q) ∧ (NoItems p.tasks → NoItems q.tasks) ∧ ((plan.items.val = [] ∧ q.invalid = true) ∨ Itemized s a m plan p.errors q) := by
  obtain ⟨key, _, denial, _, mode, apart, region, within, h⟩ := h
  dsimp only at h
  generalize setup : (⟨p, s, a, m, plan, key, denial, region, mode⟩ : BatchSetup) = b at h
  have framed (v) : Same p (b.frame v) := by subst setup; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id, fun _ => id, id⟩
  have reasoned (v) (clean : Unjudged v) (old : Reasoned p) : Reasoned (b.frame v) := by subst setup; exact old.bare order rfl rfl fun v mv => by obtain ⟨_, rfl⟩ := clean v mv; rfl
  have same (v) : (b.frame v).tasks = p.tasks := by subst setup; rfl
  have start : Unjudged b.start := fun x mx => by subst setup; change x ∈ p.verdicts.val at mx; rw [order] at mx; cases mx
  have through {v r} (clean : Unjudged v) (f : Follows (b.frame v) r) : Same p r ∧ (Reasoned p → Reasoned r) ∧ (NoItems p.tasks → NoItems r.tasks) :=
    ⟨(framed v).trans f.toSame, fun h => f.sound (reasoned v clean h), fun old => f.plain (same v ▸ old)⟩
  have with_ {r} {P : Prop} (h : Same p r ∧ (Reasoned p → Reasoned r) ∧ (NoItems p.tasks → NoItems r.tasks)) (rest : P) :
      Same p r ∧ (Reasoned p → Reasoned r) ∧ (NoItems p.tasks → NoItems r.tasks) ∧ P := ⟨h.1, h.2.1, h.2.2, rest⟩
  rcases h with ⟨none_, h⟩ | ⟨some_, h⟩
  · have deferred : Follows (b.frame b.start) (b.deferred (b.frame b.start)) := .deferred b (Nat.le_refl _)
    unfold EmptyBatch at h
    cases at_ : b.plan.blank <;> rw [at_] at h <;> dsimp only at h
    · rw [h]; exact with_ (through start deferred) (.inr (.stopped (.refl _)))
    · rcases h with ⟨_, r, op, h⟩ | ⟨_, h⟩
      · have invalid : Follows (b.frame b.start) {b.frame b.start with invalid := true, unbound := true} := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id, fun _ => id, id⟩,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun _ => id, id, fun h => h.moved rfl rfl rfl rfl rfl (Nat.le_refl _), fun _ => rfl, fun _ => id, fun _ => id⟩, id⟩
        have adds : Adds m plan.operation {b.frame b.start with invalid := true, unbound := true} q := (by subst setup; exact requested_operation op : Adds ..).trans
          (h.elim (fun h => h.2 ▸ .refl _) fun h => requested_parent h.2)
        exact with_ (through start (invalid.trans adds.follows)) (.inl ⟨none_, by rw [adds.reported.same]⟩)
      · rw [h]; exact with_ (through start deferred) (.inr (.stopped (.refl _)))
  · have plan_ : b.plan = plan := by subst setup; rfl
    unfold BatchSetup.NonemptyBatch at h
    rw [plan_] at h
    have fresh : b.start.1.val = [] ∧ b.start.2.1.val = [] ∧ b.start.2.2.1.val = [] := by subst setup; exact ⟨effects, statuses, order⟩
    have method_ : b.method = m := by subst setup; rfl
    rcases first_look h ⟨by simp [fresh.1], by simp [fresh.2.1], by simp [fresh.2.2]⟩ start marked.items with ⟨w, clean, rfl⟩ | ⟨w, clean, sized, _, looks, result, sch, fin⟩
    · exact with_ (through clean (.deferred b (Nat.le_refl _))) (.inr (.stopped (.refl _)))
    · simp only [Nat.zero_add] at sized looks
      unfold ScheduleItems at sch
      have first : OuterFirst (b.frame w) := by
        change b.initial.tasks.len.val ≤ _
        rw [alloc.vec.Vec.len_val]; exact Nat.le_refl _
      -- Without partial results every request passed the first look, or is told that it is malformed or that its resource is not there.
      have fine : (b.frame w).partial = false → ∀ i : Nat, Review ((b.frame w).statuses.val[i]?.join) := fun m i => by
        change Review (w.2.1.val[i]?.join)
        cases at_ : w.2.1.val[i]? with
        | none => trivial
        | some st =>
          have lt := (List.getElem?_eq_some_iff.mp at_).1
          rw [sized.status] at lt
          obtain ⟨st', at', ⟨yes, _⟩ | ⟨ok, _⟩⟩ := (looks i _ (List.getElem?_eq_getElem lt)).status
          · exact Bool.noConfusion (yes.symm.trans m)
          · cases at_.symm.trans at'; exact ok
      obtain ⟨follows, spares, quiet, asked⟩ := items_asked sch first (sized.order.trans sized.status.symm) (sized.effects.trans sized.status.symm)
        (by rw [Nat.zero_add, plan_]; exact Nat.le_of_eq sized.status.symm) fine
      unfold BatchSetup.AfterScheduling at fin
      split at fin
      · rename_i ok
        obtain ⟨m0, masked, r, rows, r', place, last⟩ := fin
        have ⟨mFollows, mSpares, mTasks⟩ : Follows result.2 m0 ∧ Spares result.2 m0 ∧ m0.tasks = result.2.tasks := by
          rcases masked with ⟨mode, hm⟩ | ⟨_, rfl⟩
          · suffices ∀ {n xs x y}, x.partial = true →
                Pass (BatchSetup.MaskUnboundTurn b.method (OperationFallback result.2)) (fun a b => b = a) n xs x y →
                Follows x y ∧ Spares x y ∧ y.tasks = x.tasks from this mode hm
            intro n xs x y hpart hp
            induction hp with
            | endAt e => cases e; exact ⟨.refl _, .refl _, rfl⟩
            | stop _ step => obtain ⟨_, _, bad⟩ := step; cases bad
            | @more _ _ s0 t0 _ _ j _ step _ ih =>
              obtain ⟨_, one, e⟩ := step
              cases e
              have stepRel : Follows s0 t0 ∧ Spares s0 t0 ∧ t0.tasks = s0.tasks := by
                rcases one with ⟨_, ⟨_, ho⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩⟩ | ⟨_, rfl⟩
                · cases hr : (VerdictOf s0 (some j)).reason with
                  | none => rw [hr] at ho; subst ho; exact ⟨.refl _, .refl _, rfl⟩
                  | some d =>
                    rw [hr] at ho; subst ho
                    exact ⟨.mark s0 j ((OperationFallback result.2).getD d), .set j ((OperationFallback result.2).getD d) fun no => Bool.noConfusion (hpart.symm.trans no), rfl⟩
                · exact ⟨.mark s0 j _, .set j _ fun no => Bool.noConfusion (hpart.symm.trans no), rfl⟩
                · exact ⟨.refl _, .refl _, rfl⟩
                · exact ⟨.refl _, .refl _, rfl⟩
              obtain ⟨fRest, sRest, tRest⟩ := ih (stepRel.1.mode.trans hpart)
              exact ⟨stepRel.1.trans fRest, stepRel.2.1.trans sRest, tRest.trans stepRel.2.2⟩
          · exact ⟨.refl _, .refl _, rfl⟩
        have preFollows := follows.trans mFollows
        have sizes : m0.verdicts.val.length = b.plan.items.val.length ∧ m0.statuses.val.length = b.plan.items.val.length ∧
            m0.effects.val.length = b.plan.items.val.length :=
          plan_ ▸ ⟨preFollows.places.trans sized.order, preFollows.slots.trans sized.status, preFollows.proposals.trans sized.effects⟩
        have adds : Adds m plan.operation m0 r := by
          rw [method_] at rows
          exact requested rows (preFollows.ordered first) fun i lt =>
            ⟨fun _ e => by cases e; rw [sizes.1]; exact lt, fun _ e => by cases e; rw [sizes.2.1]; exact lt, fun _ e => by cases e; rw [sizes.2.2]; exact lt⟩
        have before := preFollows.trans adds.follows
        have onward : Follows r q := by
          refine .trans (q := r') ?_ ?_
          · rcases place with ⟨_, place⟩ | ⟨_, rfl⟩
            · exact destinations place
            · exact .refl _
          · rcases last with ⟨_, ts, e, rfl⟩ | ⟨_, rfl⟩
            · exact .append e nofun rfl
            · exact .refl _
        have all := before.trans onward
        refine with_ (through clean all) (.inr ⟨by rw [all.batch]; exact nofun, all.ordered first, .inr ⟨some_, ?_, ?_, fun k it at_ => ?_, fun yes => ?_, fun shape => ?_, fun sited => ?_⟩⟩)
        · rw [all.slots]; exact sized.status
        · rw [all.proposals]; exact sized.effects
        · have looked := looks k it at_
          obtain ⟨st, at', look⟩ := looked.status
          have failed (ne : st ≠ none) : Failed q k := by
            obtain ⟨e, rfl⟩ := Option.ne_none_iff_exists'.mp ne
            exact all.failed k ⟨e, at'⟩
          rcases look with ⟨mode, denial⟩ | ⟨_, look, _⟩
          · exact .inl ⟨all.mode.trans mode, failed denial⟩
          · refine .inr ⟨?_, ?_, Knows.follows ⟨fun j e => ?_, fun nothing _ => ?_⟩ all⟩
            · have := fun c mc => (look c mc).imp_right fun h =>
                (⟨fun e => ⟨failed (h.1 e).1, ⟨b.region, by subst setup; exact within, (h.1 e).2⟩⟩, fun ps e => (h.2 ps e).imp_left failed⟩ :
                  (_ → _ ∧ Told b.server b.authority b.method plan it) ∧ _)
              subst setup; exact this
            · have := asked ok k it (by rw [plan_]; exact at_)
              rw [Nat.zero_add] at this
              have := this.follows (mFollows.trans (adds.follows.trans onward)) (follows.ordered first)
              subst setup; exact this
            · change ((w.2.2.1.val[j.val]?).getD NoVerdict).spares = _
              rw [e, looked.verdict]; rfl
            · obtain ⟨e, at_, h⟩ := looked.effect
              exact ⟨e, at_, .inl (h.elim (·.2) fun h => (h.1 nothing).elim)⟩
        · have := all.mode.symm.trans yes
          subst setup; exact apart.mp this
        · have fixed : ¬ (b.method.address = none ∨ Shaped b.method .BatchCreate) := by
            rw [method_]
            obtain ⟨_, at_, e⟩ := shape
            rintro (bad | ⟨_, bad, e'⟩)
            · rw [bad] at at_; cases at_
            · cases at_.symm.trans bad; rw [e] at e'; cases e'
          obtain rfl := (place.resolve_left fun h => fixed h.1).2
          have quiet := adds.no_destination (by rw [mTasks]; exact quiet (by rw [same]; exact still))
          rcases last with ⟨_, ts, e, rfl⟩ | ⟨_, rfl⟩
          · exact fun x mx => (appended (P := fun t => ∀ a b c d, t.work ≠ .Destination a b c d) e nofun x mx).elim (quiet x) id
          · exact quiet
        · have onward : Spares r q := by
            refine .trans (q := r') ?_ ?_
            · rcases place with ⟨makes, place⟩ | ⟨_, rfl⟩
              · refine destinations_spare place (fun it mt => ?_) fun k it at_ none_ => ?_
                · rw [plan_] at mt
                  have := sited it mt
                  subst setup; exact this
                · rw [plan_] at at_
                  obtain ⟨st, at', look⟩ := (looks k it at_).status
                  have free : w.2.1.val[k]? = some none := by rw [Nat.zero_add] at none_; exact before.still none_
                  rw [at'] at free
                  cases Option.some.inj free
                  refine ((look.resolve_left fun ⟨_, ne⟩ => ne rfl).2.2 rfl).resolve_left fun allow => ?_
                  obtain ⟨_, shape, e⟩ := marked.allows it (List.mem_of_getElem? at_) allow
                  rw [method_] at makes
                  rcases makes with bad | ⟨_, bad, e'⟩
                  · rw [bad] at shape; cases shape
                  · cases shape.symm.trans bad; rw [e] at e'; cases e'
              · exact .refl _
            · rcases last with ⟨mode, ts, e, rfl⟩ | ⟨_, rfl⟩
              · exact .pushed e fun m => Bool.noConfusion (mode.symm.trans m)
              · exact .refl _
          have all := ((spares.trans mSpares).trans adds.spares).trans onward
          refine ⟨fun m t mt w' => ?_, fun m i => all.review (all.mode.symm.trans m) i (fine (all.mode.symm.trans m) i)⟩
          have old := all.work (all.mode.symm.trans m) t mt w'
          exact handled t (by subst setup; exact old) w'
      · subst fin
        have all := follows.trans (.deferred b (by exact follows.grown.length))
        exact with_ (through clean all) (.inr (.stopped follows))

/-! ### A call about one resource -/

/-- A listing comes last. Everything before it is asked for by the checks, and it starts with the parent the call names, if it names one. -/
def Lists (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) (p : Pending) : Prop :=
  NoItems p.tasks ∨ ∃ filter ranges first ts diag, m.item_filter = some filter ∧ Resources filter.resource_type cat.resources.val (some ranges) ∧
    plan.operation.val[0]? = some first ∧ p.tasks.val = ts ++ [TaskFor (.FilterItems filter.key ranges) diag] ∧
    (∀ t ∈ ts, Ordinary m plan.operation t) ∧ p.parents = ConcreteParents first

/-- What a call about one resource adds to its checks. -/
structure Aimed (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) (p q : Pending) : Prop where
  same : Same p q
  sound : Reasoned p → Reasoned q
  lists : Lists cat m plan q

theorem singled {p cat m plan out} (h : Singular p cat m plan out) (asks : ∀ t ∈ p.tasks.val, Ordinary m plan.operation t) (bare : p.effects.val = []) :
    Aimed cat m plan p out.2 := by
  have none_ {n} : p.effects.val.length ≤ n := by rw [bare]; exact Nat.zero_le _
  have plain : NoItems p.tasks := fun t mt => (asks t mt).keeps.2
  have sole (e) : Aimed cat m plan p (Sole p e) :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id, fun _ => id, id⟩, fun h => h.moved rfl rfl rfl rfl rfl none_, .inl plain⟩
  have toward {e state target id out} (next : Adds m plan.operation (Sole p e) state) (h : Destination state cat m target plan.operation id none out) :
      Aimed cat m plan p out.2 :=
    ⟨((sole _).same.trans next.follows.toSame).trans (destined h).toSame, fun old => (destined h).sound (next.firm.sound ((sole _).sound old)),
      .inl ((destined h).plain (next.no_items plain))⟩
  obtain ⟨first, first_, lead, _, diag, _, h⟩ := h
  unfold AtTarget at h
  cases listing : m.item_filter with
  | some filter =>
    rw [listing] at h
    obtain ⟨key, known, h⟩ := h
    cases key with
    | none => cases h; exact ⟨.refl _, id, .inl plain⟩
    | some k =>
      obtain ⟨ts, e, rfl⟩ := h
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .append e, id, fun _ => id, id⟩, fun h => ((Firm.pushed e fun _ m => (List.not_mem_nil m).elim).sound h).moved rfl rfl rfl rfl rfl none_,
        .inr ⟨filter, k, first, _, diag, listing, known, first_, e, asks, rfl⟩⟩
  | none =>
    rw [listing] at h
    dsimp only at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · exact toward (.refl _) h
    generalize plan.target.getD lead.address = target at h
    cases target <;> dsimp only at h
    case Concrete n =>
      rcases h with ⟨_, h⟩ | ⟨_, state, member, h⟩
      · cases h; exact sole _
      refine toward (e := Proposed n p.kind) ?_ h
      exact requested_member member
    case Wildcard => rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h <;> exact sole _
    all_goals cases h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id, fun _ => id, id⟩, fun h => h.moved rfl rfl rfl rfl rfl (Nat.le_refl _), .inl plain⟩

/-! ### The launched call -/

/-- The call reports that a row is missing, unless it is a delete that may find nothing and check `c` is on the name that the delete is for. -/
def Reports (m : descriptor.Method) (p : Pending) (c : request.Check) : Prop :=
  p.missing = true ∨ Enforcement.Spares p ∧ Enforcement.Addressed m c

/-- How a check of the call itself stands when the call is launched: the rules grant it, the host is asked, the call is refused, or what it names is
    missing and the caller may know that. -/
def Stands (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (p : Pending) (c : request.Check) : Prop :=
  (∀ E, Granted s a m E c) ∨ Asked s a m plan.target plan.operation none c p.tasks ∨ Turned p none ∨ (∀ E, Vanished s a E c) ∧ p.verdict.absent = true ∧ Reports m p c

/-- A call that the screening let through, once its checks are scheduled and it is known what it is about. -/
def Begun (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (p : Pending) : Prop :=
  Screening s m plan.operation a (Domain s) false none ∧ ∃ k invalid allow q r rules predicates,
    Scheduled s a m plan.target plan.hidden plan.operation none (Outer s a k invalid allow) (.Ok (),q) ∧ Aim s a m plan q (.Ok (),r) ∧
      p = {r with rules, predicates, plan := some plan}

/-- How a call ends before it is launched: no requirement applies, the screening refuses it, it cannot be scheduled, or no revision is pinned
    to read at. -/
def Early (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (st : server.Status) : Prop :=
  (¬ IsBatch m plan ∧ plan.operation.val = []) ∨ Screening s m plan.operation a (Domain s) false (some st) ∨
    Screening s m plan.operation a (Domain s) false none ∧ ∃ k invalid allow q,
      Scheduled s a m plan.target plan.hidden plan.operation none (Outer s a k invalid allow) (.Err st,q) ∨
      Scheduled s a m plan.target plan.hidden plan.operation none (Outer s a k invalid allow) (.Ok (),q) ∧ ∃ r,
        Aim s a m plan q (.Err st,r) ∨ Aim s a m plan q (.Ok (),r) ∧ a.revision.bytes.val = []

/-- A call about to be released or to wait for evidence, with everything its plan still has to pass. -/
structure Arranged (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (p : Pending) : Prop where
  launched : Launched s a m plan p
  begun : Begun s a m plan p
  clear : ∀ c ∈ plan.operation.val, ¬ CheckBlocked s m a false c
  operation : ∀ c ∈ plan.operation.val, Stands s a m plan p c
  veiled : ∀ c ∈ plan.operation.val, Hides s a c → Veiled p.verdict
  items : ¬ IsBatch m plan ∨ (plan.items.val = [] ∧ p.invalid = true) ∨ Itemized s a m plan s.errors p
  selected : p.selected.val = []
  lists : Lists s.store.catalog m plan p
  searches : NoItems p.tasks ∨ (p.verdict.refused ≠ true → ∀ c ∈ plan.operation.val, SearchCheck m c → ∃ t ∈ p.tasks.val, ∃ k q, t.work = .FilterParents k q)
  worded : Worded p
  order : InOrder p
  empty : IsBatch m plan → plan.items.val = [] → Stopped p ∨ EmptyTold s a m plan

/-- What an error reports about the request or its resources, rather than about permission or the server. -/
def Finding (st : server.Status) : Prop :=
  match Handler.reason st.failure with
  | .InvalidArgument | .NotFound | .AlreadyExists | .Aborted => True
  | _ => False

theorem Finding.allowed {st} (h : Finding st) : ¬ IsDenial (some st) := fun ⟨_, _, _, e⟩ => by unfold Finding at h; rw [e] at h; exact h

/-- The answer is an error that says nothing about the request or its resources. -/
def Silent (reply : Reply) : Prop := ∃ st, reply = .Err st ∧ ¬ Finding st

theorem denied_silent {st : server.Status} (h : IsDenial (some st)) : Silent (.Err st) := ⟨st, rfl, fun f => f.allowed h⟩

theorem launch {s : server.Server} {a : server.Authority} {p reply} (h : Launch s a p reply) (worded : Worded p) :
    Silent reply ∧ p.revision.bytes.val = [] ∨ ∃ rules predicates, (p.tasks.val = [] ∨ rules = a.rules) ∧ Advances {p with rules, predicates} reply := by
  rcases h with ⟨none_, h⟩ | ⟨_, ⟨unpinned, h⟩ | ⟨_, h⟩⟩
  · exact .inr ⟨_, _, .inl none_, h⟩
  · subst h
    refine .inl ⟨?_, unpinned⟩
    cases at_ : p.verdict.said with
    | none => exact ⟨_, rfl, id⟩
    | some c => exact denied_silent (worded.said at_)
  · exact .inr ⟨_, _, .inr rfl, h⟩

/-- **What scheduling and screening leave of a check**: it is granted by the rules, asked of the host, refused, or about something that is missing
    where the caller may know that. A name whose target the caller may not see counts as missing where the call lost its row. -/
theorem settled {s m a target cs outer item c q} (h : Settled s a m target cs item s.errors c q) (clear : ¬ CheckBlocked s m a outer c)
    (bound : c.hidden = none → c.address ≠ .Unbound) : (∀ E, Granted s a m E c) ∨ (Asked s a m target cs item c q.tasks) ∨ Turned q item ∨
      (∀ E, Vanished s a E c) ∧ ((∃ ps, c.address = .Missing ps) ∨ Strayed q item (Enforcement.Addressed m c)) := by
  have permits : Selectors.Permits a.credential c.permission := Classical.byContradiction fun no => clear (.inl no)
  rcases h with allowed | asked | turned | ⟨seen, refused, zero⟩ | ⟨veiled, stray⟩
  · refine .inl fun _ => ⟨permits, ?_⟩
    unfold MethodPreview PreviewAt at allowed
    cases addr : c.address <;> rw [addr] at allowed <;> dsimp only at allowed ⊢
    case Concrete n => exact .inl allowed
    case Wildcard q => exact .inl allowed.2.2
    all_goals cases allowed
  · exact .inr (.inl asked)
  · exact .inr (.inr (.inl turned))
  · have open_ : ¬ AddressBlocked s m a outer c := fun h => clear (.inr h)
    unfold AddressBlocked at open_
    rw [Absent.plain seen] at open_
    unfold MethodPreview at refused
    cases addr : c.address <;> rw [addr] at open_ refused <;> dsimp only at open_
    case Unbound => exact (bound seen addr).elim
    case Missing ps => exact .inr (.inr (.inr ⟨fun _ => ⟨permits, .inr (by rw [addr]; exact zero ps addr)⟩, .inl ⟨ps, rfl⟩⟩))
    case Unknown => exact (open_ trivial).elim
    case Concrete n => exact (open_ (.inl refused)).elim
    case Wildcard q => exact (open_ (.inr (.inr refused))).elim
  · exact .inr (.inr (.inr ⟨fun _ => ⟨permits, .inl veiled⟩, .inr stray⟩))

/-- A call is launched as its plan says, or refused at once in words that say nothing about the request or its resources. -/
theorem arranged_any {s a m plan reply} (h : Prepare s a m plan reply) (marked : MarkedPlan m plan) :
    (∃ st, reply = .Err st ∧ ¬ Finding st ∧ Early s a m plan st) ∨ ∃ p, Arranged s a m plan p ∧ Advances p reply := by
  have silent {st} (h : Silent (.Err st)) (e : Early s a m plan st) : (∃ x, (.Err st : Reply) = .Err x ∧ ¬ Finding x ∧ Early s a m plan x) := by
    obtain ⟨_, same, quiet⟩ := h; cases same; exact ⟨st, rfl, quiet, e⟩
  obtain ⟨k, kind, invalid, _, allow, allowed, ⟨none_, _, _, _, denial, eq⟩ | ⟨_, refusal, screen, h⟩⟩ := h
  · subst eq; exact .inl (silent (denied_silent (issued_denial denial)) (.inl none_))
  cases refusal with
  | some e => have ⟨_, _, denial⟩ := screen; cases h; exact .inl (silent (denied_silent (check_denial denial)) (.inr (.inl screen)))
  | none =>
    dsimp only at h
    obtain ⟨⟨u, p⟩, sch, h⟩ := h
    cases u with
    | Err e => cases h; exact .inl (silent (denied_silent (scheduled_error sch nofun)) (.inr (.inr ⟨screen, _, _, _, _, .inl sch⟩)))
    | Ok u =>
      cases u
      dsimp only at h
      obtain ⟨adds, asked, noted, veils⟩ := all_asked sch (unplaced _) nofun
      have base := adds.follows
      have reasoned : Reasoned p := base.sound (.mk nofun (fun item yes => by cases item <;> exact Bool.noConfusion yes) fun _ mt => (List.not_mem_nil mt).elim)
      have asks : ∀ t ∈ p.tasks.val, Ordinary m plan.operation t := fun t mt => (adds.fresh t mt).resolve_left List.not_mem_nil
      have nothing : NoDestination p.tasks := fun t mt => (asks t mt).keeps.1
      have plain : NoItems p.tasks := fun t mt => (asks t mt).keeps.2
      have empty : p.effects.val = [] ∧ p.statuses.val = [] ∧ p.verdicts.val = [] := by
        refine ⟨?_, ?_, ?_⟩ <;> apply List.eq_nil_of_length_eq_zero
        · rw [base.proposals]; rfl
        · rw [base.slots]; rfl
        · rw [base.places]; rfl
      -- A check whose name led nowhere, or where the caller may not see, has the call report a missing row.
      have stands (c) (mc : c ∈ plan.operation.val) := settled (asked rfl c mc) (screen c mc) fun seen bound =>
        screen c mc (.inr (by unfold AddressBlocked; rw [Absent.plain seen, bound]))
      have stray (c) (mc : c ∈ plan.operation.val) (h : (∃ ps, c.address = .Missing ps) ∨ Strayed p none (Enforcement.Addressed m c)) :
          p.verdict.absent = true ∧ (c.missing = true ∨ p.missing = true ∨ Enforcement.Addressed m c) := by
        rcases h with ⟨ps, addr⟩ | h
        · have gone := marked.operation c mc ps addr
          exact ⟨noted (.inr ⟨c, mc, gone⟩), .inl gone⟩
        · exact ⟨h.1, .inr h.2⟩
      -- Whatever happens next keeps the tasks of the outer checks.
      have go {q : Pending} (aim : Aim s a m plan p (.Ok (),q)) (same : Same p q) (sound : Reasoned p → Reasoned q)
          (items : ¬ IsBatch m plan ∨ (plan.items.val = [] ∧ q.invalid = true) ∨ Itemized s a m plan s.errors q)
          (missing : p.verdict.absent = true → q.missing = true ∨ Enforcement.Spares q ∧ p.missing ≠ true ∧ ¬ MissesAnother m plan.operation.val)
          (lists : Lists s.store.catalog m plan q) (present : NoItems q.tasks ∨ p.verdict.absent ≠ true)
          (ordered : Worded q ∧ InOrder q) (empty : IsBatch m plan → plan.items.val = [] → Stopped q ∨ EmptyTold s a m plan) (h : Launch s a {q with plan := some plan} reply) :
          (∃ st, reply = .Err st ∧ ¬ Finding st ∧ Early s a m plan st) ∨ ∃ p, Arranged s a m plan p ∧ Advances p reply := by
        refine (launch h ⟨ordered.1.first, ordered.1.batch, ordered.1.after, ordered.1.needs, ordered.1.primary⟩).imp (fun ⟨⟨st, e, quiet⟩, unpinned⟩ =>
          ⟨st, e, quiet, .inr (.inr ⟨screen, _, _, _, _, .inr ⟨sch, _, .inr ⟨aim, by rw [← show q.revision = a.revision from same.revision.trans base.revision]; exact unpinned⟩⟩⟩)⟩) fun ⟨rules, predicates, ruled, adv⟩ => ?_
        have allow_ : q.allow_missing = allow := same.allow.trans base.allow
        have kind_ : q.kind = k := same.kind.trans base.kind
        refine ⟨{q with rules, predicates, plan := some plan}, ⟨⟨?_, ruled, same.errors.trans base.errors, same.subject.trans base.subject, same.revision.trans base.revision, kind_ ▸ kind,
          fun yes => allowed.mp (allow_ ▸ yes), (sound reasoned).moved rfl rfl rfl rfl rfl (Nat.le_refl _)⟩, ⟨screen, _, _, _, _, _, _, _, sch, aim, rfl⟩, screen,
          fun c mc => ?_, fun c mc v => same.shy (veils rfl rfl c mc v), items, ?_, lists, present.imp_right fun present live c mc search => ?_, ⟨ordered.1.first, ordered.1.batch, ordered.1.after, ordered.1.needs, ordered.1.primary⟩, ordered.2, empty⟩, adv⟩
        · change q.cursor.val = 0; rw [same.start, base.start]; rfl
        · refine (stands c mc).imp_right (.imp (·.kept same.grown) (.imp same.verdict fun ⟨gone, h⟩ => ⟨gone, ?_⟩))
          obtain ⟨absent, own⟩ := stray c mc h
          refine ⟨(same.lost True ⟨absent, .inr trivial⟩).1, (missing absent).imp_right fun ⟨spares, sure, no⟩ => ⟨spares, ?_⟩⟩
          rcases own with gone | bad | own
          · exact Classical.byContradiction fun other => no ⟨c, mc, gone, other⟩
          · exact (sure bad).elim
          · exact own
        · change q.selected.val = []; rw [same.selected, base.selected]; rfl
        · obtain ⟨_, _, other, range, addr⟩ := id search
          rcases asked rfl c mc with allowed | found | turned | ⟨seen, refused, _⟩ | ⟨_, stray⟩
          · unfold MethodPreview at allowed; rw [addr] at allowed; exact (allowed.1 search).elim
          · obtain ⟨j, t, at_, asks⟩ := found.kept same.grown
            unfold Asks at asks
            rw [addr] at asks
            exact ⟨t, List.mem_of_getElem? at_, _, range, asks.elim (fun h => (other h.1).elim) (·.2.1)⟩
          · exact (live (same.verdict turned).1).elim
          · refine (screen c mc (.inr ?_)).elim
            unfold AddressBlocked; rw [Absent.plain seen, addr]
            unfold MethodPreview at refused; rw [addr] at refused
            exact .inr (.inr refused)
          · exact (present stray.1).elim
      have first : Outermost p := (outermost_start rfl rfl rfl rfl rfl).says (scheduled_says sch fun no => (no rfl).elim)
      obtain ⟨⟨u, q⟩, aim, h⟩ := h
      have aimed := aim
      obtain ⟨r0, told0, aim⟩ := aim
      obtain ⟨missing, found, v, _, rfl⟩ := told0
      let p0 : Pending := {p with missing, op_hides_missing := v || p.op_hides_missing, hides_missing := v || p.hides_missing}
      -- Telling whether a row is missing or hidden takes nothing back.
      have kept (gone : p.missing = true) : missing = true := found.mpr (.inl gone)
      have turn : Follows p p0 :=
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id, fun _ h => ⟨h.1, h.2.imp_left kept⟩, id⟩,
         ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun _ h => ⟨h.1, h.2.imp_left kept⟩, id, fun h => h.moved rfl rfl rfl rfl rfl (Nat.le_refl _), fun _ => rfl, fun _ => id, fun _ => id⟩, id⟩
      have report (gone : p.verdict.absent = true) : missing = true ∨ Enforcement.Spares p ∧ p.missing ≠ true ∧ ¬ MissesAnother m plan.operation.val := by
        by_cases yes : missing = true
        · exact .inl yes
        · have spared : ¬ Unspared m plan p := fun bad => yes (found.mpr (.inr ⟨gone, bad⟩))
          exact .inr ⟨Classical.byContradiction fun no => spared (.inr (.inl no)), fun gone => spared (.inl gone), fun other => spared (.inr (.inr other))⟩
      rcases aim with ⟨is, r, batch, e⟩ | ⟨single, w, survey, aim⟩
      · cases e
        obtain ⟨same, sound, more, items⟩ := batched batch (fun t mt => (asks t mt).plain) empty.1 empty.2.1 empty.2.2 nothing marked
        rw [turn.errors, base.errors] at items
        have ordered := batch_order batch (first.says (.same rfl rfl rfl rfl rfl))
        refine go aimed (turn.toSame.trans same) (sound ∘ turn.sound) (.inr items) (fun gone => ?_) (.inl (more plain)) (.inl (more plain)) ⟨ordered.1, ordered.2.1⟩ (fun _ none_ => ordered.2.2 none_) h
        refine (report gone).imp (fun yes => ?_) (.imp_left fun spares => ⟨same.allow.trans (turn.allow.trans spares.1), same.kind.trans (turn.kind.trans spares.2)⟩)
        exact (same.lost False ⟨gone, .inl yes⟩).2.resolve_right id
      · have form := survey.same
        have ⟨adds, told, missing_⟩ : Adds m plan.operation p0 w ∧ Says p w ∧ w.missing = missing := by
          rcases survey with ⟨_, rows⟩ | ⟨_, rfl⟩
          · exact ⟨requested_operation rows, .trans (.same (p := p) (q := p0) rfl rfl rfl rfl rfl) (operation_says rows), by rw [rows.only_tasks]⟩
          · exact ⟨.refl _, .same rfl rfl rfl rfl rfl, rfl⟩
        have onward : Follows p w := turn.trans adds.follows
        have asks : ∀ t ∈ w.tasks.val, Ordinary m plan.operation t := fun t mt => (adds.fresh t mt).elim (asks t) id
        have empty : w.effects.val = [] ∧ w.statuses.val = [] ∧ w.verdicts.val = [] := by rw [form]; exact empty
        have plain : NoItems w.tasks := fun t mt => (asks t mt).keeps.2
        have first : Outermost w := first.says told
        rcases aim with ⟨absent, e⟩ | ⟨here, one⟩
        · cases e
          have o := first.says (q := Sole w .NoChange) (.same rfl rfl rfl rfl rfl)
          exact go (q := Sole w .NoChange) aimed (onward.toSame.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id, fun _ => id, id⟩)
            (fun old => (onward.sound old).moved rfl rfl rfl rfl rfl (by rw [empty.1]; exact Nat.zero_le _))
            (.inl single) (fun gone => (report gone).imp missing_.trans (.imp_left fun spares => ⟨onward.allow.trans spares.1, onward.kind.trans spares.2⟩))
            (.inl plain) (.inl plain) ⟨o.worded, o.order⟩ (fun is => (single is).elim) h
        · cases u with
        | Err e =>
          cases h
          refine .inl (silent ((singular_error one).elim denied_silent fun e => ?_) (.inr (.inr ⟨screen, _, _, _, _, .inr ⟨sch, _, .inl aimed⟩⟩)))
          rw [e]; exact ⟨_, rfl, id⟩
        | Ok u =>
          cases u
          obtain ⟨same, sound, lists⟩ := singled one asks empty.1
          exact go aimed (onward.toSame.trans same) (sound ∘ onward.sound) (.inl single) (fun gone => (here gone).elim) lists (.inr here) (singular_order one first) (fun is => (single is).elim) h

theorem arranged {s a m plan step} (h : Prepare s a m plan (.Ok step)) (marked : MarkedPlan m plan) : ∃ p, Arranged s a m plan p ∧ Advances p (.Ok step) :=
  (arranged_any h marked).resolve_left fun ⟨_, e, _⟩ => by cases e

/-! ## The law -/

/-- Evidence left over at the release was not looked at. -/
theorem history_used {p E reply rest} (h : Histories p E reply rest) : ∃ used, E = used ++ rest ∧ Histories p used reply [] := by
  induction h with
  | waiting => exact ⟨[], rfl, .waiting⟩
  | @released _ e _ _ h => exact ⟨[e], rfl, .released h⟩
  | @refused _ e _ _ h => exact ⟨[e], rfl, .refused h⟩
  | @advanced _ e _ _ _ _ h _ ih => obtain ⟨used, eq, more⟩ := ih; exact ⟨e :: used, by rw [eq]; rfl, .advanced h more⟩

theorem consumed_used {E reply out rest} (h : Consume Resumes E reply out rest) : ∃ used, E = used ++ rest ∧ Consume Resumes used reply out [] :=
  match reply, h with
  | .Ok (.Pending _), h => history_used h
  | .Ok (.Ready _), ⟨e, r⟩ | .Err _, ⟨e, r⟩ => ⟨[], r.symm, e, rfl⟩

/-- From the launch to the end, with the evidence in between. -/
theorem carried {I : Pending → Prop} (keep : ∀ {p t e q}, t ∈ p.tasks.val → AppliesFor p t e (.Ok (),q) → I p → I q) (move : ∀ {p} (i : Std.Usize), I p → I {p with cursor := i})
    {p reply E out} (h : Advances p reply) (reasoned : Reasoned p) (zero : p.cursor.val = 0) (inv : I p) (used : Consume Resumes E reply out []) :
    ∃ f, Later p f ∧ Ends True f out ∧ I f ∧ ∀ (j : Nat) t, j < f.cursor.val → p.tasks.val[j]? = some t → Visited p f E t := by
  obtain ⟨i, ends, all⟩ := advanced h E
  have here {r} (e : out = r) (h : reply = r) : ∃ f, Later p f ∧ Ends True f out ∧ I f ∧ ∀ (j : Nat) t, j < f.cursor.val → p.tasks.val[j]? = some t → Visited p f E t :=
    ⟨_, .cursor p i, by rw [e, ← h]; exact ends, move i inv, fun j t lt at_ => all j t (by omega) lt at_⟩
  match reply, used with
  | .Ok (.Ready _), ⟨e, _⟩ => exact here e rfl
  | .Err _, ⟨e, _⟩ => exact here e rfl
  | .Ok (.Pending next), used =>
    obtain ⟨eq, waits⟩ := ends
    subst eq
    obtain ⟨f, later, ends, inv, rest⟩ := walked keep move used (reasoned.moved rfl rfl rfl rfl rfl (Nat.le_refl _)) (move i inv)
    refine ⟨f, (Later.cursor p i).trans later, ends.mono fun _ => waits trivial, inv, fun j t lt at_ => ?_⟩
    by_cases below : j < i.val
    · rcases all j t (by omega) below at_ with ⟨r, a, b, c⟩ | ⟨x, m, r, r', a, b, c⟩
      · exact .inl ⟨r, a, b.trans later, c⟩
      · exact .inr ⟨x, m, r, r', a, b.trans later, c⟩
    · exact (rest j t (Nat.le_of_not_lt below) lt at_).after (.cursor p i) fun _ m => m

theorem no_effects {statuses i xs es fs} (h : ReleasedSlots true statuses i xs es fs) : ∀ e ∈ es, e = .NoChange := by
  induction h with
  | nil => exact nofun
  | permitted _ _ ih => exact List.forall_mem_cons.mpr ⟨rfl, ih⟩
  | failed _ _ _ ih => exact ih

theorem Asks.asking {s a m target cs item c t} (h : Asks s a m target cs item c t) : Asking t := by
  unfold Asks at h
  unfold Asking
  split at h
  · obtain ⟨⟨_, w, _⟩, _⟩ := h; rw [w]; trivial
  · rcases h with ⟨_, w, _⟩ | ⟨_, w, _⟩ <;> rw [w] <;> trivial
  · cases h

/-- **Where nothing refuses a launched call, each of its own checks was granted**, or is about a resource that is not there, and the caller may know
    that. The call then reports the absence, or it is a delete that may find nothing. -/
theorem operation_passes {s : server.Server} {a : server.Authority} {m plan p f E} (arr : Arranged s a m plan p) (later : Later p f) (clear : Unrefused f none)
    (visited : ∀ (j : Nat) t, p.tasks.val[j]? = some t → Asking t → Visited p f E t) :
    ∀ c ∈ plan.operation.val, Granted s a m E c ∨ Vanished s a E c ∧ f.verdict.absent = true ∧
      (f.missing = true ∨ Idempotent m plan ∧ Kind m plan.operation .Delete ∧ Owned m plan.target plan.operation c) := fun c mc => by
  have l := arr.launched
  have permits : Selectors.Permits a.credential c.permission := Classical.byContradiction fun no => arr.clear c mc (.inl no)
  rcases arr.operation c mc with yes | ⟨j, t, at_, asks⟩ | turned | ⟨away, gone, rest⟩
  · exact .inl (yes E)
  · rcases answered l (List.mem_of_getElem? at_) asks (visited j t at_ asks.asking) clear (fun h => (h rfl).elim) permits with
      yes | ⟨_, bad, _⟩ | ⟨away, ⟨_, bad, _⟩ | ⟨_, rest⟩⟩
    · exact .inl yes
    · cases bad
    · cases bad
    · exact .inr ⟨away, rest⟩
  · exact (clear.granted (later.turned nofun turned)).elim
  · refine .inr ⟨away E, (later.astray True ⟨gone, .inr trivial⟩).1, rest.imp later.missing fun ⟨⟨allow, delete⟩, own⟩ =>
      ⟨l.allow allow, delete ▸ l.kind, .addressed own⟩⟩

/-- **So was each check of every item**, except where the item has failed: with partial results alone, and in any other batch because the resource is
    not there, and the caller may know that, or because the check names nothing at all. A delete that may find nothing does not fail for its own
    resource, and then it changes nothing. -/
theorem items_pass {s : server.Server} {a : server.Authority} {m plan p f E} (arr : Arranged s a m plan p) (later : Later p f) (clear : ∀ i, Unrefused f (some i))
    (even : (f.partial = false → ∀ i, ¬ Failed f i) ∨ ∀ it ∈ plan.items.val, Sited s.store.catalog m it)
    (visited : ∀ (j : Nat) t, p.tasks.val[j]? = some t → Asking t → Visited p f E t) (i : Std.Usize) (it : request.Item) (at_ : plan.items.val[i.val]? = some it) :
    f.effects.val.length = plan.items.val.length ∧
      ∀ c ∈ it.checks.val, Granted s a m E c ∨ Failed f i.val ∧ (IsPartial m plan ∨ Vanished s a E c ∨ c.address = .Unbound ∧ Told s a m plan it) ∨
        Vanished s a E c ∧ it.allow_missing = true ∧ Owned m it.address it.checks c ∧ Idle f i.val := by
  have l := arr.launched
  have ne : plan.items.val ≠ [] := List.ne_nil_of_mem (List.mem_of_getElem? at_)
  obtain ⟨outer, proposals, all, apart, sited⟩ : OuterFirst p ∧ p.effects.val.length = plan.items.val.length ∧
      (∀ (i : Nat) it, plan.items.val[i]? = some it → p.partial = true ∧ Failed p i ∨ Open s m a it (Told s a m plan it) (Failed p i) ∧ Owes s a m s.errors p i it ∧ Knows p i it) ∧
      (p.partial = true → IsPartial m plan) ∧ ((∀ it ∈ plan.items.val, Sited s.store.catalog m it) → Even p) := by
    rcases arr.items with no | ⟨none_, _⟩ | ⟨_, outer, stopped | ⟨_, _, proposals, all, apart, _, sited⟩⟩
    · exact (no (.inl ne)).elim
    · exact (ne none_).elim
    · exact ((clear i).going nofun (later.stopped outer stopped)).elim
    · exact ⟨outer, proposals, all, apart, sited⟩
  have even : Even p ∨ (f.partial = false → ∀ i, ¬ Failed f i) := even.symm.imp_left sited
  refine ⟨later.proposals.trans proposals, fun c mc => ?_⟩
  have alone (h : p.partial = true ∧ Failed p i.val) : Failed f i.val ∧ (IsPartial m plan ∨ Vanished s a E c ∨ c.address = .Unbound ∧ Told s a m plan it) :=
    ⟨later.failed _ h.2, .inl (apart h.1)⟩
  have same {x : Std.Usize} (e : some i = some x) (h : Failed f x.val) : Failed f i.val := by cases e; exact h
  rcases all i.val it at_ with bad | ⟨opens, owes, knows⟩
  · exact .inr (.inl (alone bad))
  obtain ⟨open_, bound, away⟩ := opens c mc
  have permits : Selectors.Permits a.credential c.permission := Classical.byContradiction fun no => open_ (.inl no)
  by_cases named : c.address = .Unbound
  · exact .inr (.inl ⟨later.failed _ (bound named).1, .inr (.inr ⟨named, (bound named).2⟩)⟩)
  rcases owes with bad | ⟨j, eq, noted, checks⟩
  · exact .inr (.inl (alone bad))
  cases UScalar.val_inj eq
  -- The item failed for the row that is not there, or it goes without it.
  have without (gone : Vanished s a E c) (h : Without f i (Owned m it.address it.checks c)) : Granted s a m E c ∨
      Failed f i.val ∧ (IsPartial m plan ∨ Vanished s a E c ∨ c.address = .Unbound ∧ Told s a m plan it) ∨
        Vanished s a E c ∧ it.allow_missing = true ∧ Owned m it.address it.checks c ∧ Idle f i.val :=
    .inr (h.imp (fun bad => ⟨bad, .inr (.inl gone)⟩) fun ⟨own, spares, _, idle⟩ => ⟨gone, ((later.allows _).trans (knows.1 i rfl)).symm.trans spares, own, idle⟩)
  rcases settled (checks c mc) open_ fun _ => named with yes | asked | turned | ⟨gone, lost⟩
  · exact .inl (yes E)
  · obtain ⟨k, t, at', asks⟩ := asked
    rcases answered l (List.mem_of_getElem? at') asks (visited k t at' asks.asking) (clear i) (fun _ => ⟨outer, even⟩) permits with
      yes | ⟨_, e, mode, bad⟩ | ⟨gone, ⟨_, e, bad⟩ | ⟨bad, _⟩⟩
    · exact .inl yes
    · exact .inr (.inl ⟨same e bad, .inl (apart (later.mode.symm.trans mode))⟩)
    · cases e; exact without gone bad
    · cases bad
  · obtain ⟨_, e, mode, bad⟩ := (clear i).held (later.turned (fun _ => outer) turned)
    exact .inr (.inl ⟨same e bad, .inl (apart (later.mode.symm.trans mode))⟩)
  · have lost : Without p i (Enforcement.Addressed m c) := lost.elim (fun ⟨ps, e⟩ => (away ps e).imp_right fun ⟨allow, marked, own⟩ =>
      have nothing : NamesNothing it.address it.checks.val := .inr ⟨c, mc, marked⟩
      ⟨own, (knows.1 i rfl).trans allow, noted nothing, knows.2 nothing⟩) id
    exact without (gone E) (lost.imp (later.failed _) (.imp .addressed later.forgiven))

/-- **§4.3. No call is released without its permissions.** Take any plan, any evidence the host supplies, and the release it leads to.
    Each check of the call itself was granted, on the rules alone or on evidence the host gave before the release. Only a delete that may find
    nothing goes through without: its resource is not there, the caller may know that, and nothing is changed. In a batch, the same holds of each
    request that is not reported as failed; a batch without a request is not released. -/
theorem released {s : server.Server} {a : server.Authority} {m plan reply E ready rest} (prep : Prepare s a m plan reply) (marked : MarkedPlan m plan)
    (consumed : Consume Resumes E reply (.Ok (.Ready ready)) rest) : ∃ used, E = used ++ rest ∧
    (IsBatch m plan → plan.items.val ≠ []) ∧
    (∀ c ∈ plan.operation.val, Granted s a m used c ∨ Gone s a m plan used ready c) ∧
    ∀ (i : Std.Usize) it, plan.items.val[i.val]? = some it → (∀ st, (i, st) ∉ ready.failed.val) → ∀ c ∈ it.checks.val, Granted s a m used c ∨ GoneItem s a m used ready i it c := by
  obtain ⟨p, arr, adv⟩ := (arranged_any prep marked).resolve_left fun ⟨_, e, _⟩ => by subst e; cases consumed.1
  obtain ⟨used, split, consumed⟩ := consumed_used consumed
  have l := arr.launched
  obtain ⟨f, later, fin, _, all⟩ := carried (I := fun _ => True) (fun _ _ => id) (fun _ => id) adv l.reasoned l.start trivial consumed
  have visited (j : Nat) t (at_ : p.tasks.val[j]? = some t) := all j t (Nat.lt_of_lt_of_le (by rw [later.tasks]; exact (List.getElem?_eq_some_iff.mp at_).1) fin.over) at_
  have asked (j : Nat) t (at_ : p.tasks.val[j]? = some t) (_ : Asking t) := visited j t at_
  have batched (is : IsBatch m plan) : plan.items.val ≠ [] ∧ f.batch_denial ≠ none ∧ (Shaped m .BatchDelete → NoDestination p.tasks) := by
    rcases arr.items with no | ⟨_, bad⟩ | ⟨denial, outer, stopped | ⟨some_, _, _, _, _, still, _⟩⟩
    · exact (no is).elim
    · exact (fin.valid (later.invalid.trans bad)).elim
    · exact (fin.going (by rw [later.batch]; exact denial) (later.stopped outer stopped)).elim
    · exact ⟨some_, by rw [later.batch]; exact denial, still⟩
  refine ⟨used, split, fun is => (batched is).1, fun c mc => ?_, fun i it at_ fine c mc => ?_⟩
  · refine (operation_passes arr later (fin.unrefused nofun) asked c mc).imp_right fun ⟨away, gone, rest⟩ => ?_
    obtain ⟨idem, kind, own⟩ := rest.resolve_left fin.present
    have gives := fin.gives.2.2.2
    rw [show NoEffects f = true by unfold NoEffects; rw [gone]; rfl] at gives
    exact ⟨no_effects gives, idem, kind, own, away⟩
  · have is : IsBatch m plan := .inl (List.ne_nil_of_mem (List.mem_of_getElem? at_))
    obtain ⟨proposals, all⟩ := items_pass arr later (fun _ => fin.unrefused fun _ => (batched is).2.1) (.inl fin.even) asked i it at_
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have passed : ¬ Failed f i.val := fun ⟨st, hs⟩ => fine st ((failures_exact fin.gives i st).mpr ⟨by rw [proposals]; exact lt, by rw [hs]; rfl⟩)
    refine (all c mc).imp_right fun h => ?_
    obtain ⟨away, allow, own, idle⟩ := h.resolve_left fun h => passed h.1
    have shape := marked.allows it (List.mem_of_getElem? at_) allow
    obtain ⟨e, at', still⟩ := idle (by rw [later.tasks]; exact (batched is).2.2 shape)
    refine ⟨⟨if NoEffects f then .NoChange else e, ?_, ?_⟩, allow, shape, own, away⟩
    · rw [effect_of_exact fin.gives i]
      unfold EffectFor
      cases slot : f.statuses.val[i.val]?.join with
      | none => dsimp only; rw [at']; rfl
      | some st => exact (passed ⟨st, Option.join_eq_some_iff.mp slot⟩).elim
    · split
      · exact .inl rfl
      · exact still

#print axioms released
end AuthzProof.Released
