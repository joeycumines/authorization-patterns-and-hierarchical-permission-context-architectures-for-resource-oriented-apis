module
public import AuthzProof.ReleasedHistory
public import AuthzProof.EffectOf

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

/-- The one thing released without its permission: deleting, when missing resources are allowed, what is not there. The host reported that, or no
    resource can have the name. The caller may learn that it is missing, and the call changes nothing. -/
def Gone (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (E : List Evidence) (ready : Ready)
    (c : request.Check) : Prop :=
  Idempotent m plan ∧ Kind m plan.operation .Delete ∧ (∀ e ∈ ready.effects.val, Quiet e) ∧ Selectors.Permits a.credential c.permission ∧
    match c.address with
    | .Concrete n => OnTarget m plan.target plan.operation c n ∧ DisclosesAbsence s a c n ∧
        ∃ row, .Row row ∈ E ∧ row.name.path = n.path ∧ row.revision = a.revision ∧ AbsentRow row = true
    | .Wildcard q => ResourceTarget c.target ∧ Enforcement.Addressed m c plan.operation ∧
        DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key (singleton q) ∧
        ∃ rows, .Matches a.revision rows ∈ E ∧ rows.val = []
    | .Missing ps => DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key ps
    | _ => False

/-! ## What a released call was told -/

theorem Final.at_end {f ready} (h : Final f ready) : ¬ AwaitingPolicy f := fun ⟨_, at_, _⟩ =>
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 h.over)

theorem Final.validates {f ready} (h : Final f ready) : (¬ ∃ s, FinalRefusal f s) ∧ (¬ ∃ s, DeferredRefusal f s) ∧ Validates f (.Ok ()) := by
  rcases h.passed with ⟨_, _, _, bad⟩ | ⟨final, ⟨_, _, _, bad⟩ | ⟨deferred, ⟨wait, _⟩ | ⟨_, rest⟩⟩⟩
  · cases bad
  · cases bad
  · exact (h.at_end wait).elim
  · exact ⟨final, deferred, rest⟩

theorem Final.granted {f ready} (h : Final f ready) : ¬ Turned f none := fun ⟨refused, cause⟩ => by
  obtain ⟨c, first⟩ := Option.ne_none_iff_exists'.mp cause
  refine h.validates.1 ⟨c.denial, h.over, ?_⟩
  unfold server.verdict.Verdict.said server.verdict.Verdict.reason
  rw [refused, show f.verdict.first = some c from first]; rfl

theorem Final.going {f ready} (h : Final f ready) (batch : f.batch_denial ≠ none) : ¬ Stopped f := fun ⟨o, stop, le⟩ => by
  obtain ⟨s, d⟩ := Option.ne_none_iff_exists'.mp batch
  exact h.validates.2.1 ⟨s, o, stop, Nat.le_trans le h.over, d⟩

theorem Final.present {f ready} (h : Final f ready) : f.missing ≠ true := fun gone => by
  rcases h.validates.2.2 with ⟨_, bad⟩ | ⟨no, _⟩
  · cases bad
  · exact no gone

theorem Final.valid {f ready} (h : Final f ready) : f.invalid ≠ true := fun bad => by
  rcases h.validates.2.2 with ⟨_, e⟩ | ⟨_, ⟨_, ⟨_, _, _, e⟩ | ⟨_, ⟨_, e⟩ | ⟨no, _⟩⟩⟩ | ⟨_, ⟨_, e⟩ | ⟨no, _⟩⟩⟩
  · cases e
  · cases e
  · cases e
  · exact no bad
  · cases e
  · exact no bad

/-- **What was refused is not released.** In a batch, only the request that failed is held back. -/
theorem Final.held {f ready item} (h : Final f ready) (batch : item ≠ none → f.batch_denial ≠ none) (t : Turned f item) : ∃ i, item = some i ∧ Failed f i.val := by
  cases item with
  | none => exact (h.granted t).elim
  | some i => exact ⟨i, rfl, t.resolve_right (h.going (batch nofun))⟩

/-- What the launched call shares with the plan it was made from. -/
structure Launched (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (p : Pending) : Prop where
  start : p.cursor.val = 0
  rules : p.tasks.val = [] ∨ p.rules = a.rules
  errors : p.errors = s.errors
  subject : p.subject = a.subject
  revision : p.revision = a.revision
  kind : Kind m plan.operation p.kind
  allow : p.allow_missing = true → Idempotent m plan
  quiet : p.allow_missing = true → p.kind = .Delete → NoDestination p.tasks
  reasoned : Reasoned p

theorem shown_row {s a m plan p q} (l : Launched s a m plan p) (some_ : p.tasks.val ≠ []) (later : Later p q) {key row} (rev : row.revision = q.revision)
    (h : Passes q key row) : Shown s a key row := by
  obtain ⟨facts, member, ok⟩ := h
  have rules : q.rules = a.rules := later.rules.trans (l.rules.resolve_left some_)
  refine ⟨rev.trans (later.revision.trans l.revision), facts, member, ?_⟩
  unfold Authorizes at ok
  rw [rules, later.errors.trans l.errors, later.subject.trans l.subject, later.revision.trans l.revision] at ok
  exact ok.elim (fun e => e.implies_allow ..) fun h => h.2.2

/-- **A question that was asked was answered**, and the answer let the call go on. -/
theorem answered {s a m plan p f E ready target cs item c t} (l : Launched s a m plan p) (mem : t ∈ p.tasks.val) (asks : Asks s a m target cs item c t)
    (v : Visited p f E t) (fin : Final f ready) (batch : item ≠ none → p.batch_denial ≠ none ∧ OuterFirst p)
    (permits : Selectors.Permits a.credential c.permission) :
    Granted s a m E c ∨ (∃ i, item = some i ∧ Failed f i.val) ∨
      item = none ∧ Idempotent m plan ∧ Kind m plan.operation .Delete ∧ Harmless f ∧
        ((∃ n, c.address = .Concrete n ∧ OnTarget m target cs c n ∧ DisclosesAbsence s a c n ∧
          ∃ row, .Row row ∈ E ∧ row.name.path = n.path ∧ row.revision = a.revision ∧ AbsentRow row = true) ∨
        ∃ q, c.address = .Wildcard q ∧ ResourceTarget c.target ∧ Enforcement.Addressed m c cs ∧
          DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key (singleton q) ∧
          ∃ rows, .Matches a.revision rows ∈ E ∧ rows.val = []) := by
  have some_ : p.tasks.val ≠ [] := List.ne_nil_of_mem mem
  have held {q} (before : Later p q) (after : Later q f) (h : Turned q item) : ∃ i, item = some i ∧ Failed f i.val :=
    fin.held (fun ne => by rw [(before.trans after).batch]; exact (batch ne).1) (after.turned (fun ne => before.ordered (batch ne).2) h)
  -- A lost row leaves the call to a delete that may find nothing.
  have deleted {q} {own : Bool} (later : Later p q) {r} (after : Later q r) (end_ : Later r f) (none_ : item = none)
      (h : r.missing = true ∨ own = true ∧ q.kind = .Delete ∧ q.allow_missing = true ∧ (NoDestination q.tasks → Harmless r)) :
      own = true ∧ item = none ∧ Idempotent m plan ∧ Kind m plan.operation .Delete ∧ Harmless f := by
    rcases h with gone | ⟨own, delete, allow, quiet⟩
    · exact (fin.present (end_.missing gone)).elim
    · have delete' := later.kind.symm.trans delete
      have allow' := later.allow.symm.trans allow
      have still := l.quiet allow' delete'
      refine ⟨own, none_, l.allow allow', delete' ▸ l.kind, end_.harmless ?_ (quiet ?_)⟩
      · rw [after.tasks, later.tasks]; exact still
      · rw [later.tasks]; exact still
  have skipped {q} (before : Later p q) (after : Later q f) (skip : Skippable q t) :
      (∃ d, t.work = .Read d) ∨ (∃ k r, t.work = .Resolve k r) ∨ (∃ k r, t.work = .FilterParents k r) →
      t.needs.val ≠ [] ∧ ∀ need ∈ t.needs.val, ∃ i, need.item = some i ∧ Failed f i.val := fun kinds => by
    unfold Skippable at skip
    by_cases refused : q.verdict.refused = true
    · exact (fin.granted (after.turned nofun ⟨refused, (before.sound l.reasoned).1 refused⟩)).elim
    · rw [ite_eq_right refused] at skip
      have all : t.needs.val ≠ [] ∧ ∀ need ∈ t.needs.val, SettledNeed q need := by
        rcases kinds with ⟨_, w⟩ | ⟨_, _, w⟩ | ⟨_, _, w⟩ <;> rw [w] at skip <;> exact skip
      refine ⟨all.1, fun need mn => ?_⟩
      obtain ⟨i, it, ⟨st, _, _, _, at_, _⟩, _⟩ := all.2 need mn
      exact ⟨i, it, after.failed _ ⟨st, Option.join_eq_some_iff.mp at_⟩⟩
  unfold Asks at asks
  cases addr : c.address <;> rw [addr] at asks <;> dsimp only at asks
  case Concrete n =>
    obtain ⟨⟨d, work, path⟩, need, mn, key, on, real, discloses, addressed⟩ := asks
    rcases v with ⟨q, before, after, skip⟩ | ⟨e, me, q, q', before, after, h⟩
    · obtain ⟨i, it, bad⟩ := (skipped before after skip (.inl ⟨d, work⟩)).2 need mn
      exact .inr (.inl ⟨i, on.symm.trans it, bad⟩)
    · unfold AppliesFor at h
      cases e <;> simp only [work] at h
      case Row row =>
        rcases h with ⟨⟨same, rev⟩, _, h, eq⟩ | ⟨_, h⟩
        case inr => cases h
        cases eq
        have sound := (before.sound l.reasoned).2 t (by rw [before.tasks]; exact mem)
        obtain ⟨_, all⟩ := row_seen h sound
        obtain ⟨r, r', to, from_, observed⟩ := all need mn
        have way := before.trans to
        have end_ := from_.trans after
        have named : row.name.path = n.path := same.trans path
        have rev' : row.revision = r.revision := rev.trans to.revision.symm
        obtain ⟨step, ends⟩ := need_seen observed (to.placed (sound need mn).place) fun ne => to.ordered ((sound need mn).outer ne)
        rcases ends with bad | passes | turned | ⟨none_, gone, tell, rest⟩
        · rw [real] at bad; cases bad
        · refine .inl ⟨permits, ?_⟩
          rw [addr]
          exact .inr ⟨row, me, named, by rw [← key]; exact shown_row l some_ way rev' passes⟩
        · rw [on] at turned
          exact .inr (.inl (held (way.trans step) end_ turned))
        · obtain ⟨own, none_, idem, kind, still⟩ := deleted way step end_ (on.symm.trans none_) rest
          exact .inr (.inr ⟨none_, idem, kind, still, .inl ⟨n, rfl, addressed own, discloses tell, row, me, named,
            rev'.trans (way.revision.trans l.revision), gone⟩⟩)
      all_goals cases h
  case Wildcard pat =>
    rcases asks with ⟨res, work, need, only, on, discloses, addressed⟩ | ⟨search, work, none_⟩
    · have mn : need ∈ t.needs.val := by rw [only]; exact List.mem_cons_self
      rcases v with ⟨q, before, after, skip⟩ | ⟨e, me, q, q', before, after, h⟩
      · obtain ⟨i, it, bad⟩ := (skipped before after skip (.inr (.inl ⟨_, _, work⟩))).2 need mn
        exact .inr (.inl ⟨i, on.symm.trans it, bad⟩)
      unfold AppliesFor at h
      cases e <;> simp only [work] at h
      case Matches rev rows =>
        rcases h with ⟨same, h⟩ | ⟨_, h⟩
        case inr => cases h
        have rev' : rev = a.revision := same.trans (before.revision.trans l.revision)
        obtain ⟨step, ends⟩ := searched h only work ((before.sound l.reasoned).2 t (by rw [before.tasks]; exact mem) need mn)
        rcases ends with ⟨row, all, ⟨here, binds⟩, passes⟩ | turned | ⟨none_, all, tell, rest⟩
        · refine .inl ⟨permits, ?_⟩
          rw [addr]
          exact .inr (.inl ⟨res, rows, row, rev' ▸ me, all, binds, shown_row l some_ before here passes⟩)
        · rw [on] at turned
          exact .inr (.inl (held (before.trans step) after turned))
        · obtain ⟨own, none_, idem, kind, still⟩ := deleted before step after (on.symm.trans none_) rest
          exact .inr (.inr ⟨none_, idem, kind, still, .inr ⟨pat, rfl, res, addressed own, discloses tell, rows, rev' ▸ me, all⟩⟩)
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

/-- Nor has anything decided been taken back. -/
structure Follows (p q : Pending) : Prop extends Same p q, Firm p q where
  plain : NoItems p.tasks → NoItems q.tasks

theorem Same.refl (p : Pending) : Same p p := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id⟩
theorem Same.trans {p q r : Pending} (a : Same p q) (b : Same q r) : Same p r :=
  ⟨b.start.trans a.start, b.errors.trans a.errors, b.subject.trans a.subject, b.revision.trans a.revision, b.kind.trans a.kind, b.allow.trans a.allow,
    b.selected.trans a.selected, a.grown.trans b.grown, fun h => b.verdict (a.verdict h)⟩
theorem Follows.refl (p : Pending) : Follows p p := ⟨.refl p, .refl p, id⟩
theorem Follows.trans {p q r : Pending} (a : Follows p q) (b : Follows q r) : Follows p r :=
  ⟨a.toSame.trans b.toSame, a.toFirm.trans b.toFirm, fun h => b.plain (a.plain h)⟩
theorem Follows.append {p : Pending} {ts : Tasks} {t} (e : ts.val = p.tasks.val ++ [t]) (no : ∀ a b, t.work ≠ .FilterItems a b) (free : t.needs.val = []) :
    Follows p {p with tasks := ts} :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .append e, id⟩, .pushed e fun _ m => (List.not_mem_nil (free ▸ m)).elim,
    fun old x mx => (appended (P := fun t => ∀ a b, t.work ≠ .FilterItems a b) e no x mx).elim (old x) id⟩
theorem Adds.follows {m cs} {p q : Pending} (h : Adds m cs p q) : Follows p q := by
  have same := h.judged.same
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h.grown, h.firm.turned nofun⟩, h.firm, h.no_items⟩ <;> rw [same]
theorem Follows.mark (p : Pending) (i : Std.Usize) (e : server.Status) : Follows p (MarkItem p i e) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id⟩, ⟨rfl, rfl, rfl, by simp [MarkItem], rfl, rfl, Nat.le_refl _, fun _ => set_failed, fun _ => id, id, fun _ => id,
    fun h => h.moved rfl rfl rfl rfl (by simp [MarkItem])⟩, id⟩
theorem Follows.effect (p : Pending) (i : Std.Usize) (e : server.Effect) : Follows p (WithEffect p i e) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, by simp [WithEffect], Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun h => h.moved rfl rfl rfl rfl rfl⟩, id⟩
theorem Follows.deferred (b : BatchSetup) {p : Pending} (le : b.initial.tasks.val.length ≤ p.tasks.val.length) : Follows p (b.deferred p) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id,
    fun _ _ => ⟨_, rfl, by rw [alloc.vec.Vec.len_val]; exact le⟩, id, fun _ => id, fun h => h.moved rfl rfl rfl rfl rfl⟩, id⟩

/-! ### Proposing new resources adds tasks, and never drops one -/

theorem collided {p c ty parent name item diag moving out} (h : Collision p c ty parent name item diag moving out) : Follows p out.2 := by
  obtain ⟨ps, _, h⟩ := h
  cases ps with
  | none => cases h; exact .refl p
  | some ranges => obtain ⟨_, _, _, ⟨ts, e, rfl⟩, rfl⟩ := h; exact .append e nofun rfl

theorem destined {p c m target cs id item out} (h : Destination p c m target cs id item out) : Follows p out.2 := by
  unfold Destination at h
  cases at_ : m.address <;> rw [at_] at h <;> dsimp only at h
  · rcases h with ⟨x, _, _, _, _, _, step⟩ | ⟨_, h⟩
    · rcases step with ⟨_, step⟩ | ⟨_, _, _, _, _, check⟩
      · rcases step with ⟨_, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, check⟩⟩
        · exact .effect ..
        · exact .refl p
        · exact .refl p
        · exact collided check
      · exact collided check
    · cases h; exact .refl p
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases target <;> dsimp only at h
      case Concrete => obtain ⟨_, _, h⟩ := h; exact collided h
      all_goals obtain ⟨_, _, _, _, rfl⟩ := h; exact .refl p
    · cases h; exact .refl p

/-- A method that deletes or updates by name proposes nothing new. -/
theorem undestined {p c m target cs id item out} (h : Destination p c m target cs id item out) (op : Shaped m .Update ∨ Shaped m .Delete) : out = (.Ok (),p) := by
  obtain ⟨addr, at_, no⟩ : ∃ addr, m.address = some addr ∧ ¬ (addr.operation = .Create ∨ addr.operation = .BatchCreate) := by
    rcases op with ⟨addr, at_, e⟩ | ⟨addr, at_, e⟩ <;> exact ⟨addr, at_, by rw [e]; rintro (h | h) <;> cases h⟩
  unfold Destination at h
  rw [at_] at h
  exact h.elim (fun h => (no h.1).elim) (·.2)

theorem settle_follows {p : Pending} {i : Std.Usize} {u : Update Pending} (h : Follows p u.2) : Follows p (Settle i u) := by
  unfold Settle
  split
  · exact h
  · exact h.trans (.mark ..)

theorem destinations {c m n xs p q} (h : Pass (DestinationTurn c m) (fun q => (· = q)) n xs p q) : Follows p q := by
  induction h with
  | endAt e => cases e; exact .refl _
  | stop _ step => rcases step with ⟨_, _, _, bad⟩ | ⟨_, bad⟩ <;> cases bad
  | @more n it s t xs q i _ step _ ih =>
    refine .trans ?_ ih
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

/-! ### The items of a batch -/

/-- What the first look at an item leaves: a failure, or nothing against it. -/
def Open (s : server.Server) (m : descriptor.Method) (a : server.Authority) (it : request.Item) : Prop :=
  ∀ c ∈ it.checks.val, ¬ CheckBlocked s m a true c ∧ c.address ≠ .Unbound ∧ ∀ ps, c.address ≠ .Missing ps

theorem opened {s m region it a domain key} (h : ItemStatus s m region it a domain key none) : Open s m a it := by
  rcases h with ⟨_, _, bad⟩ | ⟨clear, h⟩
  · cases bad
  rcases h with ⟨_, ⟨_, bad⟩ | ⟨_, _, _, bad⟩⟩ | ⟨bound, ⟨_, bad⟩ | ⟨here, _⟩⟩
  · cases bad
  · cases bad
  · cases bad
  · exact fun c mc => ⟨clear c mc, fun e => bound (.inr ⟨c, mc, e⟩), fun ps e => here (.inr ⟨c, mc, ps, e⟩)⟩

/-- Every item gets a slot, unless the first look already refuses the whole batch. -/
theorem first_look {b : BatchSetup} {n xs v q} (h : Pass b.Turn b.Finish n xs v q) (sized : BatchSetup.Sized n v) :
    (∃ w, q = b.deferred (b.frame w)) ∨ ∃ (w : BatchSetup.Slots) (sts : List (Option server.Status)), BatchSetup.Sized (n + xs.length) w ∧ w.2.1.val = v.2.1.val ++ sts ∧
      sts.length = xs.length ∧
      (∀ (k : Nat) it, xs[k]? = some it → sts[k]? = some none → Open b.server b.method b.authority it) ∧ b.Finish w q := by
  induction h with
  | endAt fin => exact .inr ⟨_, [], by simpa using sized, by simp, rfl, by simp, fin⟩
  | stop _ step =>
    obtain ⟨_, _, ⟨_, e⟩ | ⟨_, _, _, _, _, _, _, _, _, e⟩⟩ := step
    · cases e; exact .inl ⟨_, rfl⟩
    · cases e
  | @more n x v t xs q i _ step _ ih =>
    obtain ⟨st, status, ⟨_, e⟩ | ⟨_, sts, es, order, eo, e, _, effects, ee, eq⟩⟩ := step
    · cases e
    cases eq
    have sized' : BatchSetup.Sized (n + 1) (effects, sts, order) := by
      constructor
      · change effects.val.length = _; rw [ee, List.length_append, sized.effects]; rfl
      · change sts.val.length = _; rw [es, List.length_append, sized.status]; rfl
      · change order.val.length = _; rw [eo, List.length_append, sized.order]; rfl
    rcases ih sized' with h | ⟨w, more, sizes, stat, len, all, fin⟩
    · exact .inl h
    · refine .inr ⟨w, st :: more, ?_, ?_, by simp [len], fun k it at_ none_ => ?_, fin⟩
      · rw [List.length_cons]; have e : n + (xs.length + 1) = n + 1 + xs.length := by omega
        rw [e]; exact sizes
      · rw [stat]; change sts.val ++ more = _; rw [es, List.append_assoc]; rfl
      · cases k with
        | zero => cases Option.some.inj at_; cases Option.some.inj none_; exact opened status
        | succ k => exact all k it (by simpa using at_) (by simpa using none_)

/-- What scheduling owes item `i`: a failure, or every check settled. -/
def Owes (s : server.Server) (a : server.Authority) (m : descriptor.Method) (errors : policy.ErrorPolicy) (q : Pending) (i : Nat) (it : request.Item) : Prop :=
  Failed q i ∨ ∃ j : Std.Usize, j.val = i ∧ ∀ c ∈ it.checks.val, Settled s a m it.address it.checks (some j) errors c q

theorem Owes.follows {s a m errors p q i it} (h : Owes s a m errors p i it) (f : Follows p q) (o : OuterFirst p) : Owes s a m errors q i it :=
  h.imp (f.failed i) fun ⟨j, e, all⟩ => ⟨j, e, fun c mc => (all c mc).kept f.grown f.toFirm fun _ => o⟩

theorem items_asked {s a m n xs p} {out : Decisions} (h : Pass (ScheduleItem s a m) (fun q => (· = (true,q))) n xs p out) (o : OuterFirst p)
    (places : p.verdicts.val.length = p.statuses.val.length) (len : n + xs.length ≤ p.statuses.val.length) : Follows p out.2 ∧
    (out.1 = true → ∀ (k : Nat) it, xs[k]? = some it → Owes s a m p.errors out.2 (n + k) it) := by
  have put {p : Pending} {i : Std.Usize} (places : p.verdicts.val.length = p.statuses.val.length) (lt : i.val < p.statuses.val.length) : Placed p (some i) :=
    ⟨fun _ e => by cases e; rw [places]; exact lt, fun _ e => by cases e; exact lt⟩
  induction h with
  | endAt e => cases e; exact ⟨.refl _, fun _ k it at_ => by simp at at_⟩
  | stop at_ step =>
    rw [List.length_cons] at len
    obtain ⟨_, _, ⟨_, ⟨u, r⟩, sch, e⟩ | ⟨_, e⟩⟩ := step
    · cases u with
      | Ok _ => cases e
      | Err d =>
        dsimp only at e
        split at e <;> cases e
        exact ⟨(all_asked sch (put places (by omega)) fun _ => o).1.follows, nofun⟩
    · cases e
  | @more n x p t xs out i at_ step _ ih =>
    rw [List.length_cons] at len
    obtain ⟨status, slot, step⟩ := step
    have here : Follows p t ∧ Owes s a m p.errors t n x := by
      rcases step with ⟨_, ⟨u, r⟩, sch, e⟩ | ⟨no, e⟩
      · obtain ⟨adds, asked⟩ := all_asked sch (put places (by omega)) fun _ => o
        cases u with
        | Ok _ => cases e; exact ⟨adds.follows, .inr ⟨i, at_, asked rfl⟩⟩
        | Err d =>
          dsimp only at e
          split at e <;> cases e
          refine ⟨adds.follows.trans (.mark ..), .inl ⟨d, ?_⟩⟩
          change (r.statuses.set i _).val[n]? = _
          rw [Slice.set_val, at_]; exact List.getElem?_set_self (by rw [adds.follows.slots]; omega)
      · cases e
        refine ⟨.refl _, .inl ?_⟩
        cases status with
        | none => exact (no trivial).elim
        | some st => exact ⟨st, at_ ▸ slot⟩
    obtain ⟨more, rest⟩ := ih (here.1.ordered o) (by rw [here.1.places, here.1.slots]; exact places) (by rw [here.1.slots]; omega)
    refine ⟨here.1.trans more, fun ok k it atk => ?_⟩
    cases k with
    | zero => cases Option.some.inj atk; exact here.2.follows more (here.1.ordered o)
    | succ k =>
      have e : n + (k + 1) = n + 1 + k := by omega
      rw [e, ← here.1.errors]; exact rest ok k it (by simpa using atk)

/-- What the batch passes leave of the plan's items: either the batch is refused, or each item has failed or every one of its checks is settled. -/
def Itemized (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (errors : policy.ErrorPolicy) (q : Pending) : Prop :=
  q.batch_denial ≠ none ∧ OuterFirst q ∧ (Stopped q ∨ plan.items.val ≠ [] ∧ q.statuses.val.length = plan.items.val.length ∧ q.effects.val.length = plan.items.val.length ∧
    ∀ (i : Nat) it, plan.items.val[i]? = some it → Failed q i ∨ Open s m a it ∧ Owes s a m errors q i it)

theorem Itemized.stopped {s a m plan errors} {b : BatchSetup} {v p} (f : Follows (b.frame v) p) : Itemized s a m plan errors (b.deferred p) := by
  have le : b.initial.tasks.len.val ≤ p.tasks.val.length := by rw [alloc.vec.Vec.len_val]; exact f.grown.length
  have outer : p.outer = b.initial.tasks.len := f.outer
  refine ⟨by change p.batch_denial ≠ none; rw [f.batch]; exact nofun, ?_, .inl ⟨_, rfl, le⟩⟩
  change p.outer.val ≤ p.tasks.val.length
  rw [outer]; exact le

/-- Before a batch looks at its items, no requirement belongs to one. -/
theorem Reasoned.bare {p q : Pending} (h : Reasoned p) (bare : p.verdicts.val = []) (tasks : q.tasks = p.tasks) (verdict : q.verdict = p.verdict) : Reasoned q := by
  have same : VerdictOf q none = VerdictOf p none := verdict
  refine ⟨fun yes => ?_, fun t mt n mn => ?_⟩
  · unfold Caused; rw [same]; exact h.1 (verdict ▸ yes)
  · obtain ⟨place, _, excuse⟩ := h.2 t (tasks ▸ mt) n mn
    have none_ : n.item = none := Option.eq_none_iff_forall_ne_some.mpr fun i e => by
      have := place.verdict i e; rw [bare] at this; exact absurd this (Nat.not_lt_zero _)
    refine ⟨by rw [none_]; exact unplaced q, fun ne => (ne none_).elim, fun a b c => ?_⟩
    have := excuse a b c
    unfold Caused at this ⊢
    rw [none_] at this ⊢; rw [same]; exact this

theorem batched {p s a m plan q} (h : Batch p s a m plan q) (effects : p.effects.val = []) (statuses : p.statuses.val = []) (order : p.verdicts.val = []) :
    Same p q ∧ (Reasoned p → Reasoned q) ∧ (NoItems p.tasks → NoItems q.tasks) ∧ (q.invalid = true ∨ Itemized s a m plan p.errors q) := by
  obtain ⟨key, _, denial, _, mode, _, region, _, h⟩ := h
  dsimp only at h
  generalize setup : (⟨p, s, a, m, plan, key, denial, region, mode⟩ : BatchSetup) = b at h
  have framed (v) : Same p (b.frame v) := by subst setup; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id⟩
  have reasoned (v) (old : Reasoned p) : Reasoned (b.frame v) := by subst setup; exact old.bare order rfl rfl
  have same (v) : (b.frame v).tasks = p.tasks := by subst setup; rfl
  have through {v r} (f : Follows (b.frame v) r) : Same p r ∧ (Reasoned p → Reasoned r) ∧ (NoItems p.tasks → NoItems r.tasks) :=
    ⟨(framed v).trans f.toSame, fun h => f.sound (reasoned v h), fun old => f.plain (same v ▸ old)⟩
  have with_ {r} {P : Prop} (h : Same p r ∧ (Reasoned p → Reasoned r) ∧ (NoItems p.tasks → NoItems r.tasks)) (rest : P) :
      Same p r ∧ (Reasoned p → Reasoned r) ∧ (NoItems p.tasks → NoItems r.tasks) ∧ P := ⟨h.1, h.2.1, h.2.2, rest⟩
  rcases h with ⟨_, h⟩ | ⟨some_, h⟩
  · have deferred : Follows (b.frame b.start) (b.deferred (b.frame b.start)) := .deferred b (Nat.le_refl _)
    unfold EmptyBatch at h
    cases at_ : b.plan.blank <;> rw [at_] at h <;> dsimp only at h
    · rw [h]; exact with_ (through deferred) (.inr (.stopped (.refl _)))
    · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
      · exact with_ (through (v := b.start) (r := {b.frame b.start with invalid := true}) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id⟩,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun _ => id, fun _ => id, id, fun _ => id, fun h => h.moved rfl rfl rfl rfl rfl⟩, id⟩) (.inl rfl)
      · exact with_ (through deferred) (.inr (.stopped (.refl _)))
  · have plan_ : b.plan = plan := by subst setup; rfl
    unfold BatchSetup.NonemptyBatch at h
    rw [plan_] at h
    have fresh : b.start.1.val = [] ∧ b.start.2.1.val = [] ∧ b.start.2.2.val = [] := by subst setup; exact ⟨effects, statuses, order⟩
    rcases first_look h ⟨by simp [fresh.1], by simp [fresh.2.1], by simp [fresh.2.2]⟩ with ⟨w, rfl⟩ | ⟨w, sts, sized, stat, len, opens, result, sch, fin⟩
    · exact with_ (through (.deferred b (Nat.le_refl _))) (.inr (.stopped (.refl _)))
    · rw [fresh.2.1, List.nil_append] at stat
      rw [Nat.zero_add] at sized
      unfold ScheduleItems at sch
      have first : OuterFirst (b.frame w) := by
        change b.initial.tasks.len.val ≤ _
        rw [alloc.vec.Vec.len_val]; exact Nat.le_refl _
      obtain ⟨follows, asked⟩ := items_asked sch first (sized.order.trans sized.status.symm) (by rw [Nat.zero_add, plan_]; exact Nat.le_of_eq sized.status.symm)
      unfold BatchSetup.AfterScheduling at fin
      split at fin
      · rename_i ok
        obtain ⟨r, place, last⟩ := fin
        have onward : Follows result.2 q := by
          refine .trans (q := r) ?_ ?_
          · rcases place with ⟨_, place⟩ | ⟨_, rfl⟩
            · exact destinations place
            · exact .refl _
          · rcases last with ⟨_, ts, e, rfl⟩ | ⟨_, rfl⟩
            · exact .append e nofun rfl
            · exact .refl _
        have all := follows.trans onward
        refine with_ (through all) (.inr ⟨by rw [all.batch]; exact nofun, all.ordered first, .inr ⟨some_, ?_, ?_, fun k it at_ => ?_⟩⟩)
        · rw [all.slots]; exact sized.status
        · rw [all.proposals]; exact sized.effects
        · have lt := (List.getElem?_eq_some_iff.mp at_).1
          rw [← len] at lt
          cases st : sts[k]? with
          | none => rw [List.getElem?_eq_none_iff] at st; omega
          | some st' =>
            cases st' with
            | some e => exact .inl (all.failed k ⟨e, by change w.2.1.val[k]? = _; rw [stat]; exact st⟩)
            | none =>
              refine .inr ⟨?_, ?_⟩
              · have := opens k it at_ st; subst setup; exact this
              · have := asked ok k it (by rw [plan_]; exact at_)
                rw [Nat.zero_add] at this
                have := this.follows onward (follows.ordered first)
                subst setup; exact this
      · subst fin
        have all := follows.trans (.deferred b (by exact follows.grown.length))
        exact with_ (through all) (.inr (.stopped follows))

/-! ### A call about one resource -/

/-- A listing comes last. Everything before it is asked for by the checks, and it starts with the parent the call names, if it names one. -/
def Lists (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) (p : Pending) : Prop :=
  NoItems p.tasks ∨ ∃ filter ranges first ts diag, m.item_filter = some filter ∧ Resources filter.resource_type cat.resources.val (some ranges) ∧
    plan.operation.val[0]? = some first ∧ p.tasks.val = ts ++ [TaskFor (.FilterItems filter.key ranges) diag] ∧
    (∀ t ∈ ts, Ordinary m plan.operation t) ∧ p.parents = ConcreteParents first

theorem singled {p cat m plan out} (h : Singular p cat m plan out) (asks : ∀ t ∈ p.tasks.val, Ordinary m plan.operation t) :
    Same p out.2 ∧ (Reasoned p → Reasoned out.2) ∧ (Shaped m .Update ∨ Shaped m .Delete → NoDestination out.2.tasks) ∧ Lists cat m plan out.2 := by
  have sole (e) : Same p (Sole p e) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id⟩
  have sound (e) (h : Reasoned p) : Reasoned (Sole p e) := h.moved rfl rfl rfl rfl rfl
  have still : NoDestination p.tasks := fun t mt => (asks t mt).keeps.1
  have plain : NoItems p.tasks := fun t mt => (asks t mt).keeps.2
  obtain ⟨first, first_, lead, _, diag, _, h⟩ := h
  unfold AtTarget at h
  cases listing : m.item_filter with
  | some filter =>
    rw [listing] at h
    obtain ⟨key, known, h⟩ := h
    cases key with
    | none => cases h; exact ⟨.refl _, id, fun _ => still, .inl plain⟩
    | some k =>
      obtain ⟨ts, e, rfl⟩ := h
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .append e, id⟩, fun h => ((Firm.pushed e fun _ m => (List.not_mem_nil m).elim).sound h).moved rfl rfl rfl rfl rfl, fun _ x mx => ?_, .inr ⟨filter, k, first, _, diag, listing, known, first_, e, asks, rfl⟩⟩
      exact (appended (P := fun t => ∀ a b c d, t.work ≠ .Destination a b c d) e nofun x mx).elim (still x) id
  | none =>
    rw [listing] at h
    dsimp only at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases h; exact ⟨sole _, sound _, fun _ => still, .inl plain⟩
    generalize plan.target.getD lead.address = target at h
    cases target <;> dsimp only at h
    case Concrete n =>
      rcases h with ⟨_, h⟩ | ⟨_, state, member, h⟩
      · cases h; exact ⟨sole _, sound _, fun _ => still, .inl plain⟩
      have next : Adds m plan.operation (Sole p (Proposed n p.kind)) state := by
        rcases member with ⟨_, h⟩ | ⟨_, i, place⟩
        · rw [h]; exact .refl _
        · exact placed place
      exact ⟨((sole _).trans next.follows.toSame).trans (destined h).toSame, fun h' => (destined h).sound (next.firm.sound (sound _ h')), fun op => by rw [undestined h op]; exact next.no_destination still,
        .inl ((destined h).plain (next.no_items plain))⟩
    case Wildcard => rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h <;> exact ⟨sole _, sound _, fun _ => still, .inl plain⟩
    all_goals cases h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id⟩, fun h => h.moved rfl rfl rfl rfl rfl, fun _ => still, .inl plain⟩

/-! ### The launched call -/

/-- A call about to be released or to wait for evidence, with everything its plan still has to pass. -/
structure Arranged (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (p : Pending) : Prop where
  launched : Launched s a m plan p
  clear : ∀ c ∈ plan.operation.val, ¬ CheckBlocked s m a false c
  operation : ∀ c ∈ plan.operation.val, Settled s a m plan.target plan.operation none s.errors c p
  items : ¬ IsBatch m plan ∨ p.missing = true ∨ p.invalid = true ∨ Itemized s a m plan s.errors p
  missing : HasMissing plan.operation.val → p.missing = true ∨ p.allow_missing = true ∧ p.kind = .Delete ∧ Harmless p
  selected : p.selected.val = []
  lists : Lists s.store.catalog m plan p

theorem launch {s : server.Server} {a : server.Authority} {p step} (h : Launch s a p (.Ok step)) :
    ∃ rules predicates, (p.tasks.val = [] ∨ rules = a.rules) ∧ Advances {p with rules, predicates} (.Ok step) := by
  rcases h with ⟨none_, h⟩ | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
  · exact ⟨_, _, .inl none_, h⟩
  · cases h
  · exact ⟨_, _, .inr rfl, h⟩

theorem arranged {s a m plan step} (h : Prepare s a m plan (.Ok step)) : ∃ p, Arranged s a m plan p ∧ Advances p (.Ok step) := by
  obtain ⟨k, kind, invalid, _, allow, allowed, ⟨_, _, _, _, _, bad⟩ | ⟨_, refusal, screen, h⟩⟩ := h
  · cases bad
  cases refusal with
  | some e => cases h
  | none =>
    dsimp only at h
    obtain ⟨⟨u, p⟩, sch, h⟩ := h
    cases u with
    | Err e => cases h
    | Ok _ =>
      dsimp only at h
      obtain ⟨adds, settled⟩ := all_asked sch (unplaced _) nofun
      have settled := settled rfl
      have base := adds.follows
      have reasoned : Reasoned p := base.sound ⟨nofun, fun _ mt => (List.not_mem_nil mt).elim⟩
      have asks : ∀ t ∈ p.tasks.val, Ordinary m plan.operation t := fun t mt => (adds.fresh t mt).resolve_left List.not_mem_nil
      have nothing : NoDestination p.tasks := fun t mt => (asks t mt).keeps.1
      have plain : NoItems p.tasks := fun t mt => (asks t mt).keeps.2
      have empty : p.effects.val = [] ∧ p.statuses.val = [] ∧ p.verdicts.val = [] := by
        refine ⟨?_, ?_, ?_⟩ <;> apply List.eq_nil_of_length_eq_zero
        · rw [base.proposals]; rfl
        · rw [base.slots]; rfl
        · rw [base.places]; rfl
      -- Whatever happens next keeps the tasks of the outer checks.
      have go {q : Pending} (same : Same p q) (sound : Reasoned p → Reasoned q) (quiet : allow = true → k = .Delete → NoDestination q.tasks)
          (items : ¬ IsBatch m plan ∨ q.missing = true ∨ q.invalid = true ∨ Itemized s a m plan s.errors q)
          (missing : HasMissing plan.operation.val → q.missing = true ∨ q.allow_missing = true ∧ q.kind = .Delete ∧ Harmless q) (lists : Lists s.store.catalog m plan q)
          (h : Launch s a {q with plan := some plan} (.Ok step)) : ∃ p, Arranged s a m plan p ∧ Advances p (.Ok step) := by
        obtain ⟨rules, predicates, ruled, adv⟩ := launch h
        have allow_ : q.allow_missing = allow := same.allow.trans base.allow
        have kind_ : q.kind = k := same.kind.trans base.kind
        refine ⟨{q with rules, predicates, plan := some plan}, ⟨⟨?_, ruled, same.errors.trans base.errors, same.subject.trans base.subject, same.revision.trans base.revision, kind_ ▸ kind,
          fun yes => allowed.mp (allow_ ▸ yes), fun yes delete => quiet (allow_ ▸ yes) (kind_ ▸ delete), (sound reasoned).moved rfl rfl rfl rfl rfl⟩, screen,
          fun c mc => ?_, items, missing, ?_, lists⟩, adv⟩
        · change q.cursor.val = 0; rw [same.start, base.start]; rfl
        · exact (settled c mc).imp_right fun h => h.imp (·.kept same.grown) (·.imp_left same.verdict)
        · change q.selected.val = []; rw [same.selected, base.selected]; rfl
      have sole (e gone) : Same p {Sole p e with missing := gone} ∧ (Reasoned p → Reasoned {Sole p e with missing := gone}) :=
        ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _, id⟩, fun h => h.moved rfl rfl rfl rfl rfl⟩
      obtain ⟨⟨u, q⟩, aim, h⟩ := h
      rcases aim with ⟨_, r, missed, e⟩ | ⟨_, ⟨_, e⟩ | ⟨here, ⟨_, r, batch, e⟩ | ⟨single, one⟩⟩⟩
      · cases e
        rcases missed with ⟨⟨allows, delete⟩, rfl⟩ | ⟨_, rfl⟩
        · refine go (sole .NoChange false).1 (sole .NoChange false).2 (fun _ _ => nothing) (.inl (allowed.mp (base.allow.symm.trans allows)).1)
            (fun _ => .inr ⟨allows, delete, ?_⟩) (.inl plain) h
          intro e me; exact .inl (List.mem_singleton.mp me)
        · exact go (sole .NoChange true).1 (sole .NoChange true).2 (fun _ _ => nothing) (.inr (.inl rfl)) (fun _ => .inl rfl) (.inl plain) h
      · cases e
        exact go (sole .NoChange true).1 (sole .NoChange true).2 (fun _ _ => nothing) (.inr (.inl rfl)) (fun _ => .inl rfl) (.inl plain) h
      · cases e
        obtain ⟨same, sound, more, items⟩ := batched batch empty.1 empty.2.1 empty.2.2
        rw [base.errors] at items
        exact go same sound (fun yes _ => ((allowed.mp yes).1 ‹_›).elim) (.inr (.inr items)) (fun gone => (here gone).elim) (.inl (more plain)) h
      · cases u with
        | Err e => cases h
        | Ok _ =>
          obtain ⟨same, sound, quiet, lists⟩ := singled one asks
          exact go same sound (fun yes delete => quiet (by
            have ⟨_, idem⟩ := allowed.mp yes
            split at idem
            · -- A custom upsert's own action is an update.
              rename_i custom
              obtain ⟨x, lead, update, _⟩ := idem
              unfold Enforcement.Kind at kind
              rw [custom, delete] at kind
              rcases kind with ⟨_, bad⟩ | ⟨_, ⟨_, bad⟩ | ⟨_, c, lead', bad⟩⟩
              · cases bad
              · cases bad
              · obtain ⟨_, a⟩ := lead; obtain ⟨_, b⟩ := lead'
                rw [← (a.unique b).2, update] at bad; cases bad
            · exact idem.2)) (.inl single) (fun gone => (here gone).elim) lists h

/-! ## The law -/

/-- Evidence left over at the release was not looked at. -/
theorem history_used {p E reply rest} (h : Histories p E reply rest) : ∃ used, E = used ++ rest ∧ Histories p used reply [] := by
  induction h with
  | waiting => exact ⟨[], rfl, .waiting⟩
  | @released _ e _ _ h => exact ⟨[e], rfl, .released h⟩
  | @refused _ e _ _ h => exact ⟨[e], rfl, .refused h⟩
  | @advanced _ e _ _ _ _ h _ ih => obtain ⟨used, eq, more⟩ := ih; exact ⟨e :: used, by rw [eq]; rfl, .advanced h more⟩

/-- From the launch to the release, with the evidence in between. -/
theorem carried {p step E ready} (h : Advances p (.Ok step)) (reasoned : Reasoned p) (zero : p.cursor.val = 0) (used : Consume Resumes E (.Ok step) (.Ok (.Ready ready)) []) :
    ∃ f, Later p f ∧ Final f ready ∧ ∀ (j : Nat) t, p.tasks.val[j]? = some t → Visited p f E t := by
  cases step with
  | Ready r =>
    obtain ⟨e, _⟩ := used
    cases e
    obtain ⟨f, later, final, all⟩ := advanced h E
    exact ⟨f, later, final, fun j t at_ => all j t (by omega) at_⟩
  | Pending next =>
    obtain ⟨i, cursor, _, _, rfl⟩ := h
    obtain ⟨f, later, final, all⟩ := through used (reasoned.moved rfl rfl rfl rfl rfl) rfl
    refine ⟨f, (Later.cursor p i).trans later, final, fun j t at_ => ?_⟩
    by_cases lt : j < i.val
    · exact .inl ⟨p, .refl p, (Later.cursor p i).trans later, cursor.skipped j (by omega) lt t at_⟩
    · exact (all j t (Nat.le_of_not_lt lt) at_).after (.cursor p i) fun _ m => m

/-- **What scheduling and screening leave of a check**: it is granted by the rules, asked of the host, refused, or about something that is missing
    where the caller may know that. -/
theorem settled {s m a target cs outer item c q E} (h : Settled s a m target cs item s.errors c q) (clear : ¬ CheckBlocked s m a outer c)
    (bound : c.hidden = none → c.address ≠ .Unbound) : Granted s a m E c ∨ (Asked s a m target cs item c q.tasks) ∨ Turned q item ∨
      ∃ ps, c.address = .Missing ps ∧ DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key ps := by
  have permits : Selectors.Permits a.credential c.permission := Classical.byContradiction fun no => clear (.inl no)
  rcases h with allowed | asked | turned | ⟨seen, refused, zero⟩
  · refine .inl ⟨permits, ?_⟩
    unfold MethodPreview PreviewAt at allowed
    cases addr : c.address <;> rw [addr] at allowed <;> dsimp only at allowed ⊢
    case Concrete n => exact .inl allowed
    case Wildcard q => exact .inl allowed.2.2
    all_goals cases allowed
  · exact .inr (.inl asked)
  · exact .inr (.inr (.inl turned))
  have open_ : ¬ AddressBlocked s m a outer c := fun h => clear (.inr h)
  unfold AddressBlocked at open_
  rw [Absent.plain seen] at open_
  unfold MethodPreview at refused
  cases addr : c.address <;> rw [addr] at open_ refused <;> dsimp only at open_
  case Unbound => exact (bound seen addr).elim
  case Missing ps => exact .inr (.inr (.inr ⟨ps, rfl, zero ps addr⟩))
  case Unknown => exact (open_ trivial).elim
  case Concrete n => exact (open_ (.inl refused)).elim
  case Wildcard q => exact (open_ (.inr (.inr refused))).elim

theorem quiet_release {dry statuses i xs es fs} (h : ReleasedSlots dry statuses i xs es fs) (all : ∀ e ∈ xs, Quiet e) : ∀ e ∈ es, Quiet e := by
  induction h with
  | nil => exact all
  | @permitted _ _ _ _ e _ _ ih =>
    intro x mx
    rcases List.mem_cons.mp mx with rfl | mx
    · cases dry
      · exact all e List.mem_cons_self
      · exact .inl rfl
    · exact ih (fun y my => all y (List.mem_cons_of_mem _ my)) x mx
  | failed _ _ _ ih => exact ih fun y my => all y (List.mem_cons_of_mem _ my)

/-- **§4.3. No call is released without its permissions.** Take any plan, any evidence the host supplies, and the release it leads to.
    Each check of the call itself was granted, on the rules alone or on evidence the host gave before the release. Only a delete that may find
    nothing goes through without: its resource is not there, the caller may know that, and nothing is changed. In a batch, each request that is not
    reported as failed had all its own checks granted; a batch without a request is not released. -/
theorem released {s : server.Server} {a : server.Authority} {m plan reply E ready rest} (prep : Prepare s a m plan reply)
    (consumed : Consume Resumes E reply (.Ok (.Ready ready)) rest) : ∃ used, E = used ++ rest ∧
    (IsBatch m plan → plan.items.val ≠ []) ∧
    (∀ c ∈ plan.operation.val, Granted s a m used c ∨ Gone s a m plan used ready c) ∧
    ∀ (i : Std.Usize) it, plan.items.val[i.val]? = some it → (∀ st, (i, st) ∉ ready.failed.val) → ∀ c ∈ it.checks.val, Granted s a m used c := by
  obtain ⟨step, rfl⟩ : ∃ step, reply = .Ok step := by
    cases reply with
    | Ok step => exact ⟨step, rfl⟩
    | Err e => cases consumed.1
  obtain ⟨used, split, consumed⟩ : ∃ used, E = used ++ rest ∧ Consume Resumes used (.Ok step) (.Ok (.Ready ready)) [] := by
    cases step with
    | Ready r => exact ⟨[], consumed.2.symm, consumed.1, rfl⟩
    | Pending p => exact history_used consumed
  obtain ⟨p, arr, adv⟩ := arranged prep
  have l := arr.launched
  obtain ⟨f, later, fin, visited⟩ := carried adv l.reasoned l.start consumed
  have quiet (h : Harmless f) : ∀ e ∈ ready.effects.val, Quiet e := quiet_release fin.gives.2.2.2 h
  have batched (is : IsBatch m plan) : plan.items.val ≠ [] ∧ (p.batch_denial ≠ none ∧ OuterFirst p) ∧ p.effects.val.length = plan.items.val.length ∧
      ∀ (i : Nat) it, plan.items.val[i]? = some it → Failed p i ∨ Open s m a it ∧ Owes s a m s.errors p i it := by
    rcases arr.items with no | bad | bad | ⟨denial, outer, stopped | ⟨some_, _, all⟩⟩
    · exact (no is).elim
    · exact (fin.present (later.missing bad)).elim
    · exact (fin.valid (later.invalid.trans bad)).elim
    · exact (fin.going (by rw [later.batch]; exact denial) (later.stopped outer stopped)).elim
    · exact ⟨some_, ⟨denial, outer⟩, all⟩
  refine ⟨used, split, fun is => (batched is).1, fun c mc => ?_, fun i it at_ fine c mc => ?_⟩
  · have clear := arr.clear c mc
    have permits : Selectors.Permits a.credential c.permission := Classical.byContradiction fun no => clear (.inl no)
    rcases settled (E := used) (arr.operation c mc) clear fun seen bound => clear (.inr (by unfold AddressBlocked; rw [Absent.plain seen, bound])) with
      yes | asked | turned | ⟨ps, addr, zero⟩
    · exact .inl yes
    · obtain ⟨j, t, at_, asks⟩ := asked
      rcases answered l (List.mem_of_getElem? at_) asks (visited j t at_) fin (fun h => (h rfl).elim) permits with
        yes | ⟨_, bad, _⟩ | ⟨_, idem, kind, still, ⟨n, addr, own, tells, row, mr, path, rev, absent⟩ | ⟨q, addr, res, own, tells, rows, mr, none_⟩⟩
      · exact .inl yes
      · cases bad
      all_goals refine .inr ⟨idem, kind, quiet still, permits, ?_⟩; rw [addr]
      · exact ⟨own, tells, row, mr, path, rev, absent⟩
      · exact ⟨res, own, tells, rows, mr, none_⟩
    · exact (fin.granted (later.turned nofun turned)).elim
    · rcases arr.missing ⟨c, mc, ps, addr⟩ with bad | ⟨allow, delete, still⟩
      · exact (fin.present (later.missing bad)).elim
      · refine .inr ⟨l.allow allow, delete ▸ l.kind, quiet (later.harmless (l.quiet allow delete) still), permits, ?_⟩
        rw [addr]; exact zero
  · obtain ⟨_, batch, proposals, all⟩ := batched (.inl (List.ne_nil_of_mem (List.mem_of_getElem? at_)))
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have never (h : Failed f i.val) : False := by
      obtain ⟨st, hs⟩ := h
      exact fine st ((failures_exact fin.gives i st).mpr ⟨by rw [later.proposals, proposals]; exact lt, by rw [hs]; rfl⟩)
    have lives {x} (e : some i = some x) (h : Failed f x.val) : False := by cases e; exact never h
    rcases all i.val it at_ with bad | ⟨opens, owes⟩
    · exact (never (later.failed _ bad)).elim
    obtain ⟨clear, bound, here⟩ := opens c mc
    have permits : Selectors.Permits a.credential c.permission := Classical.byContradiction fun no => clear (.inl no)
    rcases owes with bad | ⟨j, same, checks⟩
    · exact (never (later.failed _ bad)).elim
    cases UScalar.val_inj same
    rcases settled (E := used) (checks c mc) clear fun _ => bound with yes | asked | turned | ⟨ps, addr, _⟩
    · exact yes
    · obtain ⟨k, t, at', asks⟩ := asked
      rcases answered l (List.mem_of_getElem? at') asks (visited k t at') fin (fun _ => batch) permits with yes | ⟨_, e, bad⟩ | ⟨bad, _⟩
      · exact yes
      · exact (lives e bad).elim
      · cases bad
    · obtain ⟨_, e, bad⟩ := fin.held (fun _ => by rw [later.batch]; exact batch.1) (later.turned (fun _ => batch.2) turned)
      exact (lives e bad).elim
    · exact (here ps addr).elim

#print axioms released
end AuthzProof.Released
