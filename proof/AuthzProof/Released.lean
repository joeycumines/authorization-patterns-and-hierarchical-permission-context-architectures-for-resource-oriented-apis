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
open Enforcement Gives SchemaRules Grants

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

/-- The one thing released without its permission: deleting, when missing resources are allowed, what is not there. The caller may
    learn that it is missing, and the call changes nothing. -/
def Gone (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (E : List Evidence) (ready : Ready)
    (c : request.Check) : Prop :=
  Idempotent m plan ∧ Kind m plan.operation .Delete ∧ (∀ e ∈ ready.effects.val, Quiet e) ∧ Selectors.Permits a.credential c.permission ∧
    match c.address with
    | .Concrete n => Enforcement.Addressed m c plan.operation ∧ ReportsMissing s a.rules.val c n ∧
        ∃ row, .Row row ∈ E ∧ row.name.path = n.path ∧ row.revision = a.revision ∧ AbsentRow row = true
    | .Missing ps => DisclosesZero s.store.catalog a.rules.val (Boundaries s) s.errors c.permission.key ps
    | _ => False

/-! ## What a released call was told -/

theorem Final.at_end {f ready} (h : Final f ready) : ¬ AwaitingPolicy f := fun ⟨_, at_, _⟩ =>
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 h.over)

theorem Final.going {f ready} (h : Final f ready) (batch : f.batch_denial ≠ none) : ¬ Stopped f := fun ⟨o, stop, le⟩ => by
  cases d : f.batch_denial with
  | none => exact batch d
  | some s =>
    have refused : AtomicRefusal f s := ⟨o, stop, Nat.le_trans le h.over, d⟩
    rcases h.passed with ⟨_, _, _, bad⟩ | ⟨no, _⟩
    · cases bad
    · exact no ⟨s, refused⟩

theorem Final.valid {f ready} (h : Final f ready) : f.invalid ≠ true := fun bad => by
  rcases h.passed with ⟨_, _, _, e⟩ | ⟨_, ⟨wait, _⟩ | ⟨_, ⟨_, e⟩ | ⟨_, ⟨_, _, _, e⟩ | ⟨_, ⟨_, e⟩ | ⟨no, _⟩⟩⟩⟩⟩
  · cases e
  · exact h.at_end wait
  · cases e
  · cases e
  · cases e
  · exact no bad

theorem Final.present {f ready} (h : Final f ready) : f.missing ≠ true := fun gone => by
  rcases h.passed with ⟨_, _, _, bad⟩ | ⟨_, ⟨wait, _⟩ | ⟨_, ⟨_, bad⟩ | ⟨no, _⟩⟩⟩
  · cases bad
  · exact h.at_end wait
  · cases bad
  · exact no gone

/-- What a batch keeps straight while its items are looked at. -/
structure Batched (p : Pending) : Prop where
  denial : p.batch_denial ≠ none
  outer : OuterFirst p
  clean : Clean p

theorem Batched.later {p q} (h : Batched p) (l : Later p q) : Batched q := ⟨by rw [l.batch]; exact h.denial, l.ordered h.outer, l.clean h.clean⟩

/-- A request whose check was refused has failed, if the call is released at all. -/
theorem refused_need {r r' f n s hidden ready} (h : DenyingNeed r n s hidden (.Ok (),r')) (l : Later r' f) (fin : Final f ready) (b : n.item ≠ none → Batched r)
    (small : n.order.val < core.num.Usize.MAX.val) (slot : InSlot r.statuses.val.length n.item) : ∃ i, n.item = some i ∧ Failed f i.val := by
  have now := denied h
  unfold DenyingNeed at h
  cases item : n.item <;> rw [item] at h <;> dsimp only at h
  case none => cases h
  case some i =>
    have batched := b (by rw [item]; nofun)
    refine ⟨i, rfl, ?_⟩
    have lt := slot i item
    rcases h with ⟨_, ⟨_, e⟩ | ⟨no, e⟩⟩ | ⟨_, e⟩ <;> cases e
    · refine l.failed _ ⟨s, ?_⟩
      change (r.statuses.set i (some s)).val[i.val]? = _
      rw [Slice.set_val]; exact List.getElem?_set_self lt
    · refine l.failed _ ?_
      cases at_ : r.statuses.val[i.val]? with
      | none => rw [List.getElem?_eq_none_iff] at at_; omega
      | some st =>
        cases st with
        | some st => exact ⟨st, at_⟩
        | none => exact (no (.inr ⟨_, batched.clean _ at_, small⟩)).elim
    · exact (fin.going (batched.later (now.trans l)).denial (l.stopped batched.outer ⟨r.outer, rfl, batched.outer⟩)).elim

/-- What the launched call shares with the plan it was made from. -/
structure Launched (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (p : Pending) : Prop where
  start : p.cursor.val = 0
  rules : p.tasks.val = [] ∨ p.rules = a.rules
  errors : p.errors = s.errors
  subject : p.subject = a.subject
  revision : p.revision = a.revision
  kind : Kind m plan.operation p.kind
  allow : p.allow_missing = true → Idempotent m plan
  quiet : p.allow_missing = true → NoDestination p.tasks

theorem shown_row {s a m plan p q} (l : Launched s a m plan p) (some_ : p.tasks.val ≠ []) (later : Later p q) {key row} (rev : row.revision = q.revision)
    (h : Passes q key row) : Shown s a key row := by
  obtain ⟨facts, member, ok⟩ := h
  have rules : q.rules = a.rules := later.rules.trans (l.rules.resolve_left some_)
  refine ⟨rev.trans (later.revision.trans l.revision), facts, member, ?_⟩
  unfold Authorizes at ok
  rw [rules, later.errors.trans l.errors, later.subject.trans l.subject, later.revision.trans l.revision] at ok
  exact ok.elim (fun e => e.implies_allow ..) fun h => h.2.2

/-- **A question that was asked was answered**, and the answer let the call go on. -/
theorem answered {s a m plan p f E ready cs item c t} (l : Launched s a m plan p) (mem : t ∈ p.tasks.val) (asks : Asks s a m cs item c t)
    (v : Visited p f E t) (fin : Final f ready) (batch : item ≠ none → Batched p) (slot : InSlot p.statuses.val.length item)
    (permits : Selectors.Permits a.credential c.permission) (search : ∀ q, c.address = .Wildcard q → ResourceTarget c.target ∨ SearchCheck m c) :
    Granted s a m E c ∨ (∃ i, item = some i ∧ Failed f i.val) ∨
      item = none ∧ Idempotent m plan ∧ Kind m plan.operation .Delete ∧ Harmless f ∧ ∃ n, c.address = .Concrete n ∧ Enforcement.Addressed m c cs ∧
        ReportsMissing s a.rules.val c n ∧ ∃ row, .Row row ∈ E ∧ row.name.path = n.path ∧ row.revision = a.revision ∧ AbsentRow row = true := by
  have some_ : p.tasks.val ≠ [] := List.ne_nil_of_mem mem
  unfold Asks at asks
  cases addr : c.address <;> rw [addr] at asks <;> dsimp only at asks
  case Concrete n =>
    obtain ⟨⟨d, work, path⟩, need, mn, key, on, small, discloses, addressed⟩ := asks
    rcases v with ⟨q, before, after, skip⟩ | ⟨e, me, q, q', before, after, h⟩
    · unfold Skippable at skip
      rw [work] at skip
      obtain ⟨i, _, it, ⟨st, _, _, _, at_, _⟩, _⟩ := skip.2 need mn
      refine .inr (.inl ⟨i, on.symm.trans it, after.failed _ ⟨st, ?_⟩⟩)
      exact Option.join_eq_some_iff.mp at_
    · unfold AppliesFor at h
      cases e <;> simp only [work] at h
      case Row row =>
        rcases h with ⟨⟨same, rev⟩, h⟩ | ⟨_, h⟩
        · rcases h with ⟨empty, _⟩ | ⟨_, h⟩
          · rw [empty] at mn; cases mn
          obtain ⟨_, all⟩ := needs_seen h
          obtain ⟨r, r', to, from_, observed⟩ := all need mn
          have way := before.trans to
          have end_ := from_.trans after
          have named : row.name.path = n.path := same.trans path
          have rev' : row.revision = r.revision := rev.trans to.revision.symm
          have refuse {st hidden} (h : DenyingNeed r need st hidden (.Ok (),r')) : ∃ i, item = some i ∧ Failed f i.val := by
            obtain ⟨i, it, bad⟩ := refused_need h end_ fin (fun ne => (batch (by rw [← on]; exact ne)).later way) small (by rw [way.slots, on]; exact slot)
            exact ⟨i, on.symm.trans it, bad⟩
          rcases observed with ⟨passes, _⟩ | ⟨_, _, _, ⟨_, _, _, h⟩ | ⟨_, ⟨⟨gone, tell, _⟩, h⟩ | ⟨_, h⟩⟩⟩
          · refine .inl ⟨permits, ?_⟩
            rw [addr]
            exact .inr ⟨row, me, named, by rw [← key]; exact shown_row l some_ way rev' passes⟩
          · exact .inr (.inl (refuse h))
          · have now := exposed h
            unfold ExposesAbsence at h
            cases it : need.item <;> rw [it] at h <;> dsimp only at h
            · rcases h with ⟨⟨delete, allow, first, one⟩, e⟩ | ⟨_, e⟩ <;> cases e
              · refine .inr (.inr ⟨on.symm.trans it, l.allow (way.allow ▸ allow), ?_, ?_, n, rfl, addressed first, discloses tell, row, me, named,
                  rev'.trans (way.revision.trans l.revision), gone⟩)
                · rw [← delete, way.kind]; exact l.kind
                · refine end_.harmless ?_ ?_
                  · change NoDestination r.tasks; rw [way.tasks]; exact l.quiet (way.allow ▸ allow)
                  · intro e me
                    change e ∈ (r.effects.set FirstSlot _).val at me
                    rw [Slice.set_val] at me
                    obtain ⟨x, only⟩ := List.length_eq_one_iff.mp one
                    rw [only] at me
                    exact .inl (List.mem_singleton.mp me)
              · exact (fin.present (end_.missing rfl)).elim
            · rename_i i
              refine .inr (.inl ⟨i, on.symm.trans it, end_.failed _ ?_⟩)
              rcases h with ⟨⟨st, _, _, _, at_, _⟩, e⟩ | ⟨_, e⟩ <;> cases e
              · exact ⟨st, Option.join_eq_some_iff.mp at_⟩
              · refine ⟨Handler.absent r.domain, ?_⟩
                change (r.statuses.set i _).val[i.val]? = _
                rw [Slice.set_val]; exact List.getElem?_set_self (by rw [way.slots]; exact slot i (on.symm.trans it))
          · exact .inr (.inl (refuse h))
        · cases h
      all_goals cases h
  case Wildcard pat =>
    refine .inl ⟨permits, ?_⟩
    rw [addr]
    obtain ⟨none_, which⟩ := asks
    rcases v with ⟨q, _, _, skip⟩ | ⟨e, me, q, q', before, after, h⟩
    · unfold Skippable at skip
      rcases which with ⟨_, work⟩ | ⟨_, work⟩ <;> rw [work] at skip <;> exact (skip.1 none_).elim
    unfold AppliesFor at h
    rcases which with ⟨res, work⟩ | ⟨other, work⟩ <;> cases e <;> simp only [work] at h
    case inl.Matches rev rows =>
      rcases h with ⟨same, h⟩ | ⟨_, h⟩
      · have rev' : rev = a.revision := same.trans (before.revision.trans l.revision)
        generalize all : rows.val = xs at h
        rcases xs with _ | ⟨row, _ | ⟨second, more⟩⟩ <;> unfold ResolvesMatches at h
        · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          exact (fin.present (after.missing rfl)).elim
        · rcases h with ⟨⟨here, binds⟩, ⟨passes, _⟩ | ⟨_, h⟩⟩ | ⟨_, h⟩
          · exact .inr (.inl ⟨res, rows, row, rev' ▸ me, all, binds, shown_row l some_ before here passes⟩)
          · cases h
          · cases h
        · obtain ⟨_, _, h⟩ := h; cases h
      · cases h
    case inr.Parents rev rows =>
      rcases h with ⟨same, h⟩ | ⟨_, h⟩
      · exact .inr (.inr ⟨(search pat addr).resolve_left other, rows, same.trans (before.revision.trans l.revision) ▸ me⟩)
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

/-- Nor has a request that failed been taken back. -/
structure Follows (p q : Pending) : Prop extends Same p q where
  batch : q.batch_denial = p.batch_denial
  outer : q.outer = p.outer
  proposals : q.effects.val.length = p.effects.val.length
  slots : q.statuses.val.length = p.statuses.val.length
  failed : ∀ i, Failed p i → Failed q i
  clean : Clean p → Clean q
  plain : NoItems p.tasks → NoItems q.tasks

theorem Same.refl (p : Pending) : Same p p := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _⟩
theorem Same.trans {p q r : Pending} (a : Same p q) (b : Same q r) : Same p r :=
  ⟨b.start.trans a.start, b.errors.trans a.errors, b.subject.trans a.subject, b.revision.trans a.revision, b.kind.trans a.kind, b.allow.trans a.allow,
    b.selected.trans a.selected, a.grown.trans b.grown⟩
theorem Follows.refl (p : Pending) : Follows p p := ⟨.refl p, rfl, rfl, rfl, rfl, fun _ => id, id, id⟩
theorem Follows.trans {p q r : Pending} (a : Follows p q) (b : Follows q r) : Follows p r :=
  ⟨a.toSame.trans b.toSame, b.batch.trans a.batch, b.outer.trans a.outer, b.proposals.trans a.proposals, b.slots.trans a.slots,
    fun i h => b.failed i (a.failed i h), fun h => b.clean (a.clean h), fun h => b.plain (a.plain h)⟩
theorem Follows.tasks {p : Pending} {ts : Tasks} (g : Grown p.tasks ts) (plain : NoItems p.tasks → NoItems ts) : Follows p {p with tasks := ts} :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, g⟩, rfl, rfl, rfl, rfl, fun _ => id, id, plain⟩
theorem Follows.append {p : Pending} {ts : Tasks} {t} (e : ts.val = p.tasks.val ++ [t]) (no : ∀ a b, t.work ≠ .FilterItems a b) : Follows p {p with tasks := ts} :=
  .tasks (.append e) fun old x mx => (appended (P := fun t => ∀ a b, t.work ≠ .FilterItems a b) e no x mx).elim (old x) id
theorem Adds.follows {m cs} {p q : Pending} (h : Adds m cs p q) : Follows p q := by
  have plain := h.no_items
  obtain ⟨e, g, _⟩ := h
  rw [e]; exact .tasks g plain
theorem Follows.mark (p : Pending) (i : Std.Usize) (e : server.Status) : Follows p (MarkItem p i e) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _⟩, rfl, rfl, rfl, by simp [MarkItem], fun _ => set_failed, fun c j h => c j (set_open h).2, id⟩
theorem Follows.mark_first (p : Pending) (i : Std.Usize) (e : server.Status) : Follows p (MarkFirst p i e) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _⟩, rfl, rfl, rfl, by simp [MarkFirst], fun _ => set_failed, fun c j h => by
    change (p.failed_at.set i _).val[j]? = _
    rw [Slice.set_val, List.getElem?_set_ne (set_open h).1]; exact c j (set_open h).2, id⟩
theorem Follows.deferred (b : BatchSetup) (p : Pending) : Follows p (b.deferred p) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _⟩, rfl, rfl, rfl, rfl, fun _ => id, id, id⟩

/-! ### Proposing new resources adds tasks, and never drops one -/

theorem collided {p c ty parent name item diag moving out} (h : Collision p c ty parent name item diag moving out) : Follows p out.2 := by
  obtain ⟨ps, _, h⟩ := h
  cases ps with
  | none => cases h; exact .refl p
  | some ranges => obtain ⟨_, _, ts, e, rfl⟩ := h; exact .append e nofun

theorem destined {p c m target cs id item out} (h : Destination p c m target cs id item out) : Follows p out.2 := by
  unfold Destination at h
  cases at_ : m.address <;> rw [at_] at h <;> dsimp only at h
  · rcases h with ⟨x, _, _, _, _, _, _, _, _, _, h⟩ | ⟨_, h⟩
    · exact collided h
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

theorem destinations {c m n xs p q} (h : Pass (DestinationTurn c m) (fun q => (· = q)) n xs p q) : Follows p q := by
  induction h with
  | endAt e => cases e; exact .refl _
  | stop _ step => rcases step with ⟨_, _, _, bad⟩ | ⟨_, bad⟩ <;> cases bad
  | @more n it s t xs q i _ step _ ih =>
    refine .trans ?_ ih
    rcases step with ⟨_, r, h, e⟩ | ⟨_, e⟩ <;> cases e
    · unfold ItemDestination at h
      cases at_ : it.address <;> rw [at_] at h <;> dsimp only at h
      · cases h; exact .mark ..
      · obtain ⟨⟨u, r'⟩, h, rfl⟩ := h
        have := destined h
        cases u with
        | Ok _ => exact this
        | Err e => exact this.trans (.mark ..)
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
      w.2.2.val = v.2.2.val ++ List.replicate xs.length core.num.Usize.MAX ∧ sts.length = xs.length ∧
      (∀ (k : Nat) it, xs[k]? = some it → sts[k]? = some none → Open b.server b.method b.authority it) ∧ b.Finish w q := by
  induction h with
  | endAt fin => exact .inr ⟨_, [], by simpa using sized, by simp, by simp, rfl, by simp, fin⟩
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
    rcases ih sized' with h | ⟨w, more, sizes, stat, ord, len, all, fin⟩
    · exact .inl h
    · refine .inr ⟨w, st :: more, ?_, ?_, ?_, by simp [len], fun k it at_ none_ => ?_, fin⟩
      · rw [List.length_cons]; have e : n + (xs.length + 1) = n + 1 + xs.length := by omega
        rw [e]; exact sizes
      · rw [stat]; change sts.val ++ more = _; rw [es, List.append_assoc]; rfl
      · rw [ord]; change order.val ++ _ = _; rw [eo, List.append_assoc]; rfl
      · cases k with
        | zero => cases Option.some.inj at_; cases Option.some.inj none_; exact opened status
        | succ k => exact all k it (by simpa using at_) (by simpa using none_)

/-- What scheduling owes item `i`: a failure, or a task for each check its rules leave open. -/
def Owes (s : server.Server) (a : server.Authority) (m : descriptor.Method) (errors : policy.ErrorPolicy) (q : Pending) (i : Nat) (it : request.Item) : Prop :=
  Failed q i ∨ ∃ j : Std.Usize, j.val = i ∧ ∀ c ∈ it.checks.val, MethodPreview m c a.rules.val errors .Pending → Asked s a m it.checks (some j) c q.tasks

theorem Owes.follows {s a m errors p q i it} (h : Owes s a m errors p i it) (f : Follows p q) : Owes s a m errors q i it :=
  h.imp (f.failed i) fun ⟨j, e, all⟩ => ⟨j, e, fun c mc open_ => (all c mc open_).kept f.grown⟩

theorem items_asked {s a m n xs p} {out : Decisions} (h : Pass (ScheduleItem s a m) (fun q => (· = (true,q))) n xs p out) : Follows p out.2 ∧
    (out.1 = true → n + xs.length ≤ p.statuses.val.length → ∀ (k : Nat) it, xs[k]? = some it → Owes s a m p.errors out.2 (n + k) it) := by
  induction h with
  | endAt e => cases e; exact ⟨.refl _, fun _ _ k it at_ => by simp at at_⟩
  | stop _ step =>
    obtain ⟨_, _, ⟨_, ⟨u, r⟩, sch, e⟩ | ⟨_, e⟩⟩ := step
    · cases u with
      | Ok _ => cases e
      | Err d =>
        dsimp only at e
        split at e <;> cases e
        exact ⟨(all_asked sch).1.follows, nofun⟩
    · cases e
  | @more n x p t xs out i at_ step _ ih =>
    obtain ⟨more, rest⟩ := ih
    obtain ⟨status, slot, step⟩ := step
    have here : Follows p t ∧ (n < p.statuses.val.length → Owes s a m p.errors t n x) := by
      rcases step with ⟨_, ⟨u, r⟩, sch, e⟩ | ⟨no, e⟩
      · obtain ⟨adds, asked⟩ := all_asked sch
        cases u with
        | Ok _ => cases e; exact ⟨adds.follows, fun _ => .inr ⟨i, at_, asked rfl⟩⟩
        | Err d =>
          dsimp only at e
          split at e <;> cases e
          refine ⟨adds.follows.trans (.mark_first ..), fun lt => .inl ⟨d, ?_⟩⟩
          change (r.statuses.set i _).val[n]? = _
          rw [Slice.set_val, at_]; exact List.getElem?_set_self (by rw [adds.follows.slots]; exact lt)
      · cases e
        refine ⟨.refl _, fun _ => .inl ?_⟩
        cases status with
        | none => exact (no trivial).elim
        | some st => exact ⟨st, at_ ▸ slot⟩
    refine ⟨here.1.trans more, fun ok len k it atk => ?_⟩
    rw [List.length_cons] at len
    cases k with
    | zero => cases Option.some.inj atk; exact (here.2 (by omega)).follows more
    | succ k =>
      have e : n + (k + 1) = n + 1 + k := by omega
      rw [e, ← here.1.errors]; exact rest ok (by rw [here.1.slots]; omega) k it (by simpa using atk)

/-- What the batch passes leave of the plan's items: either the batch is refused, or each item has failed or is still to pass its checks. -/
def Itemized (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (errors : policy.ErrorPolicy) (q : Pending) : Prop :=
  q.batch_denial ≠ none ∧ OuterFirst q ∧ (Stopped q ∨ plan.items.val ≠ [] ∧ Clean q ∧ q.statuses.val.length = plan.items.val.length ∧ q.effects.val.length = plan.items.val.length ∧
    ∀ (i : Nat) it, plan.items.val[i]? = some it → Failed q i ∨ Open s m a it ∧ Owes s a m errors q i it)

theorem Itemized.stopped {s a m plan errors} {b : BatchSetup} {v p} (f : Follows (b.frame v) p) : Itemized s a m plan errors (b.deferred p) := by
  have le : b.initial.tasks.len.val ≤ p.tasks.val.length := by rw [alloc.vec.Vec.len_val]; exact f.grown.length
  have outer : p.outer = b.initial.tasks.len := f.outer
  refine ⟨by change p.batch_denial ≠ none; rw [f.batch]; exact nofun, ?_, .inl ⟨_, rfl, le⟩⟩
  change p.outer.val ≤ p.tasks.val.length
  rw [outer]; exact le

theorem batched {p s a m plan q} (h : Batch p s a m plan q) (effects : p.effects.val = []) (statuses : p.statuses.val = []) (order : p.failed_at.val = []) :
    Same p q ∧ (NoItems p.tasks → NoItems q.tasks) ∧ (q.invalid = true ∨ Itemized s a m plan p.errors q) := by
  obtain ⟨key, _, denial, _, mode, _, region, _, h⟩ := h
  dsimp only at h
  generalize setup : (⟨p, s, a, m, plan, key, denial, region, mode⟩ : BatchSetup) = b at h
  have framed (v) : Same p (b.frame v) := by subst setup; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _⟩
  have same (v) : (b.frame v).tasks = p.tasks := by subst setup; rfl
  have through {v r} (f : Follows (b.frame v) r) : Same p r ∧ (NoItems p.tasks → NoItems r.tasks) := ⟨(framed v).trans f.toSame, fun old => f.plain (same v ▸ old)⟩
  rcases h with ⟨_, h⟩ | ⟨some_, h⟩
  · have deferred : Same p (b.deferred (b.frame b.start)) ∧ (NoItems p.tasks → NoItems (b.deferred (b.frame b.start)).tasks) := through (.deferred b _)
    unfold EmptyBatch at h
    cases at_ : b.plan.blank <;> rw [at_] at h <;> dsimp only at h
    · rw [h]; exact ⟨deferred.1, deferred.2, .inr (.stopped (.refl _))⟩
    · rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h]
      · have marked := through (v := b.start) (r := {b.frame b.start with invalid := true}) ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _⟩, rfl, rfl, rfl, rfl, fun _ => id, id, id⟩
        exact ⟨marked.1, marked.2, .inl rfl⟩
      · exact ⟨deferred.1, deferred.2, .inr (.stopped (.refl _))⟩
  · have plan_ : b.plan = plan := by subst setup; rfl
    unfold BatchSetup.NonemptyBatch at h
    rw [plan_] at h
    have fresh : b.start.1.val = [] ∧ b.start.2.1.val = [] ∧ b.start.2.2.val = [] := by subst setup; exact ⟨effects, statuses, order⟩
    rcases first_look h ⟨by simp [fresh.1], by simp [fresh.2.1], by simp [fresh.2.2]⟩ with ⟨w, rfl⟩ | ⟨w, sts, sized, stat, ord, len, opens, result, sch, fin⟩
    · exact ⟨(through (.deferred b _)).1, (through (.deferred b _)).2, .inr (.stopped (.refl _))⟩
    · rw [fresh.2.1, List.nil_append] at stat
      rw [fresh.2.2, List.nil_append] at ord
      rw [Nat.zero_add] at sized
      unfold ScheduleItems at sch
      obtain ⟨follows, asked⟩ := items_asked sch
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
            · exact .append e nofun
            · exact .refl _
        have all := follows.trans onward
        have outer : OuterFirst q := by
          unfold OuterFirst
          rw [all.outer]
          change b.initial.tasks.len.val ≤ _
          rw [alloc.vec.Vec.len_val]; exact all.grown.length
        refine ⟨(through all).1, (through all).2, .inr ⟨by rw [all.batch]; exact nofun, outer, .inr ⟨some_, all.clean fun k at_ => ?_, ?_, ?_, fun k it at_ => ?_⟩⟩⟩
        · change w.2.2.val[k]? = _
          change w.2.1.val[k]? = _ at at_
          rw [stat] at at_
          rw [ord, List.getElem?_replicate, ite_eq_left (by rw [← len]; exact (List.getElem?_eq_some_iff.mp at_).1)]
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
              · have := asked ok (by rw [Nat.zero_add, plan_]; exact Nat.le_of_eq sized.status.symm) k it (by rw [plan_]; exact at_)
                rw [Nat.zero_add] at this
                have := this.follows onward
                subst setup; exact this
      · subst fin
        have all := follows.trans (.deferred b result.2)
        exact ⟨(through all).1, (through all).2, .inr (.stopped follows)⟩

/-! ### A call about one resource -/

/-- A listing comes last. Everything before it is asked for by the checks, and it starts with the parent the call names, if it names one. -/
def Lists (cat : descriptor.Catalog) (m : descriptor.Method) (plan : request.Plan) (p : Pending) : Prop :=
  NoItems p.tasks ∨ ∃ filter key first ts diag, m.item_filter = some filter ∧ Scan.Lookup (fun k => k.permission.key = filter.key) cat.keys.val (some key) ∧
    plan.operation.val[0]? = some first ∧ p.tasks.val = ts ++ [TaskFor (.FilterItems filter.key key.patterns) diag] ∧
    (∀ t ∈ ts, Ordinary m plan.operation t) ∧ p.parents = ConcreteParents first

theorem singled {p cat m plan out} (h : Singular p cat m plan out) (asks : ∀ t ∈ p.tasks.val, Ordinary m plan.operation t) :
    Same p out.2 ∧ (Shaped m .Update ∨ Shaped m .Delete → NoDestination out.2.tasks) ∧ Lists cat m plan out.2 := by
  have sole (e) : Same p (Sole p e) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _⟩
  have still : NoDestination p.tasks := fun t mt => (asks t mt).keeps.1
  have plain : NoItems p.tasks := fun t mt => (asks t mt).keeps.2
  obtain ⟨first, first_, lead, _, diag, _, h⟩ := h
  unfold AtTarget at h
  cases listing : m.item_filter with
  | some filter =>
    rw [listing] at h
    obtain ⟨key, known, h⟩ := h
    cases key with
    | none => cases h; exact ⟨.refl _, fun _ => still, .inl plain⟩
    | some k =>
      obtain ⟨ts, e, rfl⟩ := h
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .append e⟩, fun _ x mx => ?_, .inr ⟨filter, k, first, _, diag, listing, known, first_, e, asks, rfl⟩⟩
      exact (appended (P := fun t => ∀ a b c d, t.work ≠ .Destination a b c d) e nofun x mx).elim (still x) id
  | none =>
    rw [listing] at h
    dsimp only at h
    rcases h with ⟨_, h⟩ | ⟨_, h⟩
    · cases h; exact ⟨sole _, fun _ => still, .inl plain⟩
    generalize plan.target.getD lead.address = target at h
    cases target <;> dsimp only at h
    case Concrete n =>
      rcases h with ⟨_, h⟩ | ⟨_, state, member, h⟩
      · cases h; exact ⟨sole _, fun _ => still, .inl plain⟩
      have next : Adds m plan.operation (Sole p (Proposed n p.kind)) state := by
        rcases member with ⟨_, h⟩ | ⟨_, i, place⟩
        · rw [h]; exact .refl _
        · exact placed place
      exact ⟨((sole _).trans next.follows.toSame).trans (destined h).toSame, fun op => by rw [undestined h op]; exact next.no_destination still,
        .inl ((destined h).plain (next.no_items plain))⟩
    case Wildcard => rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h <;> exact ⟨sole _, fun _ => still, .inl plain⟩
    all_goals cases h; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _⟩, fun _ => still, .inl plain⟩

/-! ### The launched call -/

/-- A call about to be released or to wait for evidence, with everything its plan still has to pass. -/
structure Arranged (s : server.Server) (a : server.Authority) (m : descriptor.Method) (plan : request.Plan) (p : Pending) : Prop where
  launched : Launched s a m plan p
  clear : ∀ c ∈ plan.operation.val, ¬ CheckBlocked s m a false c
  operation : ∀ c ∈ plan.operation.val, MethodPreview m c a.rules.val s.errors .Pending → Asked s a m plan.operation none c p.tasks
  items : ¬ IsBatch m plan ∨ p.missing = true ∨ p.invalid = true ∨ Itemized s a m plan s.errors p
  missing : HasMissing plan.operation.val → p.missing = true ∨ p.allow_missing = true ∧ p.kind = .Delete ∧ Harmless p
  selected : p.selected.val = []
  lists : Lists s.store.catalog m plan p

theorem launch {s : server.Server} {a : server.Authority} {plan p step} (h : Launch s a plan p (.Ok step)) :
    ∃ rules predicates, (p.tasks.val = [] ∨ rules = a.rules) ∧ Advances {p with rules, predicates, plan := some plan} (.Ok step) := by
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
      obtain ⟨adds, asked⟩ := all_asked sch
      have asked := asked rfl
      have base := adds.follows
      have asks : ∀ t ∈ p.tasks.val, Ordinary m plan.operation t := fun t mt => (adds.2.2 t mt).resolve_left nofun
      have nothing : NoDestination p.tasks := fun t mt => (asks t mt).keeps.1
      have plain : NoItems p.tasks := fun t mt => (asks t mt).keeps.2
      have empty : p.effects.val = [] ∧ p.statuses.val = [] ∧ p.failed_at.val = [] := by have e : p = _ := adds.1; rw [e]; exact ⟨rfl, rfl, rfl⟩
      -- Whatever happens next keeps the tasks of the outer checks.
      have go {q : Pending} (same : Same p q) (quiet : allow = true → NoDestination q.tasks) (items : ¬ IsBatch m plan ∨ q.missing = true ∨ q.invalid = true ∨ Itemized s a m plan s.errors q)
          (missing : HasMissing plan.operation.val → q.missing = true ∨ q.allow_missing = true ∧ q.kind = .Delete ∧ Harmless q) (lists : Lists s.store.catalog m plan q) (h : Launch s a plan q (.Ok step)) :
          ∃ p, Arranged s a m plan p ∧ Advances p (.Ok step) := by
        obtain ⟨rules, predicates, ruled, adv⟩ := launch h
        have allow_ : q.allow_missing = allow := same.allow.trans base.allow
        have kind_ : q.kind = k := same.kind.trans base.kind
        refine ⟨{q with rules, predicates, plan := some plan}, ⟨⟨?_, ruled, same.errors.trans base.errors, same.subject.trans base.subject, same.revision.trans base.revision, kind_ ▸ kind,
          fun yes => allowed.mp (allow_ ▸ yes), fun yes => quiet (allow_ ▸ yes)⟩, screen, fun c mc open_ => (asked c mc open_).kept same.grown, items, missing, ?_, lists⟩, adv⟩
        · change q.cursor.val = 0; rw [same.start, base.start]; rfl
        · change q.selected.val = []; rw [same.selected, base.selected]; rfl
      rcases h with ⟨_, ⟨⟨allows, delete, _⟩, h⟩ | ⟨_, h⟩⟩ | ⟨here, ⟨_, q, batch, h⟩ | ⟨single, ⟨u, q⟩, one, h⟩⟩
      · refine go (q := {Sole p .NoChange with missing := false}) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _⟩ (fun _ => nothing) ?_ (fun _ => .inr ⟨allows, delete, ?_⟩) (.inl plain) h
        · exact .inl (allowed.mp (base.allow.symm.trans allows)).1
        · intro e me; exact .inl (List.mem_singleton.mp me)
      · exact go (q := {Sole p .NoChange with missing := true}) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, .refl _⟩ (fun _ => nothing) (.inr (.inl rfl)) (fun _ => .inl rfl) (.inl plain) h
      · obtain ⟨same, more, items⟩ := batched batch empty.1 empty.2.1 empty.2.2
        rw [base.errors] at items
        exact go same (fun yes => ((allowed.mp yes).1 ‹_›).elim) (.inr (.inr items)) (fun gone => (here (.inl gone)).elim) (.inl (more plain)) h
      · cases u with
        | Err e => cases h
        | Ok _ =>
          obtain ⟨same, quiet, lists⟩ := singled one asks
          exact go same (fun yes => quiet (allowed.mp yes).2.2) (.inl single) (fun gone => (here (.inl gone)).elim) lists h

/-! ## The law -/

/-- Evidence left over at the release was not looked at. -/
theorem history_used {p E reply rest} (h : Histories p E reply rest) : ∃ used, E = used ++ rest ∧ Histories p used reply [] := by
  induction h with
  | waiting => exact ⟨[], rfl, .waiting⟩
  | @released _ e _ _ h => exact ⟨[e], rfl, .released h⟩
  | @refused _ e _ _ h => exact ⟨[e], rfl, .refused h⟩
  | @advanced _ e _ _ _ _ h _ ih => obtain ⟨used, eq, more⟩ := ih; exact ⟨e :: used, by rw [eq]; rfl, .advanced h more⟩

/-- From the launch to the release, with the evidence in between. -/
theorem carried {p step E ready} (h : Advances p (.Ok step)) (zero : p.cursor.val = 0) (used : Consume Resumes E (.Ok step) (.Ok (.Ready ready)) []) :
    ∃ f, Later p f ∧ Final f ready ∧ ∀ (j : Nat) t, p.tasks.val[j]? = some t → Visited p f E t := by
  cases step with
  | Ready r =>
    obtain ⟨e, _⟩ := used
    cases e
    obtain ⟨f, later, final, all⟩ := advanced h E
    exact ⟨f, later, final, fun j t at_ => all j t (by omega) at_⟩
  | Pending next =>
    obtain ⟨i, cursor, _, _, rfl⟩ := h
    obtain ⟨f, later, final, all⟩ := through used rfl
    refine ⟨f, (Later.cursor p i).trans later, final, fun j t at_ => ?_⟩
    by_cases lt : j < i.val
    · exact .inl ⟨p, .refl p, (Later.cursor p i).trans later, cursor.skipped j (by omega) lt t at_⟩
    · exact (all j t (Nat.le_of_not_lt lt) at_).after (.cursor p i) fun _ m => m

/-- What screening lets through is decided by the rules, or still open. -/
theorem settled {s m a item c E} (clear : ¬ CheckBlocked s m a item c) (bound : c.address ≠ .Unbound) (here : ∀ ps, c.address ≠ .Missing ps) :
    Granted s a m E c ∨ MethodPreview m c a.rules.val s.errors .Pending := by
  have permits : Selectors.Permits a.credential c.permission := Classical.byContradiction fun no => clear (.inl no)
  have open_ : ¬ AddressBlocked s m a item c := fun h => clear (.inr h)
  unfold AddressBlocked at open_
  unfold Granted MethodPreview
  cases addr : c.address <;> rw [addr] at open_ <;> dsimp only at open_ ⊢
  case Unbound => exact (bound addr).elim
  case Missing ps => exact (here ps addr).elim
  case Unknown => exact (open_ trivial).elim
  case Concrete n =>
    by_cases sure : Decision.Established a.rules.val c.permission.key n
    · exact .inl ⟨permits, .inl sure⟩
    · exact .inr ⟨fun refused => open_ (.inl (by unfold MethodPreview; rw [addr]; exact refused)), sure⟩
  case Wildcard q =>
    by_cases search : SearchCheck m c
    · exact .inr (.inl ⟨search, fun campaign => open_ (.inr (.inr (by unfold MethodPreview; rw [addr]; exact .inl ⟨search, campaign⟩)))⟩)
    by_cases res : ResourceTarget c.target
    · exact .inr (.inr ⟨search, res⟩)
    by_cases all : Universal a.rules.val c.permission.key q
    · exact .inl ⟨permits, .inl all⟩
    · exact (open_ (.inr (.inr (by unfold MethodPreview; rw [addr]; exact .inr ⟨search, res, all⟩)))).elim

theorem open_search {m : descriptor.Method} {c rules errors} (h : MethodPreview m c rules errors .Pending) (q) (addr : c.address = .Wildcard q) :
    ResourceTarget c.target ∨ SearchCheck m c := by
  unfold MethodPreview at h
  rw [addr] at h
  exact h.elim (fun h => .inr h.1) fun h => .inl h.2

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
  obtain ⟨f, later, fin, visited⟩ := carried adv l.start consumed
  have quiet (h : Harmless f) : ∀ e ∈ ready.effects.val, Quiet e := quiet_release fin.gives.2.2.2 h
  have batched (is : IsBatch m plan) : plan.items.val ≠ [] ∧ Batched p ∧ p.statuses.val.length = plan.items.val.length ∧ p.effects.val.length = plan.items.val.length ∧
      ∀ (i : Nat) it, plan.items.val[i]? = some it → Failed p i ∨ Open s m a it ∧ Owes s a m s.errors p i it := by
    rcases arr.items with no | bad | bad | ⟨denial, outer, stopped | ⟨some_, clean, all⟩⟩
    · exact (no is).elim
    · exact (fin.present (later.missing bad)).elim
    · exact (fin.valid (later.invalid.trans bad)).elim
    · exact (fin.going (by rw [later.batch]; exact denial) (later.stopped outer stopped)).elim
    · exact ⟨some_, ⟨denial, outer, clean⟩, all⟩
  refine ⟨used, split, fun is => (batched is).1, fun c mc => ?_, fun i it at_ fine c mc => ?_⟩
  · have clear := arr.clear c mc
    have permits : Selectors.Permits a.credential c.permission := Classical.byContradiction fun no => clear (.inl no)
    by_cases bound : c.address = .Unbound
    · exact (clear (.inr (by unfold AddressBlocked; rw [bound]))).elim
    by_cases gone : ∃ ps, c.address = .Missing ps
    · obtain ⟨ps, addr⟩ := gone
      rcases arr.missing ⟨c, mc, ps, addr⟩ with bad | ⟨allow, delete, still⟩
      · exact (fin.present (later.missing bad)).elim
      · refine .inr ⟨l.allow allow, delete ▸ l.kind, quiet (later.harmless (l.quiet allow) still), permits, ?_⟩
        rw [addr]
        exact Classical.byContradiction fun no => clear (.inr (by unfold AddressBlocked; rw [addr]; exact no))
    · rcases settled (E := used) clear bound (fun ps e => gone ⟨ps, e⟩) with yes | open_
      · exact .inl yes
      obtain ⟨j, t, at_, asks⟩ := arr.operation c mc open_
      rcases answered l (List.mem_of_getElem? at_) asks (visited j t at_) fin (fun h => (h rfl).elim) nofun permits (open_search open_) with
        yes | ⟨_, bad, _⟩ | ⟨_, idem, kind, still, n, addr, own, tells, row, mr, path, rev, absent⟩
      · exact .inl yes
      · cases bad
      · refine .inr ⟨idem, kind, quiet still, permits, ?_⟩
        rw [addr]
        exact ⟨own, tells, row, mr, path, rev, absent⟩
  · obtain ⟨_, batch, slots, proposals, all⟩ := batched (.inl (List.ne_nil_of_mem (List.mem_of_getElem? at_)))
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have never (h : Failed f i.val) : False := by
      obtain ⟨st, hs⟩ := h
      exact fine st ((failures_exact fin.gives i st).mpr ⟨by rw [later.proposals, proposals]; exact lt, by rw [hs]; rfl⟩)
    rcases all i.val it at_ with bad | ⟨opens, owes⟩
    · exact (never (later.failed _ bad)).elim
    obtain ⟨clear, bound, here⟩ := opens c mc
    have permits : Selectors.Permits a.credential c.permission := Classical.byContradiction fun no => clear (.inl no)
    rcases settled (E := used) clear bound here with yes | open_
    · exact yes
    rcases owes with bad | ⟨j, same, asked⟩
    · exact (never (later.failed _ bad)).elim
    cases UScalar.val_inj same
    obtain ⟨k, t, at', asks⟩ := asked c mc open_
    rcases answered l (List.mem_of_getElem? at') asks (visited k t at') fin (fun _ => batch) (fun x e => by cases e; rw [slots]; exact lt) permits (open_search open_) with
      yes | ⟨_, e, bad⟩ | ⟨bad, _⟩
    · exact yes
    · cases e; exact (never bad).elim
    · cases bad

#print axioms released
end AuthzProof.Released
