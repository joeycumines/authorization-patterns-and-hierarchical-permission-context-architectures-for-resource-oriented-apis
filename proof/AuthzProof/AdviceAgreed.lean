module
public import AuthzProof.AdviceEnforced
public import AuthzProof.AdviceDelivered
public import AuthzProof.KeyPatterns
public import AuthzProof.Authorization
public import AuthzProof.AliasViews

/-! §§1.1, 4.3, 4.4. **The offer and the decision agree.** What a client was offered
    from one of the server's snapshots is what the server decides for the same bytes,
    while the caller's rules are those the snapshot was made from. The client may have been
    told of the call's aliases or not: its plan then differs from the server's, but each of
    its checks covers the server's own. -/

@[expose] public section
open Aeneas.Bounded authz server.flow
open alloc.vec (Vec)
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.AdviceAgreed
open Advice AdviceTruth AdviceOffer AdviceEnforced ClientTruth
open Authorization (Bound)
open Enforcement FromDescriptors Grants Binder Gives SchemaRules

/-! ## One item of a batch -/

theorem denied_status {domain c st} (h : Denial.ForCheck domain c st) : IsDenial (some st) := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  exact ⟨_, _, _, rfl⟩

section
variable {s : server.Server} {a : server.Authority} {m : descriptor.Method} {it : request.Item} {region : Option domain.Pattern} {domain key : Str}

/-- An item the client was allowed is not denied. A valid one passes; at most a name in it resolved to nothing. -/
theorem allowed_item {out} (canon : ∀ r ∈ a.rules.val, Canonical r.scope) (all : ∀ c ∈ it.checks.val, Clears s m a c)
    (named : ¬ Unnamed it) (h : ItemStatus s m region it a domain key out) :
    ¬ IsDenial out ∧ (it.invalid = false → out = none ∨ ItemMissing m it ∧ out = some (Handler.absent domain)) := by
  have bound : ¬ ItemUnbound it := by
    rintro (bad | ⟨c, mc, bad⟩)
    · exact named bad
    · have g := (all c mc).1.granted
      unfold Granted at g; rw [show c.address = .Unbound from bad] at g; exact g
  rcases h with ⟨st, ⟨c, first, _⟩, _⟩ | ⟨_, ⟨unbound, _⟩ | ⟨_, ⟨missing, rfl⟩ | ⟨_, ⟨bad, rfl⟩ | ⟨_, rfl⟩⟩⟩⟩
  · exact (granted_open canon (all c first.mem) first.1).elim
  · exact (bound unbound.1).elim
  · exact ⟨fun ⟨_, _, _, bad⟩ => (by cases bad), fun _ => .inr ⟨missing, rfl⟩⟩
  · refine ⟨fun ⟨_, _, _, bad⟩ => (by cases bad), fun ok => ?_⟩
    exact bad.elim (fun bad => by rw [ok] at bad; cases bad) fun bad => (bound bad).elim
  · exact ⟨id, fun _ => .inl rfl⟩

/-- An item the client was refused is denied, over the first check that fails. -/
theorem refused_item {out c} (mc : c ∈ it.checks.val) (blocked : CheckBlocked s m a true c)
    (h : ItemStatus s m region it a domain key out) :
    ∃ st, out = some st ∧ IsDenial out ∧ ∃ first, Scan.First (CheckBlocked s m a true) it.checks.val first ∧ Denial.ForCheck domain first st := by
  rcases h with ⟨st, ⟨first, at_, denied⟩, rfl⟩ | ⟨open_, _⟩
  · exact ⟨st, rfl, denied_status denied, first, at_, denied⟩
  · exact (open_ c mc blocked).elim

/-- An allowed item leaves no policy work and keeps its place. -/
theorem allowed_schedule {i p out} (canon : ∀ r ∈ a.rules.val, Canonical r.scope) (all : ∀ c ∈ it.checks.val, Clears s m a c)
    (clean : Unhurt p (some i)) (h : ScheduleItem s a m i it p out) : ∃ q, out = .inl q ∧ Calm p q := by
  obtain ⟨_, _, ⟨_, u, run, eq⟩ | ⟨_, rfl⟩⟩ := h
  · obtain ⟨q, rfl, calm⟩ := nothing_scheduled canon all clean run
    exact ⟨q, eq, calm⟩
  · exact ⟨p, rfl, .refl p⟩
end

/-! ## Every item of a batch -/

section
variable {b : BatchSetup}

/-- A batch whose items succeed or fail apart gives each its own status, in order. -/
theorem partial_statuses {out} (apart : b.partialMode = true) (h : BatchSetup.NonemptyBatch b out) :
    ∃ v : BatchSetup.Slots, (∃ sts, v.2.1.val = b.start.2.1.val ++ sts ∧
      List.Forall₂ (fun it st => ∃ raw u, ItemStatus b.server b.method b.region it b.authority b.initial.domain b.key raw ∧
        (u = true ↔ ItemUnbound it) ∧ st = ItemFallback b.opFallback raw it u) b.plan.items.val sts) ∧
      BatchSetup.Finish b v out := by
  unfold BatchSetup.NonemptyBatch at h
  suffices ∀ (its : List request.Item) n (v : BatchSetup.Slots), Pass b.Turn b.Finish n its v out → ∃ w : BatchSetup.Slots, (∃ sts, w.2.1.val = v.2.1.val ++ sts ∧
      List.Forall₂ (fun it st => ∃ raw u, ItemStatus b.server b.method b.region it b.authority b.initial.domain b.key raw ∧
        (u = true ↔ ItemUnbound it) ∧ st = ItemFallback b.opFallback raw it u) its sts) ∧ BatchSetup.Finish b w out from
    this _ _ _ h
  intro its
  induction its with
  | nil => intro n v h; cases h with | endAt h => exact ⟨v, ⟨[], by simp, .nil⟩, h⟩
  | cons it its ih =>
    intro n v h
    cases h with
    | stop _ turn =>
      obtain ⟨_, _, _, _, _, _, ⟨⟨no, _⟩, _⟩ | ⟨_, _, _, _, _, _, _, _, _, bad⟩⟩ := turn
      · rw [apart] at no; cases no
      · cases bad
    | more _ turn rest =>
      obtain ⟨u, hu, _, _, st, law, ⟨_, bad⟩ | ⟨_, statuses, grew, _, _, _, _, _, _, eq⟩⟩ := turn
      · cases bad
      cases eq
      obtain ⟨w, ⟨sts, same, each⟩, done⟩ := ih _ _ rest
      exact ⟨w, ⟨ItemFallback b.opFallback st it u :: sts, by rw [same]; change statuses.val ++ sts = _; rw [grew]; simp,
        .cons ⟨st, u, law, hu, rfl⟩ each⟩, done⟩

private theorem fallback_not_denial {p : Pending} (open_ : p.verdict.concealed = false)
    {st : Option server.Status} (no : ¬ IsDenial st) (it : request.Item) (u : Bool) :
    ¬ IsDenial (ItemFallback (OperationFallback p) st it u) := by
  unfold ItemFallback OperationFallback
  cases p.partial <;> cases p.op_hides_missing <;>
    simp only [open_, Bool.false_eq_true, ite_true, ite_false]
  · exact no
  · exact no
  · exact no
  · split_ifs
    · rintro ⟨_, _, _, bad⟩; cases bad
    · exact no

/-- Nothing has been refused yet, for the call or for any item. -/
def Unrefused (p : Pending) : Prop := ∀ item, Unhurt p item

/-- A batch decided as one passes whole when every item of it was allowed: nothing is denied and no policy work is left. -/
theorem allowed_batch {out} (canon : ∀ r ∈ b.authority.rules.val, Canonical r.scope)
    (all : ∀ it ∈ b.plan.items.val, (∀ c ∈ it.checks.val, Clears b.server b.method b.authority c) ∧ ¬ Unnamed it)
    (base : ∀ (v : BatchSetup.Slots) ws, v.2.2.1.val = b.start.2.2.1.val ++ ws → (∀ w ∈ ws, ∃ spares, w = Unheard spares) → Unrefused (b.frame v)) (h : BatchSetup.NonemptyBatch b out) :
    ∃ v : BatchSetup.Slots, (∃ sts, v.2.1.val = b.start.2.1.val ++ sts ∧ sts.length = b.plan.items.val.length ∧ ∀ st ∈ sts, ¬ IsDenial st) ∧
      (∃ ws, v.2.2.1.val = b.start.2.2.1.val ++ ws ∧ ∀ w ∈ ws, ∃ spares, w = Unheard spares) ∧ ∃ w, Calm (b.frame v) w ∧ BatchSetup.AfterScheduling b (true, w) out := by
  unfold BatchSetup.NonemptyBatch at h
  have calm {it st} (m : it ∈ b.plan.items.val) (law : ItemStatus b.server b.method b.region it b.authority b.initial.domain b.key st) : ¬ IsDenial st := by
    exact (allowed_item canon (all it m).1 (all it m).2 law).1
  have openOp : (b.frame b.start).verdict.concealed = false := (base b.start [] (by simp) (by simp) none).2
  have screened : ∀ (its : List request.Item) n (v : BatchSetup.Slots), (∀ it ∈ its, it ∈ b.plan.items.val) → Pass b.Turn b.Finish n its v out →
      ∃ w : BatchSetup.Slots, (∃ sts, w.2.1.val = v.2.1.val ++ sts ∧ sts.length = its.length ∧ ∀ st ∈ sts, ¬ IsDenial st) ∧
        (∃ ws, w.2.2.1.val = v.2.2.1.val ++ ws ∧ ∀ w ∈ ws, ∃ spares, w = Unheard spares) ∧ BatchSetup.Finish b w out := by
    intro its
    induction its with
    | nil => intro n v _ h; cases h with | endAt h => exact ⟨v, ⟨[], by simp, rfl, by simp⟩, ⟨[], by simp, by simp⟩, h⟩
    | cons it its ih =>
      intro n v sub h
      have here := sub it List.mem_cons_self
      cases h with
      | stop _ turn =>
        obtain ⟨_, _, _, _, _, law, ⟨⟨_, bad⟩, _⟩ | ⟨_, _, _, _, _, _, _, _, _, bad⟩⟩ := turn
        · exact (calm here law bad).elim
        · cases bad
      | more _ turn rest =>
        obtain ⟨u, _, _, _, st, law, ⟨_, bad⟩ | ⟨_, statuses, grew, verdicts, more, _, _, _, _, eq⟩⟩ := turn
        · cases bad
        cases eq
        obtain ⟨w, ⟨sts, same, len, each⟩, ⟨ws, fresh, unheard⟩, done⟩ := ih _ _ (fun it m => sub it (List.mem_cons_of_mem _ m)) rest
        refine ⟨w, ⟨ItemFallback b.opFallback st it u :: sts, by rw [same]; change statuses.val ++ sts = _; rw [grew]; simp, by simp [len], fun x mx => ?_⟩,
          ⟨Unheard it.allow_missing :: ws, by rw [fresh]; change verdicts.val ++ _ = _; rw [more]; simp, fun x mx => ?_⟩, done⟩
        rcases List.mem_cons.mp mx with rfl | mx
        · exact fallback_not_denial openOp (calm here law) it u
        · exact each x mx
        · exact (List.mem_cons.mp mx).elim (fun e => ⟨_, e⟩) (unheard x)
  obtain ⟨v, statuses, verdicts, result, scheduled, after⟩ := screened _ _ _ (fun _ m => m) h
  have still : ∀ (its : List request.Item) n p, (∀ it ∈ its, it ∈ b.plan.items.val) → Unrefused p →
      Pass (ScheduleItem b.server b.authority b.method) (fun q => (· = (true, q))) n its p result → ∃ w, result = (true, w) ∧ Calm p w := by
    intro its
    induction its with
    | nil => intro n p _ _ h; cases h with | endAt h => exact ⟨p, h, .refl p⟩
    | cons it its ih =>
      intro n p sub free h
      have clear := (all it (sub it List.mem_cons_self)).1
      cases h with
      | stop _ turn => obtain ⟨_, bad, _⟩ := allowed_schedule canon clear (free _) turn; cases bad
      | more _ turn rest =>
        obtain ⟨q, e, calm⟩ := allowed_schedule canon clear (free _) turn
        cases e
        obtain ⟨w, e, more⟩ := ih _ _ (fun it m => sub it (List.mem_cons_of_mem _ m)) (fun item => calm.unhurt (free item)) rest
        exact ⟨w, e, calm.trans more⟩
  obtain ⟨w, rfl, calm⟩ := still _ _ _ (fun _ m => m) (verdicts.elim fun ws h => base v ws h.1 h.2) scheduled
  exact ⟨v, statuses, verdicts, w, calm, after⟩

/-- A batch decided as one is refused when any item of it was: the refusal waits only for the call's own checks. -/
theorem refused_batch {out it c} (whole : b.partialMode = false) (mi : it ∈ b.plan.items.val) (mc : c ∈ it.checks.val)
    (blocked : CheckBlocked b.server b.method b.authority true c) (h : BatchSetup.NonemptyBatch b out) :
    ∃ v : BatchSetup.Slots, out = b.deferred (b.frame v) := by
  unfold BatchSetup.NonemptyBatch at h
  suffices ∀ (its : List request.Item) n (v : BatchSetup.Slots), it ∈ its → Pass b.Turn b.Finish n its v out → ∃ v : BatchSetup.Slots, out = b.deferred (b.frame v) from
    this _ _ _ mi h
  intro its
  induction its with
  | nil => intro _ _ m; cases m
  | cons x its ih =>
    intro n v m h
    cases h with
    | stop _ turn =>
      obtain ⟨_, _, _, _, _, _, ⟨_, eq⟩ | ⟨_, _, _, _, _, _, _, _, _, bad⟩⟩ := turn
      · cases eq; exact ⟨_, rfl⟩
      · cases bad
    | more _ turn rest =>
      rcases List.mem_cons.mp m with rfl | m
      · obtain ⟨_, _, _, _, st, law, ⟨_, bad⟩ | ⟨pass, _⟩⟩ := turn
        · cases bad
        · exact (pass ⟨whole, (refused_item mc blocked law).elim fun _ h => h.2.1⟩).elim
      · exact ih _ _ m rest
end

/-! ## From the client's checks to the server's -/

open PlanPairs (Alike Slots Paired Speaks)
open AliasViews (Near Over Agreeing Wider Fit Direct)

theorem fit_stands {q : domain.Pattern} (h : Fit q) : ∃ n, Stands q n := by
  by_cases empty : q.atoms.val = []
  · refine ⟨⟨Str.ofBytes [], Vec.new _⟩, .inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [empty]; rfl
    · intro i hi; rw [empty] at hi; exact absurd hi (Nat.not_lt_zero _)
  · exact shown_stands h.1 h.2 empty

/-- What holds throughout a wildcard holds throughout any it covers. -/
theorem throughout_narrow {b key r q} (w : Wider r q) (h : Throughout b key r) : Throughout b key q := by
  refine ⟨fun n st => h.1 n (w.stands st), fun ⟨n, st⟩ => ?_⟩
  obtain ⟨all, ⟨f, short, v⟩, open_⟩ := h.2 ⟨n, w.stands st⟩
  exact ⟨fun n real small => all n (w.realizes real) small, ⟨f, short.trans (AliasViews.wider_leading w), v⟩, fun p => open_ (w.private_ p)⟩

section
variable {m : descriptor.Method} {c k : request.Check}

/-- What the client was allowed clears whatever its own address covers. -/
theorem cleared_over {b : Basis} {credential} (perm : c.permission = k.permission) (target : c.target = k.target) (supplied : c.supplied = k.supplied)
    (over : Over c.supplied c.address k.address) (g : Granted b c) (direct : Direct m c)
    (within : Selectors.Permits credential c.permission) : Cleared b.rules b.boundaries credential m k := by
  obtain ⟨cover, shows_⟩ := over
  have short : Shorthand m c ↔ Shorthand m k := by unfold Shorthand; rw [perm, target]
  have wild (e : ∃ q, k.address = .Wildcard q) : ¬ Shorthand m k := by
    obtain ⟨q, e⟩ := e
    rw [← short]
    unfold AliasViews.Covers at cover
    unfold Granted at g
    cases a : c.address <;> rw [a] at g cover <;> dsimp only at g cover
    · rw [cover] at e; cases e
    · exact direct.wildcard _ a
    · exact fun short => direct.missing _ a ⟨short, by have := shows_ _ a q e; exact this⟩
  refine ⟨?_, ⟨fun q e => wild ⟨q, e⟩, fun qs e both => ?_⟩, fun q e => ?_, fun qs e => ?_, perm ▸ within⟩
  · unfold Granted at g ⊢
    unfold AliasViews.Covers at cover
    rw [← perm]
    cases a : c.address <;> rw [a] at g cover <;> dsimp only at g cover
    · rw [cover]; exact g
    · obtain ⟨q', e, wide, _⟩ := cover; rw [e]; exact throughout_narrow wide g
    · cases a' : k.address <;> rw [a'] at cover <;> dsimp only at cover ⊢
      · obtain ⟨r, mr, st⟩ := cover; exact (g r mr).1 _ st
      · obtain ⟨⟨r, mr, wide⟩, _⟩ := cover; exact throughout_narrow wide (g r mr)
      · intro q mq; obtain ⟨⟨r, mr, wide⟩, _⟩ := cover.2 q mq; exact throughout_narrow wide (g r mr)
  · unfold AliasViews.Covers at cover
    unfold Granted at g
    cases a : c.address <;> rw [a] at g cover <;> dsimp only at g cover
    · rw [cover] at e; cases e
    · obtain ⟨_, e', _⟩ := cover; rw [e'] at e; cases e
    · refine direct.missing _ a ⟨short.mpr both.1, ?_⟩
      unfold Dashed; rw [supplied]; exact both.2
  · unfold AliasViews.Covers at cover
    unfold Granted at g
    cases a : c.address <;> rw [a] at g cover <;> dsimp only at g cover
    · rw [cover] at e; cases e
    · obtain ⟨q', e', _, _, fit⟩ := cover; rw [e'] at e; cases e; exact fit_stands fit
    · rw [e] at cover; exact fit_stands cover.2
  · unfold AliasViews.Covers at cover
    unfold Granted at g
    cases a : c.address <;> rw [a] at g cover <;> dsimp only at g cover
    · rw [cover] at e; cases e
    · obtain ⟨_, e', _⟩ := cover; rw [e'] at e; cases e
    · rw [e] at cover; exact ⟨cover.1, fun q mq => fit_stands (cover.2 q mq).2⟩

/-- **A check the client was allowed clears the server's check of the same place**, and what is left of it where the
    caller may not learn that the name led there. -/
theorem cleared_across {s : server.Server} {a : server.Authority} (al : Alike False Near c k) (g : Granted (Of s a) c) (direct : Direct m c)
    (within : Selectors.Permits a.credential c.permission) : Clears s m a k :=
  ⟨cleared_over al.permission al.target al.supplied al.address.1 g direct within, fun v e =>
    ⟨(al.address.2 v e).1, cleared_over (k := {k with address := v, hidden := none}) al.permission al.target al.supplied (al.address.2 v e).2 g direct within⟩⟩

/-- **A check the client was refused is refused at the server's check of the same place**, even where the caller may not
    learn that the name led there. -/
theorem refused_across {b : Basis} (al : Alike False Near c k) (r : AdviceTruth.Refused b c) (direct : Direct m c) :
    AdviceTruth.Refused b (Unseen k) ∧ Direct m (Unseen k) := by
  have cover : AliasViews.Covers c.address (Absent k) := by
    unfold Absent
    cases e : k.hidden with
    | none => exact al.address.1.1
    | some v => exact (al.address.2 v e).2.1
  have short : Shorthand m c ↔ Shorthand m (Unseen k) := by unfold Shorthand; rw [al.permission, al.target]
  unfold AdviceTruth.Refused at r ⊢
  unfold AliasViews.Covers at cover
  dsimp only
  rw [← al.permission]
  cases a : c.address <;> rw [a] at r cover <;> dsimp only at r cover
  · have off {x} (e : Absent k = x) (ne : ∀ n, x ≠ .Concrete n) : False := ne _ (e.symm.trans cover)
    rw [cover]; exact ⟨r, ⟨fun _ e => (off e nofun).elim, fun _ e => (off e nofun).elim⟩⟩
  · obtain ⟨q', e, _, back, _⟩ := cover
    obtain ⟨n, real, small, v⟩ := r
    have off {qs} (e' : Absent k = .Missing qs) : False := by rw [e] at e'; cases e'
    rw [e]
    exact ⟨⟨n, back.realizes real, small, v⟩, ⟨fun _ _ s => direct.wildcard _ a (short.mpr s), fun _ e' => (off e').elim⟩⟩
end

/-! ## The two plans of one call -/

/-- Each name this call supplies means to the client what its hints and the server's aliases agree on. -/
def Consistent (cat : descriptor.Catalog) (call : request.Call) (hints : Slice alias.AliasHint) (aliases : Mappings) : Prop :=
  ∀ m ∈ cat.methods.val, m.rpc = call.rpc → ∀ msg, ReadsBody JsonBody cat.schema m call msg → Speaks (Agreeing hints aliases) msg m

/-- The client's plan and the server's ask the same questions of the same places. -/
def Judged (cat : descriptor.Catalog) (call : request.Call) (under : alias.Aliases) (aliases : Mappings) : Prop :=
  ∀ m ∈ cat.methods.val, m.rpc = call.rpc → ∀ p q, FullBodyUnder JsonBody cat m call under (some p) → FullBody JsonBody cat m call aliases (some q) → Paired False Near p q

theorem reads_one {cat : descriptor.Catalog} [NameTables.Indexed cat.schema] {d call x y} (hx : ReadsBody JsonBody cat.schema d call x) (hy : ReadsBody JsonBody cat.schema d call y) : x = y := by
  unfold ReadsBody at hx hy
  cases e : call.encoding <;> rw [e] at hx hy <;> dsimp only at hx hy
  · exact Option.some.inj ((Binder.binary cat.schema d call.body).unique (a := some x) (b := some y) hx hy)
  · exact Option.some.inj ((json_exact cat.schema d call.body).unique (a := some x) (b := some y) hx hy)

/-- Finishing a plan fills in the ID a create chose, and marks what no server could make. It asks nothing else. -/
theorem final_shape {cat : descriptor.Catalog} {d msg base p} (h : Finalized RootText cat d msg base p) :
    ∃ id items bad, p = { base with chosen_id := id, items := items, invalid := bad } ∧
      List.Forall₂ (fun (x y : request.Item) => ∃ bad, y = { x with invalid := bad }) base.items.val items.val := by
  have still : List.Forall₂ (fun (x y : request.Item) => ∃ bad, y = { x with invalid := bad }) base.items.val base.items.val :=
    List.forall₂_same.mpr fun x _ => ⟨x.invalid, rfl⟩
  unfold Finalized at h
  split at h
  · exact ⟨base.chosen_id, base.items, base.invalid, h, still⟩
  rcases h with ⟨_, checked⟩ | ⟨_, ⟨_, id, _, ⟨_, e⟩ | ⟨_, e⟩⟩ | ⟨_, e⟩⟩
  · refine ⟨base.chosen_id, p.items, p.invalid, checked.rest, PlanPairs.each_of checked.size.symm fun i x y hx hy => ?_⟩
    obtain ⟨z, hz, one⟩ := checked.items i x hx
    cases hy.symm.trans hz
    rcases one with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨true, rfl⟩
  · exact ⟨id, base.items, base.invalid, e, still⟩
  · exact ⟨id, base.items, true, e, still⟩
  · exact ⟨base.chosen_id, base.items, base.invalid, e, still⟩

/-- Two views of one body ask the same questions. -/
theorem bodies_pair {E N Spoken A B} (views : PlanPairs.Views E N Spoken A B) {cat : descriptor.Catalog} (known : Described cat) {d} (mem : d ∈ cat.methods.val) {call p q}
    (speaks : ∀ msg, ReadsBody JsonBody cat.schema d call msg → Speaks Spoken msg d)
    (x : FullBodyUnder JsonBody cat d call A (some p)) (y : FullBodyUnder JsonBody cat d call B (some q)) : Paired E N p q := by
  have := known.indexed
  obtain ⟨msg, reads, base, made, fin⟩ := x
  obtain ⟨msg', reads', base', made', fin'⟩ := y
  cases reads_one reads reads'
  obtain ⟨_, _, _, _, _, desc⟩ := known.read
  have pair := PlanPairs.plan_pair views (speaks msg reads) ((catalog_facts desc).2.2.2.methods d mem) made made'
  obtain ⟨_, _, _, rfl, left⟩ := final_shape fin
  obtain ⟨_, _, _, rfl, right⟩ := final_shape fin'
  have items : PlanPairs.Slots E N _ _ := PlanPairs.each_of (left.length_eq.symm.trans (pair.items.length_eq.trans right.length_eq)) fun i u v hu hv => by
    have iu := (List.getElem?_eq_some_iff.mp hu).1
    have iv := (List.getElem?_eq_some_iff.mp hv).1
    have hx := List.getElem?_eq_getElem (l := base.items.val) (i := i) (by rw [left.length_eq]; exact iu)
    have hy := List.getElem?_eq_getElem (l := base'.items.val) (i := i) (by rw [right.length_eq]; exact iv)
    obtain ⟨_, rfl⟩ := PlanPairs.each_at left hx hu
    obtain ⟨_, rfl⟩ := PlanPairs.each_at right hy hv
    have slot := PlanPairs.each_at pair.items hx hy
    exact ⟨slot.checks, slot.address⟩
  exact ⟨pair.operation, items, pair.target, pair.blank, pair.apart, pair.missing, pair.dry⟩

theorem speaks_text {cat : descriptor.Catalog} [NameTables.Indexed cat.schema] {d call msg} (reads : ReadsBody JsonBody cat.schema d call msg) : Speaks (fun s => Utf8Valid s.bytes.val) msg d := by
  have sound := sound_readable (reads_body_sound (fun _ _ r => json_sound r) reads)
  exact ⟨fun _ _ text => (path_text_input sound text).1, fun _ _ _ _ _ own s m => (own.input sound s m).1⟩

theorem hinted_judged {cat : descriptor.Catalog} (known : Described cat) {call hints aliases} (mine : PlanNames.Targets (.Advisory hints)) (theirs : PlanNames.Targets (.Verified aliases))
    (agree : Consistent cat call hints aliases) : Judged cat call (.Advisory hints) aliases := fun m mem rpc _ _ x y =>
  have := known.indexed
  bodies_pair (AliasViews.views mine theirs) known mem (fun msg reads =>
    let a := speaks_text reads
    let b := agree m mem rpc msg reads
    ⟨fun p s t => ⟨a.text p s t, b.text p s t⟩, fun e f i p vs v s ms => ⟨a.item e f i p vs v s ms, b.item e f i p vs v s ms⟩⟩) x y

/-- With no aliases there is nothing to hide. -/
theorem nothing_hidden {parts r} (h : PlanNames.Resolved (.Verified (Vec.new alias.Alias)) parts r) : r.open.val = [] := by
  induction h with
  | initial => rfl
  | next _ _ _ step ih =>
    rcases AliasViews.step_effect step with same | ⟨a, ma, _⟩
    · rw [same]; exact ih
    · cases ma

/-- With no hints and no aliases there is nothing to disagree about. -/
theorem nothing_disagrees (s : Str) : Agreeing (Vec.new _) (Vec.new _) s := fun parts _ _ c r hc hr _ => by
  obtain ⟨a, b, _⟩ := AliasViews.resolved_plain (aliases := .Advisory (Vec.new _)) rfl hc
  obtain ⟨a', b', _⟩ := AliasViews.resolved_plain (aliases := .Verified (Vec.new _)) rfl hr
  refine ⟨?_, fun shut => (shut (nothing_hidden hr)).elim⟩
  rw [AliasViews.Serves.found b']
  refine ⟨by rw [a, a'], fun i _ => ⟨by rw [b']; simp, by rw [a, a']⟩, ?_, ?_, fun no => (no b).elim⟩ <;> intro i m <;> rw [b] at m <;> cases m

theorem plain_judged {cat : descriptor.Catalog} (known : Described cat) (call : request.Call) : Judged cat call Hintless.Plainly (Vec.new _) := fun m mem rpc p q x y =>
  hinted_judged known no_hint_targets no_targets (fun _ _ _ _ _ => ⟨fun _ _ _ => nothing_disagrees _, fun _ _ _ _ _ _ _ _ => nothing_disagrees _⟩) m mem rpc p q
    ((hintless_body known mem call _).mpr x) y

/-- The client was not left without an answer about the item's own name. -/
def Known (it : request.Item) : Prop := it.address ≠ some .Unknown

/-- With no aliases the client and the server bind one plan, and nothing in it is left open. -/
theorem plain_same {cat : descriptor.Catalog} (known : Described cat) {m} (mem : m ∈ cat.methods.val) {call p q}
    (x : FullBodyUnder JsonBody cat m call Hintless.Plainly (some p)) (y : FullBody JsonBody cat m call (Vec.new _) (some q)) :
    p = q ∧ ∀ it ∈ p.items.val, Known it := by
  have := known.indexed
  have plain : PlanPairs.Views False (fun _ v _ _ => Direct v) (fun s => Utf8Valid s.bytes.val) Hintless.Plainly Hintless.Plainly := by
    refine ⟨nofun, fun _ => trivial, fun _ _ _ => trivial, fun b small s _ x _ hx _ v _ _ tv _ _ => ?_⟩
    change RequestAddress.ResolvedName b s.bytes.val _ x at hx
    unfold RequestAddress.ResolvedName at hx
    rw [ite_eq_left (.inl rfl)] at hx
    exact AliasViews.targeted_direct (AliasViews.located_direct small hx.2.2.2) tv
  have pair := bodies_pair plain known mem (fun _ => speaks_text) x x
  have one : p = q := by
    obtain ⟨⟨_, _, _, _, _, desc⟩, live⟩ := known
    obtain ⟨paths, named⟩ := catalog_method_inputs desc m mem
    exact Option.some.inj ((bind_full_exact (catalog_facts desc).2.2.2 live m mem call Hintless.Plainly no_targets paths named JsonBody
      (fun _ => json_exact cat.schema m call.body) (fun _ _ reads => json_sound reads)).unique x y)
  subst one
  refine ⟨rfl, fun it mi e => ?_⟩
  · obtain ⟨jt, _, slot⟩ := paired pair.items it mi
    have near := slot.address
    unfold PlanPairs.Near at near
    rw [e] at near
    split at near
    · rename_i bad _; cases bad
    · rename_i a _ ea _; cases ea; obtain ⟨_, _, near⟩ := near; exact near
    · exact near

/-! ## The whole call -/

/-- The rules this client learned from, in any answer it may still use, are the ones this server holds for the caller. -/
def Unchanged (world : World) (c : client.Advice) (s : server.Server) (a : server.Authority) : Prop :=
  c.catalog = s.store.catalog ∧ ∀ fr ∈ c.history.val, ∀ b, world fr.stamp b → b = Of s a

theorem proves_here {world : World} {c : client.Advice} {s a t Φ} (same : Unchanged world c s a)
    (h : Proves world c.history.val c.now c.maximum t Φ) : Φ (Of s a) := by
  obtain ⟨fr, m, _, _, b, at_, holds⟩ := h
  exact same.2 fr m b at_ ▸ holds

theorem called_mem {cat call m} (called : Called cat call m) : m ∈ cat.methods.val ∧ m.rpc = call.rpc := by
  have hit := called.1; rw [Scan.Lookup] at hit; exact ⟨hit.mem, hit.1⟩

variable {world : World} {c : client.Advice} {s : server.Server} {a : server.Authority} {call : request.Call} {m : descriptor.Method} {p q : request.Plan}
  {under : alias.Aliases} {aliases : Mappings}

theorem permitted_cleared {cs ks : List request.Check} (same : Unchanged world c s a) (rel : ∀ k ∈ ks, ∃ x ∈ cs, Alike False Near x k)
    (h : Permitted world c m a.credential cs) : ∀ k ∈ ks, Clears s m a k := by
  obtain ⟨within, t, proof⟩ := h
  have granted := proves_here same proof
  intro k mk
  obtain ⟨x, mx, al⟩ := rel k mk
  exact cleared_across al (granted x mx) (within x mx).2.1 (within x mx).1

theorem rejected_blocked {cs ks : List request.Check} (same : Unchanged world c s a) (rel : ∀ x ∈ cs, ∃ k ∈ ks, Alike False Near x k)
    (h : Rejected world c m cs) : ∃ k ∈ ks, ∀ item, CheckBlocked s m a item k := by
  obtain ⟨x, mx, direct, t, proof⟩ := h
  obtain ⟨k, mk, al⟩ := rel x mx
  obtain ⟨r, d⟩ := refused_across al (proves_here same proof) direct
  exact ⟨k, mk, fun _ => refused_blocked r d⟩

theorem beyond_blocked {cs ks : List request.Check} (rel : ∀ x ∈ cs, ∃ k ∈ ks, Alike False Near x k) (h : Beyond a.credential cs) : ∃ k ∈ ks, ∀ item, CheckBlocked s m a item k := by
  obtain ⟨x, mx, no⟩ := h
  obtain ⟨k, mk, al⟩ := rel x mx
  exact ⟨k, mk, fun _ => .inl (al.permission ▸ no)⟩

theorem item_across {it jt : request.Item} (pair : Paired False Near p q) (slot : PlanPairs.Slot False Near it jt) :
    (∀ x ∈ p.operation.val ++ it.checks.val, ∃ k ∈ q.operation.val ++ jt.checks.val, Alike False Near x k) ∧ ∀ k ∈ q.operation.val ++ jt.checks.val, ∃ x ∈ p.operation.val ++ it.checks.val, Alike False Near x k := by
  have both := PlanPairs.each_append pair.operation slot.checks
  exact ⟨paired both, ProjectionServer.behind both⟩

theorem all_across (pair : Paired False Near p q) :
    (∀ x ∈ AllChecks p, ∃ k ∈ AllChecks q, Alike False Near x k) ∧ ∀ k ∈ AllChecks q, ∃ x ∈ AllChecks p, Alike False Near x k := by
  constructor <;> intro x mx <;> rcases List.mem_append.mp mx with mx | mx
  · obtain ⟨k, mk, al⟩ := paired pair.operation x mx; exact ⟨k, List.mem_append_left _ mk, al⟩
  · obtain ⟨it, mi, mx⟩ := List.mem_flatMap.mp mx
    obtain ⟨jt, mj, slot⟩ := paired pair.items it mi
    obtain ⟨k, mk, al⟩ := paired slot.checks x mx
    exact ⟨k, List.mem_append_right _ (List.mem_flatMap.mpr ⟨jt, mj, mk⟩), al⟩
  · obtain ⟨k, mk, al⟩ := ProjectionServer.behind pair.operation x mx; exact ⟨k, List.mem_append_left _ mk, al⟩
  · obtain ⟨it, mi, mx⟩ := List.mem_flatMap.mp mx
    obtain ⟨jt, mj, slot⟩ := ProjectionServer.behind pair.items it mi
    obtain ⟨k, mk, al⟩ := ProjectionServer.behind slot.checks x mx
    exact ⟨k, List.mem_append_right _ (List.mem_flatMap.mpr ⟨jt, mj, mk⟩), al⟩

/-- An item whose own name the client could place is one the server can place. -/
theorem named_across {it jt : request.Item} (slot : PlanPairs.Slot False Near it jt) (named : ¬ Unnamed it) (known : Known it) : ¬ Unnamed jt := fun e => by
  have near := slot.address
  unfold PlanPairs.Near at near
  unfold Unnamed at named e
  unfold Known at known
  rw [e] at near
  split at near
  · rename_i bad; cases bad
  · rename_i v w ev ew
    cases ew
    obtain ⟨_, _, ⟨cover, _⟩, _⟩ := near
    unfold AliasViews.Covers at cover
    cases v <;> first
      | exact named ev
      | exact known ev
      | exact (cover : False).elim
      | exact absurd (cover : request.Address.Unbound = _) nofun
      | exact (let ⟨_, bad, _⟩ := cover; absurd bad nofun)
  · exact near

/-- The server's own route through a call to a method that declares its permissions: it prepares
    the plan it binds from the bytes, and reports the caller's alerts beside any refusal. -/
theorem read_call {out msg} (known : Described c.catalog) (same : c.catalog = s.store.catalog) (valid : ValidMappings c.catalog aliases) (called : Called c.catalog call m)
    (reads : ReadsBody JsonBody c.catalog.schema m call msg) (h : Answer Bound call aliases ⟨s, a⟩ out) :
    ∃ q r, FullBody JsonBody c.catalog m call aliases (some q) ∧ Prepare s a m q r ∧ out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts} := by
  obtain ⟨r, ⟨_, routed⟩ | ⟨bad, _⟩, eq⟩ := h
  case inr => exact (bad (same ▸ valid)).elim
  obtain ⟨found, look, routed⟩ := routed
  change Scan.Lookup _ s.store.catalog.methods.val found at look
  rw [← same] at look
  cases look.unique called.1
  obtain ⟨⟨_, _, _, _, _, desc⟩, live⟩ := known
  have facts := (catalog_facts desc).2.2.2
  unfold Route at routed
  simp only [called.2] at routed
  obtain ⟨_, _, ⟨none_, _⟩ | ⟨_, plan, binds, routed⟩⟩ := routed
  · exact (facts.stated m (called_mem called).1 called.2 none_).elim
  change FullBody JsonBody s.store.catalog m call aliases plan at binds
  rw [← same] at binds
  cases plan with
  | none => exact (binds msg reads).elim
  | some q => exact ⟨q, r, binds, routed, eq⟩

/-- From the bytes the client judged, the server binds a plan of its own. -/
theorem same_call {out} (known : Described c.catalog) (same : c.catalog = s.store.catalog) (valid : ValidMappings c.catalog aliases) (called : Called c.catalog call m)
    (bound : FullBodyUnder JsonBody c.catalog m call under (some p)) (h : Answer Bound call aliases ⟨s, a⟩ out) :
    ∃ q r, FullBody JsonBody c.catalog m call aliases (some q) ∧ Prepare s a m q r ∧ out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts} :=
  let ⟨_, reads, _⟩ := bound; read_call known same valid called reads h

/-- A plan's items succeed or fail apart exactly when the server treats them so. -/
theorem apart_partial (bound : FullBodyUnder JsonBody c.catalog m call under (some p)) : AdviceOffer.Apart m p ↔ Enforcement.IsPartial m p := by
  obtain ⟨msg, _, base, made, fin⟩ := bound
  have flag : p.partial = true ↔ Binder.IsPartial m msg := by
    obtain ⟨_, _, _, _, _, _, _, _, part, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, selected, _, _, rfl⟩ := made
    obtain ⟨_, _, _, rfl, _⟩ := final_shape fin
    exact selected
  unfold AdviceOffer.Apart Enforcement.IsPartial
  rw [flag]
  unfold Binder.IsPartial
  cases hb : m.batch with
  | none => simp
  | some cfg => cases part : cfg.partial <;> simp [part]

theorem apart_across (pair : Paired False Near p q) : AdviceOffer.Apart m p ↔ AdviceOffer.Apart m q := by
  unfold AdviceOffer.Apart; rw [pair.apart]

/-- What the server's work looks like once the whole call was allowed: no policy question is open and nothing is refused.
    `p` is the client's plan of the call and `q` the server's. -/
structure Unhindered (s : server.Server) (a : server.Authority) (m : descriptor.Method) (p q : request.Plan) (work : Pending) (out : Reply) : Prop where
  idle : work.tasks.val = []
  free : Unrefused work
  valid : work.invalid = true ↔ IsMalformed q
  goes : AfterOuter s a m q work out
  batch : q.items.val ≠ [] → (∀ it ∈ p.items.val, Known it) → ∀ r, Batch work s a m q r → ∃ (b : BatchSetup) (w : Pending), b.plan = q ∧
    w.statuses.val.length = q.items.val.length ∧ (∀ st ∈ w.statuses.val, ¬ IsDenial st) ∧ w.tasks.val = [] ∧ Unrefused w ∧ b.AfterScheduling (true, w) r

/-- **An allowed call is one the server lets through.** From the same bytes it finds no check to
    refuse and none left to ask the policy, and turns to the effects. -/
theorem allowed_answer {out} (known : Described c.catalog) (same : Unchanged world c s a) (canon : ∀ r ∈ a.rules.val, Canonical r.scope)
    (valid : ValidMappings c.catalog aliases) (judged : Judged c.catalog call under aliases)
    (kept : KeptUnder under world c call a.credential (.Atomic .Allow)) (h : Answer Bound call aliases ⟨s, a⟩ out) :
    ∃ m p q r, Called c.catalog call m ∧ FullBodyUnder JsonBody c.catalog m call under (some p) ∧ p.invalid = false ∧ FullBody JsonBody c.catalog m call aliases (some q) ∧
      (∃ work, Unhindered s a m p q work r) ∧ out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts} := by
  obtain ⟨m, called, p, bound, _, proper, _, named, some_, permitted⟩ := kept.1 rfl
  obtain ⟨q, r, bound', prep, eq⟩ := same_call known same.1 valid called bound h
  have pair := judged m (called_mem called).1 (called_mem called).2 p q bound bound'
  refine ⟨m, p, q, r, called, bound, proper, bound', ?_, eq⟩
  have clear := permitted_cleared same (all_across pair).2 permitted
  have enough : IsBatch m q ∨ q.operation.val ≠ [] := by
    by_cases items : q.items.val = []
    · refine .inr fun none_ => ?_
      obtain ⟨x, mx⟩ := List.exists_mem_of_ne_nil _ some_
      obtain ⟨k, mk, _⟩ := (all_across pair).1 x mx
      unfold AllChecks at mk; rw [none_, items] at mk; cases mk
    · exact .inl (.inl items)
  obtain ⟨k, _, invalid, bad, allow, _, idle, work, calm, goes⟩ := allowed_prepare canon enough (fun c mc => clear c (List.mem_append_left _ mc)) prep
  have idle : work.tasks.val = [] := by rw [calm.tasks]; exact idle
  have start : Unrefused (Outer s a k invalid allow) := fun item => by cases item <;> exact ⟨rfl, rfl⟩
  have free : Unrefused work := fun item => calm.unhurt (start item)
  have none_ : work.statuses.val = [] := by rw [calm.statuses fun item => (start item).1]; rfl
  have fresh : work.verdicts.val = [] := List.eq_nil_of_length_eq_zero calm.judged.verdicts
  refine ⟨work, idle, free, by rw [calm.invalid]; exact bad, goes, ?_⟩
  intro items told r batch
  obtain ⟨key, _, denial, _, mode, _, region, _, ⟨empty, _⟩ | ⟨_, pass⟩⟩ := batch
  · exact (items empty).elim
  have own : ∀ jt ∈ q.items.val, (∀ c ∈ jt.checks.val, Clears s m a c) ∧ ¬ Unnamed jt := fun jt mj => by
    obtain ⟨it, mi, slot⟩ := ProjectionServer.behind pair.items jt mj
    exact ⟨fun c mc => clear c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨jt, mj, mc⟩)), named_across slot (named it mi) (told it mi)⟩
  have base (v : BatchSetup.Slots) ws (order : v.2.2.1.val = work.verdicts.val ++ ws) (unheard : ∀ w ∈ ws, ∃ spares, w = Unheard spares) :
      Unrefused (BatchSetup.frame ⟨work, s, a, m, q, key, denial, region, mode⟩ v) := fun item => by
    cases item with
    | none => exact free none
    | some i =>
      obtain ⟨_, here⟩ : ∃ spares, (v.2.2.1.val[i.val]?).getD NoVerdict = Unheard spares := by
        rw [order, fresh, List.nil_append]
        cases at_ : ws[i.val]? with
        | none => exact ⟨false, rfl⟩
        | some w => exact unheard w (List.mem_of_getElem? at_)
      change ((v.2.2.1.val[i.val]?).getD NoVerdict).refused = false ∧ ((v.2.2.1.val[i.val]?).getD NoVerdict).concealed = false
      rw [here]; exact ⟨rfl, rfl⟩
  obtain ⟨v, ⟨sts, stat, len, quiet⟩, ⟨ws, verdicts, unheard⟩, w, still, after⟩ := allowed_batch (b := ⟨work, s, a, m, q, key, denial, region, mode⟩) canon own base pass
  have stat : v.2.1.val = sts := by rw [stat]; change work.statuses.val ++ sts = sts; rw [none_]; rfl
  have base := base v ws verdicts unheard
  have same : w.statuses.val = sts := by rw [still.statuses fun item => (base item).1]; exact stat
  exact ⟨_, w, rfl, by rw [same]; exact len, by rw [same]; exact quiet, by rw [still.tasks]; exact idle, fun item => still.unhurt (base item), after⟩

/-- What the server does once some check of the call is known to fail: its own check that fails first is refused at once;
    otherwise an item's refusal is recorded, to be given as soon as the call's own checks are settled. A batch without items is
    refused whatever the rules allow: as invalid if the caller may learn that much, and as denied if not. -/
def Barred (s : server.Server) (a : server.Authority) (m : descriptor.Method) (p : request.Plan) (r : Reply) : Prop :=
  (∃ st first, r = .Err st ∧ Scan.First (CheckBlocked s m a false) p.operation.val first ∧ Denial.ForCheck (Grants.Domain s) first st) ∨
    ((∃ it ∈ p.items.val, ∃ c ∈ it.checks.val, CheckBlocked s m a true c) ∧ Prepare s a m p r ∧
      ∀ q w, Batch q s a m p w → ∃ (b : BatchSetup) (v : BatchSetup.Slots), b.plan = p ∧ w = b.deferred (b.frame v)) ∨
    (p.blank ≠ none ∧ Prepare s a m p r ∧ ∀ q w, Batch q s a m p w → p.items.val = [] → ∃ b : BatchSetup, b.plan = p ∧
      (w.invalid = true ∨ w = b.deferred (b.frame b.start)))

theorem blank_barred {r} (blank : p.blank ≠ none) (prep : Prepare s a m p r) : Barred s a m p r := by
  refine .inr (.inr ⟨blank, prep, fun q w batch none_ => ?_⟩)
  obtain ⟨key, _, denial, _, mode, _, region, _, ⟨_, empty⟩ | ⟨some_, _⟩⟩ := batch
  · refine ⟨⟨q, s, a, m, p, key, denial, region, mode⟩, rfl, ?_⟩
    unfold EmptyBatch at empty
    dsimp only at empty
    cases some_ : p.blank with
    | none => exact (blank some_).elim
    | some it => 
      rw [some_] at empty
      refine empty.imp (fun ⟨_, r, op, last⟩ => ?_) And.right
      have invalid : r.invalid = true := by rw [op.only_tasks]
      rcases last with ⟨_, rfl⟩ | ⟨_, last⟩
      · exact invalid
      · rw [last.only_tasks]; exact invalid
  · exact (some_ none_).elim

theorem blocked_barred {r k} (bound : FullBody JsonBody c.catalog m call aliases (some p)) (apart : ¬ AdviceOffer.Apart m p)
    (mk : k ∈ AllChecks p) (blocked : ∀ item, CheckBlocked s m a item k) (prep : Prepare s a m p r) : Barred s a m p r := by
  rcases List.mem_append.mp mk with mk | mk
  · obtain ⟨st, e, first, at_, denied⟩ := refused_prepare mk (blocked _) prep
    exact .inl ⟨st, first, e, at_, denied⟩
  obtain ⟨it, mi, mc⟩ := List.mem_flatMap.mp mk
  refine .inr (.inl ⟨⟨it, mi, k, mc, blocked _⟩, prep, fun q w batch => ?_⟩)
  obtain ⟨key, _, denial, _, mode, part, region, _, ⟨none_, _⟩ | ⟨_, pass⟩⟩ := batch
  · rw [none_] at mi; cases mi
  have whole : mode = false := by
    cases mode with
    | false => rfl
    | true => exact (apart ((apart_partial bound).mpr (part.mp rfl))).elim
  obtain ⟨v, e⟩ := refused_batch (b := ⟨q, s, a, m, p, key, denial, region, mode⟩) whole mi mc (blocked _) pass
  exact ⟨_, v, rfl, e⟩

/-- **A refused call is one the server refuses**, whether the rules or the credential's ceiling refused it. -/
theorem refused_answer {v out} (known : Described c.catalog) (same : Unchanged world c s a) (denied : v = client.Verdict.DenyPolicy ∨ v = .DenyCeiling)
    (valid : ValidMappings c.catalog aliases) (judged : Judged c.catalog call under aliases)
    (kept : KeptUnder under world c call a.credential (.Atomic v)) (h : Answer Bound call aliases ⟨s, a⟩ out) :
    ∃ m q r, Called c.catalog call m ∧ FullBody JsonBody c.catalog m call aliases (some q) ∧
      (out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts}) ∧ Barred s a m q r := by
  have go {m p} (called : Called c.catalog call m) (bound : FullBodyUnder JsonBody c.catalog m call under (some p)) (apart : ¬ AdviceOffer.Apart m p)
      (stuck : ∀ q, Paired False Near p q → ∃ k ∈ AllChecks q, ∀ item, CheckBlocked s m a item k) :
      ∃ m q r, Called c.catalog call m ∧ FullBody JsonBody c.catalog m call aliases (some q) ∧
        (out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts}) ∧ Barred s a m q r := by
    obtain ⟨q, r, bound', prep, eq⟩ := same_call known same.1 valid called bound h
    have pair := judged m (called_mem called).1 (called_mem called).2 p q bound bound'
    obtain ⟨k, mk, blocked⟩ := stuck q pair
    exact ⟨m, q, r, called, bound', eq, blocked_barred bound' (fun yes => apart ((apart_across pair).mpr yes)) mk blocked prep⟩
  rcases denied with rfl | rfl
  · obtain ⟨m, called, p, bound, apart, rejected⟩ := kept.2.1 rfl
    exact go called bound apart fun q pair => rejected_blocked same (all_across pair).1 rejected
  · obtain ⟨m, called, p, bound, apart, beyond⟩ := kept.2.2 rfl
    obtain ⟨c, mc, no⟩ := beyond
    rcases List.mem_append.mp mc with mc | mc
    · exact go called bound apart fun q pair => beyond_blocked (all_across pair).1 ⟨c, mc, no⟩
    obtain ⟨q, r, bound', prep, eq⟩ := same_call known same.1 valid called bound h
    have pair := judged m (called_mem called).1 (called_mem called).2 p q bound bound'
    refine ⟨m, q, r, called, bound', eq, blank_barred (fun none_ => ?_) prep⟩
    rw [AdviceOffer.BlankChecks, pair.blank.mpr none_] at mc
    cases mc

/-- What a partial batch's offer says of each item: an allowed item is not denied (unless the operation's own hidden
    alias already conceals it); a refused item fails (denied or masked by the operation's hidden-alias fallback),
    unless one of the call's own checks already refuses the call. -/
def ItemsAgree (s : server.Server) (a : server.Authority) (m : descriptor.Method) (p q : request.Plan) (vs : alloc.vec.Vec client.Verdict) (r : Reply) : Prop :=
  Prepare s a m q r ∧ ∀ work w, work.statuses.val = [] → Batch work s a m q w → q.items.val ≠ [] → ∃ (b : BatchSetup) (v : BatchSetup.Slots), b.plan = q ∧ b.Finish v w ∧
    ∀ (i : Nat) (v' : client.Verdict) (st : Option server.Status), vs.val[i]? = some v' → v.2.1.val[i]? = some st →
      (v' = .Allow → (∀ it, p.items.val[i]? = some it → Known it) → work.verdict.concealed = false → ¬ IsDenial st) ∧
      (v' = .DenyPolicy ∨ v' = .DenyCeiling → IsDenial st ∨ (b.opFallback = st ∧ st ≠ none) ∨ ∃ c ∈ q.operation.val, CheckBlocked s m a false c)

/-- **Each item of a partial batch gets the status its offer promised.** -/
theorem partial_answer {op vs} (known : Described c.catalog) (same : Unchanged world c s a) (canon : ∀ r ∈ a.rules.val, Canonical r.scope)
    (valid : ValidMappings c.catalog aliases) (judged : Judged c.catalog call under aliases)
    (kept : KeptUnder under world c call a.credential (.Partial op vs)) {out} (h : Answer Bound call aliases ⟨s, a⟩ out) :
    ∃ m p q r, Called c.catalog call m ∧ FullBodyUnder JsonBody c.catalog m call under (some p) ∧ FullBody JsonBody c.catalog m call aliases (some q) ∧
      (out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts}) ∧ ItemsAgree s a m p q vs r := by
  obtain ⟨m, called, p, bound, apart, each⟩ := kept
  obtain ⟨q, r, bound', prep, eq⟩ := same_call known same.1 valid called bound h
  have pair := judged m (called_mem called).1 (called_mem called).2 p q bound bound'
  refine ⟨m, p, q, r, called, bound, bound', eq, prep, fun work w fresh batch items => ?_⟩
  obtain ⟨key, _, denial, _, mode, part, region, _, ⟨none_, _⟩ | ⟨_, pass⟩⟩ := batch
  · exact (items none_).elim
  obtain ⟨v, ⟨sts, stat, ruled⟩, finish⟩ := partial_statuses (b := ⟨work, s, a, m, q, key, denial, region, mode⟩)
    (part.mpr ((apart_partial bound').mp ((apart_across pair).mp apart))) pass
  have start : v.2.1.val = sts := by rw [stat]; change work.statuses.val ++ sts = sts; rw [fresh]; rfl
  refine ⟨_, v, rfl, finish, fun i v' st hv hs => ?_⟩
  rw [start] at hs
  have iv := (List.getElem?_eq_some_iff.mp hv).1
  have ii : i < p.items.val.length := by rw [each.length_eq]; exact iv
  have ij : i < q.items.val.length := by rw [← pair.items.length_eq]; exact ii
  have promise := PlanPairs.each_at each (List.getElem?_eq_getElem ii) hv
  have slot := PlanPairs.each_at pair.items (List.getElem?_eq_getElem ii) (List.getElem?_eq_getElem ij)
  obtain ⟨raw, u, law, _, rfl⟩ := PlanPairs.each_at ruled (List.getElem?_eq_getElem ij) hs
  have mj := List.getElem_mem ij
  have across := item_across pair slot
  refine ⟨fun e told openOp => ?_, fun e => ?_⟩
  · obtain ⟨_, _, named, _, permitted⟩ := promise.1 e
    have clear := permitted_cleared same across.2 permitted
    have no := (allowed_item canon (fun c mc => clear c (List.mem_append_right _ mc)) (named_across slot named (told _ (List.getElem?_eq_getElem ii))) law).1
    exact fallback_not_denial (p := BatchSetup.frame ⟨work, s, a, m, q, key, denial, region, mode⟩ (BatchSetup.start ⟨work, s, a, m, q, key, denial, region, mode⟩)) openOp no _ u
  · have ⟨k, mk, blocked⟩ : ∃ k ∈ q.operation.val ++ q.items.val[i].checks.val, ∀ item, CheckBlocked s m a item k := by
      rcases e with e | e
      · exact rejected_blocked same across.1 (promise.2.1 e)
      · exact beyond_blocked across.1 (promise.2.2 e)
    rcases List.mem_append.mp mk with mk | mk
    · exact .inr (.inr ⟨k, mk, blocked _⟩)
    · obtain ⟨_, _, denied, _⟩ := refused_item mk (blocked _) law
      unfold ItemFallback
      cases hfb : BatchSetup.opFallback ⟨work, s, a, m, q, key, denial, region, mode⟩ with
      | none => exact .inl denied
      | some fb =>
        dsimp only
        rw [ite_eq_left (.inl denied)]
        exact .inr (.inl ⟨rfl, nofun⟩)

/-- What each verdict of an offer says about the answer `out` the server gives the same call. The client
    bound its plan `under` what it was told of the call's aliases, the server with the `aliases` it verified. -/
def Agrees (cat : descriptor.Catalog) (call : request.Call) (under : alias.Aliases) (aliases : Mappings) (s : server.Server) (a : server.Authority) (out : Reply) : client.Offer → Prop
  | .Atomic v => ∃ r, (out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts}) ∧
      (v = .Allow → ∃ m p q, Called cat call m ∧ FullBodyUnder JsonBody cat m call under (some p) ∧ p.invalid = false ∧ FullBody JsonBody cat m call aliases (some q) ∧
        ∃ work, Unhindered s a m p q work r) ∧
      (v = .DenyPolicy ∨ v = .DenyCeiling → ∃ m q, Called cat call m ∧ FullBody JsonBody cat m call aliases (some q) ∧ Barred s a m q r)
  | .Partial _ vs => ∃ m p q r, Called cat call m ∧ FullBodyUnder JsonBody cat m call under (some p) ∧ FullBody JsonBody cat m call aliases (some q) ∧
      (out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts}) ∧ ItemsAgree s a m p q vs r

theorem kept_agrees {o out} (known : Described c.catalog) (same : Unchanged world c s a) (canon : ∀ r ∈ a.rules.val, Canonical r.scope)
    (valid : ValidMappings c.catalog aliases) (judged : Judged c.catalog call under aliases)
    (kept : KeptUnder under world c call a.credential o) (h : Answer Bound call aliases ⟨s, a⟩ out) : Agrees c.catalog call under aliases s a out o := by
  cases o with
  | Partial op vs => exact partial_answer known same canon valid judged kept h
  | Atomic v =>
    have plain : ∃ r : Reply, out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts} := by
      obtain ⟨r, _, eq⟩ := h; exact ⟨r, eq⟩
    cases v with
    | Allow =>
      obtain ⟨m, p, q, r, called, bound, proper, bound', free, eq⟩ := allowed_answer known same canon valid judged kept h
      exact ⟨r, eq, fun _ => ⟨m, p, q, called, bound, proper, bound', free⟩, fun e => by rcases e with e | e <;> cases e⟩
    | DenyPolicy =>
      obtain ⟨m, q, r, called, bound, eq, barred⟩ := refused_answer known same (.inl rfl) valid judged kept h
      exact ⟨r, eq, nofun, fun _ => ⟨m, q, called, bound, barred⟩⟩
    | DenyCeiling =>
      obtain ⟨m, q, r, called, bound, eq, barred⟩ := refused_answer known same (.inr rfl) valid judged kept h
      exact ⟨r, eq, nofun, fun _ => ⟨m, q, called, bound, barred⟩⟩
    | Defer | Conditional | Unloaded =>
      obtain ⟨r, eq⟩ := plain
      exact ⟨r, eq, nofun, fun e => by rcases e with e | e <;> cases e⟩

open AdviceDelivered History ProjectionServer
open ServerHistory (Current Held)

/-- A pinned caller's answer to one call, and what any offer kept from the same rules says of it. -/
theorem pinned_agrees {world : World} {c : client.Advice} (known : Described c.catalog) {i : Installation} {s : server.Server} {caller : server.Caller} {revision : Str} {pin : server.Pin}
    {call : request.Call} {under : alias.Aliases} {aliases : Mappings} (current : Current i s) (inv : Invocation s caller)
    (pinned : server.Server.pin s caller revision = .ok (.Ok pin)) (input : CallInput i call aliases) (same : Unchanged world c s pin.authority)
    (valid : ValidMappings c.catalog aliases) (judged : Judged c.catalog call under aliases) :
    ∃ reply, server.point.Pin.authorize_with_aliases pin call aliases = .ok reply ∧
      ∀ o, KeptUnder under world c call caller.credential o → Agrees c.catalog call under aliases s pin.authority reply o := by
  have checked : Pinned s caller revision (.Ok pin) := by
    obtain ⟨_, _, go, rfl, only⟩ := Grants.pin current.2 inv revision
    cases Result.ok.inj (go.symm.trans pinned)
    exact (only _).mpr rfl
  have fields := pinned_fields checked
  obtain ⟨reply, answer, only, _⟩ := (Authorization.Reusable.of_held (Held.of_pinned current inv checked)).calls call aliases input
  refine ⟨reply, answer, fun o promise => ?_⟩
  have law := (only reply).mpr rfl
  have shape : pin = ⟨s, pin.authority⟩ := by rw [← fields.2.1]
  rw [shape] at law
  rw [← fields.2.2.2.2.2.1] at promise
  exact kept_agrees known same (pinned_usable current.2 inv checked).scopes valid judged promise law

/-- **§§1.1, 4.3, 4.4. The whole chain, client and server, over the wire.** Start a client on any descriptors and run
    any finite list of events on replies the server encoded. A caller of that server, whose rules are still those the
    client's snapshots recorded, then asks the client about any call and sends the server the same bytes. Both functions
    return, and every verdict the client gave is what the server's answer does. -/
theorem offer_agrees {world : World} (coherent : Coherent world) (cat : descriptor.Catalog) (session : Str) (retention : client.Retention)
    (events : List ClientDecoded.Event) (faithful : Faithful world cat events) :
    ∃ inputs initial, List.Forall₂ ClientDecoded.Decodes events inputs ∧ client.Client.new cat session retention = .ok initial ∧
      ∀ start, initial = .Ok start → ∃ outputs last, Trace (Executes ClientHistory.call) start inputs outputs last ∧
        (InMemory last.history.val → ∀ (now : freshness.Timestamp) (maximum : context.Profile) (call : request.Call) (i : Installation) (s : server.Server)
          (caller : server.Caller) (revision : Str) (pin : server.Pin),
          Current i s → Invocation s caller → server.Server.pin s caller revision = .ok (.Ok pin) → CallInput i call (Vec.new _) →
          Unchanged world ⟨last.catalog, last.history, now, maximum⟩ s pin.authority →
          ∃ offer reply, client.Advice.offer ⟨last.catalog, last.history, now, maximum⟩ call caller.credential = .ok offer ∧
            server.point.Pin.authorize_with_aliases pin call (Vec.new _) = .ok reply ∧
            (∀ o, offer = .Ok o → Agrees last.catalog call Hintless.Plainly (Vec.new _) s pin.authority reply o) ∧
            ∀ m ∈ last.catalog.methods.val, ∀ p q, FullBodyUnder JsonBody last.catalog m call Hintless.Plainly (some p) →
              FullBody JsonBody last.catalog m call (Vec.new _) (some q) → p = q ∧ ∀ it ∈ p.items.val, Known it) := by
  obtain ⟨inputs, initial, read, run, rest⟩ := delivered_offer coherent cat session retention events faithful
  refine ⟨inputs, initial, read, run, fun start eq => ?_⟩
  obtain ⟨outputs, last, trace, known, serve⟩ := rest start eq
  refine ⟨outputs, last, trace, fun room now maximum call i s caller revision pin current inv pinned input same => ?_⟩
  obtain ⟨offer, went, _, kept⟩ := serve room now maximum call caller.credential
  obtain ⟨reply, answer, agrees⟩ := pinned_agrees (c := ⟨last.catalog, last.history, now, maximum⟩) known current inv pinned input same (no_aliases _) (plain_judged known call)
  exact ⟨offer, reply, went, answer, fun o e => agrees o (kept o e), fun m mem p q => plain_same known mem⟩

/-- **The same with aliases.** The client was given hints about the call's aliases and the server the aliases its
    host verified. Whatever the hints left open, so long as they do not contradict the aliases, every verdict the
    client gave is what the server's answer does. -/
theorem hinted_agrees {world : World} (coherent : Coherent world) (cat : descriptor.Catalog) (session : Str) (retention : client.Retention)
    (events : List ClientDecoded.Event) (faithful : Faithful world cat events) :
    ∃ inputs initial, List.Forall₂ ClientDecoded.Decodes events inputs ∧ client.Client.new cat session retention = .ok initial ∧
      ∀ start, initial = .Ok start → ∃ outputs last, Trace (Executes ClientHistory.call) start inputs outputs last ∧
        (InMemory last.history.val → ∀ (now : freshness.Timestamp) (maximum : context.Profile) (call : request.Call) (i : Installation) (s : server.Server)
          (caller : server.Caller) (revision : Str) (pin : server.Pin) (hints : Slice alias.AliasHint) (aliases : Mappings),
          Current i s → Invocation s caller → server.Server.pin s caller revision = .ok (.Ok pin) → CallInput i call aliases →
          Unchanged world ⟨last.catalog, last.history, now, maximum⟩ s pin.authority →
          ValidMappings last.catalog aliases → PlanNames.Targets (.Advisory hints) → Consistent last.catalog call hints aliases →
          (Alias.ValidHints last.catalog hints.val → ∀ m ∈ last.catalog.methods.val, ∀ p,
            request.bind_with_aliases last.catalog m call (.Advisory hints) = .ok (.Ok p) → Breadth (AllChecks p) < UScalarTy.Usize.size) →
          ∃ offer reply, client.Advice.offer_with_aliases ⟨last.catalog, last.history, now, maximum⟩ call caller.credential hints = .ok offer ∧
            server.point.Pin.authorize_with_aliases pin call aliases = .ok reply ∧
            ∀ o, offer = .Ok o → Agrees last.catalog call (.Advisory hints) aliases s pin.authority reply o) := by
  obtain ⟨inputs, initial, read, run, rest⟩ := delivered_state cat session retention events faithful
  refine ⟨inputs, initial, read, run, fun start eq => ?_⟩
  obtain ⟨outputs, last, trace, held⟩ := rest start eq
  refine ⟨outputs, last, trace, fun room now maximum call i s caller revision pin hints aliases current inv pinned input same valid targets agree fits => ?_⟩
  obtain ⟨offer, went, _, kept⟩ := delivered_hints coherent held room now maximum call caller.credential hints targets fits
  obtain ⟨reply, answer, agrees⟩ := pinned_agrees (c := ⟨last.catalog, last.history, now, maximum⟩) held.known current inv pinned input same valid
    (hinted_judged held.known targets input.targets agree)
  exact ⟨offer, reply, went, answer, fun o e => agrees o (kept o e)⟩

#print axioms kept_agrees
#print axioms offer_agrees
#print axioms hinted_agrees
end AuthzProof.AdviceAgreed
