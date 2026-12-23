module
public import AuthzProof.AdviceEnforced
public import AuthzProof.AdviceDelivered
public import AuthzProof.KeyPatterns
public import AuthzProof.Authorization

/-! §§1.1, 4.3, 4.4. **The offer and the decision agree.** What a client was offered
    from one of the server's snapshots is what the server decides for the same bytes,
    while the caller's rules are those the snapshot was made from. -/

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

/-- An item the client was allowed is not denied. A valid one passes; at most its own name may be missing. -/
theorem allowed_item {out} (canon : ∀ r ∈ a.rules.val, Canonical r.scope) (all : ∀ c ∈ it.checks.val, Cleared s m a c)
    (named : ¬ Unnamed it) (h : ItemStatus s m region it a domain key out) :
    ¬ IsDenial out ∧ (it.invalid = false → out = none ∨ (∃ ranges, it.address = some (.Missing ranges)) ∧ out = some (Handler.absent domain)) := by
  rcases h with ⟨st, ⟨c, first, _⟩, _⟩ | ⟨_, ⟨unbound, _⟩ | ⟨_, ⟨missing, rfl⟩ | ⟨_, ⟨bad, rfl⟩ | ⟨_, rfl⟩⟩⟩⟩
  · have ok := all c first.mem
    exact (granted_open canon ok.granted ok.direct ok.settled ok.some_ ok.within first.1).elim
  · rcases unbound with bad | ⟨c, mc, bad⟩
    · exact (named bad).elim
    · have g := (all c mc).granted
      unfold Granted at g; rw [show c.address = .Unbound from bad] at g; exact g.elim
  · refine ⟨fun ⟨_, _, _, bad⟩ => (by cases bad), fun _ => ?_⟩
    rcases missing with own | ⟨c, mc, ranges, bad⟩
    · exact .inr ⟨own, rfl⟩
    · exact ((all c mc).settled ranges bad).elim
  · refine ⟨fun ⟨_, _, _, bad⟩ => (by cases bad), fun ok => ?_⟩
    rw [ok] at bad; cases bad
  · exact ⟨id, fun _ => .inl rfl⟩

/-- An item the client was refused is denied, over the first check that fails. -/
theorem refused_item {out c} (mc : c ∈ it.checks.val) (blocked : CheckBlocked s m a true c)
    (h : ItemStatus s m region it a domain key out) :
    ∃ st, out = some st ∧ IsDenial out ∧ ∃ first, Scan.First (CheckBlocked s m a true) it.checks.val first ∧ Denial.ForCheck domain first st := by
  rcases h with ⟨st, ⟨first, at_, denied⟩, rfl⟩ | ⟨open_, _⟩
  · exact ⟨st, rfl, denied_status denied, first, at_, denied⟩
  · exact (open_ c mc blocked).elim

/-- An allowed item leaves no policy work and keeps its place. -/
theorem allowed_schedule {i p out} (canon : ∀ r ∈ a.rules.val, Canonical r.scope) (all : ∀ c ∈ it.checks.val, Cleared s m a c)
    (errors : p.errors = s.errors) (h : ScheduleItem s a m i it p out) : out = .inl p := by
  obtain ⟨_, _, ⟨_, u, run, eq⟩ | ⟨_, rfl⟩⟩ := h
  · cases nothing_scheduled (fun c mc => by rw [errors]; exact granted_allowed _ canon (all c mc).granted (all c mc).direct (all c mc).settled (all c mc).some_) run
    exact eq
  · rfl
end

/-! ## Every item of a batch -/

section
variable {b : BatchSetup}

/-- A batch whose items succeed or fail apart gives each its own status, in order. -/
theorem partial_statuses {out} (apart : b.partialMode = true) (h : BatchSetup.NonemptyBatch b out) :
    ∃ v : BatchSetup.Slots, (∃ sts, v.2.1.val = b.start.2.1.val ++ sts ∧
      List.Forall₂ (fun it st => ItemStatus b.server b.method b.region it b.authority b.initial.domain b.key st) b.plan.items.val sts) ∧
      BatchSetup.Finish b v out := by
  unfold BatchSetup.NonemptyBatch at h
  suffices ∀ (its : List request.Item) n (v : BatchSetup.Slots), Pass b.Turn b.Finish n its v out → ∃ w : BatchSetup.Slots, (∃ sts, w.2.1.val = v.2.1.val ++ sts ∧
      List.Forall₂ (fun it st => ItemStatus b.server b.method b.region it b.authority b.initial.domain b.key st) its sts) ∧ BatchSetup.Finish b w out from
    this _ _ _ h
  intro its
  induction its with
  | nil => intro n v h; cases h with | endAt h => exact ⟨v, ⟨[], by simp, .nil⟩, h⟩
  | cons it its ih =>
    intro n v h
    cases h with
    | stop _ turn =>
      obtain ⟨_, _, ⟨⟨no, _⟩, _⟩ | ⟨_, _, _, _, _, _, _, _, _, bad⟩⟩ := turn
      · rw [apart] at no; cases no
      · cases bad
    | more _ turn rest =>
      obtain ⟨st, law, ⟨_, bad⟩ | ⟨_, statuses, grew, _, _, _, _, _, _, eq⟩⟩ := turn
      · cases bad
      cases eq
      obtain ⟨w, ⟨sts, same, each⟩, done⟩ := ih _ _ rest
      exact ⟨w, ⟨st :: sts, by rw [same]; change statuses.val ++ sts = _; rw [grew]; simp, .cons law each⟩, done⟩

/-- A batch decided as one passes whole when every item of it was allowed: nothing is denied and no policy work is left. -/
theorem allowed_batch {out} (canon : ∀ r ∈ b.authority.rules.val, Canonical r.scope) (errors : b.initial.errors = b.server.errors)
    (all : ∀ it ∈ b.plan.items.val, (∀ c ∈ it.checks.val, Cleared b.server b.method b.authority c) ∧ ¬ Unnamed it)
    (h : BatchSetup.NonemptyBatch b out) :
    ∃ v : BatchSetup.Slots, (∃ sts, v.2.1.val = b.start.2.1.val ++ sts ∧ sts.length = b.plan.items.val.length ∧ ∀ st ∈ sts, ¬ IsDenial st) ∧
      BatchSetup.AfterScheduling b (true, b.frame v) out := by
  unfold BatchSetup.NonemptyBatch at h
  have calm {it st} (m : it ∈ b.plan.items.val) (law : ItemStatus b.server b.method b.region it b.authority b.initial.domain b.key st) : ¬ IsDenial st := by
    exact (allowed_item canon (all it m).1 (all it m).2 law).1
  have screened : ∀ (its : List request.Item) n (v : BatchSetup.Slots), (∀ it ∈ its, it ∈ b.plan.items.val) → Pass b.Turn b.Finish n its v out →
      ∃ w : BatchSetup.Slots, (∃ sts, w.2.1.val = v.2.1.val ++ sts ∧ sts.length = its.length ∧ ∀ st ∈ sts, ¬ IsDenial st) ∧ BatchSetup.Finish b w out := by
    intro its
    induction its with
    | nil => intro n v _ h; cases h with | endAt h => exact ⟨v, ⟨[], by simp, rfl, by simp⟩, h⟩
    | cons it its ih =>
      intro n v sub h
      have here := sub it List.mem_cons_self
      cases h with
      | stop _ turn =>
        obtain ⟨_, law, ⟨⟨_, bad⟩, _⟩ | ⟨_, _, _, _, _, _, _, _, _, bad⟩⟩ := turn
        · exact (calm here law bad).elim
        · cases bad
      | more _ turn rest =>
        obtain ⟨st, law, ⟨_, bad⟩ | ⟨_, statuses, grew, _, _, _, _, _, _, eq⟩⟩ := turn
        · cases bad
        cases eq
        obtain ⟨w, ⟨sts, same, len, each⟩, done⟩ := ih _ _ (fun it m => sub it (List.mem_cons_of_mem _ m)) rest
        refine ⟨w, ⟨st :: sts, by rw [same]; change statuses.val ++ sts = _; rw [grew]; simp, by simp [len], fun x mx => ?_⟩, done⟩
        rcases List.mem_cons.mp mx with rfl | mx
        · exact calm here law
        · exact each x mx
  obtain ⟨v, statuses, result, scheduled, after⟩ := screened _ _ _ (fun _ m => m) h
  have still : ∀ (its : List request.Item) n, (∀ it ∈ its, it ∈ b.plan.items.val) →
      Pass (ScheduleItem b.server b.authority b.method) (fun q => (· = (true, q))) n its (b.frame v) result → result = (true, b.frame v) := by
    intro its
    induction its with
    | nil => intro n _ h; cases h with | endAt h => exact h
    | cons it its ih =>
      intro n sub h
      have clear := (all it (sub it List.mem_cons_self)).1
      cases h with
      | stop _ turn => cases allowed_schedule (p := b.frame v) canon clear errors turn
      | more _ turn rest => cases allowed_schedule (p := b.frame v) canon clear errors turn; exact ih _ (fun it m => sub it (List.mem_cons_of_mem _ m)) rest
  cases still _ _ (fun _ m => m) scheduled
  exact ⟨v, statuses, after⟩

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
      obtain ⟨_, _, ⟨_, eq⟩ | ⟨_, _, _, _, _, _, _, _, _, bad⟩⟩ := turn
      · cases eq; exact ⟨v, rfl⟩
      · cases bad
    | more _ turn rest =>
      rcases List.mem_cons.mp m with rfl | m
      · obtain ⟨st, law, ⟨_, bad⟩ | ⟨pass, _⟩⟩ := turn
        · cases bad
        · exact (pass ⟨whole, (refused_item mc blocked law).elim fun _ h => h.2.1⟩).elim
      · exact ih _ _ m rest
end

/-! ## The checks of the call are the server's own -/

/-- Every wildcard of a plan bound with no hints could be spelled, and no name in it is left to candidates. -/
theorem plan_shown {c : descriptor.Catalog} {d call p} (known : Described c) (mem : d ∈ c.methods.val)
    (made : FullBody JsonBody c d call (Vec.new _) (some p)) :
    ∀ k ∈ AllChecks p, CheckInput k ∧ PlanAddresses.Settled k.address := by
  obtain ⟨⟨_, _, _, _, _, desc⟩, live⟩ := known
  have facts := (catalog_facts desc).2.2.2
  obtain ⟨paths, named⟩ := catalog_method_inputs desc d mem
  have safe := bind_full_input facts live mem no_targets paths named (fun _ _ r => json_sound r) made
  obtain ⟨res, plan, bound, dec, law⟩ := bind_full_exact facts live d mem call (.Verified (Vec.new _)) no_targets paths named JsonBody
    (fun _ => json_exact c.schema d call.body) (fun _ _ reads => json_sound reads)
  cases (law _).mp made
  cases dec
  have run := (Hintless.bind_with_aliases _ _ _).trans bound
  obtain ⟨setOp, setItems⟩ := PlanAddresses.bound_settled run
  intro k m
  rcases List.mem_append.mp m with m | m
  · exact ⟨safe.operation k m, setOp k m⟩
  · obtain ⟨it, mi, mk⟩ := List.mem_flatMap.mp m
    exact ⟨safe.items it mi k mk, setItems it mi k mk⟩

/-- A check the client was allowed from these rules is clear before this server. -/
theorem check_cleared {s : server.Server} {a : server.Authority} {m c} (facts : CatalogFacts s.store.catalog) (input : CheckInput c)
    (settled : PlanAddresses.Settled c.address) (granted : Granted (Of s a) c) (direct : Direct m c) (deep : Patterned s.store.catalog c)
    (within : Selectors.Permits a.credential c.permission) : Cleared s m a c := by
  refine ⟨granted, direct, settled, fun q at_ => ?_, within⟩
  obtain ⟨e, me, p, mp, len⟩ := deep q at_
  by_cases empty : q.atoms.val = []
  · refine ⟨⟨Str.ofBytes [], Vec.new _⟩, .inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · rw [empty]; rfl
    · intro i hi; rw [empty] at hi; exact absurd hi (Nat.not_lt_zero _)
  · exact shown_stands (input.wild q at_) (len ▸ facts.brief e me p mp) empty

/-! ## The whole call -/

/-- The rules this client learned from, in any answer it may still use, are the ones this server holds for the caller. -/
def Unchanged (world : World) (c : client.Advice) (s : server.Server) (a : server.Authority) : Prop :=
  c.catalog = s.store.catalog ∧ ∀ fr ∈ c.history.val, ∀ b, world fr.stamp b → b = Of s a

theorem proves_here {world : World} {c : client.Advice} {s a t Φ} (same : Unchanged world c s a)
    (h : Proves world c.history.val c.now c.maximum t Φ) : Φ (Of s a) := by
  obtain ⟨fr, m, _, _, b, at_, holds⟩ := h
  exact same.2 fr m b at_ ▸ holds

variable {world : World} {c : client.Advice} {s : server.Server} {a : server.Authority} {call : request.Call} {m : descriptor.Method} {p : request.Plan}

theorem permitted_cleared {cs} (known : Described c.catalog) (same : Unchanged world c s a) (mem : m ∈ c.catalog.methods.val)
    (bound : FullBody JsonBody c.catalog m call (Vec.new _) (some p)) (sub : ∀ k ∈ cs, k ∈ AllChecks p)
    (h : Permitted world c m a.credential cs) : ∀ k ∈ cs, Cleared s m a k := by
  obtain ⟨within, t, proof⟩ := h
  have granted := proves_here same proof
  obtain ⟨_, _, _, _, _, desc⟩ := known.read
  intro k mk
  obtain ⟨input, settled⟩ := plan_shown known mem bound k (sub k mk)
  obtain ⟨ceiling, direct, deep⟩ := within k mk
  exact check_cleared (same.1 ▸ (catalog_facts desc).2.2.2) input settled (granted k mk) direct (same.1 ▸ deep) ceiling

/-- The server's own route through a call to a method that declares its permissions: it prepares
    the very plan the client judged, and reports the caller's alerts beside any refusal. -/
theorem same_plan {out} (known : Described c.catalog) (same : c.catalog = s.store.catalog) (called : Called c.catalog call m)
    (bound : FullBody JsonBody c.catalog m call (Vec.new _) (some p)) (h : Answer Bound call (Vec.new _) ⟨s, a⟩ out) :
    ∃ r, Prepare s a m p r ∧ out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts} := by
  obtain ⟨r, ⟨_, routed⟩ | ⟨bad, _⟩, eq⟩ := h
  case inr => exact (bad fun i h at_ => by simp [Vec.new] at at_).elim
  refine ⟨r, ?_, eq⟩
  obtain ⟨found, look, routed⟩ := routed
  change Scan.Lookup _ s.store.catalog.methods.val found at look
  rw [← same] at look
  cases look.unique called.1
  obtain ⟨⟨_, _, _, _, _, desc⟩, live⟩ := known
  have facts := (catalog_facts desc).2.2.2
  have mem : m ∈ c.catalog.methods.val := by have hit := called.1; rw [Scan.Lookup] at hit; exact hit.mem
  unfold Route at routed
  simp only [called.2] at routed
  obtain ⟨_, _, ⟨none_, _⟩ | ⟨_, plan, binds, routed⟩⟩ := routed
  · exact (facts.stated m mem called.2 none_).elim
  obtain ⟨paths, named⟩ := catalog_method_inputs desc m mem
  obtain ⟨_, _, _, _, law⟩ := bind_full_exact facts live m mem call (.Verified (Vec.new _)) no_targets paths named JsonBody
    (fun _ => json_exact c.catalog.schema m call.body) (fun _ _ reads => json_sound reads)
  change FullBody JsonBody s.store.catalog m call (Vec.new _) plan at binds
  rw [← same] at binds
  cases ((law _).mp binds).trans ((law _).mp bound).symm
  exact routed

/-- A plan's items succeed or fail apart exactly when the server treats them so. -/
theorem apart_partial (bound : FullBody JsonBody c.catalog m call (Vec.new _) (some p)) : AdviceOffer.Apart m p ↔ Enforcement.IsPartial m p := by
  obtain ⟨msg, _, base, made, fin⟩ := bound
  have flag : p.partial = true ↔ Binder.IsPartial m msg := by
    obtain ⟨_, _, _, _, _, _, _, _, part, _, _, _, _, _, _, _, _, _, _, _, _, _, _, selected, _, _, rfl⟩ := made
    unfold Finalized at fin
    cases at_ : m.address with
    | none => rw [at_] at fin; rw [fin]; exact selected
    | some _ => rw [at_] at fin; rcases fin with ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact selected
  unfold AdviceOffer.Apart Enforcement.IsPartial
  rw [flag]
  unfold Binder.IsPartial
  cases hb : m.batch with
  | none => simp
  | some cfg => cases part : cfg.partial <;> simp [part]

/-- What the server's work looks like once the whole call was allowed: no policy question is open. -/
structure Unhindered (s : server.Server) (a : server.Authority) (m : descriptor.Method) (p : request.Plan) (q : Pending) (out : Reply) : Prop where
  idle : q.tasks.val = []
  valid : q.invalid = true ↔ p.target = some .Unbound
  goes : AfterOuter s a m p q out
  batch : p.items.val ≠ [] → ∀ r, Batch q s a m p r → ∃ (b : BatchSetup) (v : BatchSetup.Slots), b.plan = p ∧
    v.2.1.val.length = p.items.val.length ∧ (∀ st ∈ v.2.1.val, ¬ IsDenial st) ∧ (b.frame v).tasks.val = [] ∧ b.AfterScheduling (true, b.frame v) r

/-- **An allowed call is one the server lets through.** It binds the same plan from the same bytes, finds no check to
    refuse and none left to ask the policy, and turns to the effects. -/
theorem allowed_answer {out} (known : Described c.catalog) (same : Unchanged world c s a) (canon : ∀ r ∈ a.rules.val, Canonical r.scope)
    (kept : Kept world c call a.credential (.Atomic .Allow)) (h : Answer Bound call (Vec.new _) ⟨s, a⟩ out) :
    ∃ m p q r, Called c.catalog call m ∧ FullBody JsonBody c.catalog m call (Vec.new _) (some p) ∧ Unhindered s a m p q r ∧
      out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts} := by
  obtain ⟨m, called, p, bound, apart, valid, _, named, some_, permitted⟩ := kept.1 rfl
  have mem : m ∈ c.catalog.methods.val := by have hit := called.1; rw [Scan.Lookup] at hit; exact hit.mem
  have clear := permitted_cleared known same mem bound (fun _ m => m) permitted
  obtain ⟨r, prep, eq⟩ := same_plan known same.1 called bound h
  have enough : IsBatch m p ∨ p.operation.val ≠ [] := by
    by_cases items : p.items.val = []
    · exact .inr fun none_ => some_ (by unfold AllChecks; rw [none_, items]; rfl)
    · exact .inl (.inl items)
  obtain ⟨k, _, invalid, bad, allow, _, idle, goes⟩ := allowed_prepare canon enough (fun c mc => clear c (List.mem_append_left _ mc)) prep
  refine ⟨m, p, _, r, called, bound, ⟨idle, ?_, goes, ?_⟩, eq⟩
  · exact bad.trans ⟨fun h => h.resolve_left (by rw [valid]; exact Bool.noConfusion), .inr⟩
  · intro items r batch
    obtain ⟨key, _, denial, _, mode, _, region, _, ⟨none_, _⟩ | ⟨_, pass⟩⟩ := batch
    · exact (items none_).elim
    have own : ∀ it ∈ p.items.val, (∀ c ∈ it.checks.val, Cleared s m a c) ∧ ¬ Unnamed it := fun it mi =>
      ⟨fun c mc => clear c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨it, mi, mc⟩)), named it mi⟩
    obtain ⟨v, ⟨sts, stat, len, calm⟩, after⟩ := allowed_batch (b := ⟨Outer s a k invalid allow, s, a, m, p, key, denial, region, mode⟩) canon rfl own pass
    have fresh : v.2.1.val = sts := by rw [stat]; rfl
    exact ⟨_, v, rfl, by rw [fresh, len], by rw [fresh]; exact calm, rfl, after⟩

/-- What the server does once some check of the call is known to fail: its own check that fails first is refused at once;
    otherwise an item's refusal is recorded, to be given as soon as the call's own checks are settled. -/
def Barred (s : server.Server) (a : server.Authority) (m : descriptor.Method) (p : request.Plan) (r : Reply) : Prop :=
  (∃ st first, r = .Err st ∧ Scan.First (CheckBlocked s m a false) p.operation.val first ∧ Denial.ForCheck (Grants.Domain s) first st) ∨
    ((∃ it ∈ p.items.val, ∃ c ∈ it.checks.val, CheckBlocked s m a true c) ∧ Prepare s a m p r ∧
      ∀ q w, Batch q s a m p w → ∃ (b : BatchSetup) (v : BatchSetup.Slots), b.plan = p ∧ w = b.deferred (b.frame v))

theorem blocked_barred {r k} (bound : FullBody JsonBody c.catalog m call (Vec.new _) (some p)) (apart : ¬ AdviceOffer.Apart m p)
    (mk : k ∈ AllChecks p) (blocked : ∀ item, CheckBlocked s m a item k) (prep : Prepare s a m p r) : Barred s a m p r := by
  rcases List.mem_append.mp mk with mk | mk
  · obtain ⟨st, e, first, at_, denied⟩ := refused_prepare mk (blocked _) prep
    exact .inl ⟨st, first, e, at_, denied⟩
  obtain ⟨it, mi, mc⟩ := List.mem_flatMap.mp mk
  refine .inr ⟨⟨it, mi, k, mc, blocked _⟩, prep, fun q w batch => ?_⟩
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
    (kept : Kept world c call a.credential (.Atomic v)) (h : Answer Bound call (Vec.new _) ⟨s, a⟩ out) :
    ∃ m p r, Called c.catalog call m ∧ FullBody JsonBody c.catalog m call (Vec.new _) (some p) ∧
      (out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts}) ∧ Barred s a m p r := by
  rcases denied with rfl | rfl
  · obtain ⟨m, called, p, bound, apart, k, mk, direct, t, proof⟩ := kept.2.1 rfl
    obtain ⟨r, prep, eq⟩ := same_plan known same.1 called bound h
    exact ⟨m, p, r, called, bound, eq, blocked_barred bound apart mk (fun _ => refused_blocked (proves_here same proof) direct) prep⟩
  · obtain ⟨m, called, p, bound, apart, k, mk, no⟩ := kept.2.2 rfl
    obtain ⟨r, prep, eq⟩ := same_plan known same.1 called bound h
    exact ⟨m, p, r, called, bound, eq, blocked_barred bound apart mk (fun _ => .inl no) prep⟩

/-- **Each item of a partial batch gets the status its offer promised.** An allowed item is not denied; a refused
    item is denied, unless one of the call's own checks already refuses the call. -/
theorem partial_answer {op vs} (known : Described c.catalog) (same : Unchanged world c s a) (canon : ∀ r ∈ a.rules.val, Canonical r.scope)
    (kept : Kept world c call a.credential (.Partial op vs)) {out} (h : Answer Bound call (Vec.new _) ⟨s, a⟩ out) :
    ∃ m p r, Called c.catalog call m ∧ FullBody JsonBody c.catalog m call (Vec.new _) (some p) ∧ Prepare s a m p r ∧
      (out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts}) ∧
      ∀ q w, q.statuses.val = [] → Batch q s a m p w → p.items.val ≠ [] → ∃ (b : BatchSetup) (v : BatchSetup.Slots), b.plan = p ∧ b.Finish v w ∧
        ∀ (i : Nat) (v' : client.Verdict) (st : Option server.Status), vs.val[i]? = some v' → v.2.1.val[i]? = some st →
          (v' = .Allow → ¬ IsDenial st) ∧ (v' = .DenyPolicy ∨ v' = .DenyCeiling → IsDenial st ∨ ∃ c ∈ p.operation.val, CheckBlocked s m a false c) := by
  obtain ⟨m, called, p, bound, apart, each⟩ := kept
  have mem : m ∈ c.catalog.methods.val := by have hit := called.1; rw [Scan.Lookup] at hit; exact hit.mem
  obtain ⟨r, prep, eq⟩ := same_plan known same.1 called bound h
  refine ⟨m, p, r, called, bound, prep, eq, fun q w fresh batch items => ?_⟩
  obtain ⟨key, _, denial, _, mode, part, region, _, ⟨none_, _⟩ | ⟨_, pass⟩⟩ := batch
  · exact (items none_).elim
  obtain ⟨v, ⟨sts, stat, ruled⟩, finish⟩ := partial_statuses (b := ⟨q, s, a, m, p, key, denial, region, mode⟩) (part.mpr ((apart_partial bound).mp apart)) pass
  have start : v.2.1.val = sts := by rw [stat]; change q.statuses.val ++ sts = sts; rw [fresh]; rfl
  refine ⟨_, v, rfl, finish, fun i v' st hv hs => ?_⟩
  rw [start] at hs
  obtain ⟨iv, ev⟩ := List.getElem?_eq_some_iff.mp hv
  obtain ⟨is_, es⟩ := List.getElem?_eq_some_iff.mp hs
  have ii : i < p.items.val.length := by rw [each.length_eq]; exact iv
  have promise := (List.forall₂_iff_get.mp each).2 i ii iv
  have law := (List.forall₂_iff_get.mp ruled).2 i ii is_
  simp only [List.get_eq_getElem, ev, es] at promise law
  have mi := List.getElem_mem ii
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨_, _, named, _, permitted⟩ := promise.1 e
    have clear := permitted_cleared known same mem bound (fun k mk => ?_) permitted
    · exact (allowed_item canon (fun c mc => clear c (List.mem_append_right _ mc)) named law).1
    · rcases List.mem_append.mp mk with mk | mk
      · exact List.mem_append_left _ mk
      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, mi, mk⟩)
  · have ⟨k, mk, blocked⟩ : ∃ k ∈ p.operation.val ++ p.items.val[i].checks.val, ∀ item, CheckBlocked s m a item k := by
      rcases e with e | e
      · obtain ⟨k, mk, direct, t, proof⟩ := promise.2.1 e
        exact ⟨k, mk, fun _ => refused_blocked (proves_here same proof) direct⟩
      · obtain ⟨k, mk, no⟩ := promise.2.2 e
        exact ⟨k, mk, fun _ => .inl no⟩
    rcases List.mem_append.mp mk with mk | mk
    · exact .inr ⟨k, mk, blocked _⟩
    · obtain ⟨_, _, denied, _⟩ := refused_item mk (blocked _) law
      exact .inl denied

/-- What each verdict of an offer says about the answer `out` the server gives the same call. -/
def Agrees (cat : descriptor.Catalog) (call : request.Call) (s : server.Server) (a : server.Authority) (out : Reply) : client.Offer → Prop
  | .Atomic v => ∃ r, (out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts}) ∧
      (v = .Allow → ∃ m p q, Called cat call m ∧ FullBody JsonBody cat m call (Vec.new _) (some p) ∧ Unhindered s a m p q r) ∧
      (v = .DenyPolicy ∨ v = .DenyCeiling → ∃ m p, Called cat call m ∧ FullBody JsonBody cat m call (Vec.new _) (some p) ∧ Barred s a m p r)
  | .Partial _ vs => ∃ m p r, Called cat call m ∧ FullBody JsonBody cat m call (Vec.new _) (some p) ∧ Prepare s a m p r ∧
      (out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts}) ∧
      ∀ q w, q.statuses.val = [] → Batch q s a m p w → p.items.val ≠ [] → ∃ (b : BatchSetup) (v : BatchSetup.Slots), b.plan = p ∧ b.Finish v w ∧
        ∀ (i : Nat) (v' : client.Verdict) (st : Option server.Status), vs.val[i]? = some v' → v.2.1.val[i]? = some st →
          (v' = .Allow → ¬ IsDenial st) ∧ (v' = .DenyPolicy ∨ v' = .DenyCeiling → IsDenial st ∨ ∃ c ∈ p.operation.val, CheckBlocked s m a false c)

theorem kept_agrees {o out} (known : Described c.catalog) (same : Unchanged world c s a) (canon : ∀ r ∈ a.rules.val, Canonical r.scope)
    (kept : Kept world c call a.credential o) (h : Answer Bound call (Vec.new _) ⟨s, a⟩ out) : Agrees c.catalog call s a out o := by
  cases o with
  | Partial op vs => exact partial_answer known same canon kept h
  | Atomic v =>
    have plain : ∃ r : Reply, out = match r with | .Ok _ => r | .Err e => .Err {e with alerts := a.alerts} := by
      obtain ⟨r, _, eq⟩ := h; exact ⟨r, eq⟩
    cases v with
    | Allow =>
      obtain ⟨m, p, q, r, called, bound, free, eq⟩ := allowed_answer known same canon kept h
      exact ⟨r, eq, fun _ => ⟨m, p, q, called, bound, free⟩, fun e => by rcases e with e | e <;> cases e⟩
    | DenyPolicy =>
      obtain ⟨m, p, r, called, bound, eq, barred⟩ := refused_answer known same (.inl rfl) kept h
      exact ⟨r, eq, nofun, fun _ => ⟨m, p, called, bound, barred⟩⟩
    | DenyCeiling =>
      obtain ⟨m, p, r, called, bound, eq, barred⟩ := refused_answer known same (.inr rfl) kept h
      exact ⟨r, eq, nofun, fun _ => ⟨m, p, called, bound, barred⟩⟩
    | Defer | Conditional | Unloaded =>
      obtain ⟨r, eq⟩ := plain
      exact ⟨r, eq, nofun, fun e => by rcases e with e | e <;> cases e⟩

open AdviceDelivered History ProjectionServer
open ServerHistory (Current Held)

/-- **§§1.1, 4.3, 4.4. The whole chain, client and server, over the wire.** Start a client on any descriptors and run
    any finite list of events on replies the server encoded. A caller of that server, whose rules are still those the
    client's snapshots recorded, then asks the client about any call and sends the server the same bytes. Both functions
    return, and every verdict the client gave is what the server's answer does. -/
theorem offer_agrees {world : World} (coherent : Coherent world) (cat : descriptor.Catalog) (session : Str) (retention : client.Retention)
    (events : List ClientDecoded.Event) (faithful : Faithful world cat events) :
    ∃ inputs initial, List.Forall₂ ClientDecoded.Decodes events inputs ∧ client.Client.new cat session retention = .ok initial ∧
      ∀ start, initial = .Ok start → ∃ outputs last, Trace (Executes ClientHistory.call) start inputs outputs last ∧
        ∀ (now : freshness.Timestamp) (maximum : context.Profile) (call : request.Call) (i : Installation) (s : server.Server)
          (caller : server.Caller) (revision : Str) (pin : server.Pin),
          Current i s → Invocation s caller → server.Server.pin s caller revision = .ok (.Ok pin) → CallInput i call (Vec.new _) →
          Unchanged world ⟨last.catalog, last.history, now, maximum⟩ s pin.authority →
          ∃ offer reply, client.Advice.offer ⟨last.catalog, last.history, now, maximum⟩ call caller.credential = .ok offer ∧
            server.point.Pin.authorize_with_aliases pin call (Vec.new _) = .ok reply ∧
            ∀ o, offer = .Ok o → Agrees last.catalog call s pin.authority reply o := by
  obtain ⟨inputs, initial, read, run, rest⟩ := delivered_offer coherent cat session retention events faithful
  refine ⟨inputs, initial, read, run, fun start eq => ?_⟩
  obtain ⟨outputs, last, trace, known, serve⟩ := rest start eq
  refine ⟨outputs, last, trace, fun now maximum call i s caller revision pin current inv pinned input same => ?_⟩
  obtain ⟨offer, went, _, kept⟩ := serve now maximum call caller.credential
  have checked : Pinned s caller revision (.Ok pin) := by
    obtain ⟨_, _, go, rfl, only⟩ := Grants.pin current.2 inv revision
    cases Result.ok.inj (go.symm.trans pinned)
    exact (only _).mpr rfl
  have fields := pinned_fields checked
  obtain ⟨reply, answer, only, _⟩ := (Authorization.Reusable.of_held (Held.of_pinned current inv checked)).calls call (Vec.new _) input
  refine ⟨offer, reply, went, answer, fun o e => ?_⟩
  have law := (only reply).mpr rfl
  have shape : pin = ⟨s, pin.authority⟩ := by rw [← fields.2.1]
  rw [shape] at law
  have promise := kept o e
  rw [← fields.2.2.2.2.2.1] at promise
  exact kept_agrees known same (pinned_usable current.2 inv checked).scopes promise law

#print axioms kept_agrees
#print axioms offer_agrees
#print axioms allowed_answer
#print axioms refused_answer
#print axioms partial_answer
end AuthzProof.AdviceAgreed
