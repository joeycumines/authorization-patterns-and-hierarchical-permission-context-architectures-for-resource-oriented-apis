module
public import AuthzProof.AnswerBatch
public import AuthzProof.GrantRulesExact

/-! Any call is answered as the contract says (§4.3, §4.4). -/

@[expose] public section
open Aeneas.Bounded authz Std.Do
open core.slice.iter (Iter)
set_option linter.deprecated.syntax false
namespace AuthzProof.Answer
open Triple RequestTree Alternation
open Scan (First)
open CheckPreview Selectors Hierarchy Decision
attribute [local spec 1] RequestTree.any

/-- The value a step returned, kept as an equation. -/
theorem ran {α : Type} (f : Aeneas.Bounded.Result α) : ⦃⌜True⌝⦄ f ⦃⇓? r => ⌜f = .ok r⌝⦄ := partial_iff.mpr fun _ _ e => e

theorem bind_ran (a b c d) : ⦃⌜True⌝⦄ request.bind_with_aliases a b c d
    ⦃⇓? r => ⌜request.bind_with_aliases a b c d = .ok r⌝⦄ := ran _
theorem alias_spec (c as) : ⦃⌜True⌝⦄ alias.valid_for_catalog c as
    ⦃⇓? b => ⌜b = true ↔ ∀ a ∈ as.val, Alias.ValidAlias c a⌝⦄ := lawful (Alias.valid_for_catalog_iff c as)
theorem is_batch_spec (m plan) : ⦃⌜True⌝⦄ server.is_batch m plan
    ⦃⇓? b => ⌜b = true ↔ plan.items.val ≠ [] ∨ m.batch.isSome = true⌝⦄ :=
  lawful ⟨_, ServerScanTotals.is_batch_exact m plan, by simp⟩
theorem lookup_spec (c : descriptor.Catalog) (rpc : name.Text) : ⦃⌜True⌝⦄ descriptor.Catalog.lookup c rpc
    ⦃⇓? o => ⌜match o with
      | none => ∀ m ∈ c.methods.val, m.rpc ≠ rpc
      | some m => First (fun m => m.rpc = rpc) c.methods.val m⌝⦄ := by
  obtain ⟨o, h, s⟩ := Lookup.rpc c rpc
  refine lawful ⟨o, h, ?_⟩
  cases o with
  | none => exact fun m hm e => s m hm (congrArg Slice.val e)
  | some m => exact ⟨Slice.val_inj s.1, s.2.imp fun _ => .imp fun _ ⟨e, no⟩ => ⟨e, fun x hx e => no x hx (congrArg Slice.val e)⟩⟩

/-- The service names the domain before anything is checked. -/
theorem in_domain {α : Type} {srv : server.Server} {F : name.Text → Aeneas.Bounded.Result α} {Q : PostCond α Triple.Shape}
    (h : ⦃⌜True⌝⦄ F (ServerFlow.domainOf srv) ⦃Q⦄) : ⦃⌜True⌝⦄ (match srv.catalog.service with
      | none => do F (← name.Text.Insts.CoreConvertFromShared0Str.from (Str.ofBytes []))
      | some service => do F (← name.Text.Insts.CoreCloneClone.clone service)) ⦃Q⦄ := by
  unfold ServerFlow.domainOf at h
  cases e : srv.catalog.service <;> simp only [e] at h ⊢ <;> simpa only [textClone, textFrom, bind_ok] using h

section
variable (k : Case)

def Shares (plan : request.Plan) (chosen : Std.Usize) (b : Bool) : Prop := ∀ c, plan.operation.val[chosen.val]? = some c →
  (b = true ↔ ∀ d ∈ plan.operation.val, k.Open d → ServerHelpers.SameRequestTarget c.address d.address)

open scoped Classical in
def Extras (plan : request.Plan) (chosen : Std.Usize) (v : alloc.vec.Vec name.Text) : Prop :=
  ∀ before c rest, plan.operation.val = before ++ c :: rest → before.length = chosen.val →
    (∀ d ∈ before, ¬ k.Open d) → (∀ d ∈ rest, k.Open d → ServerHelpers.SameRequestTarget c.address d.address) →
    v.val = (rest.filter fun d => decide (k.Open d)).map fun d => d.permission.key

def WildcardAnswer (c : request.Check) (chosen : Std.Usize) (p : domain.Pattern) : Reply → Prop :=
  When (SearchFilterP k.method c ∧ chosen.val = 0)
    (Case.Does (.FilterParents c.permission.key p :: k.filter) (.ListRange p)) <|
  When (TargetIsResource c.target ∧ k.Serves k.srv.handlers.wildcard_gets)
    (Case.Does [.Resolve c.permission.key p] .NoChange) <|
  Refuse (k.CheckDenial c)

def Facts (d : server.Read) (x : Bool × server.Read) : Prop := d.predicates.val = [] ∧ d.evaluations.val = [] →
  let rules := k.bearing d.name (d.key :: d.extra_keys.val)
  (x.1 = true ↔ ¬ ∃ r ∈ rules, ∃ p, r.predicate = some p ∧ p ∉ k.srv.handlers.predicates.val) ∧
  ∃ ps es, x.2 = { d with predicates := ps, evaluations := es } ∧
    (x.1 = true → ps.val = (rules.filterMap fun r => r.predicate).eraseDups ∧
      es.val = (rules.filter fun r => r.may_error).map fact)
end

theorem acted_spec (plan : request.Plan) (row) : ⦃⌜True⌝⦄ server.acted_on plan row
    ⦃⇓? n => ⌜n = match plan.target with | some (.Concrete n) => n | _ => row⌝⦄ := by
  unfold server.acted_on
  returned <;> simp_all

open scoped Classical in
theorem malformed_spec (plan : request.Plan) : ⦃⌜True⌝⦄ server.is_malformed plan
    ⦃⇓? b => ⌜b = (plan.invalid || decide (plan.target = some .Unbound))⌝⦄ := by
  unfold server.is_malformed
  returned <;> simp_all

theorem update_only_spec (plan : request.Plan) (c) : ⦃⌜True⌝⦄ server.reports_update_only plan c
    ⦃⇓? b => ⌜b = (plan.allow_missing && c.indirect)⌝⦄ := by
  unfold server.reports_update_only
  returned <;> simp_all

/-! ## From a case to its rule -/

section
variable {k : Case} {plan : request.Plan} {revision : Str} {c : request.Check} {at' : Std.Usize}

/-- A method with requirements, and a request that binds. -/
theorem planned {srv caller call revision aliases m rules plan r} (valid : ∀ a ∈ aliases.val, Alias.ValidAlias srv.catalog a)
    (found : First (fun m => m.rpc = call.rpc) srv.catalog.methods.val m) (kept : m.disposition = .Requirements)
    (some' : ¬ m.requirements.val.isEmpty = true) (rev : ¬ revision.bytes.val.isEmpty = true)
    (granted : ¬ Grants.Faulty srv.policy srv.catalog caller srv.projection ∧ Grants.Rules srv.policy srv.catalog caller rules.val)
    (bound : BodyPlan srv.catalog.schema m call.body aliases.val (some plan))
    (h : Case.Planned ⟨srv, caller, m, rules⟩ plan revision r) : Answered srv caller call revision aliases r := by
  refine .no (not_not_intro valid) <| .no (fun no => no m found.mem found.1) ⟨m, found, ?_⟩
  rw [kept]
  exact .no (by simpa using some') <| .no (by simpa using rev) <| .no granted.1 ⟨_, granted.2, _, bound, h⟩

theorem keyed {d key key' : name.Text} {s : List Std.U8} {st} (same : key' = key) (none : s = [])
    (h : ∃ r, Shown s r ∧ Denial d key' r st) : Denial d key [] st := same ▸ nameless none h

theorem wildcard_at {k : Case} {c chosen p r} {before : List request.Check} (len : before.length = UScalar.val chosen)
    (h : WildcardAnswer k c chosen p r) :
    (When (SearchFilterP k.method c ∧ before = [])
       (Case.Does (.FilterParents c.permission.key p :: k.filter) (.ListRange p)) <|
     When (TargetIsResource c.target ∧ k.Serves k.srv.handlers.wildcard_gets)
       (Case.Does [.Resolve c.permission.key p] .NoChange) <|
     Refuse (k.CheckDenial c)) r := by
  rwa [← List.length_eq_zero_iff, len]

theorem unbound_closed (h : c.address = .Unbound) : ¬ k.Open c := by simp [Case.Open, Case.View, MethodPreviewSemantics, h]
theorem missing_closed {ps} (h : c.address = .Missing ps) : ¬ k.Open c := by simp [Case.Open, Case.View, MethodPreviewSemantics, h]

/-- The first open check splits the request. -/
theorem residual {r} (first : FirstOpen k plan.operation.val 0 (some at')) (hc : plan.operation.val[at'.val]? = some c)
    (answer : ∀ before rest, plan.operation.val = before ++ c :: rest → before.length = at'.val → (∀ d ∈ before, ¬ k.Open d) →
      rest = plan.operation.val.drop (at'.val + 1) → match (generalizing := false) c.address with
        | .Wildcard p =>
          (Unless .Err (k.FirstDenial k.Open rest) <|
           When (SearchFilterP k.method c ∧ before = [])
             (Case.Does (.FilterParents c.permission.key p :: k.filter) (.ListRange p)) <|
           When (TargetIsResource c.target ∧ k.Serves k.srv.handlers.wildcard_gets)
             (Case.Does [.Resolve c.permission.key p] .NoChange) <|
           Refuse (k.CheckDenial c)) r
        | .Concrete target =>
          When (∀ d ∈ rest, k.Open d → d.address = .Concrete target) (k.ReadRow plan revision c rest target)
            (Refuse (k.CheckDenial c)) r
        | _ => False) {rest} : When (∃ c ∈ plan.operation.val, k.Open c) (k.Residual plan revision) rest r := by
  obtain ⟨_, ⟨c', hc', op⟩, before⟩ := first
  cases hc.symm.trans hc'
  have quiet : ∀ d ∈ plan.operation.val.take at'.val, ¬ k.Open d := fun d m => by
    obtain ⟨j, l, e⟩ := List.mem_iff_getElem.mp m
    rw [List.length_take] at l
    exact before j (Nat.zero_le _) (by omega) d (by rw [← e, List.getElem_take]; exact List.getElem?_eq_getElem _)
  exact .yes ⟨c, List.mem_of_getElem? hc, op⟩ ⟨_, c, _, (split_at hc).1, op, quiet,
    answer _ _ (split_at hc).1 (split_at hc).2 quiet rfl⟩

/-- Every open check asks for the row, or one does not. -/
theorem shares {before rest target} {b : Bool} (h : Shares k plan at' b) (split : plan.operation.val = before ++ c :: rest)
    (len : before.length = at'.val) (quiet : ∀ d ∈ before, ¬ k.Open d) (ha : c.address = .Concrete target) :
    b = true ↔ ∀ d ∈ rest, k.Open d → d.address = .Concrete target := by
  have same : ∀ d : request.Check, ServerHelpers.SameRequestTarget c.address d.address ↔ d.address = .Concrete target := fun d => by
    rw [ha]; cases d.address <;> simp [ServerHelpers.SameRequestTarget, eq_comm]
  rw [h c (by rw [split, ← len]; simp)]
  simp only [same, split, List.mem_append, List.mem_cons]
  constructor
  · exact fun h d m o => h d (.inr (.inr m)) o
  · rintro h d (m | rfl | m) o
    · exact (quiet d m o).elim
    · exact ha
    · exact h d m o

open scoped Classical in
/-- The demand for the row, and the refusal when a predicate it needs has no handler. -/
theorem row {rest : List request.Check} {target : name.Name} {d : server.Read} {x : Bool × server.Read} (_ : k.Open c)
    (facts : Facts k d x)
    (hextra : d.extra_keys.val = (rest.filter fun d => decide (k.Open d)).map fun d => d.permission.key)
    (clear : d.predicates.val = [] ∧ d.evaluations.val = []) (demand : k.Demand plan revision c d) (hname : d.name = target)
    (heffect : d.effect = match plan.target with | some (.Concrete n) => n | _ => target) (hsettled : d.settled = false)
    (hopaque : d.opaque = (plan.allow_missing && c.indirect)) (hmissing : d.disclose_missing = true ↔ k.ListsAbove c target)
    (hkind : d.kind = if k.method.server_streaming = true then .OpenStream else k.kind)
    (hinvalid : d.invalid = (plan.invalid || decide (plan.target = some .Unbound))) :
    (¬ x.1 = true → k.ReadRow plan revision c rest target (.Err x.2.denial)) ∧
    (x.1 = true → ∀ os : alloc.vec.Vec server.Obligation, os.val = .Predicate c.permission.key target :: k.filter →
      k.ReadRow plan revision c rest target (.Ok ⟨os, .Read x.2⟩)) := by
  obtain ⟨known, ps, es, same, got⟩ := facts clear
  rw [hname, demand.key, hextra] at known got
  obtain ⟨_, read⟩ := x
  subst same
  unfold Case.ReadRow
  refine ⟨fun no => .yes ?_ ⟨_, demand.denial, rfl⟩, fun yes os hos => .no (known.mp yes) ?_⟩
  · exact Classical.byContradiction fun h => no (known.mpr h)
  · obtain ⟨hp, he⟩ := got yes
    exact ⟨_, _, rfl, hos, rfl, { demand with }, hname, heffect, hsettled, hopaque, hp, he,
      by rw [Bool.eq_iff_iff, hmissing, decide_eq_true_iff], hkind, hinvalid, hextra⟩
end

theorem answered_spec (srv : server.Server) (caller : server.Caller) (call : request.Call) (revision : Str) (aliases)
    (regular : ∀ m ∈ srv.catalog.methods.val, ∀ r ∈ m.requirements.val, Alternation.Regular r.binding.patterns.val)
    (service : Authoring.ServiceBound srv.catalog)
    (binds : ∀ m ∈ srv.catalog.methods.val, ∀ r, request.bind_with_aliases srv.catalog.schema m call.body aliases = .ok r →
      BodyPlan srv.catalog.schema m call.body aliases.val (bound r)) :
    ⦃⌜True⌝⦄ server.Server.authorize_with_aliases srv caller call revision aliases
    ⦃⇓? r => ⌜Answered srv caller call revision aliases r⌝⦄ := by
  let K := fun (m : descriptor.Method) (rules : alloc.vec.Vec policy.Rule) => Case.mk srv caller m rules
  have bounds : ⦃⌜True⌝⦄ server.Server.boundaries srv ⦃⇓? B => ⌜∀ m rules, B.val = (K m rules).boundaries⌝⦄ :=
    partial_iff.mpr fun _ _ e m rules => of_ok (boundaries_spec (K m rules)) trivial e
  have batch : ∀ (m : descriptor.Method) (rules : alloc.vec.Vec policy.Rule) (B : Slice store.Boundary) (plan : request.Plan),
      ⦃⌜True⌝⦄ server.authorize_batch srv.catalog m plan caller rules.deref B srv.errors srv.handlers (ServerFlow.domainOf srv)
      ⦃⇓? r => ⌜B.val = Case.boundaries ⟨srv, caller, m, rules⟩ → Case.Batch ⟨srv, caller, m, rules⟩ plan r⌝⦄ :=
    fun m rules B plan => partial_iff.mpr fun _ _ e h => of_ok (batch_spec (K m rules) plan h regular) trivial e
  have zero : ∀ m rules plan, ⦃⌜True⌝⦄ server.Server.zero_match srv m plan (alloc.vec.Vec.deref rules) (ServerFlow.domainOf srv)
      ⦃⇓? r => ⌜(K m rules).ZeroMatch plan r⌝⦄ := fun m rules plan => zero_spec (K m rules) regular plan
  have settled : ∀ m rules plan, ⦃⌜True⌝⦄ server.Server.authorize_settled srv m plan rules caller revision (ServerFlow.domainOf srv)
      ⦃⇓? r => ⌜(K m rules).Settled plan revision r⌝⦄ := fun m rules plan => settled_spec (K m rules) plan revision
  have deny : ∀ c, ⦃⌜True⌝⦄ server.check_denial (ServerFlow.domainOf srv) c
      ⦃⇓? st => ⌜∀ m rules, (K m rules).CheckDenial c st⌝⦄ :=
    fun c => partial_iff.mpr fun _ _ e m rules => of_ok (denial_spec (K m rules) c) trivial e
  have credential : ∀ cs, ⦃⌜True⌝⦄ server.first_credential_denial cs caller (ServerFlow.domainOf srv)
      ⦃⇓? o => ⌜∀ m rules, Tells ((K m rules).FirstDenial (K m rules).Excluded cs.val) o⌝⦄ :=
    fun cs => partial_iff.mpr fun _ _ e m rules => of_ok (credential_spec (K m rules) cs) trivial e
  have static : ∀ m rules B cs, ⦃⌜True⌝⦄ server.first_static_denial m cs (alloc.vec.Vec.deref rules) B srv.errors (ServerFlow.domainOf srv)
      ⦃⇓? o => ⌜B.val = (K m rules).boundaries → Tells ((K m rules).FirstDenial (K m rules).Refused cs.val) o⌝⦄ :=
    fun m rules B cs => partial_iff.mpr fun _ _ e h => of_ok (static_spec (K m rules) h cs) trivial e
  have open' : ∀ m rules cs start, ⦃⌜True⌝⦄ server.pending_index_after m cs start (alloc.vec.Vec.deref rules) srv.errors
      ⦃⇓? o => ⌜FirstOpen (K m rules) cs.val start.val o⌝⦄ := fun m rules cs start => pending_spec (K m rules) cs start
  have open0 : ∀ m rules cs, ⦃⌜True⌝⦄ server.pending_index m cs (alloc.vec.Vec.deref rules) srv.errors
      ⦃⇓? o => ⌜FirstOpen (K m rules) cs.val 0 o⌝⦄ := fun m rules cs => by
    unfold server.pending_index; exact pending_spec (K m rules) cs _
  have shared : ∀ m rules plan chosen, ⦃⌜True⌝⦄ server.all_pending_share_target m plan chosen (alloc.vec.Vec.deref rules) srv.errors
      ⦃⇓? b => ⌜Shares (K m rules) plan chosen b⌝⦄ := fun m rules plan chosen => shared_spec (K m rules) plan chosen
  have extra : ∀ m rules plan chosen, ⦃⌜True⌝⦄ server.extra_pending_keys m plan chosen (alloc.vec.Vec.deref rules) srv.errors
      ⦃⇓? v => ⌜Extras (K m rules) plan chosen v⌝⦄ := fun m rules plan chosen => extra_spec (K m rules) plan chosen
  have report : ∀ rules c target, ⦃⌜True⌝⦄ server.Server.may_report_missing srv (alloc.vec.Vec.deref rules) c target
      ⦃⇓? b => ⌜∀ m, b = true ↔ (K m rules).ListsAbove c target⌝⦄ :=
    fun rules c target => partial_iff.mpr fun _ _ e m => of_ok (may_report_spec (K m rules) c target regular) trivial e
  have wild : ∀ m c chosen p, ⦃⌜True⌝⦄ server.Server.authorize_pending_wildcard srv m c chosen p (ServerFlow.domainOf srv)
      ⦃⇓? r => ⌜∀ rules, WildcardAnswer (K m rules) c chosen p r⌝⦄ :=
    fun m c chosen p => partial_iff.mpr fun _ _ e rules => of_ok (wildcard_spec (K m rules) c chosen p) trivial e
  have serves : ∀ m v, ⦃⌜True⌝⦄ server.contains_rpc m (alloc.vec.Vec.deref v) ⦃⇓? b => ⌜∀ rules, b = true ↔ (K m rules).Serves v⌝⦄ :=
    fun m v => partial_iff.mpr fun _ _ e rules => of_ok (serves_spec (K m rules) v) trivial e
  have filt : ∀ m os, ⦃⌜True⌝⦄ server.maybe_push_item_filter os (descriptor.Method.item_filter m)
      ⦃⇓? v => ⌜∀ rules, v.val = os.val ++ (K m rules).filter⌝⦄ :=
    fun m os => partial_iff.mpr fun _ _ e rules => of_ok (filter_spec (K m rules) os) trivial e
  have kind : ∀ m, ⦃⌜True⌝⦄ server.pending_kind m ⦃⇓? r => ⌜∀ rules, r = if m.server_streaming = true then .OpenStream else (K m rules).kind⌝⦄ :=
    fun m => partial_iff.mpr fun _ _ e rules => of_ok (pending_kind_spec (K m rules)) trivial e
  have facts : ∀ d : server.Read, ⦃⌜True⌝⦄ server.Read.require_facts d srv.handlers
      ⦃⇓? x => ⌜∀ m, Facts (K m d.rules) d x⌝⦄ :=
    fun d => partial_iff.mpr fun _ _ e m clear => of_ok (facts_spec (K m d.rules) d rfl clear) trivial e
  have grants := Grants.effective_spec srv.policy srv.catalog regular service caller srv.projection
  unfold server.Server.authorize_with_aliases
  dsimp only
  refine in_domain ?_
  returned [bounds, zero, settled, batch, grants, bind_ran, alias_spec, key_spec, is_batch_spec, missing_spec, lookup_spec,
    fault_spec, denied_spec, unimplemented_spec, deny, credential, static, open', open0, shared, extra, report, wild, serves, filt,
    kind, facts, acted_spec, malformed_spec, update_only_spec, contains_spec, revision_spec, one_spec]
  all_goals clear deny credential static open' open0 shared extra report wild serves filt kind facts bounds zero settled batch
  all_goals try intro answer
  all_goals try have valid := ‹_ ↔ ∀ a ∈ aliases.val, Alias.ValidAlias srv.catalog a›.mp ‹_›
  -- The request never reaches a plan.
  all_goals try exact .yes (mt ‹_ ↔ ∀ a ∈ aliases.val, Alias.ValidAlias srv.catalog a›.mpr ‹_›) ⟨_, ‹Fault _ _›, rfl⟩
  all_goals first
    | refine planned valid ‹First _ _ _› ‹_› ‹_› ‹_› ‹_› (binds _ (‹First _ srv.catalog.methods.val _›).mem _ ‹request.bind_with_aliases _ _ _ _ = _›) ?_
    | (refine .no (not_not_intro valid) ?_
       first
       | exact .yes ‹∀ m ∈ srv.catalog.methods.val, m.rpc ≠ call.rpc› ⟨_, nameless rfl ‹∃ r, _›, rfl⟩
       | (have found := ‹First _ srv.catalog.methods.val _›
          refine .no (fun no => no _ found.mem found.1) ⟨_, found, ?_⟩
          rw [‹descriptor.Method.disposition _ = _›]
          first
          | exact ⟨_, ‹Unserved _ _›, rfl⟩
          | exact ⟨_, nameless rfl ‹∃ r, _›, rfl⟩
          | exact .no (mt (‹_ ↔ _ ∈ (alloc.vec.Vec.deref srv.handlers.policies).val›).mpr ‹_›) ⟨_, nameless rfl ‹∃ r, _›, rfl⟩
          | exact .yes (‹_ ↔ _ ∈ (alloc.vec.Vec.deref srv.handlers.policies).val›.mp ‹_›) ⟨_, _, rfl, ‹_›, rfl, ‹_ ∧ _›⟩
          | exact .yes (by simpa using ‹(descriptor.Method.requirements _).val.isEmpty = true›) ⟨_, nameless rfl (‹_ = ServerHelpers.methodKeySpec _› ▸ ‹∃ r, _›), rfl⟩
          | (refine .no (by simpa using ‹¬ (descriptor.Method.requirements _).val.isEmpty = true›) ?_
             first
             | exact .yes (by simpa using ‹revision.bytes.val.isEmpty = true›) ⟨_, ‹Fault _ _›, rfl⟩
             | (refine .no (by simpa using ‹¬ revision.bytes.val.isEmpty = true›) ?_
                first
                | exact .yes ‹Grants.Faulty ..› ⟨_, ‹Fault _ _›, rfl⟩
                | exact .no (‹¬ Grants.Faulty .. ∧ _›).1 ⟨_, (‹¬ Grants.Faulty .. ∧ _›).2, none, binds _ found.mem (.Err _) ‹request.bind_with_aliases _ _ _ _ = _›, ⟨_, nameless rfl (‹_ = ServerHelpers.methodKeySpec _› ▸ ‹∃ r, _›), rfl⟩⟩))))
    | trace_state
  -- A batch.
  all_goals first
    | exact .yes ((‹_ ↔ _ ∨ Option.isSome _ = true›).mp ‹_›) (answer (‹∀ m rules, _ = (K m rules).boundaries› _ _))
    | refine .no (mt (‹_ ↔ _ ∨ Option.isSome _ = true›).mpr ‹¬ _›) ?_
  -- One request: what its method needs before any check.
  all_goals first
    | exact .yes (by simpa using ‹(request.Plan.operation _).val.isEmpty = true›)
        ⟨_, keyed ‹_ = ServerHelpers.methodKeySpec _› rfl ‹∃ r, _›, rfl⟩
    | refine .no (by simpa using ‹¬ (request.Plan.operation _).val.isEmpty = true›) ?_
  all_goals first
    | refine .no (fun h => ‹¬ core.option.Option.is_some _ = true› h.1) ?_
    | refine .no (fun h => h.2 ((‹∀ rules, _ ↔ (K _ rules).Serves srv.handlers.item_filters› _).mp ‹_›)) ?_
    | exact .yes ⟨‹core.option.Option.is_some _ = true›, mt (‹∀ rules, _ ↔ (K _ rules).Serves srv.handlers.item_filters› _).mpr ‹_›⟩
        ⟨_, ⟨_, head_index ‹_›, ‹∀ m rules, (K m rules).CheckDenial _ _› _ _⟩, rfl⟩
  -- The credential, names that resolved to nothing, and refusals by policy.
  all_goals first
    | exact .stop (‹∀ m rules, Tells ((K m rules).FirstDenial (K m rules).Excluded _) (some _)› _ _)
    | refine .go (‹∀ m rules, Tells ((K m rules).FirstDenial (K m rules).Excluded _) none› _ _) ?_
  all_goals first
    | exact .yes (‹_ ↔ Case.Missed _›.mp ‹_›) answer
    | refine .no (mt ‹_ ↔ Case.Missed _›.mpr ‹_›) ?_
  all_goals have bounded := ‹∀ m rules, _ = (K m rules).boundaries›
  all_goals first
    | exact .stop (‹_ → Tells ((K _ _).FirstDenial (K _ _).Refused _) (some _)› (bounded _ _))
    | refine .go (‹_ → Tells ((K _ _).FirstDenial (K _ _).Refused _) none› (bounded _ _)) ?_
  -- Nothing open.
  all_goals try
    refine .no ?_ answer
    rintro ⟨c, m, op⟩
    obtain ⟨j, l, e⟩ := List.mem_iff_getElem.mp m
    exact ‹FirstOpen _ _ 0 none› j (Nat.zero_le _) c (by rw [← e]; exact List.getElem?_eq_getElem l) op
  -- The first open check.
  all_goals
    have first' := ‹FirstOpen _ _ 0 (some _)›
    have opened := opens first' ‹(request.Plan.operation _).val[UScalar.val _]? = some _›
  all_goals try exact (unbound_closed ‹request.Check.address _ = _› opened).elim
  all_goals try exact (missing_closed ‹request.Check.address _ = _› opened).elim
  all_goals
    have addressed := ‹request.Check.address _ = _›
    refine residual first' ‹(request.Plan.operation _).val[UScalar.val _]? = some _› ?_
    rw [addressed]
    rintro before rest split len quiet rfl
    try have deny := ‹∀ m rules, (K m rules).CheckDenial _ _›
  all_goals first
    -- An open wildcard, alone or with another open check after it.
    | exact .go (none_after ‹_› ‹FirstOpen _ _ _ none›) (wildcard_at len (answer _))
    | (have next := ‹UScalar.val _ = UScalar.val _ + 1›
       have later := ‹FirstOpen _ _ (UScalar.val _) (some _)›
       exact .stop (some_after next later ‹_› (deny _ _)))
    -- A row, when every open check asks for it.
    | exact .no (mt (shares ‹Shares _ _ _ _› split len quiet addressed).mpr ‹¬ _›) ⟨_, deny _ _, rfl⟩
    | (refine .yes ((shares ‹Shares _ _ _ _› split len quiet addressed).mp ‹_›) ?_
       have together := (shares ‹Shares _ _ _ _› split len quiet addressed).mp ‹_›
       have learned := ‹∀ m, Facts (K m _) _ _›
       have keys := ‹Extras _ _ _ _› _ _ _ split len quiet fun d m o => by
         rw [addressed, together d m o]; exact rfl
       have listed := ‹∀ m, _ ↔ (K m _).ListsAbove _ _›
       have kinds := ‹∀ rules, (_ : server.ReadKind) = _›
       have demanded := row (revision := revision) opened (learned _) keys ⟨rfl, rfl⟩
         ⟨rfl, rfl, rfl, rfl, rfl, deny _ _, rfl, rfl⟩ rfl ‹_› rfl ‹_› (listed _) (kinds _) ‹_›
       first
       | exact demanded.1 ‹_›
       | (have filtered := ‹∀ rules, (_ : List server.Obligation) = _›
          have pushed := ‹(_ : List server.Obligation) = _ ++ [server.Obligation.Predicate _ _]›
          exact demanded.2 ‹_› _ (by rw [filtered, pushed]; rfl)))
end AuthzProof.Answer
