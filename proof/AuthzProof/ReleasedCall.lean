module
public import AuthzProof.ReleasedListing
public import AuthzProof.ItemPlaces

/-! §4.3. **What a release proves.** The safety of the whole library in one statement: from descriptor bytes, policy, caller, request bytes
    and evidence, to a call the handler may run. Whatever permission the method declares for that request has been granted. -/

@[expose] public section
open Aeneas.Bounded authz server.flow
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.Released
open Enforcement Gives SchemaRules Grants Binder
open Authorization (Bound)

variable {s : server.Server} {a : server.Authority} {m : descriptor.Method} {plan : request.Plan}

/-- What was granted does not depend on the key a refusal would have named. -/
theorem granted_within {c} {cs : List request.Check} {P : request.Check → Prop} (all : ∀ k ∈ cs, P k) (h : GuardsEnforced.Within c cs)
    (same : ∀ (k : request.Check) x, P k → P {k with reported := x}) : P c := by
  obtain ⟨k, mk, e⟩ := h
  exact e ▸ same k c.reported (all k mk)

/-- A call whose permission is decided elsewhere waits for that decision. -/
theorem policy_answered {domain id work denial E ready rest} (kind : work = .HandlerPolicy id ∨ work = .DeploymentPolicy id)
    (consumed : Consume Resumes E (.Ok (PolicyWork a domain work denial)) (.Ok (.Ready ready)) rest) : ∃ used, E = used ++ rest ∧ Evidence.Policy id a.revision .Allowed ∈ used := by
  obtain ⟨used, split, consumed⟩ := history_used consumed
  obtain ⟨f, _, final, all⟩ := through consumed ⟨nofun, fun item yes => by cases item <;> exact Bool.noConfusion yes, fun t mt n mn => by cases List.mem_singleton.mp mt; cases mn⟩
  refine ⟨used, split, ?_⟩
  rcases all 0 _ (Nat.zero_le 0) rfl with ⟨q, before, after, skip⟩ | ⟨e, me, q, q', before, _, h⟩
  · by_cases no : q.verdict.refused = true
    · have reasoned := before.sound ⟨nofun, fun item yes => by cases item <;> exact Bool.noConfusion yes, fun t mt n mn => by cases List.mem_singleton.mp mt; cases mn⟩
      exact (final.granted ⟨after.refused no, after.caused none (reasoned.refused no)⟩).elim
    · unfold Skippable at skip
      rw [ite_eq_right no] at skip
      rcases kind with rfl | rfl <;> exact (skip.1 rfl).elim
  · have revision : q.revision = a.revision := before.revision
    unfold AppliesFor at h
    rcases kind with rfl | rfl <;> cases e <;> dsimp only [TaskFor] at h
    all_goals first
      | cases h; done
      | obtain ⟨rfl, rev, rfl, _⟩ := h.passed; rw [← revision, ← rev]; exact me

/-- What the plan's checks satisfy, each declared permission that applies to the request satisfies. -/
theorem declared_requires {msg : request.Message} {under : alias.Aliases} {plan : request.Plan} {cat : descriptor.Catalog} {base}
    (made : FullPlan m msg under base) (fin : Finalized RootText cat m msg base plan) {P : request.Check → Prop} {Q : Std.Usize → request.Check → Prop}
    (ops : ∀ c ∈ plan.operation.val, P c) (items : ∀ (i : Std.Usize) it, plan.items.val[i.val]? = some it → ∀ c ∈ it.checks.val, Q i c)
    (same : ∀ (k : request.Check) x, P k → P {k with reported := x}) (same' : ∀ i (k : request.Check) x, Q i k → Q i {k with reported := x}) :
    ∀ r ∈ m.requirements.val, (r.binding.per_item = true → ¬ IsEmptyBatch msg m) → PlanRequires.Requires msg m under r P Q := fun r mr given => by
  obtain ⟨id, finished, _, rfl, kept⟩ := AdviceAgreed.final_shape fin
  refine (PlanRequires.plan_requires made r mr given).mono (fun c w => granted_within ops w same) fun _ i c w => ?_
  obtain ⟨it, at_, w⟩ := w
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have at' := List.getElem?_eq_getElem (l := finished.val) (i := i.val) (by rw [← kept.length_eq]; exact lt)
  obtain ⟨_, e⟩ := PlanPairs.each_at kept at_ at'
  exact granted_within (fun k mk => items i _ at' k (by rw [e]; exact mk)) w (same' i)

/-- What stands behind a release of a method that declares its permissions. The request was read. Each declared permission that applies to it was
    granted on what the request names, for the call or, in a batch, for each request not reported as failed. So was everything else the plan checks,
    guards included, and every name to be listed. -/
def Declared (s : server.Server) (a : server.Authority) (call : request.Call) (aliases : Mappings) (used : List Evidence) (ready : Ready) (m : descriptor.Method) : Prop :=
  ∃ msg plan, ReadsBody JsonBody s.store.catalog.schema m call msg ∧ Bound s.store.catalog m call aliases (some plan) ∧
    (IsBatch m plan → plan.items.val ≠ []) ∧
    (∀ r ∈ m.requirements.val, (r.binding.per_item = true → ¬ IsEmptyBatch msg m) →
      PlanRequires.Requires msg m (.Verified aliases) r (fun c => Granted s a m used c ∨ Gone s a m plan used ready c)
        (fun i c => (∀ st, (i, st) ∉ ready.failed.val) → Granted s a m used c ∨ ∃ it, plan.items.val[i.val]? = some it ∧ GoneItem s a m used ready i it c)) ∧
    (∀ c ∈ plan.operation.val, Granted s a m used c ∨ Gone s a m plan used ready c) ∧
    (∀ (i : Std.Usize) it, plan.items.val[i.val]? = some it → (∀ st, (i, st) ∉ ready.failed.val) → ∀ c ∈ it.checks.val,
      Granted s a m used c ∨ GoneItem s a m used ready i it c) ∧
    ∀ n ∈ ready.selected.val, Listed s a m plan used n

/-- What stands behind a release, by who decides the method's permissions. The handler or the deployment decides by a yes under the name it was
    asked for, at the pinned revision. -/
def Proven (s : server.Server) (a : server.Authority) (call : request.Call) (aliases : Mappings) (used : List Evidence) (ready : Ready) (m : descriptor.Method) : Prop :=
  match m.disposition with
  | .Unimplemented => False
  | .Undeclared => Evidence.Policy m.rpc a.revision .Allowed ∈ used
  | .HandlerPolicy name => Evidence.Policy name a.revision .Allowed ∈ used
  | .Requirements => Declared s a call aliases used ready m

/-- Binding marks every check whose name cannot exist, and only items of a BatchDelete as allowing a missing resource. -/
theorem bound_marked {bytes service tags advisory lite cat m call aliases plan} (known : CatalogMeaning MethodReaders bytes service tags advisory lite (.Ok cat))
    (mm : m ∈ cat.methods.val) (h : Bound cat m call aliases (some plan)) : MarkedPlan m plan := by
  obtain ⟨msg, _, base, made, fin⟩ := h
  obtain ⟨_, items, _, rfl, kept⟩ := AdviceAgreed.final_shape fin
  have views : PlanPairs.Views False (fun _ _ _ _ => True) (fun _ => True) (.Verified aliases) (.Verified aliases) :=
    ⟨nofun, fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩
  have pair := PlanPairs.plan_pair views ⟨fun _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩ ((catalog_facts known).2.2.2.methods m mm) made made
  have each {cs : List request.Check} (h : List.Forall₂ (PlanPairs.Alike False fun _ _ _ _ => True) cs cs) : Marked cs := fun c mc => (List.forall₂_same.mp h c mc).marked
  have from_ (it) (mt : it ∈ items.val) : ∃ old ∈ base.items.val, ∃ bad, it = {old with invalid := bad} := by
    obtain ⟨j, lt, eq⟩ := List.getElem_of_mem mt
    have lt' : j < base.items.val.length := by rw [kept.length_eq]; exact lt
    obtain ⟨_, same⟩ := PlanPairs.each_at kept (List.getElem?_eq_getElem lt') (List.getElem?_eq_some_iff.mpr ⟨lt, eq⟩)
    exact ⟨_, List.getElem_mem lt', _, same⟩
  refine ⟨each pair.operation, fun it mt => ?_, fun it mt allow => ?_⟩
  · obtain ⟨old, mo, _, rfl⟩ := from_ it mt
    exact each (List.forall₂_same.mp pair.items _ mo).checks
  · obtain ⟨old, mo, _, rfl⟩ := from_ it mt
    exact ItemPlaces.item_allows made old mo allow

/-- The law for any answer the specification allows, over any catalog where binding marks a name that cannot exist. -/
theorem released_call {call aliases out E ready rest} (marks : ∀ m ∈ s.store.catalog.methods.val, ∀ plan, Bound s.store.catalog m call aliases (some plan) → MarkedPlan m plan)
    (answer : Answer Bound call aliases ⟨s, a⟩ out) (consumed : Consume Resumes E out (.Ok (.Ready ready)) rest) :
    ∃ used m, E = used ++ rest ∧ Scan.Lookup (fun m => m.rpc = call.rpc) s.store.catalog.methods.val (some m) ∧ Proven s a call aliases used ready m := by
  obtain ⟨r, routed, eq⟩ := answer
  obtain ⟨step, rfl⟩ : ∃ step, r = .Ok step := by
    cases r with
    | Ok step => exact ⟨step, rfl⟩
    | Err e => subst eq; cases consumed.1
  subst eq
  rcases routed with ⟨_, found, look, routed⟩ | ⟨_, bad⟩
  case inr => cases bad
  cases found with
  | none => obtain ⟨_, _, bad⟩ := routed; cases bad
  | some m =>
    dsimp only at routed
    suffices all : ∃ used, E = used ++ rest ∧ Proven s a call aliases used ready m from let ⟨used, split, h⟩ := all; ⟨used, m, split, look, h⟩
    unfold Route at routed
    unfold Proven
    cases disposed : m.disposition <;> rw [disposed] at routed <;> dsimp only at routed ⊢
    case Unimplemented => cases routed
    case Undeclared => obtain ⟨_, _, e⟩ := routed; cases e; exact policy_answered (.inr rfl) consumed
    case HandlerPolicy => obtain ⟨_, _, e⟩ := routed; cases e; exact policy_answered (.inl rfl) consumed
    obtain ⟨_, _, ⟨_, _, _, bad⟩ | ⟨_, bound, binds, prep⟩⟩ := routed
    · cases bad
    cases bound with
    | none => obtain ⟨_, _, bad⟩ := prep; cases bad
    | some plan =>
      have marked := marks m (Scan.First.mem (P := fun m : descriptor.Method => m.rpc = call.rpc) look) plan binds
      obtain ⟨used, split, some_, ops, items⟩ := released prep marked consumed
      obtain ⟨used', split', names⟩ := listed prep marked consumed
      cases List.append_cancel_right (split.symm.trans split')
      have ⟨msg, reads, base, made, fin⟩ := binds
      exact ⟨used, split, msg, plan, reads, binds, some_, declared_requires made fin ops (fun i it at_ c mc fine => (items i it at_ fine c mc).imp_right fun gone => ⟨it, at_, gone⟩) (fun _ _ h => h) (fun _ _ _ h => h), ops, items, names⟩

open Publication FromDescriptors Authorization in
/-- What the public functions say of a call, and of the evidence given for it, is what the specification allows. -/
theorem answered_by {i : Installation} {caller : server.Caller} (inputs : Inputs i caller) {revision : Str} {call : request.Call} {aliases : Mappings}
    (input : CallInput i call aliases) {pin reply} (run : PublicCall i caller revision call aliases = .ok (.served pin reply)) {observations out rest}
    (rep : HistoryRepresentation observations) (told : ObservationCalls observations reply out rest) :
    Interpreted i (.Ok pin.server.store.catalog) ∧ Answer Bound call aliases pin reply ∧ Consume Resumes observations reply out rest := by
  obtain ⟨initial, run', served, settles⟩ := authorize_exact inputs revision input
  cases Result.ok.inj (run.symm.trans run')
  obtain ⟨final, remaining, calls, _, only, _⟩ := settles pin reply rfl observations rep
  have same : out = final ∧ rest = remaining := by
    rcases reply with (ready' | p) | e
    · exact ⟨told.1.trans calls.1.symm, told.2.trans calls.2.symm⟩
    · exact RunsHistory.unique told calls
    · exact ⟨told.1.trans calls.1.symm, told.2.trans calls.2.symm⟩
  refine and_assoc.mp ⟨?_, (only _ _).mpr same⟩
  rcases (served _).mpr rfl with ⟨_, _, bad⟩ | ⟨_, desc, ⟨_, _, bad⟩ | ⟨_, created, ⟨_, _, bad⟩ | ⟨_, installed, ⟨_, _, bad⟩ | ⟨_, pinned, _, h, e⟩⟩⟩⟩
  · cases bad
  · cases bad
  · cases bad
  · cases bad
  · cases e
    refine ⟨?_, h⟩
    rw [(pinned_fields pinned).2.1]
    exact (invocation inputs desc created installed).1

open Publication FromDescriptors Authorization in
/-- **§4.3. No call is released without its permissions.** Install any descriptors and policy, pin any caller, send any bytes under any name, and
    resume the answer with any evidence. If the public functions release the call, its method is registered and what stands behind the release is
    what `Proven` says. -/
theorem release_proven {i : Installation} {caller : server.Caller} (inputs : Inputs i caller) {revision : Str} {call : request.Call} {aliases : Mappings}
    (input : CallInput i call aliases) {pin reply} (run : PublicCall i caller revision call aliases = .ok (.served pin reply)) {observations ready rest}
    (rep : HistoryRepresentation observations) (told : ObservationCalls observations reply (.Ok (.Ready ready)) rest) :
    ∃ used m, observations = used ++ rest ∧ Scan.Lookup (fun m => m.rpc = call.rpc) pin.server.store.catalog.methods.val (some m) ∧
      Proven pin.server pin.authority call aliases used ready m := by
  obtain ⟨known, answer, consumed⟩ := answered_by inputs input run rep told
  exact released_call (fun _ mm _ => bound_marked known mm) answer consumed

#print axioms release_proven
end AuthzProof.Released
