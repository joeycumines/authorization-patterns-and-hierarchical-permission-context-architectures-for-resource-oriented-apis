module
public import AuthzProof.Validated
public import AuthzProof.ReleasedCall
public import AuthzProof.ItemPlaces

/-! §4.3. **What a finding proves**, in one statement: from descriptor bytes, policy, caller, request bytes and evidence, to an answer that says
    something about the request or its resources. Whatever permission the method declares for that request was checked first. -/

@[expose] public section
open Aeneas.Bounded authz server.flow
set_option linter.deprecated.syntax false
set_option autoImplicit false

namespace AuthzProof.Released
open Enforcement Gives SchemaRules Grants Binder
open Authorization (Bound)

variable {s : server.Server} {a : server.Authority} {m : descriptor.Method} {plan : request.Plan}

/-- Nothing has been found so far, and nothing is held back. -/
def Unmarked (p : Pending) : Prop :=
  p.verdict = NoVerdict ∧ p.verdicts.val = [] ∧ p.refuse_after = none ∧ p.missing = false ∧ p.partial = false ∧ p.unbound = false ∧ p.invalid = false ∧ p.statuses.val = []

theorem Unmarked.passes {p : Pending} (u : Unmarked p) {st} : ¬ Preflights p (.Err st) := by
  obtain ⟨said, bare, later, missing, partial_, unbound, invalid, slots⟩ := u
  rintro (⟨⟨_, _, e⟩, _⟩ | ⟨_, ⟨⟨_, _, e, _⟩, _⟩ | ⟨_, ⟨_, e⟩ | ⟨_, ⟨⟨⟨_, _, veiled⟩, _⟩, _⟩ | ⟨_, h⟩⟩⟩⟩)
  · rw [said] at e; cases e
  · rw [later] at e; cases e
  · cases e
  · rw [said, bare] at veiled
    rcases veiled with e | ⟨_, m, _⟩ <;> [cases e; cases m]
  unfold Validates at h
  rw [partial_, unbound, invalid] at h
  rcases h with ⟨e, _⟩ | ⟨_, ⟨e, _⟩ | ⟨_, ⟨e, _⟩ | ⟨_, h⟩⟩⟩
  · rcases e with (e | ⟨_, _, m, _⟩) | ⟨_, e, _⟩
    · rw [missing] at e; cases e
    · rw [slots] at m; cases m
    · cases e
  iterate 2 cases e
  rw [slots] at h
  obtain ⟨_, _, _, e, _⟩ := h
  exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) e.symm

/-- A policy that decides elsewhere finds out nothing about the request. It says yes, or the call is refused, or the host is at fault. -/
theorem policy_answer {p : Pending} {e reply t} (u : Unmarked p) (one : p.tasks.val = [t]) (here : p.cursor.val = 0)
    (kind : ∃ id, t.work = .HandlerPolicy id ∨ t.work = .DeploymentPolicy id) (h : Resumes p e reply) :
    (∃ ready, reply = .Ok (.Ready ready)) ∨ Silent reply := by
  obtain ⟨⟨r, q⟩, ⟨t', at_, ap⟩, go⟩ := h
  rw [one, here] at at_; cases at_
  have told : r = .Ok () ∧ q = p ∨ ∃ st, r = .Err st ∧ ¬ Finding st := by
    have fault {x : ApplyResult} (e : x = HostFault p) : ∃ st, x.1 = .Err st ∧ ¬ Finding st := ⟨_, congrArg Prod.fst e, id⟩
    have report {name v outcome id} (h : PolicyReport p id name v outcome (r, q)) : r = .Ok () ∧ q = p ∨ ∃ st, r = .Err st ∧ ¬ Finding st := by
      cases r with
      | Ok u => exact .inl ⟨rfl, h.passed.2.2.2⟩
      | Err st =>
        refine .inr ⟨st, rfl, ?_⟩
        rcases h.refused.2 with ⟨_, _, _, _, _, _, said⟩ | same
        · exact fun f => f.allowed (said ▸ ⟨_, _, _, rfl⟩)
        · exact same ▸ fun f => f
    unfold AppliesFor at ap
    obtain ⟨id, kind | kind⟩ := kind <;> rw [kind] at ap <;> cases e
    all_goals first | exact report ap | exact .inr (fault ap)
  rcases told with ⟨rfl, rfl⟩ | ⟨st, rfl, silent⟩
  case inr => exact .inr ⟨_, go, silent⟩
  obtain ⟨i, up, j, next, h⟩ := go
  have over : 1 ≤ j.val := by rw [here] at up; exact Nat.le_trans (Nat.le_of_eq up.symm) next.forward
  match reply, h with
  | .Ok (.Ready ready), _ => exact .inl ⟨ready, rfl⟩
  | .Ok (.Pending _), ⟨_, lt, _⟩ => exact absurd (Nat.lt_of_lt_of_eq lt (congrArg List.length one)) (Nat.not_lt_of_le over)
  | .Err _, ⟨_, pre, _⟩ => exact (Unmarked.passes (p := {({q with cursor := i} : Pending) with cursor := j}) u pre).elim

theorem policy_silent {domain id work denial E st rest} (kind : work = .HandlerPolicy id ∨ work = .DeploymentPolicy id)
    (consumed : Consume Resumes E (.Ok (PolicyWork a domain work denial)) (.Err st) rest) : ¬ Finding st := by
  have ends (st) (h : (∃ ready, (.Err st : Reply) = .Ok (.Ready ready)) ∨ Silent (.Err st)) : ¬ Finding st := by
    rcases h with ⟨_, e⟩ | ⟨_, e, silent⟩ <;> cases e; exact silent
  generalize eq : PolicyWork a domain work denial = step at consumed
  cases step with
  | Ready _ => cases eq
  | Pending p =>
    have ⟨u, one, here⟩ : Unmarked p ∧ p.tasks.val = [TaskFor work denial] ∧ p.cursor.val = 0 := by cases eq; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
    generalize out : (.Err st : Reply) = reply at consumed
    cases (show Histories p E reply rest from consumed) with
    | waiting | released => cases out
    | refused use => cases out; exact ends _ (policy_answer u one here ⟨_, kind⟩ use)
    | advanced use _ => rcases policy_answer u one here ⟨_, kind⟩ use with ⟨_, e⟩ | ⟨_, e, _⟩ <;> cases e

/-- Check `c` was granted, or its resource is not there and the caller may know that. -/
def Checked (s : server.Server) (a : server.Authority) (m : descriptor.Method) (used : List Evidence) (c : request.Check) : Prop :=
  Granted s a m used c ∨ Vanished s a used c

/-- What stands behind a finding about a request. The request was read. Each declared permission that applies to it was checked on what the request
    names: for the call, and in a batch that succeeds or fails as one, for every item. So was everything else the plan checks, guards included.
    That a batch is empty, or that an item names nothing, is told only to a caller who holds the permissions everywhere under its parent. -/
def Examined (s : server.Server) (a : server.Authority) (call : request.Call) (aliases : Mappings) (used : List Evidence) (m : descriptor.Method) : Prop :=
  ∃ msg plan, ReadsBody JsonBody s.store.catalog.schema m call msg ∧ Bound s.store.catalog m call aliases (some plan) ∧
    (IsBatch m plan → plan.items.val = [] → EmptyTold s a m plan) ∧
    (∀ r ∈ m.requirements.val, (r.binding.per_item = true → ¬ IsEmptyBatch msg m) →
      PlanRequires.Requires msg m (.Verified aliases) r (Checked s a m used)
        (fun i c => ¬ IsPartial m plan → Checked s a m used c ∨ c.address = .Unbound ∧ ∃ it, plan.items.val[i.val]? = some it ∧ Told s a m plan it)) ∧
    (∀ c ∈ plan.operation.val, Checked s a m used c) ∧
    (¬ IsPartial m plan → ∀ it ∈ plan.items.val, ∀ c ∈ it.checks.val, Checked s a m used c ∨ c.address = .Unbound ∧ Told s a m plan it)

/-- Where a request in a batch creates a resource, it names no more than one parent, and the catalog knows the type. -/
theorem bound_sited {bytes service tags cat m call aliases plan} (known : CatalogMeaning MethodReaders bytes service tags false false (.Ok cat)) (mm : m ∈ cat.methods.val)
    (h : Bound cat m call aliases (some plan)) : ∀ it ∈ plan.items.val, Sited cat m it := by
  obtain ⟨msg, _, base, made, fin⟩ := h
  obtain ⟨_, items, _, rfl, kept⟩ := AdviceAgreed.final_shape fin
  intro it mt addr at_ creates
  obtain ⟨shape, typed⟩ := catalog_creates known m mm
  refine ⟨fun ⟨r, look, none_⟩ => ?_, fun t e => ?_⟩
  · obtain ⟨x, mx, same⟩ := typed addr at_ creates
    cases r with
    | some _ => cases none_
    | none => exact look x mx same
  · obtain ⟨j, lt, eq⟩ := List.getElem_of_mem mt
    have lt' : j < base.items.val.length := by rw [kept.length_eq]; exact lt
    obtain ⟨_, same⟩ := PlanPairs.each_at kept (List.getElem?_eq_getElem lt') (List.getElem?_eq_some_iff.mpr ⟨lt, eq⟩)
    exact ItemPlaces.creating_single shape (fun a e => ((catalog_facts known).2.2.2.methods m mm).2.2.2 a e) made at_ creates _ (List.getElem_mem lt') t (by rw [same] at e; exact e)

/-- The law for any answer the specification allows, over any catalog where a request that creates says where. -/
theorem validated_call {call aliases out E st rest} (marks : ∀ m ∈ s.store.catalog.methods.val, ∀ plan, Bound s.store.catalog m call aliases (some plan) → MarkedPlan m plan)
    (sited : ∀ m ∈ s.store.catalog.methods.val, ∀ plan, Bound s.store.catalog m call aliases (some plan) →
      ∀ it ∈ plan.items.val, Sited s.store.catalog m it) (answer : Answer Bound call aliases ⟨s, a⟩ out) (consumed : Consume Resumes E out (.Err st) rest) (found : Finding st) :
    ∃ used m, E = used ++ rest ∧ Scan.Lookup (fun m => m.rpc = call.rpc) s.store.catalog.methods.val (some m) ∧ m.disposition = .Requirements ∧
      Examined s a call aliases used m := by
  obtain ⟨r, routed, eq⟩ := answer
  -- The alerts that an error carries do not change what it says.
  obtain ⟨st, consumed, found⟩ : ∃ st, Consume Resumes E r (.Err st) rest ∧ Finding st := by
    cases r with
    | Ok step => subst eq; exact ⟨st, consumed, found⟩
    | Err e => subst eq; obtain ⟨e', rest'⟩ := consumed; cases e'; exact ⟨e, ⟨rfl, rest'⟩, found⟩
  have silent {e} (h : r = .Err e) (no : ¬ Finding e) : False := by subst h; cases consumed.1; exact no found
  rcases routed with ⟨_, found', look, routed⟩ | ⟨_, bad⟩
  case inr => exact (silent bad id).elim
  cases found' with
  | none => obtain ⟨_, denial, bad⟩ := routed; exact (silent bad fun f => f.allowed (issued_denial denial)).elim
  | some m =>
    dsimp only at routed
    suffices all : m.disposition = .Requirements ∧ ∃ used, E = used ++ rest ∧ Examined s a call aliases used m from let ⟨disposed, used, split, h⟩ := all; ⟨used, m, split, look, disposed, h⟩
    unfold Route at routed
    cases disposed : m.disposition <;> rw [disposed] at routed <;> dsimp only at routed
    case Unimplemented => exact (silent routed id).elim
    case Undeclared => obtain ⟨_, _, e⟩ := routed; cases e; exact (policy_silent (.inr rfl) consumed found).elim
    case HandlerPolicy => obtain ⟨_, _, e⟩ := routed; cases e; exact (policy_silent (.inl rfl) consumed found).elim
    obtain ⟨_, _, ⟨_, _, denial, bad⟩ | ⟨_, bound, binds, prep⟩⟩ := routed
    · exact (silent bad fun f => f.allowed (issued_denial denial)).elim
    cases bound with
    | none => obtain ⟨_, denial, bad⟩ := prep; exact (silent bad fun f => f.allowed (issued_denial denial)).elim
    | some plan =>
      have mm := Scan.First.mem (P := fun m : descriptor.Method => m.rpc = call.rpc) look
      obtain ⟨used, split, ops, empty, rest_⟩ := validated prep (marks m mm plan binds) consumed found
      have items (whole : ¬ IsPartial m plan) it (mt : it ∈ plan.items.val) c (mc : c ∈ it.checks.val) :
          Checked s a m used c ∨ c.address = .Unbound ∧ Told s a m plan it := or_assoc.mpr (rest_ whole (sited m mm plan binds) it mt c mc)
      have ⟨msg, reads, base, made, fin⟩ := binds
      exact ⟨rfl, used, split, msg, plan, reads, binds, empty,
        declared_requires made fin ops (fun i it at_ c mc whole => (items whole it (List.mem_of_getElem? at_) c mc).imp_right fun ⟨no, told⟩ => ⟨no, it, at_, told⟩)
          (fun _ _ h => h) (fun _ _ _ h => h), ops, items⟩

open Publication FromDescriptors Authorization in
/-- **§4.3. No finding is revealed before every permission.** Install any descriptors and policy, pin any caller, send any bytes under any name, and
    resume the answer with any evidence. If the public functions answer INVALID_ARGUMENT, NOT_FOUND, ALREADY_EXISTS or ABORTED, the method is
    registered, declares its permissions, and what stands behind the answer is what `Examined` says. -/
theorem finding_examined {i : Installation} {caller : server.Caller} (inputs : Inputs i caller) {revision : Str} {call : request.Call} {aliases : Mappings}
    (input : CallInput i call aliases) {pin reply} (run : PublicCall i caller revision call aliases = .ok (.served pin reply)) {observations st rest}
    (rep : HistoryRepresentation observations) (told : ObservationCalls observations reply (.Err st) rest) (found : Finding st) :
    ∃ used m, observations = used ++ rest ∧ Scan.Lookup (fun m => m.rpc = call.rpc) pin.server.store.catalog.methods.val (some m) ∧
      m.disposition = .Requirements ∧ Examined pin.server pin.authority call aliases used m := by
  obtain ⟨known, answer, consumed⟩ := answered_by inputs input run rep told
  exact validated_call (fun _ mm _ => bound_marked known mm) (fun _ mm _ => bound_sited known mm) answer consumed found

#print axioms finding_examined
end AuthzProof.Released
