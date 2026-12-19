module
public import AuthzProof.Server
public import AuthzProof.Policy

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof
open core.slice.iter

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace AuthzProof.ServerFlow

def domainOf (srv : server.Server) : name.Text :=
  match srv.catalog.service with
  | none => (Str.ofBytes []).bytes
  | some service => service

def emptyText : name.Text := (Str.ofBytes []).bytes

def vec1 {α : Type} (x : α) : alloc.vec.Vec α :=
  ⟨[x], by change (1 : Nat) < 18446744073709551616; decide⟩

def vec0 {α : Type} : alloc.vec.Vec α :=
  ⟨[], by change (0 : Nat) < 18446744073709551616; decide⟩

def vec2 {α : Type} (x y : α) : alloc.vec.Vec α :=
  ⟨[x, y], by change (2 : Nat) < 18446744073709551616; decide⟩

abbrev usizeZero : Std.Usize := ⟨0, by decide⟩

def targetIsResource (t : descriptor.Target) : Prop :=
  match t with
  | .Resource _ => True
  | _ => False

private theorem new_vec0 {α : Type} : alloc.vec.Vec.new α = vec0 (α := α) := rfl

private theorem push_new {α : Type} (x : α) :
    alloc.vec.Vec.push (alloc.vec.Vec.new α) x = .ok (vec1 x) := by
  rw [alloc.vec.Vec.push_eq_ok_iff]
  simp [alloc.vec.Vec.new, vec1]

private theorem push_vec0 {α : Type} (x : α) :
    alloc.vec.Vec.push (vec0 (α := α)) x = .ok (vec1 x) := by
  rw [alloc.vec.Vec.push_eq_ok_iff]
  rfl

private theorem push_vec1 {α : Type} (x y : α) :
    alloc.vec.Vec.push (vec1 x) y = .ok (vec2 x y) := by
  rw [alloc.vec.Vec.push_eq_ok_iff]
  rfl

private theorem patternClone (p : domain.Pattern) :
    domain.Pattern.Insts.CoreCloneClone.clone p = .ok p := by
  have hatom : ∀ a : domain.Atom, domain.Atom.Insts.CoreCloneClone.clone a = .ok a := by
    intro a
    cases a <;> simp [domain.Atom.Insts.CoreCloneClone.clone, textClone, bind_ok]
  have hcopy : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone p.atoms = .ok p.atoms :=
    alloc.vec.CloneVec.clone_eq_self_iff.mpr (fun x _ => hatom x)
  cases p with
  | mk atoms =>
    simp [domain.Pattern.Insts.CoreCloneClone.clone, hcopy, bind_ok]

private theorem maybe_push_item_filter_none (obs : alloc.vec.Vec server.Obligation) :
    server.maybe_push_item_filter obs none = .ok obs := rfl

abbrev readInput
    (rules : alloc.vec.Vec policy.Rule) (errors : policy.ErrorPolicy)
    (kind : server.ReadKind) (plan : request.Plan) (name1 effect : name.Name)
    (settled : Bool) (key : name.Text) (denial : server.Status)
    (isOpaque disclose : Bool) (extra : alloc.vec.Vec name.Text)
    (revision subject : name.Text) : server.Read :=
  { «name» := name1, effect := effect, settled := settled,
    revision := revision, subject := subject,
    predicates := alloc.vec.Vec.new name.Text,
    evaluations := alloc.vec.Vec.new policy.Evaluation,
    rules := rules, errors := errors, key := key, denial := denial,
    «opaque» := isOpaque, disclose_missing := disclose, kind := kind,
    allow_missing := plan.allow_missing, validate_only := plan.validate_only,
    invalid := plan.invalid, extra_keys := extra }

private theorem outcome_one_exact (effect : server.Effect) :
    server.Outcome.one effect =
      .ok ⟨vec1 effect, vec0⟩ := by
  unfold server.Outcome.one
  simp only [push_new, bind_ok]
  rfl

theorem authorize_invalid_aliases
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias)
    (invalid : alias.valid_for_catalog srv.catalog aliases = .ok false) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err (Handler.unavailable (domainOf srv))) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      invalid, bind_ok, Handler.fault]

theorem authorize_unknown_rpc
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (st : server.Status)
    (hvalid : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok none)
    (hstatus : server.Status.denied (domainOf srv) emptyText emptyText = .ok st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, emptyText, textFrom,
      textClone, textAsBytes, hvalid, bind_ok] at hlookup hstatus ⊢ <;>
    simp [hlookup, hstatus]

theorem authorize_undeclared
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method) (st : server.Status)
    (hvalid : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdisp : method.disposition = .Undeclared)
    (hstatus : server.Status.denied (domainOf srv) emptyText emptyText = .ok st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, emptyText, textFrom,
      textClone, textAsBytes, hvalid, bind_ok] at hlookup hstatus ⊢ <;>
    simp [hlookup, hstatus, hdisp]

theorem authorize_unimplemented
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method) (st : server.Status)
    (hvalid : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdisp : method.disposition = .Unimplemented)
    (hstatus : server.Status.unimplemented (domainOf srv) = .ok st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, emptyText, textFrom,
      textClone, textAsBytes, hvalid, bind_ok] at hlookup hstatus ⊢ <;>
    simp [hlookup, hstatus, hdisp]

theorem authorize_handler_policy_unregistered
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (policyName : name.Text) (st : server.Status)
    (hvalid : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdisp : method.disposition = .HandlerPolicy policyName)
    (hcontains : server.contains srv.handlers.policies policyName = .ok false)
    (hstatus : server.Status.denied (domainOf srv) emptyText emptyText = .ok st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, emptyText, textFrom,
      textClone, textAsBytes, hvalid, bind_ok] at hlookup hstatus ⊢ <;>
    simp [hlookup, hstatus, hdisp, hcontains]

theorem authorize_handler_policy_registered
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (policyName : name.Text)
    (hvalid : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdisp : method.disposition = .HandlerPolicy policyName)
    (hcontains : server.contains srv.handlers.policies policyName = .ok true) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Ok ⟨vec1 (server.Obligation.HandlerPolicy policyName),
        server.Step.Complete ⟨vec1 server.Effect.NoChange, vec0⟩⟩) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok] at hlookup ⊢ <;>
    simp [hlookup, hdisp, hcontains, textClone, push_new, outcome_one_exact]

theorem authorize_empty_requirements
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (st : server.Status)
    (hvalid : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdisp : method.disposition = .Requirements)
    (hkey : server.method_key method = .ok key)
    (hempty : alloc.vec.Vec.is_empty method.requirements = .ok true)
    (hstatus : server.Status.denied (domainOf srv) key emptyText = .ok st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, emptyText, textFrom,
      textClone, textAsBytes, hvalid, bind_ok] at hlookup hstatus hkey hempty ⊢ <;>
    simp [hlookup, hdisp, hkey, hempty, hstatus, bind_ok]

theorem authorize_empty_revision
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text)
    (hvalid : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdisp : method.disposition = .Requirements)
    (hkey : server.method_key method = .ok key)
    (hnonempty : alloc.vec.Vec.is_empty method.requirements = .ok false)
    (hrev : core.slice.Slice.is_empty revision.bytes = .ok true) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err (Handler.unavailable (domainOf srv))) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, bind_ok, Handler.fault, core.str.Str.as_bytes_eq_ok]

theorem authorize_effective_grants_error
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (error : policy.expand.PolicyError)
    (hvalid : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdisp : method.disposition = .Requirements)
    (hkey : server.method_key method = .ok key)
    (hnonempty : alloc.vec.Vec.is_empty method.requirements = .ok false)
    (hrev : core.slice.Slice.is_empty revision.bytes = .ok false)
    (hgrants : policy.expand.effective_grants srv.catalog srv.policy caller srv.projection =
      .ok (.Err error)) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err (Handler.unavailable (domainOf srv))) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, bind_ok, Handler.fault, core.str.Str.as_bytes_eq_ok]

theorem authorize_bind_error
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule)
    (error : request.DecodeError) (st : server.Status)
    (hvalid : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdisp : method.disposition = .Requirements)
    (hkey : server.method_key method = .ok key)
    (hnonempty : alloc.vec.Vec.is_empty method.requirements = .ok false)
    (hrev : core.slice.Slice.is_empty revision.bytes = .ok false)
    (hgrants : policy.expand.effective_grants srv.catalog srv.policy caller srv.projection =
      .ok (.Ok rules))
    (hbind : request.bind_with_aliases srv.catalog.schema method call.body aliases =
      .ok (.Err error))
    (hstatus : server.Status.denied (domainOf srv) key emptyText = .ok st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, emptyText, textFrom,
      textClone, textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hstatus hkey hnonempty hrev hgrants hbind ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hstatus, bind_ok, core.str.Str.as_bytes_eq_ok]

theorem authorize_batch_dispatch
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
    (boundaries : Slice store.Boundary)
    (hvalid : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdisp : method.disposition = .Requirements)
    (hkey : server.method_key method = .ok key)
    (hnonempty : alloc.vec.Vec.is_empty method.requirements = .ok false)
    (hrev : core.slice.Slice.is_empty revision.bytes = .ok false)
    (hgrants : policy.expand.effective_grants srv.catalog srv.policy caller srv.projection =
      .ok (.Ok rules))
    (hbind : request.bind_with_aliases srv.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hbatch : server.is_batch method plan = .ok true)
    (hbnd : server.Server.boundaries srv = .ok boundaries) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      server.authorize_batch srv.catalog method plan caller (alloc.vec.Vec.deref rules)
        boundaries srv.errors srv.handlers (domainOf srv) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hbnd ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hbnd, bind_ok, core.str.Str.as_bytes_eq_ok]

theorem authorize_empty_operation
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
    (st : server.Status)
    (hvalid : alias.valid_for_catalog srv.catalog aliases = .ok true)
    (hlookup : descriptor.Catalog.lookup srv.catalog call.rpc = .ok (some method))
    (hdisp : method.disposition = .Requirements)
    (hkey : server.method_key method = .ok key)
    (hnonempty : alloc.vec.Vec.is_empty method.requirements = .ok false)
    (hrev : core.slice.Slice.is_empty revision.bytes = .ok false)
    (hgrants : policy.expand.effective_grants srv.catalog srv.policy caller srv.projection =
      .ok (.Ok rules))
    (hbind : request.bind_with_aliases srv.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hbatch : server.is_batch method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok true)
    (hstatus : server.Status.denied (domainOf srv) key emptyText = .ok st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, emptyText, textFrom,
      textClone, textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hstatus hkey hnonempty hrev hgrants hbind hbatch hemptyop ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hemptyop, hstatus, bind_ok, core.str.Str.as_bytes_eq_ok]

/-! ## `authorize_pending_wildcard` -/

theorem authorize_pending_wildcard_zero_none
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (htrue : server.search_filter_check method check = .ok true)
    (hzero : chosen = usizeZero)
    (hfilter : method.item_filter = none) :
    server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
      .ok (.Ok ⟨vec1 (.FilterParents check.permission.key pattern),
        .Complete ⟨vec1 (.ListRange pattern), vec0⟩⟩) := by
  simp [server.Server.authorize_pending_wildcard, htrue, hzero, usizeZero, hfilter,
    textClone, patternClone, outcome_one_exact, bind_ok, new_vec0, push_vec0,
    maybe_push_item_filter_none]

theorem authorize_pending_wildcard_zero_filter
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (filter : descriptor.Permission)
    (htrue : server.search_filter_check method check = .ok true)
    (hzero : chosen = usizeZero)
    (hfilter : method.item_filter = some filter) :
    server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
      .ok (.Ok ⟨vec2 (.FilterParents check.permission.key pattern) (.FilterItems filter.key),
        .Complete ⟨vec1 (.ListRange pattern), vec0⟩⟩) := by
  simp [server.Server.authorize_pending_wildcard, htrue, hzero, usizeZero, hfilter,
    textClone, patternClone, outcome_one_exact, bind_ok, new_vec0, push_vec0, push_vec1,
    server.maybe_push_item_filter]

theorem authorize_pending_wildcard_resource_ok
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (resource : name.Text) (filterPassed : Bool)
    (hsearch : server.search_filter_check method check = .ok filterPassed)
    (hnz : filterPassed = true → chosen ≠ usizeZero)
    (htarget : check.target = .Resource resource)
    (hcontains : server.contains_rpc method srv.handlers.wildcard_gets = .ok true) :
    server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
      .ok (.Ok ⟨vec1 (.Resolve check.permission.key pattern),
        .Complete ⟨vec1 .NoChange, vec0⟩⟩) := by
  cases filterPassed with
  | false =>
    simp [server.Server.authorize_pending_wildcard, hsearch, htarget,
      descriptor.Target.is_resource, hcontains,
      textClone, patternClone, outcome_one_exact, bind_ok, new_vec0, push_vec0]
  | true =>
    have hnz' : chosen ≠ usizeZero := hnz rfl
    simp [server.Server.authorize_pending_wildcard, hsearch, hnz', usizeZero, htarget,
      descriptor.Target.is_resource, hcontains,
      textClone, patternClone, outcome_one_exact, bind_ok, new_vec0, push_vec0]

theorem authorize_pending_wildcard_resource_denied
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (resource : name.Text) (filterPassed : Bool) (st : server.Status)
    (hsearch : server.search_filter_check method check = .ok filterPassed)
    (hnz : filterPassed = true → chosen ≠ usizeZero)
    (htarget : check.target = .Resource resource)
    (hcontains : server.contains_rpc method srv.handlers.wildcard_gets = .ok false)
    (hdenial : server.check_denial domain1 check = .ok st) :
    server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
      .ok (.Err st) := by
  cases filterPassed with
  | false =>
    simp [server.Server.authorize_pending_wildcard, hsearch, htarget,
      descriptor.Target.is_resource, hcontains, hdenial, bind_ok]
  | true =>
    have hnz' : chosen ≠ usizeZero := hnz rfl
    simp [server.Server.authorize_pending_wildcard, hsearch, hnz', usizeZero, htarget,
      descriptor.Target.is_resource, hcontains, hdenial, bind_ok]

theorem authorize_pending_wildcard_denied
    (srv : server.Server) (method : descriptor.Method) (check : request.Check)
    (chosen : Std.Usize) (pattern : domain.Pattern) (domain1 : name.Text)
    (filterPassed : Bool) (st : server.Status)
    (hsearch : server.search_filter_check method check = .ok filterPassed)
    (hnz : filterPassed = true → chosen ≠ usizeZero)
    (htarget : ¬ targetIsResource check.target)
    (hdenial : server.check_denial domain1 check = .ok st) :
    server.Server.authorize_pending_wildcard srv method check chosen pattern domain1 =
      .ok (.Err st) := by
  rcases check with ⟨permission, target, supplied, reported, indirect, address⟩
  cases target with
  | Resource resource => simp [targetIsResource] at htarget
  | Root =>
    cases filterPassed with
    | false =>
      simp [server.Server.authorize_pending_wildcard, hsearch,
        descriptor.Target.is_resource, hdenial, bind_ok]
    | true =>
      have hnz' := hnz rfl
      simp [server.Server.authorize_pending_wildcard, hsearch, hnz', usizeZero,
        descriptor.Target.is_resource, hdenial, bind_ok]
  | Parent value =>
    cases filterPassed with
    | false =>
      simp [server.Server.authorize_pending_wildcard, hsearch,
        descriptor.Target.is_resource, hdenial, bind_ok]
    | true =>
      have hnz' := hnz rfl
      simp [server.Server.authorize_pending_wildcard, hsearch, hnz', usizeZero,
        descriptor.Target.is_resource, hdenial, bind_ok]
  | ParentOf value =>
    cases filterPassed with
    | false =>
      simp [server.Server.authorize_pending_wildcard, hsearch,
        descriptor.Target.is_resource, hdenial, bind_ok]
    | true =>
      have hnz' := hnz rfl
      simp [server.Server.authorize_pending_wildcard, hsearch, hnz', usizeZero,
        descriptor.Target.is_resource, hdenial, bind_ok]

end AuthzProof.ServerFlow
