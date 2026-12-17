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

private theorem new_vec0 {α : Type} : alloc.vec.Vec.new α = vec0 (α := α) := rfl

private theorem push_new {α : Type} (x : α) :
    alloc.vec.Vec.push (alloc.vec.Vec.new α) x = .ok (vec1 x) := by
  rw [alloc.vec.Vec.push_eq_ok_iff]
  simp [alloc.vec.Vec.new, vec1]

private theorem push_vec0 {α : Type} (x : α) :
    alloc.vec.Vec.push (vec0 (α := α)) x = .ok (vec1 x) := by
  rw [alloc.vec.Vec.push_eq_ok_iff]
  rfl

private theorem maybe_push_item_filter_none (obs : alloc.vec.Vec server.Obligation) :
    server.maybe_push_item_filter obs none = .ok obs := rfl

abbrev readInput
    (rules : alloc.vec.Vec policy.Rule) (errors : policy.ErrorPolicy)
    (kind : server.ReadKind) (plan : request.Plan) (name1 : name.Name)
    (denial : server.Status) (disclose : Bool) (extra : alloc.vec.Vec name.Text)
    (revision subject : name.Text) : server.Read :=
  { «name» := name1, revision := revision, subject := subject,
    predicates := (alloc.vec.Vec.new name.Text),
    evaluations := (alloc.vec.Vec.new policy.Evaluation),
    rules := rules, errors := errors, denial := denial,
    disclose_missing := disclose, kind := kind,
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
    (hbatch : server.is_batch method plan = .ok true) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      server.authorize_batch method plan caller (alloc.vec.Vec.deref rules)
        srv.errors srv.handlers (domainOf srv) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, bind_ok, core.str.Str.as_bytes_eq_ok]

theorem authorize_partial_dispatch
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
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
    (hpartial : server.is_partial method plan = .ok true) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      server.authorize_batch method plan caller (alloc.vec.Vec.deref rules)
        srv.errors srv.handlers (domainOf srv) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial, bind_ok, core.str.Str.as_bytes_eq_ok]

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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok true)
    (hstatus : server.Status.denied (domainOf srv) key emptyText = .ok st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, emptyText, textFrom,
      textClone, textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hstatus hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial, hemptyop, hstatus, bind_ok, core.str.Str.as_bytes_eq_ok]

theorem authorize_no_filter_credential_denial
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hfilter : method.item_filter = none)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok (some st)) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcred ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcred, core.option.Option.is_some, bind_ok, core.str.Str.as_bytes_eq_ok]

theorem authorize_no_filter_static_denial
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hfilter : method.item_filter = none)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok none)
    (hstatic : server.first_static_denial method plan (alloc.vec.Vec.deref rules)
      srv.errors (domainOf srv) = .ok (some st)) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcred hstatic ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcred, hstatic, core.option.Option.is_some, bind_ok, core.str.Str.as_bytes_eq_ok]

theorem authorize_no_filter_pending_none
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hfilter : method.item_filter = none)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok none)
    (hstatic : server.first_static_denial method plan (alloc.vec.Vec.deref rules)
      srv.errors (domainOf srv) = .ok none)
    (hpending : server.pending_index method plan (alloc.vec.Vec.deref rules) srv.errors =
      .ok none) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      server.Server.authorize_without_pending srv method plan rules caller revision
        (domainOf srv) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcred hstatic hpending ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcred, hstatic, hpending, core.option.Option.is_some, bind_ok, core.str.Str.as_bytes_eq_ok]
theorem authorize_no_filter_pending_unbound
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
    (chosen : Std.Usize) (check : request.Check) (st : server.Status) (shared : Bool)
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hfilter : method.item_filter = none)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok none)
    (hstatic : server.first_static_denial method plan (alloc.vec.Vec.deref rules)
      srv.errors (domainOf srv) = .ok none)
    (hpending : server.pending_index method plan (alloc.vec.Vec.deref rules) srv.errors =
      .ok (some chosen))
    (hcheck : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation chosen = .ok check)
    (haddr : check.address = .Unbound)
    (hshare : server.all_pending_share_target method plan chosen (alloc.vec.Vec.deref rules)
      srv.errors = .ok shared)
    (hdenial : server.check_denial (domainOf srv) check = .ok st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcred hstatic hpending hcheck haddr hshare hdenial ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcred, hstatic, hpending, hcheck, haddr, hshare, hdenial, core.option.Option.is_some, bind_ok, core.str.Str.as_bytes_eq_ok]
theorem authorize_no_filter_pending_concrete_denial
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
    (chosen : Std.Usize) (check : request.Check) (name1 : name.Name) (st : server.Status)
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hfilter : method.item_filter = none)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok none)
    (hstatic : server.first_static_denial method plan (alloc.vec.Vec.deref rules)
      srv.errors (domainOf srv) = .ok none)
    (hpending : server.pending_index method plan (alloc.vec.Vec.deref rules) srv.errors =
      .ok (some chosen))
    (hcheck : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation chosen = .ok check)
    (haddr : check.address = .Concrete name1)
    (hshare : server.all_pending_share_target method plan chosen (alloc.vec.Vec.deref rules)
      srv.errors = .ok false)
    (hdenial : server.check_denial (domainOf srv) check = .ok st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcred hstatic hpending hcheck haddr hshare hdenial ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcred, hstatic, hpending, hcheck, haddr, hshare, hdenial, core.option.Option.is_some, bind_ok, core.str.Str.as_bytes_eq_ok]
theorem authorize_no_filter_pending_concrete_refuse
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
    (chosen : Std.Usize) (check : request.Check) (name1 : name.Name)
    (kind : server.ReadKind) (extra : alloc.vec.Vec name.Text)
    (denial : server.Status) (disclose : Bool) (read : server.Read)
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hfilter : method.item_filter = none)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok none)
    (hstatic : server.first_static_denial method plan (alloc.vec.Vec.deref rules)
      srv.errors (domainOf srv) = .ok none)
    (hpending : server.pending_index method plan (alloc.vec.Vec.deref rules) srv.errors =
      .ok (some chosen))
    (hcheck : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation chosen = .ok check)
    (haddr : check.address = .Concrete name1)
    (hshare : server.all_pending_share_target method plan chosen (alloc.vec.Vec.deref rules)
      srv.errors = .ok true)
    (hkind : server.read_kind_for_maybe_custom method = .ok kind)
    (hextra : server.extra_pending_keys method plan chosen (alloc.vec.Vec.deref rules)
      srv.errors = .ok extra)
    (hdenial : server.check_denial (domainOf srv) check = .ok denial)
    (hdisclose : server.Server.may_report_missing srv (alloc.vec.Vec.deref rules) check name1 =
      .ok disclose)
    (hrequire : server.Read.require_facts
      (readInput rules srv.errors kind plan name1 denial disclose extra revision.bytes caller.subject_context)
      srv.handlers = .ok (false, read)) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err read.denial) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcred hstatic hpending hcheck haddr hshare hkind hextra hdenial hdisclose hrequire ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcred, hstatic, hpending, hcheck, haddr, hshare, hkind, hextra,
      hdenial, hdisclose, hrequire, core.option.Option.is_some, textFrom, textClone,
      nameClone, readInput, push_new, maybe_push_item_filter_none, bind_ok,
      core.str.Str.as_bytes_eq_ok]

theorem authorize_no_filter_pending_concrete_read
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
    (chosen : Std.Usize) (check : request.Check) (name1 : name.Name)
    (kind : server.ReadKind) (extra : alloc.vec.Vec name.Text)
    (denial : server.Status) (disclose : Bool) (read : server.Read)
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hfilter : method.item_filter = none)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok none)
    (hstatic : server.first_static_denial method plan (alloc.vec.Vec.deref rules)
      srv.errors (domainOf srv) = .ok none)
    (hpending : server.pending_index method plan (alloc.vec.Vec.deref rules) srv.errors =
      .ok (some chosen))
    (hcheck : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation chosen = .ok check)
    (haddr : check.address = .Concrete name1)
    (hshare : server.all_pending_share_target method plan chosen (alloc.vec.Vec.deref rules)
      srv.errors = .ok true)
    (hkind : server.read_kind_for_maybe_custom method = .ok kind)
    (hextra : server.extra_pending_keys method plan chosen (alloc.vec.Vec.deref rules)
      srv.errors = .ok extra)
    (hdenial : server.check_denial (domainOf srv) check = .ok denial)
    (hdisclose : server.Server.may_report_missing srv (alloc.vec.Vec.deref rules) check name1 =
      .ok disclose)
    (hrequire : server.Read.require_facts
      (readInput rules srv.errors kind plan name1 denial disclose extra revision.bytes caller.subject_context)
      srv.handlers = .ok (true, read)) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Ok ⟨vec1 (server.Obligation.Predicate check.permission.key name1), server.Step.Read read⟩) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcred hstatic hpending hcheck haddr hshare hkind hextra hdenial hdisclose hrequire ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcred, hstatic, hpending, hcheck, haddr, hshare, hkind, hextra,
      hdenial, hdisclose, hrequire, core.option.Option.is_some, textFrom, textClone,
      nameClone, readInput, push_new, maybe_push_item_filter_none, bind_ok,
      core.str.Str.as_bytes_eq_ok]

theorem authorize_no_filter_pending_wildcard
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
    (chosen : Std.Usize) (check : request.Check) (pattern : domain.Pattern)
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hfilter : method.item_filter = none)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok none)
    (hstatic : server.first_static_denial method plan (alloc.vec.Vec.deref rules)
      srv.errors (domainOf srv) = .ok none)
    (hpending : server.pending_index method plan (alloc.vec.Vec.deref rules) srv.errors =
      .ok (some chosen))
    (hcheck : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation chosen = .ok check)
    (haddr : check.address = .Wildcard pattern) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      server.Server.authorize_pending_wildcard srv method check chosen pattern (domainOf srv) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcred hstatic hpending hcheck haddr ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcred, hstatic, hpending, hcheck, haddr, core.option.Option.is_some, bind_ok, core.str.Str.as_bytes_eq_ok]
theorem authorize_filtered_credential_denial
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (filter : descriptor.Permission) (hfilter : method.item_filter = some filter)
    (hcontains : server.contains_rpc method (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok true)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok (some st)) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcontains hcred ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcontains, hcred, core.option.Option.is_some, bind_ok, core.str.Str.as_bytes_eq_ok]

theorem authorize_filtered_static_denial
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (filter : descriptor.Permission) (hfilter : method.item_filter = some filter)
    (hcontains : server.contains_rpc method (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok true)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok none)
    (hstatic : server.first_static_denial method plan (alloc.vec.Vec.deref rules)
      srv.errors (domainOf srv) = .ok (some st)) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcontains hcred hstatic ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcontains, hcred, hstatic, core.option.Option.is_some, bind_ok, core.str.Str.as_bytes_eq_ok]

theorem authorize_filtered_pending_none
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (filter : descriptor.Permission) (hfilter : method.item_filter = some filter)
    (hcontains : server.contains_rpc method (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok true)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok none)
    (hstatic : server.first_static_denial method plan (alloc.vec.Vec.deref rules)
      srv.errors (domainOf srv) = .ok none)
    (hpending : server.pending_index method plan (alloc.vec.Vec.deref rules) srv.errors =
      .ok none) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      server.Server.authorize_without_pending srv method plan rules caller revision
        (domainOf srv) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcontains hcred hstatic hpending ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcontains, hcred, hstatic, hpending, core.option.Option.is_some, bind_ok, core.str.Str.as_bytes_eq_ok]
theorem authorize_filtered_pending_unbound
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
    (chosen : Std.Usize) (check : request.Check) (st : server.Status) (shared : Bool)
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (filter : descriptor.Permission) (hfilter : method.item_filter = some filter)
    (hcontains : server.contains_rpc method (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok true)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok none)
    (hstatic : server.first_static_denial method plan (alloc.vec.Vec.deref rules)
      srv.errors (domainOf srv) = .ok none)
    (hpending : server.pending_index method plan (alloc.vec.Vec.deref rules) srv.errors =
      .ok (some chosen))
    (hcheck : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation chosen = .ok check)
    (haddr : check.address = .Unbound)
    (hshare : server.all_pending_share_target method plan chosen (alloc.vec.Vec.deref rules)
      srv.errors = .ok shared)
    (hdenial : server.check_denial (domainOf srv) check = .ok st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcontains hcred hstatic hpending hcheck haddr hshare hdenial ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcontains, hcred, hstatic, hpending, hcheck, haddr, hshare, hdenial, core.option.Option.is_some, bind_ok, core.str.Str.as_bytes_eq_ok]
theorem authorize_filtered_pending_concrete_denial
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
    (chosen : Std.Usize) (check : request.Check) (name1 : name.Name) (st : server.Status)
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (filter : descriptor.Permission) (hfilter : method.item_filter = some filter)
    (hcontains : server.contains_rpc method (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok true)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok none)
    (hstatic : server.first_static_denial method plan (alloc.vec.Vec.deref rules)
      srv.errors (domainOf srv) = .ok none)
    (hpending : server.pending_index method plan (alloc.vec.Vec.deref rules) srv.errors =
      .ok (some chosen))
    (hcheck : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation chosen = .ok check)
    (haddr : check.address = .Concrete name1)
    (hshare : server.all_pending_share_target method plan chosen (alloc.vec.Vec.deref rules)
      srv.errors = .ok false)
    (hdenial : server.check_denial (domainOf srv) check = .ok st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcontains hcred hstatic hpending hcheck haddr hshare hdenial ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcontains, hcred, hstatic, hpending, hcheck, haddr, hshare, hdenial, core.option.Option.is_some, bind_ok, core.str.Str.as_bytes_eq_ok]
theorem authorize_filtered_pending_concrete_refuse
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
    (chosen : Std.Usize) (check : request.Check) (name1 : name.Name)
    (kind : server.ReadKind) (extra : alloc.vec.Vec name.Text)
    (denial : server.Status) (disclose : Bool) (read : server.Read)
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (filter : descriptor.Permission) (hfilter : method.item_filter = some filter)
    (hcontains : server.contains_rpc method (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok true)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok none)
    (hstatic : server.first_static_denial method plan (alloc.vec.Vec.deref rules)
      srv.errors (domainOf srv) = .ok none)
    (hpending : server.pending_index method plan (alloc.vec.Vec.deref rules) srv.errors =
      .ok (some chosen))
    (hcheck : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation chosen = .ok check)
    (haddr : check.address = .Concrete name1)
    (hshare : server.all_pending_share_target method plan chosen (alloc.vec.Vec.deref rules)
      srv.errors = .ok true)
    (hkind : server.read_kind_for_maybe_custom method = .ok kind)
    (hextra : server.extra_pending_keys method plan chosen (alloc.vec.Vec.deref rules)
      srv.errors = .ok extra)
    (hdenial : server.check_denial (domainOf srv) check = .ok denial)
    (hdisclose : server.Server.may_report_missing srv (alloc.vec.Vec.deref rules) check name1 =
      .ok disclose)
    (hrequire : server.Read.require_facts
      (readInput rules srv.errors kind plan name1 denial disclose extra revision.bytes caller.subject_context)
      srv.handlers = .ok (false, read)) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err read.denial) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcontains hcred hstatic hpending hcheck haddr hshare hkind hextra hdenial hdisclose hrequire ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcontains, hcred, hstatic, hpending, hcheck, haddr, hshare, hkind, hextra,
      hdenial, hdisclose, hrequire, core.option.Option.is_some, textFrom, textClone,
      nameClone, readInput, push_new, maybe_push_item_filter_none, bind_ok,
      core.str.Str.as_bytes_eq_ok]

theorem authorize_filtered_pending_wildcard
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
    (chosen : Std.Usize) (check : request.Check) (pattern : domain.Pattern)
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (filter : descriptor.Permission) (hfilter : method.item_filter = some filter)
    (hcontains : server.contains_rpc method (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok true)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok none)
    (hstatic : server.first_static_denial method plan (alloc.vec.Vec.deref rules)
      srv.errors (domainOf srv) = .ok none)
    (hpending : server.pending_index method plan (alloc.vec.Vec.deref rules) srv.errors =
      .ok (some chosen))
    (hcheck : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation chosen = .ok check)
    (haddr : check.address = .Wildcard pattern) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      server.Server.authorize_pending_wildcard srv method check chosen pattern (domainOf srv) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcontains hcred hstatic hpending hcheck haddr ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcontains, hcred, hstatic, hpending, hcheck, haddr, core.option.Option.is_some, bind_ok, core.str.Str.as_bytes_eq_ok]
theorem authorize_filtered_pending_concrete_read
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
    (chosen : Std.Usize) (check : request.Check) (name1 : name.Name)
    (kind : server.ReadKind) (extra : alloc.vec.Vec name.Text)
    (obligations1 : alloc.vec.Vec server.Obligation)
    (denial : server.Status) (disclose : Bool) (read : server.Read)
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (filter : descriptor.Permission) (hfilter : method.item_filter = some filter)
    (hcontains : server.contains_rpc method (alloc.vec.Vec.deref srv.handlers.item_filters) = .ok true)
    (hcred : server.first_bound_credential_denial plan caller (domainOf srv) = .ok none)
    (hstatic : server.first_static_denial method plan (alloc.vec.Vec.deref rules)
      srv.errors (domainOf srv) = .ok none)
    (hpending : server.pending_index method plan (alloc.vec.Vec.deref rules) srv.errors =
      .ok (some chosen))
    (hcheck : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation chosen = .ok check)
    (haddr : check.address = .Concrete name1)
    (hshare : server.all_pending_share_target method plan chosen (alloc.vec.Vec.deref rules)
      srv.errors = .ok true)
    (hkind : server.read_kind_for_maybe_custom method = .ok kind)
    (hextra : server.extra_pending_keys method plan chosen (alloc.vec.Vec.deref rules)
      srv.errors = .ok extra)
    (hdenial : server.check_denial (domainOf srv) check = .ok denial)
    (hdisclose : server.Server.may_report_missing srv (alloc.vec.Vec.deref rules) check name1 =
      .ok disclose)
    (hmaybe : server.maybe_push_item_filter
      (vec1 (server.Obligation.Predicate check.permission.key name1))
      (some filter) = .ok obligations1)
    (hrequire : server.Read.require_facts
      (readInput rules srv.errors kind plan name1 denial disclose extra revision.bytes caller.subject_context)
      srv.handlers = .ok (true, read)) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Ok ⟨obligations1, server.Step.Read read⟩) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcontains hcred hstatic hpending hcheck haddr hshare hkind hextra hdenial hdisclose hmaybe hrequire ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcontains, hcred, hstatic, hpending, hcheck, haddr, hshare, hkind, hextra,
      hdenial, hdisclose, hmaybe, hrequire, core.option.Option.is_some, textFrom, textClone,
      nameClone, readInput, push_new, bind_ok,
      core.str.Str.as_bytes_eq_ok]

theorem authorize_filter_missing_handler
    (srv : server.Server) (caller : server.Caller) (call : request.Call)
    (revision : Str) (aliases : Slice alias.Alias) (method : descriptor.Method)
    (key : name.Text) (rules : alloc.vec.Vec policy.Rule) (plan : request.Plan)
    (filter : descriptor.Permission) (check : request.Check) (st : server.Status)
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
    (hpartial : server.is_partial method plan = .ok false)
    (hemptyop : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hfilter : method.item_filter = some filter)
    (hcontains : server.contains_rpc method (alloc.vec.Vec.deref srv.handlers.item_filters) =
      .ok false)
    (hzero : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation (⟨0, by decide⟩ : Std.Usize) = .ok check)
    (hdenial : server.check_denial (domainOf srv) check = .ok st) :
    server.Server.authorize_with_aliases srv caller call revision aliases =
      .ok (.Err st) := by
  cases h : srv.catalog.service <;>
    simp [server.Server.authorize_with_aliases, domainOf, h, textFrom, textClone,
      textAsBytes, hvalid, bind_ok, core.str.Str.as_bytes_eq_ok] at hlookup hkey hnonempty hrev hgrants hbind hbatch hpartial hemptyop hfilter hcontains hzero hdenial ⊢ <;>
    simp [hlookup, hdisp, hkey, hnonempty, hrev, hgrants, hbind, hbatch, hpartial,
      hemptyop, hfilter, hcontains, hzero, hdenial, core.option.Option.is_some, bind_ok,
      core.str.Str.as_bytes_eq_ok]

theorem authorize_without_pending_custom
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text)
    (haddr : method.address = none) :
    server.Server.authorize_without_pending srv method plan rules caller revision domain1 =
      server.Server.authorize_custom_without_pending srv method plan rules caller revision domain1 := by
  simp [server.Server.authorize_without_pending, haddr]

theorem authorize_without_pending_streaming
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (address : descriptor.Address)
    (source : request.Check) (kind : server.ReadKind)
    (haddr : method.address = some address)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation (⟨0, by decide⟩ : Std.Usize) = .ok source)
    (hkind : server.read_kind_for address.operation = .ok kind)
    (hstream : method.server_streaming = true) :
    server.Server.authorize_without_pending srv method plan rules caller revision domain1 =
      .ok (.Ok ⟨vec0, server.Step.Complete ⟨vec1 server.Effect.OpenStream, vec0⟩⟩) := by
  simp [server.Server.authorize_without_pending, haddr, hindex, hkind, hstream, bind_ok,
    outcome_one_exact, vec0, new_vec0]

theorem authorize_without_pending_list
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (address : descriptor.Address)
    (source : request.Check) (kind : server.ReadKind)
    (haddr : method.address = some address)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation (⟨0, by decide⟩ : Std.Usize) = .ok source)
    (hkind : server.read_kind_for address.operation = .ok kind)
    (hstream : method.server_streaming = false)
    (hlist : descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq address.operation
      descriptor.Standard.List = .ok true) :
    server.Server.authorize_without_pending srv method plan rules caller revision domain1 =
      server.authorize_list_without_pending method source domain1 := by
  simp [server.Server.authorize_without_pending, haddr, hindex, hkind, hstream, hlist, bind_ok]

theorem authorize_without_pending_unbound
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (address : descriptor.Address)
    (source : request.Check) (kind : server.ReadKind) (st : server.Status)
    (haddr : method.address = some address)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation (⟨0, by decide⟩ : Std.Usize) = .ok source)
    (hkind : server.read_kind_for address.operation = .ok kind)
    (hstream : method.server_streaming = false)
    (hlist : descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq address.operation
      descriptor.Standard.List = .ok false)
    (hsource : source.address = .Unbound)
    (hdenial : server.check_denial domain1 source = .ok st) :
    server.Server.authorize_without_pending srv method plan rules caller revision domain1 =
      .ok (.Err st) := by
  simp [server.Server.authorize_without_pending, haddr, hindex, hkind, hstream, hlist,
    hsource, hdenial, bind_ok]

theorem authorize_without_pending_concrete
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (address : descriptor.Address)
    (source : request.Check) (kind : server.ReadKind) (name1 : name.Name) (st : server.Status)
    (haddr : method.address = some address)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation (⟨0, by decide⟩ : Std.Usize) = .ok source)
    (hkind : server.read_kind_for address.operation = .ok kind)
    (hstream : method.server_streaming = false)
    (hlist : descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq address.operation
      descriptor.Standard.List = .ok false)
    (hsource : source.address = .Concrete name1)
    (hdenial : server.check_denial domain1 source = .ok st) :
    server.Server.authorize_without_pending srv method plan rules caller revision domain1 =
      .ok (.Ok ⟨vec0, server.Step.Read
        (readInput rules srv.errors kind plan name1 st true vec0 revision.bytes
          caller.subject_context)⟩) := by
  simp [server.Server.authorize_without_pending, haddr, hindex, hkind, hstream, hlist,
    hsource, hdenial, bind_ok, readInput, textFrom, textClone, nameClone, vec0, new_vec0]

theorem authorize_without_pending_wildcard
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (address : descriptor.Address)
    (source : request.Check) (kind : server.ReadKind) (pattern : domain.Pattern)
    (haddr : method.address = some address)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation (⟨0, by decide⟩ : Std.Usize) = .ok source)
    (hkind : server.read_kind_for address.operation = .ok kind)
    (hstream : method.server_streaming = false)
    (hlist : descriptor.Standard.Insts.CoreCmpPartialEqStandard.eq address.operation
      descriptor.Standard.List = .ok false)
    (hsource : source.address = .Wildcard pattern) :
    server.Server.authorize_without_pending srv method plan rules caller revision domain1 =
      server.Server.authorize_wildcard_without_pending srv method source pattern domain1 := by
  simp [server.Server.authorize_without_pending, haddr, hindex, hkind, hstream, hlist,
    hsource, bind_ok]


def vec2 {α : Type} (x y : α) : alloc.vec.Vec α :=
  ⟨[x, y], by change (2 : Nat) < 18446744073709551616; decide⟩

private theorem push_vec1 {α : Type} (x y : α) :
    alloc.vec.Vec.push (vec1 x) y = .ok (vec2 x y) := by
  rw [alloc.vec.Vec.push_eq_ok_iff]
  rfl

private theorem atomClone (a : domain.Atom) :
    domain.Atom.Insts.CoreCloneClone.clone a = .ok a := by
  cases a with
  | Literal t => simp [domain.Atom.Insts.CoreCloneClone.clone, textClone]
  | Id t => simp [domain.Atom.Insts.CoreCloneClone.clone, textClone]

private theorem patternClone (p : domain.Pattern) :
    domain.Pattern.Insts.CoreCloneClone.clone p = .ok p := by
  cases p with
  | mk atoms =>
    have h : alloc.vec.CloneVec.clone domain.Atom.Insts.CoreCloneClone atoms = .ok atoms :=
      alloc.vec.CloneVec.clone_eq_self_iff.mpr (by intro x _; exact atomClone x)
    simp [domain.Pattern.Insts.CoreCloneClone.clone, h]

private theorem maybe_push_item_filter_some_local
    (obs : alloc.vec.Vec server.Obligation) (perm : descriptor.Permission)
    (out : alloc.vec.Vec server.Obligation)
    (h : alloc.vec.Vec.push obs (.FilterItems perm.key) = .ok out) :
    server.maybe_push_item_filter obs (some perm) = .ok out := by
  simp [server.maybe_push_item_filter, textClone, h]

theorem authorize_list_without_pending_unbound
    (method : descriptor.Method) (source : request.Check) (domain1 : name.Text)
    (st : server.Status)
    (haddr : source.address = .Unbound)
    (hdenial : server.check_denial domain1 source = .ok st) :
    server.authorize_list_without_pending method source domain1 = .ok (.Err st) := by
  simp [server.authorize_list_without_pending, haddr, hdenial, bind_ok]

theorem authorize_list_without_pending_concrete_none
    (method : descriptor.Method) (source : request.Check) (domain1 : name.Text)
    (parent : name.Name)
    (haddr : source.address = .Concrete parent)
    (hfilter : method.item_filter = none) :
    server.authorize_list_without_pending method source domain1 =
      .ok (.Ok ⟨vec0, .Complete ⟨vec1 (.List parent), vec0⟩⟩) := by
  simp [server.authorize_list_without_pending, haddr, hfilter, nameClone,
    outcome_one_exact, bind_ok, new_vec0]

theorem authorize_list_without_pending_concrete_filter
    (method : descriptor.Method) (source : request.Check) (domain1 : name.Text)
    (parent : name.Name) (filter : descriptor.Permission)
    (haddr : source.address = .Concrete parent)
    (hfilter : method.item_filter = some filter) :
    server.authorize_list_without_pending method source domain1 =
      .ok (.Ok ⟨vec1 (.FilterItems filter.key),
        .Complete ⟨vec1 (.List parent), vec0⟩⟩) := by
  simp [server.authorize_list_without_pending, haddr, hfilter, nameClone, textClone,
    outcome_one_exact, bind_ok, new_vec0, push_vec0]

theorem authorize_list_without_pending_wildcard_none
    (method : descriptor.Method) (source : request.Check) (domain1 : name.Text)
    (pattern : domain.Pattern)
    (haddr : source.address = .Wildcard pattern)
    (hfilter : method.item_filter = none) :
    server.authorize_list_without_pending method source domain1 =
      .ok (.Ok ⟨vec0, .Complete ⟨vec1 (.ListRange pattern), vec0⟩⟩) := by
  simp [server.authorize_list_without_pending, haddr, hfilter, patternClone,
    outcome_one_exact, bind_ok, core.option.Option.is_some, new_vec0]

theorem authorize_list_without_pending_wildcard_filter
    (method : descriptor.Method) (source : request.Check) (domain1 : name.Text)
    (pattern : domain.Pattern) (filter : descriptor.Permission)
    (haddr : source.address = .Wildcard pattern)
    (hfilter : method.item_filter = some filter) :
    server.authorize_list_without_pending method source domain1 =
      .ok (.Ok ⟨vec2 (.FilterParents source.permission.key pattern)
          (.FilterItems filter.key),
        .Complete ⟨vec1 (.ListRange pattern), vec0⟩⟩) := by
  simp [server.authorize_list_without_pending, haddr, hfilter, patternClone, textClone,
    outcome_one_exact, bind_ok, core.option.Option.is_some, new_vec0, push_vec0,
    push_vec1]

def targetIsResource (t : descriptor.Target) : Prop :=
  ∃ resource, t = .Resource resource

theorem authorize_wildcard_without_pending_resource_ok_none
    (srv : server.Server) (method : descriptor.Method) (source : request.Check)
    (pattern : domain.Pattern) (domain1 : name.Text) (resource : name.Text)
    (htarget : source.target = .Resource resource)
    (hcontains : server.contains_rpc method srv.handlers.wildcard_gets = .ok true)
    (hfilter : method.item_filter = none) :
    server.Server.authorize_wildcard_without_pending srv method source pattern domain1 =
      .ok (.Ok ⟨vec1 (.Resolve source.permission.key pattern),
        .Complete ⟨vec1 .NoChange, vec0⟩⟩) := by
  simp [server.Server.authorize_wildcard_without_pending, htarget, hcontains, hfilter,
    textClone, patternClone, outcome_one_exact, bind_ok, new_vec0, push_vec0]

theorem authorize_wildcard_without_pending_resource_ok_filter
    (srv : server.Server) (method : descriptor.Method) (source : request.Check)
    (pattern : domain.Pattern) (domain1 : name.Text) (resource : name.Text)
    (filter : descriptor.Permission)
    (htarget : source.target = .Resource resource)
    (hcontains : server.contains_rpc method srv.handlers.wildcard_gets = .ok true)
    (hfilter : method.item_filter = some filter) :
    server.Server.authorize_wildcard_without_pending srv method source pattern domain1 =
      .ok (.Ok ⟨vec2 (.Resolve source.permission.key pattern) (.FilterItems filter.key),
        .Complete ⟨vec1 .NoChange, vec0⟩⟩) := by
  simp [server.Server.authorize_wildcard_without_pending, htarget, hcontains, hfilter,
    textClone, patternClone, outcome_one_exact, bind_ok, new_vec0, push_vec0, push_vec1]

theorem authorize_wildcard_without_pending_resource_denied
    (srv : server.Server) (method : descriptor.Method) (source : request.Check)
    (pattern : domain.Pattern) (domain1 : name.Text) (resource : name.Text)
    (st : server.Status)
    (htarget : source.target = .Resource resource)
    (hcontains : server.contains_rpc method srv.handlers.wildcard_gets = .ok false)
    (hdenial : server.check_denial domain1 source = .ok st) :
    server.Server.authorize_wildcard_without_pending srv method source pattern domain1 =
      .ok (.Err st) := by
  have hupd : ({ source with target := descriptor.Target.Resource resource } : request.Check) = source := by
    cases source with
    | mk permission target supplied address =>
      simp_all
  have hdenial' : server.check_denial domain1
      { source with target := descriptor.Target.Resource resource } = .ok st := by
    rw [hupd]; exact hdenial
  simp [server.Server.authorize_wildcard_without_pending, htarget, hcontains,
    hdenial', bind_ok]

theorem authorize_wildcard_without_pending_denied
    (srv : server.Server) (method : descriptor.Method) (source : request.Check)
    (pattern : domain.Pattern) (domain1 : name.Text) (st : server.Status)
    (htarget : ¬ targetIsResource source.target)
    (hdenial : server.check_denial domain1 source = .ok st) :
    server.Server.authorize_wildcard_without_pending srv method source pattern domain1 =
      .ok (.Err st) := by
  rcases source with ⟨permission, target, supplied, address⟩
  cases target with
  | Resource resource => simp [targetIsResource] at htarget
  | Root =>
    simp [server.Server.authorize_wildcard_without_pending, hdenial, bind_ok]
  | Parent value =>
    simp [server.Server.authorize_wildcard_without_pending, hdenial, bind_ok]
  | ParentOf value =>
    simp [server.Server.authorize_wildcard_without_pending, hdenial, bind_ok]


abbrev usizeZero : Std.Usize := ⟨0, by decide⟩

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
    simp [server.Server.authorize_pending_wildcard, hsearch, htarget, hcontains,
      textClone, patternClone, outcome_one_exact, bind_ok, new_vec0, push_vec0]
  | true =>
    have hnz' : chosen ≠ usizeZero := hnz rfl
    simp [server.Server.authorize_pending_wildcard, hsearch, hnz', usizeZero, htarget,
      hcontains, textClone, patternClone, outcome_one_exact, bind_ok, new_vec0, push_vec0]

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
  have hupd : ({ check with target := descriptor.Target.Resource resource } : request.Check) = check := by
    cases check with
    | mk permission target supplied address => simp_all
  have hdenial' : server.check_denial domain1
      { check with target := descriptor.Target.Resource resource } = .ok st := by
    rw [hupd]; exact hdenial
  cases filterPassed with
  | false =>
    simp [server.Server.authorize_pending_wildcard, hsearch, htarget, hcontains,
      hdenial', bind_ok]
  | true =>
    have hnz' : chosen ≠ usizeZero := hnz rfl
    simp [server.Server.authorize_pending_wildcard, hsearch, hnz', usizeZero, htarget,
      hcontains, hdenial', bind_ok]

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
  rcases check with ⟨permission, target, supplied, address⟩
  cases target with
  | Resource resource => simp [targetIsResource] at htarget
  | Root =>
    cases filterPassed with
    | false => simp [server.Server.authorize_pending_wildcard, hsearch, hdenial, bind_ok]
    | true =>
      have hnz' := hnz rfl
      simp [server.Server.authorize_pending_wildcard, hsearch, hnz', usizeZero, hdenial, bind_ok]
  | Parent value =>
    cases filterPassed with
    | false => simp [server.Server.authorize_pending_wildcard, hsearch, hdenial, bind_ok]
    | true =>
      have hnz' := hnz rfl
      simp [server.Server.authorize_pending_wildcard, hsearch, hnz', usizeZero, hdenial, bind_ok]
  | ParentOf value =>
    cases filterPassed with
    | false => simp [server.Server.authorize_pending_wildcard, hsearch, hdenial, bind_ok]
    | true =>
      have hnz' := hnz rfl
      simp [server.Server.authorize_pending_wildcard, hsearch, hnz', usizeZero, hdenial, bind_ok]


def customFilterCompleteTarget (t : descriptor.Target) : Bool :=
  match t with
  | .Root => true
  | .Parent _ => true
  | _ => false

theorem authorize_custom_streaming
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text)
    (hstream : method.server_streaming = true) :
    server.Server.authorize_custom_without_pending srv method plan rules caller revision domain1 =
      .ok (.Ok ⟨vec0, .Complete ⟨vec1 .OpenStream, vec0⟩⟩) := by
  simp [server.Server.authorize_custom_without_pending, hstream, outcome_one_exact,
    bind_ok, new_vec0]

theorem authorize_custom_empty_operation
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (key : name.Text) (st : server.Status)
    (hstream : method.server_streaming = false)
    (hempty : alloc.vec.Vec.is_empty plan.operation = .ok true)
    (hkey : server.method_key method = .ok key)
    (hstatus : server.Status.denied domain1 key emptyText = .ok st) :
    server.Server.authorize_custom_without_pending srv method plan rules caller revision domain1 =
      .ok (.Err st) := by
  have hstatus' : server.Status.denied domain1 key (Str.ofBytes []).bytes = .ok st := by
    simpa only [emptyText] using hstatus
  simp [server.Server.authorize_custom_without_pending, hstream, hempty, hkey, hstatus',
    textFrom, bind_ok]

theorem authorize_custom_unbound
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (source : request.Check) (st : server.Status)
    (hstream : method.server_streaming = false)
    (hempty : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation (⟨0, by decide⟩ : Std.Usize) = .ok source)
    (haddr : source.address = .Unbound)
    (hdenial : server.check_denial domain1 source = .ok st) :
    server.Server.authorize_custom_without_pending srv method plan rules caller revision domain1 =
      .ok (.Err st) := by
  simp [server.Server.authorize_custom_without_pending, hstream, hempty, hindex, haddr,
    hdenial, bind_ok]

theorem authorize_custom_concrete_none
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (source : request.Check)
    (target_name : name.Name) (st : server.Status) (kind : server.ReadKind)
    (hstream : method.server_streaming = false)
    (hempty : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation (⟨0, by decide⟩ : Std.Usize) = .ok source)
    (haddr : source.address = .Concrete target_name)
    (hfilter : method.item_filter = none)
    (hkind : server.custom_read_kind method = .ok kind)
    (hdenial : server.check_denial domain1 source = .ok st) :
    server.Server.authorize_custom_without_pending srv method plan rules caller revision domain1 =
      .ok (.Ok ⟨vec0, .Read
        (readInput rules srv.errors kind plan target_name st false vec0
          revision.bytes caller.subject_context)⟩) := by
  simp [server.Server.authorize_custom_without_pending, hstream, hempty, hindex, haddr,
    hfilter, hkind, hdenial, nameClone, textFrom, textClone, maybe_push_item_filter_none,
    readInput, bind_ok, new_vec0]

theorem authorize_custom_concrete_filter_complete
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (source : request.Check)
    (target_name : name.Name) (filter : descriptor.Permission)
    (hstream : method.server_streaming = false)
    (hempty : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation (⟨0, by decide⟩ : Std.Usize) = .ok source)
    (haddr : source.address = .Concrete target_name)
    (hfilter : method.item_filter = some filter)
    (hcomplete : customFilterCompleteTarget source.target = true) :
    server.Server.authorize_custom_without_pending srv method plan rules caller revision domain1 =
      .ok (.Ok ⟨vec1 (.FilterItems filter.key),
        .Complete ⟨vec1 .NoChange, vec0⟩⟩) := by
  cases htarget : source.target <;>
    simp [customFilterCompleteTarget, htarget] at hcomplete
  all_goals
    simp [server.Server.authorize_custom_without_pending, hstream, hempty, hindex, haddr,
      hfilter, htarget, nameClone, textClone, outcome_one_exact, bind_ok, new_vec0,
      push_vec0, core.option.Option.is_some, server.maybe_push_item_filter]

theorem authorize_custom_concrete_filter_read
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (source : request.Check)
    (target_name : name.Name) (filter : descriptor.Permission) (st : server.Status)
    (kind : server.ReadKind)
    (hstream : method.server_streaming = false)
    (hempty : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation (⟨0, by decide⟩ : Std.Usize) = .ok source)
    (haddr : source.address = .Concrete target_name)
    (hfilter : method.item_filter = some filter)
    (hread : customFilterCompleteTarget source.target = false)
    (hkind : server.custom_read_kind method = .ok kind)
    (hdenial : server.check_denial domain1 source = .ok st) :
    server.Server.authorize_custom_without_pending srv method plan rules caller revision domain1 =
      .ok (.Ok ⟨vec1 (.FilterItems filter.key), .Read
        (readInput rules srv.errors kind plan target_name st false vec0
          revision.bytes caller.subject_context)⟩) := by
  rcases source with ⟨permission, target, supplied, address⟩
  change address = .Concrete target_name at haddr
  rw [haddr] at hdenial
  change server.check_denial domain1
    { permission := permission, target := target, supplied := supplied, address := .Concrete target_name } =
      .ok st at hdenial
  cases target with
  | Root => simp [customFilterCompleteTarget] at hread
  | Parent value => simp [customFilterCompleteTarget] at hread
  | Resource value =>
    simp [server.Server.authorize_custom_without_pending, hstream, hempty, hindex, haddr,
      hfilter, hkind, hdenial, nameClone, textFrom, textClone, outcome_one_exact, bind_ok,
      new_vec0, push_vec0, core.option.Option.is_some, server.maybe_push_item_filter, readInput]
  | ParentOf value =>
    simp [server.Server.authorize_custom_without_pending, hstream, hempty, hindex, haddr,
      hfilter, hkind, hdenial, nameClone, textFrom, textClone, outcome_one_exact, bind_ok,
      new_vec0, push_vec0, core.option.Option.is_some, server.maybe_push_item_filter, readInput]

theorem authorize_custom_wildcard_filter
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (source : request.Check)
    (pattern : domain.Pattern) (filter : descriptor.Permission)
    (hstream : method.server_streaming = false)
    (hempty : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation (⟨0, by decide⟩ : Std.Usize) = .ok source)
    (haddr : source.address = .Wildcard pattern)
    (hfilter : method.item_filter = some filter) :
    server.Server.authorize_custom_without_pending srv method plan rules caller revision domain1 =
      .ok (.Ok ⟨vec2 (.FilterParents source.permission.key pattern) (.FilterItems filter.key),
        .Complete ⟨vec1 (.ListRange pattern), vec0⟩⟩) := by
  simp [server.Server.authorize_custom_without_pending, hstream, hempty, hindex, haddr,
    hfilter, textClone, patternClone, outcome_one_exact, bind_ok, new_vec0, push_vec0,
    push_vec1, core.option.Option.is_some, server.maybe_push_item_filter]

theorem authorize_custom_wildcard_none_resolve
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (source : request.Check)
    (pattern : domain.Pattern) (resource : name.Text)
    (hstream : method.server_streaming = false)
    (hempty : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation (⟨0, by decide⟩ : Std.Usize) = .ok source)
    (haddr : source.address = .Wildcard pattern)
    (hfilter : method.item_filter = none)
    (htarget : source.target = .Resource resource) :
    server.Server.authorize_custom_without_pending srv method plan rules caller revision domain1 =
      .ok (.Ok ⟨vec1 (.Resolve source.permission.key pattern),
        .Complete ⟨vec1 .NoChange, vec0⟩⟩) := by
  simp [server.Server.authorize_custom_without_pending, hstream, hempty, hindex, haddr,
    hfilter, htarget, textClone, patternClone, outcome_one_exact, bind_ok, new_vec0,
    push_vec0, core.option.Option.is_some]

theorem authorize_custom_wildcard_none_denied
    (srv : server.Server) (method : descriptor.Method) (plan : request.Plan)
    (rules : alloc.vec.Vec policy.Rule) (caller : server.Caller)
    (revision : Str) (domain1 : name.Text) (source : request.Check)
    (pattern : domain.Pattern) (st : server.Status)
    (hstream : method.server_streaming = false)
    (hempty : alloc.vec.Vec.is_empty plan.operation = .ok false)
    (hindex : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice request.Check)
      plan.operation (⟨0, by decide⟩ : Std.Usize) = .ok source)
    (haddr : source.address = .Wildcard pattern)
    (hfilter : method.item_filter = none)
    (htarget : ¬ targetIsResource source.target)
    (hdenial : server.check_denial domain1 source = .ok st) :
    server.Server.authorize_custom_without_pending srv method plan rules caller revision domain1 =
      .ok (.Err st) := by
  rcases source with ⟨permission, target, supplied, address⟩
  change address = .Wildcard pattern at haddr
  rw [haddr] at hdenial
  change ¬ targetIsResource target at htarget
  change server.check_denial domain1
    { permission := permission, target := target, supplied := supplied,
      address := .Wildcard pattern } = .ok st at hdenial
  cases target with
  | Resource resource => simp [targetIsResource] at htarget
  | Root =>
    simp [server.Server.authorize_custom_without_pending, hstream, hempty, hindex, haddr,
      hfilter, hdenial, core.option.Option.is_some, bind_ok]
  | Parent value =>
    simp [server.Server.authorize_custom_without_pending, hstream, hempty, hindex, haddr,
      hfilter, hdenial, core.option.Option.is_some, bind_ok]
  | ParentOf value =>
    simp [server.Server.authorize_custom_without_pending, hstream, hempty, hindex, haddr,
      hfilter, hdenial, core.option.Option.is_some, bind_ok]


theorem authorize_batch_gate_denied
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 : name.Text) (key : name.Text)
    (st : server.Status)
    (hkey : server.method_key method = .ok key)
    (hgate : server.batch_outer_gate method plan caller rules errors domain1 key =
      .ok (.Err st)) :
    server.authorize_batch method plan caller rules errors handlers domain1 =
      .ok (.Err st) := by
  simp [server.authorize_batch, server.batch_primary_key, hkey, hgate, bind_ok]

theorem authorize_batch_partial_no_handler
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 : name.Text) (key : name.Text)
    (st : server.Status)
    (hkey : server.method_key method = .ok key)
    (hgate : server.batch_outer_gate method plan caller rules errors domain1 key =
      .ok (.Ok ()))
    (hpartial : server.is_partial method plan = .ok true)
    (hcontains : server.contains_rpc method handlers.partial_batches = .ok false)
    (hbatch : server.batch_denial domain1 plan key = .ok st) :
    server.authorize_batch method plan caller rules errors handlers domain1 =
      .ok (.Err st) := by
  simp [server.authorize_batch, server.batch_primary_key, hkey, hgate, hpartial,
    hcontains, hbatch, bind_ok]

theorem authorize_batch_partial_empty_universal
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 : name.Text) (key : name.Text)
    (st : server.Status)
    (hkey : server.method_key method = .ok key)
    (hgate : server.batch_outer_gate method plan caller rules errors domain1 key =
      .ok (.Ok ()))
    (hpartial : server.is_partial method plan = .ok true)
    (hcontains : server.contains_rpc method handlers.partial_batches = .ok true)
    (hempty : alloc.vec.Vec.is_empty plan.items = .ok true)
    (huniv : server.universal_parent_ok method plan rules errors = .ok true)
    (hinvalid : server.Status.invalid_argument domain1 = .ok st) :
    server.authorize_batch method plan caller rules errors handlers domain1 =
      .ok (.Err st) := by
  simp [server.authorize_batch, server.batch_primary_key, hkey, hgate, hpartial,
    hcontains, hempty, huniv, hinvalid, bind_ok]

theorem authorize_batch_partial_empty_denied
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 : name.Text) (key : name.Text)
    (st : server.Status)
    (hkey : server.method_key method = .ok key)
    (hgate : server.batch_outer_gate method plan caller rules errors domain1 key =
      .ok (.Ok ()))
    (hpartial : server.is_partial method plan = .ok true)
    (hcontains : server.contains_rpc method handlers.partial_batches = .ok true)
    (hempty : alloc.vec.Vec.is_empty plan.items = .ok true)
    (huniv : server.universal_parent_ok method plan rules errors = .ok false)
    (hbatch : server.batch_denial domain1 plan key = .ok st) :
    server.authorize_batch method plan caller rules errors handlers domain1 =
      .ok (.Err st) := by
  simp [server.authorize_batch, server.batch_primary_key, hkey, hgate, hpartial,
    hcontains, hempty, huniv, hbatch, bind_ok]

theorem authorize_batch_partial_outcome_ok
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 : name.Text) (key : name.Text)
    (value : server.Outcome)
    (hkey : server.method_key method = .ok key)
    (hgate : server.batch_outer_gate method plan caller rules errors domain1 key =
      .ok (.Ok ()))
    (hpartial : server.is_partial method plan = .ok true)
    (hcontains : server.contains_rpc method handlers.partial_batches = .ok true)
    (hempty : alloc.vec.Vec.is_empty plan.items = .ok false)
    (hout : server.partial_batch_outcome method plan caller rules errors domain1 key =
      .ok (.Ok value)) :
    server.authorize_batch method plan caller rules errors handlers domain1 =
      .ok (.Ok ⟨vec1 .PartialBatch, .Complete value⟩) := by
  simp [server.authorize_batch, server.batch_primary_key, hkey, hgate, hpartial,
    hcontains, hempty, hout, bind_ok, push_vec0, new_vec0]

theorem authorize_batch_partial_outcome_error
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 : name.Text) (key : name.Text)
    (st : server.Status)
    (hkey : server.method_key method = .ok key)
    (hgate : server.batch_outer_gate method plan caller rules errors domain1 key =
      .ok (.Ok ()))
    (hpartial : server.is_partial method plan = .ok true)
    (hcontains : server.contains_rpc method handlers.partial_batches = .ok true)
    (hempty : alloc.vec.Vec.is_empty plan.items = .ok false)
    (hout : server.partial_batch_outcome method plan caller rules errors domain1 key =
      .ok (.Err st)) :
    server.authorize_batch method plan caller rules errors handlers domain1 =
      .ok (.Err st) := by
  simp [server.authorize_batch, server.batch_primary_key, hkey, hgate, hpartial,
    hcontains, hempty, hout, bind_ok]

theorem authorize_batch_nonpartial_empty_universal
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 : name.Text) (key : name.Text)
    (st : server.Status)
    (hkey : server.method_key method = .ok key)
    (hgate : server.batch_outer_gate method plan caller rules errors domain1 key =
      .ok (.Ok ()))
    (hpartial : server.is_partial method plan = .ok false)
    (hempty : alloc.vec.Vec.is_empty plan.items = .ok true)
    (huniv : server.universal_parent_ok method plan rules errors = .ok true)
    (hinvalid : server.Status.invalid_argument domain1 = .ok st) :
    server.authorize_batch method plan caller rules errors handlers domain1 =
      .ok (.Err st) := by
  simp [server.authorize_batch, server.batch_primary_key, hkey, hgate, hpartial,
    hempty, huniv, hinvalid, bind_ok]

theorem authorize_batch_nonpartial_empty_denied
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 : name.Text) (key : name.Text)
    (st : server.Status)
    (hkey : server.method_key method = .ok key)
    (hgate : server.batch_outer_gate method plan caller rules errors domain1 key =
      .ok (.Ok ()))
    (hpartial : server.is_partial method plan = .ok false)
    (hempty : alloc.vec.Vec.is_empty plan.items = .ok true)
    (huniv : server.universal_parent_ok method plan rules errors = .ok false)
    (hbatch : server.batch_denial domain1 plan key = .ok st) :
    server.authorize_batch method plan caller rules errors handlers domain1 =
      .ok (.Err st) := by
  simp [server.authorize_batch, server.batch_primary_key, hkey, hgate, hpartial,
    hempty, huniv, hbatch, bind_ok]

theorem authorize_batch_nonpartial_scan_refused
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 : name.Text) (key : name.Text)
    (st : server.Status) (pending unbound : Bool)
    (hkey : server.method_key method = .ok key)
    (hgate : server.batch_outer_gate method plan caller rules errors domain1 key =
      .ok (.Ok ()))
    (hpartial : server.is_partial method plan = .ok false)
    (hempty : alloc.vec.Vec.is_empty plan.items = .ok false)
    (hscan : server.batch_scan_static plan.items caller rules errors =
      .ok (true, pending, unbound))
    (hbatch : server.batch_denial domain1 plan key = .ok st) :
    server.authorize_batch method plan caller rules errors handlers domain1 =
      .ok (.Err st) := by
  simp [server.authorize_batch, server.batch_primary_key, hkey, hgate, hpartial,
    hempty, hscan, hbatch, bind_ok]

theorem authorize_batch_nonpartial_scan_pending
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 : name.Text) (key : name.Text)
    (st : server.Status) (unbound : Bool)
    (hkey : server.method_key method = .ok key)
    (hgate : server.batch_outer_gate method plan caller rules errors domain1 key =
      .ok (.Ok ()))
    (hpartial : server.is_partial method plan = .ok false)
    (hempty : alloc.vec.Vec.is_empty plan.items = .ok false)
    (hscan : server.batch_scan_static plan.items caller rules errors =
      .ok (false, true, unbound))
    (hbatch : server.batch_denial domain1 plan key = .ok st) :
    server.authorize_batch method plan caller rules errors handlers domain1 =
      .ok (.Err st) := by
  simp [server.authorize_batch, server.batch_primary_key, hkey, hgate, hpartial,
    hempty, hscan, hbatch, bind_ok]

theorem authorize_batch_nonpartial_scan_unbound_universal
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 : name.Text) (key : name.Text)
    (st : server.Status)
    (hkey : server.method_key method = .ok key)
    (hgate : server.batch_outer_gate method plan caller rules errors domain1 key =
      .ok (.Ok ()))
    (hpartial : server.is_partial method plan = .ok false)
    (hempty : alloc.vec.Vec.is_empty plan.items = .ok false)
    (hscan : server.batch_scan_static plan.items caller rules errors =
      .ok (false, false, true))
    (huniv : server.universal_parent_ok method plan rules errors = .ok true)
    (hinvalid : server.Status.invalid_argument domain1 = .ok st) :
    server.authorize_batch method plan caller rules errors handlers domain1 =
      .ok (.Err st) := by
  simp [server.authorize_batch, server.batch_primary_key, hkey, hgate, hpartial,
    hempty, hscan, huniv, hinvalid, bind_ok]

theorem authorize_batch_nonpartial_scan_unbound_denied
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 : name.Text) (key : name.Text)
    (st : server.Status)
    (hkey : server.method_key method = .ok key)
    (hgate : server.batch_outer_gate method plan caller rules errors domain1 key =
      .ok (.Ok ()))
    (hpartial : server.is_partial method plan = .ok false)
    (hempty : alloc.vec.Vec.is_empty plan.items = .ok false)
    (hscan : server.batch_scan_static plan.items caller rules errors =
      .ok (false, false, true))
    (huniv : server.universal_parent_ok method plan rules errors = .ok false)
    (hbatch : server.batch_denial domain1 plan key = .ok st) :
    server.authorize_batch method plan caller rules errors handlers domain1 =
      .ok (.Err st) := by
  simp [server.authorize_batch, server.batch_primary_key, hkey, hgate, hpartial,
    hempty, hscan, huniv, hbatch, bind_ok]

theorem authorize_batch_nonpartial_invalid_authorized
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 : name.Text) (key : name.Text)
    (st : server.Status)
    (hkey : server.method_key method = .ok key)
    (hgate : server.batch_outer_gate method plan caller rules errors domain1 key =
      .ok (.Ok ()))
    (hpartial : server.is_partial method plan = .ok false)
    (hempty : alloc.vec.Vec.is_empty plan.items = .ok false)
    (hscan : server.batch_scan_static plan.items caller rules errors =
      .ok (false, false, false))
    (hinvalid : plan.invalid = true)
    (hauth : server.batch_all_authorized plan.items rules errors = .ok true)
    (hstatus : server.Status.invalid_argument domain1 = .ok st) :
    server.authorize_batch method plan caller rules errors handlers domain1 =
      .ok (.Err st) := by
  simp [server.authorize_batch, server.batch_primary_key, hkey, hgate, hpartial,
    hempty, hscan, hinvalid, hauth, hstatus, bind_ok]

theorem authorize_batch_nonpartial_invalid_denied
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 : name.Text) (key : name.Text)
    (st : server.Status)
    (hkey : server.method_key method = .ok key)
    (hgate : server.batch_outer_gate method plan caller rules errors domain1 key =
      .ok (.Ok ()))
    (hpartial : server.is_partial method plan = .ok false)
    (hempty : alloc.vec.Vec.is_empty plan.items = .ok false)
    (hscan : server.batch_scan_static plan.items caller rules errors =
      .ok (false, false, false))
    (hinvalid : plan.invalid = true)
    (hauth : server.batch_all_authorized plan.items rules errors = .ok false)
    (hbatch : server.batch_denial domain1 plan key = .ok st) :
    server.authorize_batch method plan caller rules errors handlers domain1 =
      .ok (.Err st) := by
  simp [server.authorize_batch, server.batch_primary_key, hkey, hgate, hpartial,
    hempty, hscan, hinvalid, hauth, hbatch, bind_ok]

theorem authorize_batch_nonpartial_loop
    (method : descriptor.Method) (plan : request.Plan) (caller : server.Caller)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (handlers : server.Handlers) (domain1 : name.Text) (key : name.Text)
    (answer : core.result.Result server.Proceed server.Status)
    (hkey : server.method_key method = .ok key)
    (hgate : server.batch_outer_gate method plan caller rules errors domain1 key =
      .ok (.Ok ()))
    (hpartial : server.is_partial method plan = .ok false)
    (hempty : alloc.vec.Vec.is_empty plan.items = .ok false)
    (hscan : server.batch_scan_static plan.items caller rules errors =
      .ok (false, false, false))
    (hinvalid : plan.invalid = false)
    (hloop : server.authorize_batch_loop1 ⟨plan.items.val⟩ method plan.operation
      plan.items plan.parent plan.partial plan.allow_missing plan.validate_only
      false rules errors domain1 key = .ok answer) :
    server.authorize_batch method plan caller rules errors handlers domain1 =
      .ok answer := by
  simp [server.authorize_batch, server.batch_primary_key, hkey, hgate, hpartial,
    hempty, hscan, hinvalid, hloop, bind_ok, core.slice.iter.iter_eq_ok,
    alloc.vec.Vec.deref_eq]


def batchLoopBaseResult
    (answer : core.result.Result (alloc.vec.Vec server.Effect) server.Status) :
    core.result.Result server.Proceed server.Status :=
  match answer with
  | .Ok value =>
    .Ok ⟨alloc.vec.Vec.new server.Obligation,
      .Complete ⟨value, alloc.vec.Vec.new (Std.Usize × server.Status)⟩⟩
  | .Err status => .Err status

private theorem batchLoop1_none_aux
    (method : descriptor.Method) (v : alloc.vec.Vec request.Check)
    (v1 : alloc.vec.Vec request.Item) (parent : Option request.Address)
    (partialFlag allowMissing validateOnly invalid : Bool)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain1 key : name.Text)
    (answer : core.result.Result (alloc.vec.Vec server.Effect) server.Status)
    (hout : server.atomic_batch_effects method
      ({ operation := v, items := v1, parent := parent, «partial» := partialFlag, allow_missing := allowMissing, validate_only := validateOnly, invalid := invalid })
      rules errors domain1 key = .ok answer)
    (xs : List request.Item) (hno : ∀ item ∈ xs, item.invalid = false) :
    ∃ n, n ≤ xs.length + 1 ∧
      Runs (fun iter => server.authorize_batch_loop1.body method v v1 parent
        partialFlag allowMissing validateOnly invalid rules errors domain1 key iter)
        ⟨xs⟩ n (.ok (batchLoopBaseResult answer)) := by
  induction xs with
  | nil =>
    cases answer with
    | Ok value =>
      refine ⟨1, Nat.le_refl _, .done ?_⟩
      simp [server.authorize_batch_loop1.body, IteratorSliceIter.next_nil, hout,
        batchLoopBaseResult]
    | Err status =>
      refine ⟨1, Nat.le_refl _, .done ?_⟩
      simp [server.authorize_batch_loop1.body, IteratorSliceIter.next_nil, hout,
        batchLoopBaseResult]
  | cons x xs ih =>
    have hx : x.invalid = false := hno x List.mem_cons_self
    have htail : ∀ item ∈ xs, item.invalid = false := by
      intro item mem; exact hno item (List.mem_cons_of_mem _ mem)
    obtain ⟨n, bound, run⟩ := ih htail
    refine ⟨n + 1, Nat.succ_le_succ bound, .cont ?_ run⟩
    simp [server.authorize_batch_loop1.body, IteratorSliceIter.next_cons, hx]

private theorem batchLoop1_invalid_true_aux
    (method : descriptor.Method) (v : alloc.vec.Vec request.Check)
    (v1 : alloc.vec.Vec request.Item) (parent : Option request.Address)
    (partialFlag allowMissing validateOnly invalid : Bool)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain1 key : name.Text) (st : server.Status)
    (hauth : server.batch_all_authorized v1 rules errors = .ok true)
    (hstatus : server.Status.invalid_argument domain1 = .ok st)
    (xs : List request.Item) (hsome : ∃ item ∈ xs, item.invalid = true) :
    ∃ n, n ≤ xs.length + 1 ∧
      Runs (fun iter => server.authorize_batch_loop1.body method v v1 parent
        partialFlag allowMissing validateOnly invalid rules errors domain1 key iter)
        ⟨xs⟩ n (.ok (.Err st)) := by
  induction xs with
  | nil => rcases hsome with ⟨_, hmem⟩; simp at hmem
  | cons x xs ih =>
    by_cases hx : x.invalid = true
    · refine ⟨1, by simp, .done ?_⟩
      simp [server.authorize_batch_loop1.body, IteratorSliceIter.next_cons, hx,
        hauth, hstatus]
    · have hsomeTail : ∃ item ∈ xs, item.invalid = true := by
        rcases hsome with ⟨item, hmem, hinv⟩
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact (hx hinv).elim
        · exact ⟨item, htail, hinv⟩
      obtain ⟨n, bound, run⟩ := ih hsomeTail
      refine ⟨n + 1, Nat.succ_le_succ bound, .cont ?_ run⟩
      have hxfalse : x.invalid = false := by
        cases hx' : x.invalid with
        | false => rfl
        | true => exact (hx hx').elim
      simp [server.authorize_batch_loop1.body, IteratorSliceIter.next_cons, hxfalse]

private theorem batchLoop1_invalid_false_aux
    (method : descriptor.Method) (v : alloc.vec.Vec request.Check)
    (v1 : alloc.vec.Vec request.Item) (parent : Option request.Address)
    (partialFlag allowMissing validateOnly invalid : Bool)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain1 key : name.Text) (st : server.Status)
    (hauth : server.batch_all_authorized v1 rules errors = .ok false)
    (hstatus : server.batch_denial domain1
      ({ operation := v, items := v1, parent := parent, «partial» := partialFlag, allow_missing := allowMissing, validate_only := validateOnly, invalid := invalid }) key = .ok st)
    (xs : List request.Item) (hsome : ∃ item ∈ xs, item.invalid = true) :
    ∃ n, n ≤ xs.length + 1 ∧
      Runs (fun iter => server.authorize_batch_loop1.body method v v1 parent
        partialFlag allowMissing validateOnly invalid rules errors domain1 key iter)
        ⟨xs⟩ n (.ok (.Err st)) := by
  induction xs with
  | nil => rcases hsome with ⟨_, hmem⟩; simp at hmem
  | cons x xs ih =>
    by_cases hx : x.invalid = true
    · refine ⟨1, by simp, .done ?_⟩
      simp [server.authorize_batch_loop1.body, IteratorSliceIter.next_cons, hx,
        hauth, hstatus]
    · have hsomeTail : ∃ item ∈ xs, item.invalid = true := by
        rcases hsome with ⟨item, hmem, hinv⟩
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact (hx hinv).elim
        · exact ⟨item, htail, hinv⟩
      obtain ⟨n, bound, run⟩ := ih hsomeTail
      refine ⟨n + 1, Nat.succ_le_succ bound, .cont ?_ run⟩
      have hxfalse : x.invalid = false := by
        cases hx' : x.invalid with
        | false => rfl
        | true => exact (hx hx').elim
      simp [server.authorize_batch_loop1.body, IteratorSliceIter.next_cons, hxfalse]

theorem authorize_batch_loop1_no_invalid
    (method : descriptor.Method) (v : alloc.vec.Vec request.Check)
    (v1 : alloc.vec.Vec request.Item) (parent : Option request.Address)
    (partialFlag allowMissing validateOnly invalid : Bool)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain1 key : name.Text)
    (answer : core.result.Result (alloc.vec.Vec server.Effect) server.Status)
    (hout : server.atomic_batch_effects method
      ({ operation := v, items := v1, parent := parent, «partial» := partialFlag, allow_missing := allowMissing, validate_only := validateOnly, invalid := invalid })
      rules errors domain1 key = .ok answer)
    (hno : ∀ item ∈ v1.val, item.invalid = false) :
    server.authorize_batch_loop1 ⟨v1.val⟩ method v v1 parent partialFlag allowMissing
      validateOnly invalid rules errors domain1 key = .ok (batchLoopBaseResult answer) := by
  obtain ⟨n, bound, run⟩ := batchLoop1_none_aux method v v1 parent partialFlag
    allowMissing validateOnly invalid rules errors domain1 key answer hout v1.val hno
  exact run.iterate_eq bound

theorem authorize_batch_loop1_invalid_true
    (method : descriptor.Method) (v : alloc.vec.Vec request.Check)
    (v1 : alloc.vec.Vec request.Item) (parent : Option request.Address)
    (partialFlag allowMissing validateOnly invalid : Bool)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain1 key : name.Text) (st : server.Status)
    (hauth : server.batch_all_authorized v1 rules errors = .ok true)
    (hstatus : server.Status.invalid_argument domain1 = .ok st)
    (hsome : ∃ item ∈ v1.val, item.invalid = true) :
    server.authorize_batch_loop1 ⟨v1.val⟩ method v v1 parent partialFlag allowMissing
      validateOnly invalid rules errors domain1 key = .ok (.Err st) := by
  obtain ⟨n, bound, run⟩ := batchLoop1_invalid_true_aux method v v1 parent partialFlag
    allowMissing validateOnly invalid rules errors domain1 key st hauth hstatus v1.val hsome
  exact run.iterate_eq bound

theorem authorize_batch_loop1_invalid_false
    (method : descriptor.Method) (v : alloc.vec.Vec request.Check)
    (v1 : alloc.vec.Vec request.Item) (parent : Option request.Address)
    (partialFlag allowMissing validateOnly invalid : Bool)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain1 key : name.Text) (st : server.Status)
    (hauth : server.batch_all_authorized v1 rules errors = .ok false)
    (hstatus : server.batch_denial domain1
      ({ operation := v, items := v1, parent := parent, «partial» := partialFlag, allow_missing := allowMissing, validate_only := validateOnly, invalid := invalid }) key = .ok st)
    (hsome : ∃ item ∈ v1.val, item.invalid = true) :
    server.authorize_batch_loop1 ⟨v1.val⟩ method v v1 parent partialFlag allowMissing
      validateOnly invalid rules errors domain1 key = .ok (.Err st) := by
  obtain ⟨n, bound, run⟩ := batchLoop1_invalid_false_aux method v v1 parent partialFlag
    allowMissing validateOnly invalid rules errors domain1 key st hauth hstatus v1.val hsome
  exact run.iterate_eq bound

theorem authorize_batch_loop0_eq_loop1
    (iter : core.slice.iter.Iter request.Item) (method : descriptor.Method)
    (v : alloc.vec.Vec request.Check) (v1 : alloc.vec.Vec request.Item)
    (parent : Option request.Address)
    (partialFlag allowMissing validateOnly invalid : Bool)
    (rules : Slice policy.Rule) (errors : policy.ErrorPolicy)
    (domain1 key : name.Text) :
    server.authorize_batch_loop0 iter method v v1 parent partialFlag allowMissing
      validateOnly invalid rules errors domain1 key =
    server.authorize_batch_loop1 iter method v v1 parent partialFlag allowMissing
      validateOnly invalid rules errors domain1 key := rfl

end AuthzProof.ServerFlow
