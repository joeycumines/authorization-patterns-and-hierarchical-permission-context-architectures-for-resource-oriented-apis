module
public import AuthzProof.FlowSupport
public import AuthzProof.DescriptorFrames
public import AuthzProof.Frame
public import AuthzProof.Policy

/-! Additional universal laws for descriptor records/schema, the advisory
    client state machine, and gateway routing/normalization. -/

@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.ClientGatewayLaws

-- ---------------------------------------------------------------------------
-- Schema.decode: immediate exact outcomes of descriptor framing.

namespace SchemaDecode

def emptySchema : descriptor.schema.Schema :=
  { files := alloc.vec.Vec.new descriptor.schema.File
    messages := alloc.vec.Vec.new descriptor.schema.Message
    enums := alloc.vec.Vec.new descriptor.schema.Enum
    services := alloc.vec.Vec.new descriptor.schema.Service
    extensions := alloc.vec.Vec.new descriptor.schema.Extension }

theorem parse_error (bytes : Slice Std.U8) (error : descriptor.RegistrationError)
    (hparse : descriptor.record.Record.parse bytes = .ok (.Err error)) :
    descriptor.schema.Schema.decode bytes = .ok (.Err error) := by
  unfold descriptor.schema.Schema.decode
  rw [hparse]
  simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

theorem parse_ok (bytes : Slice Std.U8) (record : descriptor.record.Record)
    (hparse : descriptor.record.Record.parse bytes = .ok (.Ok record)) :
    descriptor.schema.Schema.decode bytes =
      descriptor.schema.Schema.decode_loop ⟨record.fields.val⟩ emptySchema := by
  unfold descriptor.schema.Schema.decode
  rw [hparse]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  rfl

private theorem loop_done_with_pos {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x : σ) (y : α)
    (h : body x = .ok (.done y)) (hpos : 0 < LoopBound.steps x) :
    loop body x = .ok y := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]

private theorem check_imports_empty :
    descriptor.schema.files.Schema.check_imports emptySchema = .ok (.Ok ()) := by
  unfold descriptor.schema.files.Schema.check_imports
  unfold descriptor.schema.files.Schema.check_imports_loop
  apply loop_done_with_pos
  · have hlen : alloc.vec.Vec.len emptySchema.files = (⟨0, by decide⟩ : Std.Usize) := by
      apply UScalar.val_inj
      rfl
    have hnot : ¬ ((⟨0, by decide⟩ : Std.Usize) < alloc.vec.Vec.len emptySchema.files) := by
      rw [hlen]
      simp [AuthzProof.Primitives.uscalar_lt_iff]
    simp [descriptor.schema.files.Schema.check_imports_loop.body, hnot]
  · change 0 < UScalarTy.Usize.size - 0
    decide

theorem decode_empty :
    descriptor.schema.Schema.decode (⟨[], by decide⟩ : Slice Std.U8) =
      .ok (.Ok emptySchema) := by
  have decodeEmpty : wire.decode (⟨[], by decide⟩ : Slice Std.U8) .Descriptor =
      .ok (.Ok ⟨[], by decide⟩) := by
    have hempty : (Str.ofBytes []).bytes = (⟨[], by decide⟩ : Slice Std.U8) := by
      apply Slice.val_inj
      rfl
    rw [← hempty]
    exact AuthzProof.Frame.empty.2
  have parseEmpty : descriptor.record.Record.parse (⟨[], by decide⟩ : Slice Std.U8) =
      .ok (.Ok ⟨⟨[], by decide⟩⟩) := by
    unfold descriptor.record.Record.parse
    rw [decodeEmpty]
    rfl
  unfold descriptor.schema.Schema.decode
  rw [parseEmpty]
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  change descriptor.schema.Schema.decode_loop ⟨[]⟩ emptySchema = .ok (.Ok emptySchema)
  unfold descriptor.schema.Schema.decode_loop
  apply loop_done_with_pos
  · have hcheck := check_imports_empty
    simp [descriptor.schema.Schema.decode_loop.body,
      core.slice.iter.IteratorSliceIter.next, hcheck,
        core.result.Result.Insts.CoreOpsTry.branch]
  · change 0 < 0 + 1
    decide

end SchemaDecode


-- ---------------------------------------------------------------------------
-- Advisory client state machine laws beyond Client/ClientLaws.

namespace ClientExtra

private theorem loop_done_pos {σ α : Type} [LoopBound σ]
    (body : σ → Result (ControlFlow σ α)) (x : σ) (y : α)
    (h : body x = .ok (.done y)) (hpos : 0 < LoopBound.steps x) :
    loop body x = .ok y := by
  have hpos' : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos']
  simp [iterate, h]

theorem reject_current_after_pending_single (self : client.Client)
    (maximum : context.Profile) (response : context.Response)
    (now : freshness.Timestamp) (h : self.retention = .Single) :
    client.Client.reject_current_after_pending self maximum response now =
      .ok (⟨false, true, client.RefreshAction.None, ⟨0, by decide⟩⟩,
        { self with history := alloc.vec.Vec.new client.Frame }) := by
  unfold client.Client.reject_current_after_pending
  simp [h]

theorem reject_current_after_pending_multi (self : client.Client)
    (maximum : context.Profile) (response : context.Response)
    (now : freshness.Timestamp) (h : self.retention = .Multi) :
    client.Client.reject_current_after_pending self maximum response now =
      .ok (⟨false, true, client.RefreshAction.None, ⟨0, by decide⟩⟩, self) := by
  cases self with
  | mk catalog session retention generation pending subject floor loaded_etag history =>
    simp at h
    subst h
    simp [client.Client.reject_current_after_pending]

theorem receive_not_current (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok false) :
    client.Client.receive c t resp now =
      .ok (⟨false, false, client.RefreshAction.None, ⟨0, by decide⟩⟩, c) := by
  unfold client.Client.receive
  simp [hconsumed, hcurrent]

theorem receive_no_service (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = none) :
    client.Client.receive c t resp now =
      .ok (⟨false, true, client.RefreshAction.None, ⟨0, by decide⟩⟩,
        { c with pending := false }) := by
  unfold client.Client.receive
  have hnone : descriptor.Catalog.impl.service c.catalog = .ok none := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  simp [hconsumed, hcurrent, hnone]

theorem receive_empty_token (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val = []) :
    client.Client.receive c t resp now =
      client.Client.reject_current_after_pending { c with pending := false }
        t.maximum resp now := by
  unfold client.Client.receive
  have hsome : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have hempty : name.Text.is_empty resp.stamp.token = .ok true := by
    rw [AuthzProof.textIsEmpty]
    simp [htoken]
  simp [hconsumed, hcurrent, hsome, textClone, hempty]

theorem receive_empty_token_single (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val = [])
    (hret : c.retention = .Single) :
    client.Client.receive c t resp now =
      .ok (⟨false, true, client.RefreshAction.None, ⟨0, by decide⟩⟩,
        { c with pending := false, history := alloc.vec.Vec.new client.Frame }) := by
  rw [receive_empty_token c t resp now service hconsumed hcurrent hservice htoken]
  have hs := reject_current_after_pending_single { c with pending := false }
    t.maximum resp now hret
  rw [hs]

theorem receive_empty_token_multi (c : client.Client) (t : client.Ticket)
    (resp : context.Response) (now : freshness.Timestamp) (service : name.Text)
    (hconsumed : t.consumed = false)
    (hcurrent : client.Client.current_ticket c { t with consumed := true } = .ok true)
    (hservice : c.catalog.service = some service)
    (htoken : resp.stamp.token.val = [])
    (hret : c.retention = .Multi) :
    client.Client.receive c t resp now =
      .ok (⟨false, true, client.RefreshAction.None, ⟨0, by decide⟩⟩,
        { c with pending := false }) := by
  rw [receive_empty_token c t resp now service hconsumed hcurrent hservice htoken]
  rw [reject_current_after_pending_multi { c with pending := false }
    t.maximum resp now hret]

theorem usable_methods_empty (c : client.Client) (scope : Option name.Name)
    (ceiling : policy.Ceiling) (now : freshness.Timestamp)
    (h : c.catalog.methods.val = []) :
    client.Client.usable_methods c scope ceiling now =
      .ok (alloc.vec.Vec.new client.UsableMethod) := by
  unfold client.Client.usable_methods
  unfold client.Client.usable_methods_loop
  apply loop_done_pos
  · simp [client.Client.usable_methods_loop.body, h,
      AuthzProof.Primitives.uscalar_lt_iff, descriptor.Catalog.impl.methods]
  · change 0 < UScalarTy.Usize.size - 0
    decide

theorem allowed_keys_root_empty (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp)
    (hroot : name.Name.is_root target = .ok true)
    (hkeys : c.catalog.keys.val = []) :
    client.Client.allowed_keys c target now =
      .ok (alloc.vec.Vec.new name.Text) := by
  unfold client.Client.allowed_keys
  have hloop : client.Client.allowed_keys_loop0 c target now
      (alloc.vec.Vec.new name.Text) (⟨0, by decide⟩ : Std.Usize) =
      .ok (alloc.vec.Vec.new name.Text) := by
    unfold client.Client.allowed_keys_loop0
    apply loop_done_pos
    · simp [client.Client.allowed_keys_loop0.body, hkeys,
        AuthzProof.Primitives.uscalar_lt_iff, descriptor.Catalog.impl.keys]
    · change 0 < UScalarTy.Usize.size - 0
      decide
  simp [hroot, hloop]

theorem allowed_keys_resource_empty (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp)
    (hroot : name.Name.is_root target = .ok false)
    (hres : descriptor.Catalog.is_resource c.catalog target = .ok true)
    (hkeys : c.catalog.keys.val = []) :
    client.Client.allowed_keys c target now =
      .ok (alloc.vec.Vec.new name.Text) := by
  unfold client.Client.allowed_keys
  have hloop : client.Client.allowed_keys_loop1 c.catalog c.session c.retention
      c.generation c.pending c.subject c.floor c.loaded_etag c.history
      target now (alloc.vec.Vec.new name.Text) (⟨0, by decide⟩ : Std.Usize) =
      .ok (alloc.vec.Vec.new name.Text) := by
    unfold client.Client.allowed_keys_loop1
    apply loop_done_pos
    · simp [client.Client.allowed_keys_loop1.body, hkeys,
        AuthzProof.Primitives.uscalar_lt_iff, descriptor.Catalog.impl.keys]
    · change 0 < UScalarTy.Usize.size - 0
      decide
  simp [hroot, hres, hloop]


theorem offer_with_aliases_unknown_read_only (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok none)
    (hread : policy.Ceiling.read_only ceiling = .ok true) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Err client.Unavailable.Effect) := by
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, hread, bind_ok]

theorem offer_with_aliases_unknown_unrestricted (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok none)
    (hread : policy.Ceiling.read_only ceiling = .ok false) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, hread, bind_ok]

theorem offer_with_aliases_availability_error (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (error : client.Unavailable)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Err error)) :
    client.Client.offer_with_aliases c call ceiling now aliases = .ok (.Err error) := by
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, AuthzProof.Primitives.branch_exact,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, bind_ok]

theorem offer_with_aliases_unimplemented (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (hdisp : method.disposition = .Unimplemented) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Err client.Unavailable.Unimplemented) := by
  apply offer_with_aliases_availability_error c call ceiling now aliases method
    client.Unavailable.Unimplemented hlookup
  exact AuthzProof.FlowSupport.availability_unimplemented method ceiling hdisp

theorem offer_with_aliases_handler_policy_defer (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (policyName : name.Text)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .HandlerPolicy policyName) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, hdisp, AuthzProof.Primitives.branch_exact, bind_ok]

theorem offer_with_aliases_undeclared_defer (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Undeclared) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, hdisp, AuthzProof.Primitives.branch_exact, bind_ok]

theorem offer_with_aliases_ceiling_deny (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Requirements)
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok true) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .DenyCeiling)) := by
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, hdisp, hdeny,
    AuthzProof.Primitives.branch_exact, bind_ok]

theorem offer_with_aliases_bind_error_defer (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (decodeError : request.DecodeError)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Requirements)
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Err decodeError)) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  unfold client.Client.offer_with_aliases
  simp [AuthzProof.textAsBytes, hlookup, havail, hdisp, hdeny, hbind,
    AuthzProof.Primitives.branch_exact, bind_ok]

theorem offer_with_aliases_invalid_plan_defer (c : client.Client)
    (call : request.Call) (ceiling : policy.Ceiling)
    (now : freshness.Timestamp) (aliases : Slice alias.Alias)
    (method : descriptor.Method) (plan : request.Plan)
    (hlookup : descriptor.Catalog.lookup c.catalog call.rpc = .ok (some method))
    (havail : client.Method.availability method ceiling = .ok (.Ok ()))
    (hdisp : method.disposition = .Requirements)
    (hdeny : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hbind : request.bind_with_aliases c.catalog.schema method call.body aliases =
      .ok (.Ok plan))
    (hbatch : method.batch = none)
    (hpartial : plan.partial = false)
    (hinvalid : plan.invalid = true)
    (checks checks1 : alloc.vec.Vec request.Check)
    (hpush : client.push_checks (alloc.vec.Vec.new request.Check)
      (alloc.vec.Vec.deref plan.operation) (⟨0, by decide⟩ : Std.Usize) = .ok checks)
    (hloop : client.Client.atomic_batch_verdict_loop plan.items checks false
      (⟨0, by decide⟩ : Std.Usize) = .ok (checks1, false))
    (hceil : client.ceiling_denies (alloc.vec.Vec.deref checks1) ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false) :
    client.Client.offer_with_aliases c call ceiling now aliases =
      .ok (.Ok (.Atomic .Defer)) := by
  unfold client.Client.offer_with_aliases
  simp only [AuthzProof.textAsBytes, hlookup, havail, hdisp, hdeny, hbind, hbatch, hpartial,
    hinvalid, client.Client.atomic_batch_verdict, alloc.vec.Vec.deref_eq,
    AuthzProof.Primitives.branch_exact, bind_ok, Bool.not_true, Bool.false_eq_true, ite_false] at *
  rw [hpush, bind_ok, hloop, bind_ok, hceil, bind_ok]
  rfl

theorem dispatch_invalid_anchor (c : client.Client)
    (anchors : alloc.vec.Vec name.Name) (maximum : context.Profile)
    (service : name.Text) (error : client.ClientError)
    (hservice : c.catalog.service = some service)
    (hnonempty : anchors.val ≠ [])
    (hmax : anchors.val.length ≤ 1024)
    (hvalidate : client.Client.validate_anchors c anchors = .ok (.Err error)) :
    client.Client.dispatch c anchors maximum = .ok (.Err error, c) := by
  unfold client.Client.dispatch
  have hs : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have hempty : alloc.vec.Vec.is_empty anchors = .ok false := by
    simp [alloc.vec.Vec.is_empty, hnonempty]
  have hnotbig : ¬ (alloc.vec.Vec.len anchors > (⟨1024, by decide⟩ : Std.Usize)) := by
    show ¬ (1024 < anchors.val.length)
    omega
  simp [hs, textClone, hempty, hnotbig, client.max_anchors, hvalidate,
    AuthzProof.Primitives.branch_exact,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, bind_ok]

theorem dispatch_advance_error (c : client.Client) (c1 : client.Client)
    (anchors : alloc.vec.Vec name.Name) (maximum : context.Profile)
    (service : name.Text) (error : client.ClientError)
    (hservice : c.catalog.service = some service)
    (hnonempty : anchors.val ≠ [])
    (hmax : anchors.val.length ≤ 1024)
    (hvalidate : client.Client.validate_anchors c anchors = .ok (.Ok ()))
    (hadvance : client.Client.advance_generation c = .ok (.Err error, c1)) :
    client.Client.dispatch c anchors maximum = .ok (.Err error, c1) := by
  unfold client.Client.dispatch
  have hs : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have hempty : alloc.vec.Vec.is_empty anchors = .ok false := by
    simp [alloc.vec.Vec.is_empty, hnonempty]
  have hnotbig : ¬ (alloc.vec.Vec.len anchors > (⟨1024, by decide⟩ : Std.Usize)) := by
    show ¬ (1024 < anchors.val.length)
    omega
  simp [hs, textClone, hempty, hnotbig, client.max_anchors, hvalidate, hadvance,
    AuthzProof.Primitives.branch_exact,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame, bind_ok]

end ClientExtra


-- ---------------------------------------------------------------------------
-- Gateway routing and normalization.

namespace GatewayLaws

def noRoute : Str := Str.ofBytes [78, 79, 95, 82, 79, 85, 84, 69]
def invalidMetadata : Str :=
  Str.ofBytes [73, 78, 86, 65, 76, 73, 68, 95, 77, 69, 84, 65, 68, 65, 84, 65]
def invalidQuery : Str :=
  Str.ofBytes [73, 78, 86, 65, 76, 73, 68, 95, 81, 85, 69, 82, 89]
def conflictingField : Str :=
  Str.ofBytes [67, 79, 78, 70, 76, 73, 67, 84, 73, 78, 71, 95, 70, 73, 69, 76, 68]
def unknownField : Str :=
  Str.ofBytes [85, 78, 75, 78, 79, 87, 78, 95, 70, 73, 69, 76, 68]

theorem strOfBytes_bytes_eq (xs : List Nat)
    (h1 : xs.length < UScalarTy.Usize.size) (v1 : ∀ x ∈ xs, x < 256)
    (h2 : xs.length < UScalarTy.Usize.size) (v2 : ∀ x ∈ xs, x < 256) :
    (Str.ofBytes xs h1 v1).bytes = (Str.ofBytes xs h2 v2).bytes := by
  apply Slice.val_inj
  simp [Str.ofBytes]

theorem gateway_error_exact (request1 : request.GatewayRequest) (message : Str) :
    request.gateway_error request1 message =
      .ok { request1 with ok := false, error := some message.bytes } := by
  unfold request.gateway_error
  have hfrom : name.Text.Insts.CoreConvertFromShared0Str.from message = .ok message.bytes :=
    AuthzProof.textFrom message
  simp [hfrom, bind_ok]

theorem normalize_no_route (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (hroute : request.Gateway.route g method target = .ok none) :
    request.Gateway.normalize g method target body headers =
      .ok { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
            metadata := alloc.vec.Vec.new (name.Text × name.Text), ok := false,
            error := some noRoute.bytes } := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textClone, hroute, gateway_error_exact, bind_ok]
  exact strOfBytes_bytes_eq [78, 79, 95, 82, 79, 85, 84, 69] _ _ _ _

theorem normalize_invalid_metadata (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text))
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok none) :
    request.Gateway.normalize g method target body headers =
      .ok { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
            metadata := alloc.vec.Vec.new (name.Text × name.Text), ok := false,
            error := some invalidMetadata.bytes } := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textClone, hroute, hheaders, gateway_error_exact, bind_ok]
  exact strOfBytes_bytes_eq [73, 78, 86, 65, 76, 73, 68, 95, 77, 69, 84, 65, 68, 65, 84, 65] _ _ _ _

theorem normalize_invalid_query (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text)) (normalized : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok none) :
    request.Gateway.normalize g method target body headers =
      .ok { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
            metadata := normalized, ok := false, error := some invalidQuery.bytes } := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit, hquery,
    gateway_error_exact, bind_ok]
  exact strOfBytes_bytes_eq [73, 78, 86, 65, 76, 73, 68, 95, 81, 85, 69, 82, 89] _ _ _ _

theorem normalize_conflict_body (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text)) (normalized : alloc.vec.Vec (name.Text × name.Text))
    (queryPairs : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8) (discarded : alloc.vec.Vec (name.Text × name.Text))
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (hbody : request.apply_body_fields body routed = .ok (false, discarded)) :
    request.Gateway.normalize g method target body headers =
      .ok { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
            metadata := normalized, ok := false, error := some conflictingField.bytes } := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit, hquery,
    hbody, gateway_error_exact, bind_ok]
  exact strOfBytes_bytes_eq [67, 79, 78, 70, 76, 73, 67, 84, 73, 78, 71, 95, 70, 73, 69, 76, 68] _ _ _ _

theorem normalize_conflict_query (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text)) (normalized : alloc.vec.Vec (name.Text × name.Text))
    (queryPairs : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (afterBody afterQuery : alloc.vec.Vec (name.Text × name.Text))
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (hbody : request.apply_body_fields body routed = .ok (true, afterBody))
    (hsecond : request.apply_body_fields queryPairs afterBody = .ok (false, afterQuery)) :
    request.Gateway.normalize g method target body headers =
      .ok { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
            metadata := normalized, ok := false, error := some conflictingField.bytes } := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit, hquery,
    hbody, hsecond, gateway_error_exact, bind_ok]
  exact strOfBytes_bytes_eq [67, 79, 78, 70, 76, 73, 67, 84, 73, 78, 71, 95, 70, 73, 69, 76, 68] _ _ _ _

theorem normalize_unknown_field (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text)) (normalized : alloc.vec.Vec (name.Text × name.Text))
    (queryPairs : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (afterBody afterQuery : alloc.vec.Vec (name.Text × name.Text))
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (hbody : request.apply_body_fields body routed = .ok (true, afterBody))
    (hsecond : request.apply_body_fields queryPairs afterBody = .ok (true, afterQuery))
    (hnotallowed : request.all_fields_allowed g.fields afterQuery = .ok false) :
    request.Gateway.normalize g method target body headers =
      .ok { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
            metadata := normalized, ok := false, error := some unknownField.bytes } := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit, hquery,
    hbody, hsecond, hnotallowed, gateway_error_exact, bind_ok]
  exact strOfBytes_bytes_eq [85, 78, 75, 78, 79, 87, 78, 95, 70, 73, 69, 76, 68] _ _ _ _

theorem normalize_success (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text)) (normalized : alloc.vec.Vec (name.Text × name.Text))
    (queryPairs : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (afterBody afterQuery : alloc.vec.Vec (name.Text × name.Text))
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (hbody : request.apply_body_fields body routed = .ok (true, afterBody))
    (hsecond : request.apply_body_fields queryPairs afterBody = .ok (true, afterQuery))
    (hallowed : request.all_fields_allowed g.fields afterQuery = .ok true) :
    request.Gateway.normalize g method target body headers =
      .ok { rpc := g.rpc, request := afterQuery, metadata := normalized, ok := true,
            error := none } := by
  unfold request.Gateway.normalize
  simp [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit, hquery,
    hbody, hsecond, hallowed, bind_ok]


theorem normalize_success_iff (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text))
    (normalized : alloc.vec.Vec (name.Text × name.Text))
    (queryPairs : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs))
    (result : request.GatewayRequest) :
    request.Gateway.normalize g method target body headers = .ok result ∧
      result.error = none ↔
    ∃ afterBody afterQuery : alloc.vec.Vec (name.Text × name.Text),
      request.apply_body_fields body routed = .ok (true, afterBody) ∧
      request.apply_body_fields queryPairs afterBody = .ok (true, afterQuery) ∧
      request.all_fields_allowed g.fields afterQuery = .ok true ∧
      result = { rpc := g.rpc, request := afterQuery, metadata := normalized, ok := true,
                 error := none } := by
  constructor
  · rintro ⟨hres, herr⟩
    have hres0 := hres
    unfold request.Gateway.normalize at hres
    simp only [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit,
      hquery, alloc.vec.Vec.deref, bind_ok] at hres
    cases hbody : request.apply_body_fields body routed with
    | fail e =>
      rw [hbody] at hres
      simp [bind_fail] at hres
    | exhausted =>
      rw [hbody] at hres
      simp [bind_exhausted] at hres
    | ok pair =>
      rcases pair with ⟨b, afterBody⟩
      cases b
      · have hnorm := normalize_conflict_body g method target body headers routed normalized
          queryPairs index front queryRaw afterBody hroute hheaders hfind hsplit hquery hbody
        rw [hnorm] at hres0
        have same := Result.ok.inj hres0
        subst same
        simp [conflictingField] at herr
      · rw [hbody] at hres
        simp only [bind_ok] at hres
        cases hsecond : request.apply_body_fields queryPairs afterBody with
        | fail e =>
          rw [hsecond] at hres
          simp [bind_fail] at hres
        | exhausted =>
          rw [hsecond] at hres
          simp [bind_exhausted] at hres
        | ok pair2 =>
          rcases pair2 with ⟨b2, afterQuery⟩
          cases b2
          · have hnorm := normalize_conflict_query g method target body headers routed
              normalized queryPairs index front queryRaw afterBody afterQuery
              hroute hheaders hfind hsplit hquery hbody hsecond
            rw [hnorm] at hres0
            have same := Result.ok.inj hres0
            subst same
            simp [conflictingField] at herr
          · rw [hsecond] at hres
            simp only [bind_ok] at hres
            cases hallowed : request.all_fields_allowed g.fields afterQuery with
            | fail e =>
              rw [hallowed] at hres
              simp [bind_fail] at hres
            | exhausted =>
              rw [hallowed] at hres
              simp [bind_exhausted] at hres
            | ok allowed =>
              cases allowed
              · have hnorm := normalize_unknown_field g method target body headers routed
                  normalized queryPairs index front queryRaw afterBody afterQuery
                  hroute hheaders hfind hsplit hquery hbody hsecond hallowed
                rw [hnorm] at hres0
                have same := Result.ok.inj hres0
                subst same
                simp [unknownField] at herr
              · have hnorm := normalize_success g method target body headers routed
                  normalized queryPairs index front queryRaw afterBody afterQuery
                  hroute hheaders hfind hsplit hquery hbody hsecond hallowed
                rw [hnorm] at hres0
                have same := Result.ok.inj hres0
                subst same
                exact ⟨afterBody, afterQuery, rfl, hsecond, hallowed, rfl⟩
  · rintro ⟨afterBody, afterQuery, hbody, hsecond, hallowed, rfl⟩
    refine ⟨?_, rfl⟩
    exact normalize_success g method target body headers routed normalized queryPairs index
      front queryRaw afterBody afterQuery hroute hheaders hfind hsplit hquery hbody hsecond hallowed

theorem normalize_conflict_iff (g : request.Gateway) (method target : name.Text)
    (body : Slice (name.Text × name.Text)) (headers : Slice (name.Text × name.Text))
    (routed : alloc.vec.Vec (name.Text × name.Text))
    (normalized : alloc.vec.Vec (name.Text × name.Text))
    (queryPairs : alloc.vec.Vec (name.Text × name.Text))
    (index : Std.Usize) (front queryRaw : Slice Std.U8)
    (hroute : request.Gateway.route g method target = .ok (some routed))
    (hheaders : request.normalize_headers headers = .ok (some normalized))
    (hfind : request.find_query_start target = .ok index)
    (hsplit : core.slice.Slice.split_at target index = .ok (front, queryRaw))
    (hquery : request.query_pairs queryRaw = .ok (some queryPairs)) :
    (∃ result : request.GatewayRequest,
      request.Gateway.normalize g method target body headers = .ok result ∧
      result.error = some conflictingField.bytes) ↔
    (∃ discarded : alloc.vec.Vec (name.Text × name.Text),
      request.apply_body_fields body routed = .ok (false, discarded)) ∨
    (∃ afterBody discarded : alloc.vec.Vec (name.Text × name.Text),
      request.apply_body_fields body routed = .ok (true, afterBody) ∧
      request.apply_body_fields queryPairs afterBody = .ok (false, discarded)) := by
  constructor
  · rintro ⟨result, hres, herr⟩
    have hres0 := hres
    unfold request.Gateway.normalize at hres
    simp only [AuthzProof.textAsBytes, AuthzProof.textClone, hroute, hheaders, hfind, hsplit,
      hquery, alloc.vec.Vec.deref, bind_ok] at hres
    cases hbody : request.apply_body_fields body routed with
    | fail e =>
      rw [hbody] at hres
      simp [bind_fail] at hres
    | exhausted =>
      rw [hbody] at hres
      simp [bind_exhausted] at hres
    | ok pair =>
      rcases pair with ⟨b, afterBody⟩
      cases b
      · left
        exact ⟨afterBody, rfl⟩
      · rw [hbody] at hres
        simp only [bind_ok] at hres
        cases hsecond : request.apply_body_fields queryPairs afterBody with
        | fail e =>
          rw [hsecond] at hres
          simp [bind_fail] at hres
        | exhausted =>
          rw [hsecond] at hres
          simp [bind_exhausted] at hres
        | ok pair2 =>
          rcases pair2 with ⟨b2, afterQuery⟩
          cases b2
          · right
            refine ⟨afterBody, afterQuery, rfl, hsecond⟩
          · rw [hsecond] at hres
            simp only [bind_ok] at hres
            cases hallowed : request.all_fields_allowed g.fields afterQuery with
            | fail e =>
              rw [hallowed] at hres
              simp [bind_fail] at hres
            | exhausted =>
              rw [hallowed] at hres
              simp [bind_exhausted] at hres
            | ok allowed =>
              cases allowed
              · have hnorm := normalize_unknown_field g method target body headers routed
                  normalized queryPairs index front queryRaw afterBody afterQuery
                  hroute hheaders hfind hsplit hquery hbody hsecond hallowed
                rw [hnorm] at hres0
                have same := Result.ok.inj hres0
                subst same
                have bytes := congrArg (fun t : name.Text => t.val)
                  (Option.some.inj herr)
                simp [unknownField, conflictingField, Str.ofBytes] at bytes
              · have hnorm := normalize_success g method target body headers routed
                  normalized queryPairs index front queryRaw afterBody afterQuery
                  hroute hheaders hfind hsplit hquery hbody hsecond hallowed
                rw [hnorm] at hres0
                have same := Result.ok.inj hres0
                subst same
                simp at herr
  · rintro (⟨discarded, hbody⟩ | ⟨afterBody, discarded, hbody, hsecond⟩)
    · let witness : request.GatewayRequest :=
        { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
          metadata := normalized, ok := false, error := some conflictingField.bytes }
      refine ⟨witness, ?_, rfl⟩
      exact normalize_conflict_body g method target body headers routed normalized queryPairs
        index front queryRaw discarded hroute hheaders hfind hsplit hquery hbody
    · let witness : request.GatewayRequest :=
        { rpc := g.rpc, request := alloc.vec.Vec.new (name.Text × name.Text),
          metadata := normalized, ok := false, error := some conflictingField.bytes }
      refine ⟨witness, ?_, rfl⟩
      exact normalize_conflict_query g method target body headers routed normalized queryPairs
        index front queryRaw afterBody discarded hroute hheaders hfind hsplit hquery hbody hsecond


theorem slice_split_at_len {α : Type} (s : Slice α) :
    ∃ tail : Slice α,
      core.slice.Slice.split_at s (Slice.len s) = .ok (s, tail) := by
  obtain ⟨left, right, eq, append, hlen⟩ :=
    Aeneas.Bounded.split_at_spec s (Slice.len s) (Nat.le_refl _)
  change left.val.length = s.val.length at hlen
  have lengths := congrArg List.length append
  simp only [List.length_append] at lengths
  have rightLen : right.val.length = 0 := by omega
  have rightNil : right.val = [] := by
    cases hv : right.val with
    | nil => rfl
    | cons x xs => simp [hv] at rightLen
  have leftVal : left.val = s.val := by
    rw [← append, rightNil, List.append_nil]
  have leftEq : left = s := Slice.val_inj leftVal
  rw [leftEq] at eq
  exact ⟨right, eq⟩

private theorem route_loop_runs_aux (raw : Slice Std.U8) (remaining : Nat) :
    ∀ (i : Std.Usize), i.val ≤ raw.val.length →
      raw.val.length - i.val = remaining →
      ∃ steps finish, steps ≤ raw.val.length - i.val + 1 ∧
        Runs (fun j => request.Gateway.route_loop.body raw (Slice.len raw) j)
          i steps (.ok finish) ∧ finish.val ≤ raw.val.length := by
  induction remaining using Nat.strongRecOn with
  | ind remaining ih =>
    intro i hle hrem
    by_cases hlt : i.val < raw.val.length
    · have hidx : Slice.index_usize raw i = .ok raw.val[i.val] :=
        Slice.index_usize_of_lt raw i hlt
      have hlt' : i < Slice.len raw := hlt
      by_cases q : raw.val[i.val].val = 63
      · refine ⟨1, i, by omega, ?_, hle⟩
        apply Runs.done
        unfold request.Gateway.route_loop.body
        rw [ite_eq_left hlt']
        simp only [hidx, bind_ok]
        rw [ite_eq_left ((AuthzProof.Primitives.uscalar_eq_iff _ _).mpr q)]
      · have hnext : i.val + 1 < UScalarTy.Usize.size := by
          have := raw.bound
          omega
        let j : Std.Usize := ⟨i.val + 1, hnext⟩
        have hadd : i + (⟨1, by decide⟩ : Std.Usize) = Result.ok j :=
          UScalar.add_of_lt i (⟨1, by decide⟩ : Std.Usize) hnext
        have hjle : j.val ≤ raw.val.length := by
          dsimp [j]
          omega
        have hremj : raw.val.length - j.val < remaining := by
          rw [← hrem]
          dsimp [j]
          omega
        obtain ⟨steps, finish, bound, run, finishLe⟩ :=
          ih (raw.val.length - j.val) hremj j hjle rfl
        refine ⟨steps + 1, finish, ?_, ?_, finishLe⟩
        · dsimp [j] at bound
          omega
        · apply Runs.cont (x' := j)
          · unfold request.Gateway.route_loop.body
            rw [ite_eq_left hlt']
            simp only [hidx, bind_ok]
            have hfalse : ¬ (raw.val[i.val] = (⟨63, by decide⟩ : Std.U8)) := by
              intro h
              exact q (congrArg UScalar.val h)
            rw [ite_eq_right hfalse]
            simp [hadd]
          · exact run
    · refine ⟨1, Slice.len raw, by omega, ?_, by simp [Slice.len]⟩
      apply Runs.done
      have hnotlt : ¬ (i < Slice.len raw) := hlt
      simp [request.Gateway.route_loop.body, hnotlt]

theorem route_loop_total (raw : Slice Std.U8) (i : Std.Usize)
    (hle : i.val ≤ raw.val.length) :
    ∃ finish, request.Gateway.route_loop raw (Slice.len raw) i = .ok finish ∧
      finish.val ≤ raw.val.length := by
  obtain ⟨steps, finish, bound, run, finishLe⟩ :=
    route_loop_runs_aux raw (raw.val.length - i.val) i hle rfl
  have ibound : steps ≤ UScalarTy.Usize.size - i.val := by
    have hb := raw.bound
    omega
  exact ⟨finish, run.iterate_eq ibound, finishLe⟩

theorem gateway_route_not_slash (g : request.Gateway) (target : name.Text)
    (first : Std.U8) (rest : List Std.U8)
    (htarget : target.val = first :: rest)
    (hslash : first ≠ (⟨47, by decide⟩ : Std.U8)) :
    request.Gateway.route g g.method target = .ok none := by
  have hne : core.cmp.PartialEq.ne.trait_default
      name.Text.Insts.CoreCmpPartialEqText g.method g.method = .ok false := by
    unfold core.cmp.PartialEq.ne.trait_default
    simp [AuthzProof.textEquality g.method g.method]
  have hemp : core.slice.Slice.is_empty target = .ok false := by
    change Result.ok target.val.isEmpty = .ok false
    simp [htarget]
  have hidx : Slice.index_usize target (⟨0, by decide⟩ : Std.Usize) = .ok first := by
    have h0 := Slice.index_usize_of_lt target (⟨0, by decide⟩ : Std.Usize)
      (by simp [htarget])
    simpa [htarget] using h0
  have hvalNe : first.val ≠ 47 := by
    intro same
    exact hslash (UScalar.val_inj same)
  unfold request.Gateway.route
  simp [hne, AuthzProof.textAsBytes, hemp, hidx,
    AuthzProof.Primitives.uscalar_eq_iff, hvalNe, bind_ok]


theorem gateway_route_suffix_none_exact (g : request.Gateway) (method target : name.Text)
    (first : Std.U8) (rest : List Std.U8) (pathEnd pathIndex : Std.Usize)
    (head afterSlash pathOnly discarded : Slice Std.U8)
    (hsame : g.method = method)
    (htarget : target.val = first :: rest)
    (hfirst : first.val = 47)
    (hsize : target.val.length ≤ 4194304)
    (hloop : request.Gateway.route_loop target (Slice.len target)
      (⟨1, by decide⟩ : Std.Usize) = .ok pathEnd)
    (hsub : pathEnd - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathIndex)
    (hsplit1 : core.slice.Slice.split_at target (⟨1, by decide⟩ : Std.Usize) =
      .ok (head, afterSlash))
    (hsplit2 : core.slice.Slice.split_at afterSlash pathIndex = .ok (pathOnly, discarded))
    (hsuffix : g.suffix = none) :
    request.Gateway.route g method target =
      request.match_gateway_path g.fields pathOnly := by
  have heqText : name.Text.Insts.CoreCmpPartialEqText.eq g.method method = .ok true := by
    rw [AuthzProof.textEquality]
    simp [hsame]
  have hne : core.cmp.PartialEq.ne.trait_default
      name.Text.Insts.CoreCmpPartialEqText g.method method = .ok false := by
    unfold core.cmp.PartialEq.ne.trait_default
    simp only [heqText, bind_ok]
    rfl
  have hemp : core.slice.Slice.is_empty target = .ok false := by
    change Result.ok target.val.isEmpty = .ok false
    simp [htarget]
  have hidx : Slice.index_usize target (⟨0, by decide⟩ : Std.Usize) =
      .ok first := by
    have h0 := Slice.index_usize_of_lt target (⟨0, by decide⟩ : Std.Usize)
      (by simp [htarget])
    simpa [htarget] using h0
  have hfirstEq : first = (⟨47, by decide⟩ : Std.U8) :=
    (AuthzProof.Primitives.uscalar_eq_iff _ _).mpr hfirst
  have hbneFalse : (first != (⟨47, by decide⟩ : Std.U8)) = false := by
    simp [hfirstEq]
  have hslash : ¬ Slice.len target > (⟨4194304, by decide⟩ : Std.Usize) := by
    show ¬ (4194304 < target.val.length)
    omega
  obtain ⟨tail, hself⟩ := slice_split_at_len pathOnly
  unfold request.Gateway.route
  simp only [hne, bind_ok, Bool.false_eq_true, ite_false, AuthzProof.textAsBytes,
    hemp, hidx, hbneFalse, hslash, hloop, hsub,
    hsplit1, hsplit2, hsuffix, hself]
  cases hpath : request.match_gateway_path g.fields pathOnly with
  | ok result =>
    cases result <;> simp [hpath]
  | fail error => simp [hpath]
  | exhausted => simp [hpath]

theorem gateway_route_suffix_none_accepts_iff (g : request.Gateway)
    (method target : name.Text) (first : Std.U8) (rest : List Std.U8)
    (pathEnd pathIndex : Std.Usize)
    (head afterSlash pathOnly discarded : Slice Std.U8)
    (hsame : g.method = method)
    (htarget : target.val = first :: rest)
    (hfirst : first.val = 47)
    (hsize : target.val.length ≤ 4194304)
    (hloop : request.Gateway.route_loop target (Slice.len target)
      (⟨1, by decide⟩ : Std.Usize) = .ok pathEnd)
    (hsub : pathEnd - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathIndex)
    (hsplit1 : core.slice.Slice.split_at target (⟨1, by decide⟩ : Std.Usize) =
      .ok (head, afterSlash))
    (hsplit2 : core.slice.Slice.split_at afterSlash pathIndex = .ok (pathOnly, discarded))
    (hsuffix : g.suffix = none) :
    (∃ pairs, request.Gateway.route g method target = .ok (some pairs)) ↔
      ∃ pairs, request.match_gateway_path g.fields pathOnly = .ok (some pairs) := by
  rw [gateway_route_suffix_none_exact g method target first rest pathEnd pathIndex head afterSlash
    pathOnly discarded hsame htarget hfirst hsize hloop hsub hsplit1 hsplit2 hsuffix]

theorem gateway_route_suffix_none_refusal_iff (g : request.Gateway)
    (method target : name.Text) (first : Std.U8) (rest : List Std.U8)
    (pathEnd pathIndex : Std.Usize)
    (head afterSlash pathOnly discarded : Slice Std.U8)
    (hsame : g.method = method)
    (htarget : target.val = first :: rest)
    (hfirst : first.val = 47)
    (hsize : target.val.length ≤ 4194304)
    (hloop : request.Gateway.route_loop target (Slice.len target)
      (⟨1, by decide⟩ : Std.Usize) = .ok pathEnd)
    (hsub : pathEnd - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathIndex)
    (hsplit1 : core.slice.Slice.split_at target (⟨1, by decide⟩ : Std.Usize) =
      .ok (head, afterSlash))
    (hsplit2 : core.slice.Slice.split_at afterSlash pathIndex = .ok (pathOnly, discarded))
    (hsuffix : g.suffix = none) :
    request.Gateway.route g method target = .ok none ↔
      request.match_gateway_path g.fields pathOnly = .ok none := by
  rw [gateway_route_suffix_none_exact g method target first rest pathEnd pathIndex head afterSlash
    pathOnly discarded hsame htarget hfirst hsize hloop hsub hsplit1 hsplit2 hsuffix]


theorem gateway_parse_not_slash (method rpc template : name.Text)
    (first : Std.U8) (rest : List Std.U8)
    (htemplate : template.val = first :: rest)
    (hnot : first.val ≠ 47) :
    request.Gateway.parse method rpc template = .ok none := by
  have hemp : core.slice.Slice.is_empty template = .ok false := by
    change Result.ok template.val.isEmpty = .ok false
    simp [htemplate]
  have hidx : Slice.index_usize template (⟨0, by decide⟩ : Std.Usize) = .ok first := by
    have h0 := Slice.index_usize_of_lt template (⟨0, by decide⟩ : Std.Usize)
      (by simp [htemplate])
    simpa [htemplate] using h0
  unfold request.Gateway.parse
  simp [AuthzProof.textAsBytes, hemp, hidx,
    AuthzProof.Primitives.uscalar_eq_iff, hnot, bind_ok]

theorem gateway_parse_slash_only (method rpc : name.Text) :
    request.Gateway.parse method rpc
      (⟨[⟨47, by decide⟩], by decide⟩ : name.Text) = .ok none := rfl


theorem gateway_route_suffix_some_exact (g : request.Gateway) (method target : name.Text)
    (first : Std.U8) (rest : List Std.U8) (suffix : name.Text)
    (pathEnd pathIndex sumLength suffixLength pathLength : Std.Usize)
    (head afterSlash pathOnly discardedPath path pathTail : Slice Std.U8)
    (colon : Std.U8)
    (hsame : g.method = method)
    (htarget : target.val = first :: rest)
    (hfirst : first.val = 47)
    (hsize : target.val.length ≤ 4194304)
    (hloop : request.Gateway.route_loop target (Slice.len target)
      (⟨1, by decide⟩ : Std.Usize) = .ok pathEnd)
    (hsubPrefix : pathEnd - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathIndex)
    (hsplit1 : core.slice.Slice.split_at target (⟨1, by decide⟩ : Std.Usize) =
      .ok (head, afterSlash))
    (hsplit2 : core.slice.Slice.split_at afterSlash pathIndex = .ok (pathOnly, discardedPath))
    (hsuffix : g.suffix = some suffix)
    (hsum : Slice.len suffix + (⟨1, by decide⟩ : Std.Usize) = Result.ok sumLength)
    (hmore : ¬ Slice.len pathOnly ≤ sumLength)
    (hsubSuffix : Slice.len pathOnly - Slice.len suffix = Result.ok suffixLength)
    (hsubPath : suffixLength - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathLength)
    (hcolonIndex : Slice.index_usize pathOnly pathLength = .ok colon)
    (hcolonVal : colon.val = 58)
    (hbytes : request.bytes_match_at pathOnly suffixLength suffix = .ok true)
    (hpathSplit : core.slice.Slice.split_at pathOnly pathLength = .ok (path, pathTail)) :
    request.Gateway.route g method target =
      request.match_gateway_path g.fields path := by
  have heqText : name.Text.Insts.CoreCmpPartialEqText.eq g.method method = .ok true := by
    rw [AuthzProof.textEquality]
    simp [hsame]
  have hne : core.cmp.PartialEq.ne.trait_default
      name.Text.Insts.CoreCmpPartialEqText g.method method = .ok false := by
    unfold core.cmp.PartialEq.ne.trait_default
    simp only [heqText, bind_ok]
    rfl
  have hemp : core.slice.Slice.is_empty target = .ok false := by
    change Result.ok target.val.isEmpty = .ok false
    simp [htarget]
  have hidx : Slice.index_usize target (⟨0, by decide⟩ : Std.Usize) = .ok first := by
    have h0 := Slice.index_usize_of_lt target (⟨0, by decide⟩ : Std.Usize)
      (by simp [htarget])
    simpa [htarget] using h0
  have hfirstEq : first = (⟨47, by decide⟩ : Std.U8) :=
    (AuthzProof.Primitives.uscalar_eq_iff _ _).mpr hfirst
  have hbneFalse : (first != (⟨47, by decide⟩ : Std.U8)) = false := by
    simp [hfirstEq]
  have hcolonEq : colon = (⟨58, by decide⟩ : Std.U8) :=
    (AuthzProof.Primitives.uscalar_eq_iff _ _).mpr hcolonVal
  have hcolonBne : (colon != (⟨58, by decide⟩ : Std.U8)) = false := by
    simp [hcolonEq]
  have hslash : ¬ Slice.len target > (⟨4194304, by decide⟩ : Std.Usize) := by
    show ¬ (4194304 < target.val.length)
    omega
  unfold request.Gateway.route
  simp only [hne, bind_ok, Bool.false_eq_true, ite_false, AuthzProof.textAsBytes,
    hemp, hidx, hbneFalse, ite_true, hslash, hloop, hsubPrefix,
    hsplit1, hsplit2, hsuffix, hsum, hmore, hsubSuffix, hsubPath, hcolonIndex,
    hcolonBne, hbytes, hpathSplit]
  cases hpath : request.match_gateway_path g.fields path with
  | ok result =>
    cases result <;> simp [hpath]
  | fail error => simp [hpath]
  | exhausted => simp [hpath]

theorem gateway_route_suffix_some_accepts_iff (g : request.Gateway)
    (method target : name.Text) (first : Std.U8) (rest : List Std.U8)
    (suffix : name.Text) (pathEnd pathIndex sumLength suffixLength pathLength : Std.Usize)
    (head afterSlash pathOnly discardedPath path pathTail : Slice Std.U8)
    (colon : Std.U8)
    (hsame : g.method = method)
    (htarget : target.val = first :: rest)
    (hfirst : first.val = 47)
    (hsize : target.val.length ≤ 4194304)
    (hloop : request.Gateway.route_loop target (Slice.len target)
      (⟨1, by decide⟩ : Std.Usize) = .ok pathEnd)
    (hsubPrefix : pathEnd - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathIndex)
    (hsplit1 : core.slice.Slice.split_at target (⟨1, by decide⟩ : Std.Usize) =
      .ok (head, afterSlash))
    (hsplit2 : core.slice.Slice.split_at afterSlash pathIndex = .ok (pathOnly, discardedPath))
    (hsuffix : g.suffix = some suffix)
    (hsum : Slice.len suffix + (⟨1, by decide⟩ : Std.Usize) = Result.ok sumLength)
    (hmore : ¬ Slice.len pathOnly ≤ sumLength)
    (hsubSuffix : Slice.len pathOnly - Slice.len suffix = Result.ok suffixLength)
    (hsubPath : suffixLength - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathLength)
    (hcolonIndex : Slice.index_usize pathOnly pathLength = .ok colon)
    (hcolonVal : colon.val = 58)
    (hbytes : request.bytes_match_at pathOnly suffixLength suffix = .ok true)
    (hpathSplit : core.slice.Slice.split_at pathOnly pathLength = .ok (path, pathTail)) :
    (∃ pairs, request.Gateway.route g method target = .ok (some pairs)) ↔
      ∃ pairs, request.match_gateway_path g.fields path = .ok (some pairs) := by
  rw [gateway_route_suffix_some_exact g method target first rest suffix pathEnd pathIndex
    sumLength suffixLength pathLength head afterSlash pathOnly discardedPath path pathTail
    colon hsame htarget hfirst hsize hloop hsubPrefix hsplit1 hsplit2 hsuffix hsum hmore
    hsubSuffix hsubPath hcolonIndex hcolonVal hbytes hpathSplit]


theorem gateway_route_suffix_some_refusal_iff (g : request.Gateway)
    (method target : name.Text) (first : Std.U8) (rest : List Std.U8)
    (suffix : name.Text) (pathEnd pathIndex sumLength suffixLength pathLength : Std.Usize)
    (head afterSlash pathOnly discardedPath path pathTail : Slice Std.U8)
    (colon : Std.U8)
    (hsame : g.method = method)
    (htarget : target.val = first :: rest)
    (hfirst : first.val = 47)
    (hsize : target.val.length ≤ 4194304)
    (hloop : request.Gateway.route_loop target (Slice.len target)
      (⟨1, by decide⟩ : Std.Usize) = .ok pathEnd)
    (hsubPrefix : pathEnd - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathIndex)
    (hsplit1 : core.slice.Slice.split_at target (⟨1, by decide⟩ : Std.Usize) =
      .ok (head, afterSlash))
    (hsplit2 : core.slice.Slice.split_at afterSlash pathIndex = .ok (pathOnly, discardedPath))
    (hsuffix : g.suffix = some suffix)
    (hsum : Slice.len suffix + (⟨1, by decide⟩ : Std.Usize) = Result.ok sumLength)
    (hmore : ¬ Slice.len pathOnly ≤ sumLength)
    (hsubSuffix : Slice.len pathOnly - Slice.len suffix = Result.ok suffixLength)
    (hsubPath : suffixLength - (⟨1, by decide⟩ : Std.Usize) = Result.ok pathLength)
    (hcolonIndex : Slice.index_usize pathOnly pathLength = .ok colon)
    (hcolonVal : colon.val = 58)
    (hbytes : request.bytes_match_at pathOnly suffixLength suffix = .ok true)
    (hpathSplit : core.slice.Slice.split_at pathOnly pathLength = .ok (path, pathTail)) :
    request.Gateway.route g method target = .ok none ↔
      request.match_gateway_path g.fields path = .ok none := by
  rw [gateway_route_suffix_some_exact g method target first rest suffix pathEnd pathIndex
    sumLength suffixLength pathLength head afterSlash pathOnly discardedPath path pathTail
    colon hsame htarget hfirst hsize hloop hsubPrefix hsplit1 hsplit2 hsuffix hsum hmore
    hsubSuffix hsubPath hcolonIndex hcolonVal hbytes hpathSplit]

end GatewayLaws


end AuthzProof.ClientGatewayLaws
