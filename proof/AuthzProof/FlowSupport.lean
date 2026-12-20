module
public import AuthzProof.ClientLaws
public import AuthzProof.ContextLaws
public import AuthzProof.RequestBind
public import AuthzProof.Pattern

/-! Supporting universal laws for entry points adjacent to the authorization
    flow: permission-context queries, client availability/dispatch/target
    checks, gateway rejection branches, and response-wide key-set validation.
    Branch laws state exact results from the generated definitions; closed
    reductions in the check files cover concrete full values. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.FlowSupport

-- Permission-context query entry point.

theorem query_permission_contexts_policy_error
    (srv : server.Server) (caller : server.Caller) (query : context.Query)
    (snapshot : context.Snapshot) (aliases : Slice alias.Alias)
    (err : policy.expand.PolicyError)
    (h : policy.expand.effective_grants srv.catalog srv.policy caller srv.projection =
      .ok (.Err err))
    (svc : name.Text)
    (hval : context.validate_query srv.catalog query aliases = .ok (.Ok svc)) :
    server.Server.query_permission_contexts srv caller query snapshot aliases =
      .ok (.Err context.ContextError.Fault) := by
  simp [server.Server.query_permission_contexts, h, hval,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

theorem query_permission_contexts_dispatch
    (srv : server.Server) (caller : server.Caller) (query : context.Query)
    (snapshot : context.Snapshot) (aliases : Slice alias.Alias)
    (rules : alloc.vec.Vec policy.Rule) (etag : name.Text)
    (boundaries : Slice store.Boundary)
    (projected : Result (core.result.Result context.Response context.ContextError))
    (hgrants : policy.expand.effective_grants srv.catalog srv.policy caller srv.projection =
      .ok (.Ok rules))
    (hetag : descriptor.Catalog.etag srv.catalog = .ok etag)
    (hbnd : server.Server.boundaries srv = .ok boundaries)
    (hproject : context.project srv.catalog rules query snapshot etag
      caller.subject_context aliases srv.projection boundaries = projected) :
    server.Server.query_permission_contexts srv caller query snapshot aliases = projected := by
  simp [server.Server.query_permission_contexts, hgrants, hetag, hbnd, hproject, bind_ok]

-- Client availability decisions and exact target rejection.

private theorem methodEffect_ne_readOnly (e : descriptor.MethodEffect) :
    core.cmp.PartialEq.ne.trait_default descriptor.MethodEffect.Insts.CoreCmpPartialEqMethodEffect
      e descriptor.MethodEffect.ReadOnly =
    .ok (match e with
      | .ReadOnly => false
      | .Mutating => true
      | .Destructive => true
      | .Unknown => true) := by
  cases e <;> rfl

theorem availability_unimplemented (method : descriptor.Method) (ceiling : policy.Ceiling)
    (hdisp : method.disposition = .Unimplemented) :
    client.Method.availability method ceiling =
      .ok (.Err client.Unavailable.Unimplemented) := by
  simp [client.Method.availability, hdisp]

theorem availability_requirements_ceiling (method : descriptor.Method) (ceiling : policy.Ceiling)
    (hdisp : method.disposition = .Requirements)
    (hdenies : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok true) :
    client.Method.availability method ceiling =
      .ok (.Err client.Unavailable.Ceiling) := by
  simp [client.Method.availability, hdisp, hdenies, bind_ok]

theorem availability_requirements_read_only_refuses (method : descriptor.Method)
    (ceiling : policy.Ceiling)
    (hdisp : method.disposition = .Requirements)
    (hdenies : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hread : policy.Ceiling.read_only ceiling = .ok true)
    (heffect : method.effect ≠ .ReadOnly) :
    client.Method.availability method ceiling =
      .ok (.Err client.Unavailable.Effect) := by
  have hne : core.cmp.PartialEq.ne.trait_default
      descriptor.MethodEffect.Insts.CoreCmpPartialEqMethodEffect method.effect .ReadOnly =
      .ok true := by
    rw [methodEffect_ne_readOnly]
    cases e : method.effect with
    | ReadOnly => exact (heffect e).elim
    | Mutating => rfl
    | Destructive => rfl
    | Unknown => rfl
  simp [client.Method.availability, hdisp, hdenies, hread, hne, bind_ok]

theorem availability_requirements_allowed (method : descriptor.Method) (ceiling : policy.Ceiling)
    (hdisp : method.disposition = .Requirements)
    (hdenies : client.unconditional_ceiling_denies method ceiling
      (⟨0, by decide⟩ : Std.Usize) = .ok false)
    (hread : policy.Ceiling.read_only ceiling = .ok false) :
    client.Method.availability method ceiling = .ok (.Ok ()) := by
  simp [client.Method.availability, hdisp, hdenies, hread, bind_ok]

theorem availability_handler_no_read_only (method : descriptor.Method)
    (ceiling : policy.Ceiling) (policyName : name.Text)
    (hdisp : method.disposition = .HandlerPolicy policyName)
    (hread : policy.Ceiling.read_only ceiling = .ok false) :
    client.Method.availability method ceiling = .ok (.Ok ()) := by
  simp [client.Method.availability, hdisp, hread, bind_ok]

theorem availability_handler_read_only_effect (method : descriptor.Method)
    (ceiling : policy.Ceiling) (policyName : name.Text)
    (hdisp : method.disposition = .HandlerPolicy policyName)
    (hread : policy.Ceiling.read_only ceiling = .ok true)
    (heffect : method.effect ≠ .ReadOnly) :
    client.Method.availability method ceiling =
      .ok (.Err client.Unavailable.Effect) := by
  have hne : core.cmp.PartialEq.ne.trait_default
      descriptor.MethodEffect.Insts.CoreCmpPartialEqMethodEffect method.effect .ReadOnly =
      .ok true := by
    rw [methodEffect_ne_readOnly]
    cases e : method.effect with
    | ReadOnly => exact (heffect e).elim
    | Mutating => rfl
    | Destructive => rfl
    | Unknown => rfl
  simp [client.Method.availability, hdisp, hread, hne, bind_ok]

theorem availability_handler_read_only_ok (method : descriptor.Method)
    (ceiling : policy.Ceiling) (policyName : name.Text)
    (hdisp : method.disposition = .HandlerPolicy policyName)
    (hread : policy.Ceiling.read_only ceiling = .ok true)
    (heffect : method.effect = .ReadOnly) :
    client.Method.availability method ceiling = .ok (.Ok ()) := by
  simp [client.Method.availability, hdisp, hread, heffect, methodEffect_ne_readOnly, bind_ok]

theorem availability_undeclared_no_read_only (method : descriptor.Method)
    (ceiling : policy.Ceiling)
    (hdisp : method.disposition = .Undeclared)
    (hread : policy.Ceiling.read_only ceiling = .ok false) :
    client.Method.availability method ceiling = .ok (.Ok ()) := by
  simp [client.Method.availability, hdisp, hread, bind_ok]

theorem availability_undeclared_read_only (method : descriptor.Method)
    (ceiling : policy.Ceiling)
    (hdisp : method.disposition = .Undeclared)
    (hread : policy.Ceiling.read_only ceiling = .ok true) :
    client.Method.availability method ceiling =
      .ok (.Err client.Unavailable.Effect) := by
  simp [client.Method.availability, hdisp, hread, methodEffect_ne_readOnly, bind_ok]

theorem client_dispatch_too_many_anchors
    (c : client.Client) (anchors : alloc.vec.Vec name.Name) (maximum : context.Profile)
    (service : name.Text)
    (hservice : c.catalog.service = some service)
    (hempty : alloc.vec.Vec.is_empty anchors = .ok false)
    (hbig : 1024 < anchors.val.length) :
    client.Client.dispatch c anchors maximum =
      .ok (.Err client.ClientError.TooManyAnchors, c) := by
  have hmax : alloc.vec.Vec.len anchors >
      (⟨1024, by decide⟩ : Std.Usize) := hbig
  unfold client.Client.dispatch
  have hs : descriptor.Catalog.impl.service c.catalog = .ok (some service) := by
    simp [descriptor.Catalog.impl.service, core.option.Option.as_ref, hservice]
  have hlen : alloc.vec.Vec.len anchors > (⟨1024, by decide⟩ : Std.Usize) := by
    show 1024 < anchors.val.length; exact hbig
  simp only [hs, bind_ok, textClone, hempty, Bool.false_eq_true, ite_false]
  simp [client.max_anchors, hlen]

theorem client_valid_anchor_exact (c : client.Client) (anchor : name.Name) :
    ∃ b, client.Client.valid_anchor c anchor = .ok b ∧
      (b = true ↔ anchor.segments.val = [] ∨
        (anchor.segments.val ≠ [] ∧ ∃ r ∈ c.catalog.resources.val,
          AuthzProof.Hierarchy.HasResourceAt r anchor)) := by
  by_cases root : anchor.segments.val = []
  · refine ⟨true, ?_, by simp [root]⟩
    simp [client.Client.valid_anchor, nameIsRoot, root]
  · obtain ⟨b, exec, spec⟩ := AuthzProof.Hierarchy.catalog_is_resource c.catalog anchor
    refine ⟨b, ?_, ?_⟩
    · simp [client.Client.valid_anchor, nameIsRoot, root, exec]
    · constructor
      · intro hb
        rw [spec] at hb
        exact Or.inr ⟨hb.1, hb.2⟩
      · rintro (hroot | ⟨hne, hres⟩)
        · exact (root hroot).elim
        · have hb : AuthzProof.Hierarchy.IsResource c.catalog anchor := ⟨hne, hres⟩
          exact spec.mpr hb

theorem allowed_keys_invalid_target (c : client.Client) (target : name.Name)
    (now : freshness.Timestamp)
    (hroot : name.Name.is_root target = .ok false)
    (hres : descriptor.Catalog.is_resource c.catalog target = .ok false) :
    client.Client.allowed_keys c target now =
      .ok (alloc.vec.Vec.new name.Text) := by
  simp [client.Client.allowed_keys, hroot, hres, bind_ok]

-- Gateway top-level rejection branches.

theorem gateway_parse_empty_template (method rpc : name.Text) :
    request.Gateway.parse method rpc ⟨[], by decide⟩ = .ok none := by
  have hraw : name.Text.as_bytes (⟨[], by decide⟩ : name.Text) = .ok ⟨[], by decide⟩ := rfl
  have hemp : core.slice.Slice.is_empty (⟨[], by decide⟩ : Slice Std.U8) = .ok true := rfl
  unfold request.Gateway.parse
  simp [textAsBytes, hemp, bind_ok]

theorem gateway_route_empty_target (g : request.Gateway) (m : name.Text) :
    request.Gateway.route g m ⟨[], by decide⟩ = .ok none := by
  unfold request.Gateway.route
  by_cases same : g.method = m
  · have hne : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
        g.method m = .ok false := by
      rw [← same]
      unfold core.cmp.PartialEq.ne.trait_default
      simp [textEquality g.method g.method]
    have hemp : core.slice.Slice.is_empty (⟨[], by decide⟩ : Slice Std.U8) = .ok true := rfl
    simp [hne, textAsBytes, hemp, bind_ok]
  · have hne : core.cmp.PartialEq.ne.trait_default name.Text.Insts.CoreCmpPartialEqText
        g.method m = .ok true := by
      unfold core.cmp.PartialEq.ne.trait_default
      simp [textEquality g.method m, same]
    simp [hne, bind_ok]

-- Response-wide key-set validation first-failure laws.

theorem validate_response_key_sets_empty :
    context.validate_response_key_sets (⟨[], by decide⟩ : Slice context.KeySet) =
      .ok (.Ok ()) := rfl




private theorem loop_index_done {α : Type}
    (body : Std.Usize → Result (ControlFlow Std.Usize α))
    (x : Std.Usize) (y : α) (h : body x = .ok (.done y)) :
    loop body x = .ok y := by
  have hsteps : 0 < LoopBound.steps x := by
    show 0 < UScalarTy.Usize.size - x.val
    have := x.bound
    omega
  have hpos : LoopBound.steps x = (LoopBound.steps x - 1) + 1 := by omega
  unfold loop
  rw [hpos]
  simp [iterate, h]

theorem validate_response_key_sets_bad_id (sets : Slice context.KeySet)
    (ks : context.KeySet) (rest : List context.KeySet)
    (hsets : sets.val = ks :: rest) (hbad : ks.id ≤ (⟨0, by decide⟩ : Std.I32)) :
    context.validate_response_key_sets sets = .ok (.Err context.ContextError.MalformedWire) := by
  unfold context.validate_response_key_sets context.validate_response_key_sets_loop
  apply loop_index_done
  unfold context.validate_response_key_sets_loop.body
  have hlen : (⟨0, by decide⟩ : Std.Usize) < Slice.len sets := by
    show 0 < sets.val.length
    simp [hsets]
  have hidx : Slice.index_usize sets (⟨0, by decide⟩ : Std.Usize) = .ok ks := by
    apply Slice.index_usize_eq_ok_iff.mpr
    refine ⟨?_, ?_⟩
    · show 0 < sets.val.length; simp [hsets]
    · simp [hsets]
  simp [hlen, hidx, hbad]

theorem validate_response_key_sets_unsorted (sets : Slice context.KeySet)
    (ks : context.KeySet) (rest : List context.KeySet)
    (hsets : sets.val = ks :: rest)
    (hpositive : ¬ ks.id ≤ (⟨0, by decide⟩ : Std.I32))
    (hunsorted : context.response_key_set_sorted ks.keys = .ok false) :
    context.validate_response_key_sets sets = .ok (.Err context.ContextError.MalformedWire) := by
  unfold context.validate_response_key_sets context.validate_response_key_sets_loop
  apply loop_index_done
  unfold context.validate_response_key_sets_loop.body
  have hlen : (⟨0, by decide⟩ : Std.Usize) < Slice.len sets := by
    show 0 < sets.val.length; simp [hsets]
  have hidx : Slice.index_usize sets (⟨0, by decide⟩ : Std.Usize) = .ok ks := by
    apply Slice.index_usize_eq_ok_iff.mpr
    refine ⟨?_, ?_⟩
    · show 0 < sets.val.length; simp [hsets]
    · simp [hsets]
  simp [hlen, hidx, hpositive, hunsorted]

theorem validate_response_key_sets_duplicate_id (sets : Slice context.KeySet)
    (ks : context.KeySet) (rest : List context.KeySet)
    (hsets : sets.val = ks :: rest)
    (hpositive : ¬ ks.id ≤ (⟨0, by decide⟩ : Std.I32))
    (hsorted : context.response_key_set_sorted ks.keys = .ok true)
    (hdup : context.key_set_id_unused sets (⟨0, by decide⟩ : Std.Usize) = .ok false) :
    context.validate_response_key_sets sets = .ok (.Err context.ContextError.MalformedWire) := by
  unfold context.validate_response_key_sets context.validate_response_key_sets_loop
  apply loop_index_done
  unfold context.validate_response_key_sets_loop.body
  have hlen : (⟨0, by decide⟩ : Std.Usize) < Slice.len sets := by
    show 0 < sets.val.length; simp [hsets]
  have hidx : Slice.index_usize sets (⟨0, by decide⟩ : Std.Usize) = .ok ks := by
    apply Slice.index_usize_eq_ok_iff.mpr
    refine ⟨?_, ?_⟩
    · show 0 < sets.val.length; simp [hsets]
    · simp [hsets]
  simp [hlen, hidx, hpositive, hsorted, hdup]

theorem validate_query_anchors_empty (catalog : descriptor.Catalog)
    (aliases : Slice alias.Alias) :
    context.validate_query_anchors catalog (⟨[], by decide⟩ : Slice name.Name) aliases =
      .ok (.Ok ()) := rfl

theorem decode_contexts_list_empty :
    context.decode_contexts_list (⟨[], by decide⟩ : Slice (alloc.vec.Vec Std.U8)) =
      .ok (.Ok (⟨[], by decide⟩, ⟨0, by decide⟩)) := rfl

end AuthzProof.FlowSupport
