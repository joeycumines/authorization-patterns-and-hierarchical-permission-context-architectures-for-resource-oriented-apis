module
public import AuthzProof.Policy
public import AuthzProof.Storage

/-! The constructors in the simple deployment preserve the supplied
    spellings and order; no constructor silently supplies authority. -/
@[expose] public section
open Aeneas.Bounded authz policy.document
namespace AuthzProof.Construction

theorem class_selector (t : Str) (cls : descriptor.AccessClass) :
    policy.Selector.class t cls = .ok ⟨.Exact t, .Class cls⟩ := rfl

theorem operation_selector (t op : Str) :
    policy.Selector.operation t op = .ok ⟨.Exact t, .Operation op⟩ := rfl

theorem role (id : Str) (selectors : Slice policy.Selector) :
    Role.new id selectors = .ok ⟨id, selectors⟩ := rfl

theorem permit (scope : name.Name) (selection : policy.Selection) :
    policy.Grant.permit scope selection =
      .ok ⟨scope, selection, .Permit, .Unrestricted, none, false, false⟩ := rfl

theorem forbid (scope : name.Name) (selection : policy.Selection) :
    policy.Grant.forbid scope selection =
      .ok ⟨scope, selection, .Forbid, .Unrestricted, none, false, false⟩ := rfl

theorem caller (id session : Str) :
    server.Caller.new ⟨id,session⟩ = .ok
      (if id.bytes.val = [] ∨ session.bytes.val = [] then .Err .InvalidSubject else
       .Ok ⟨id,session,.Unrestricted,⟨[],by decide⟩,.Supplement ⟨[],by decide⟩⟩) := by
  have empty (s : Str) : core.str.Str.is_empty s = .ok (decide (s.bytes.val = [])) := textIsEmpty s
  by_cases hi : id.bytes.val = [] <;> by_cases hs : session.bytes.val = [] <;>
    simp [server.Caller.new,empty,textFrom,hi,hs,alloc.vec.Vec.new]

theorem with_grants (c : server.Caller) (grants : server.ResolvedGrants) :
    server.Caller.with_grants c grants = .ok {c with grants} := rfl

theorem with_ceiling (c : server.Caller) (ceiling : policy.Ceiling) :
    server.Caller.with_ceiling c ceiling = .ok {c with credential := ceiling} := rfl

theorem with_scoped_ceilings (c : server.Caller) (ceilings : alloc.vec.Vec policy.ScopedCeiling) :
    server.Caller.with_scoped_ceilings c ceilings = .ok {c with sites := ceilings} := rfl

theorem protobuf (path : Str) (body : Slice Std.U8) :
    request.Call.protobuf path body = .ok ⟨path,.Protobuf,body⟩ := rfl

theorem proto_json (path : Str) (body : Slice Std.U8) :
    request.Call.proto_json path body = .ok ⟨path,.ProtoJson,body⟩ := rfl

theorem encoded (call : request.EncodedCall) :
    request.EncodedCall.as_call call = .ok ⟨call.rpc,call.encoding,call.body⟩ := rfl

theorem no_handlers : server.Handlers.none =
    .ok ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
       ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩ := rfl

theorem initial : Policy.new =
    .ok ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
      ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩ := rfl

theorem default_policy : Policy.Insts.CoreDefaultDefault.default = Policy.new := rfl

theorem assign (p : Policy) (owner : Str) (g : policy.Grant)
    (live : Storage.Addressable 168 p.bindings.val.length) :
    ∃ bindings, Policy.assign_subject p owner g = .ok {p with bindings} ∧
      bindings.val = p.bindings.val ++ [⟨.Subject owner, g⟩] := by
  have space := Nat.lt_of_le_of_lt (Nat.succ_le_succ live.count)
    (by decide : Storage.userEnd + 1 < UScalarTy.Usize.size)
  refine ⟨⟨_, by simpa using space⟩, ?_, rfl⟩
  simp only [Policy.assign_subject, textFrom, bind_ok, alloc.vec.Vec.push_of_lt p.bindings _ space]

theorem read_catalog (s : server.Server) :
    server.Server.impl.store s = .ok s.store ∧ store.Store.impl.catalog s.store = .ok s.store.catalog ∧
    store.Store.impl.policy s.store = .ok s.store.policy ∧
    store.Store.impl.revision s.store = .ok s.store.revision ∧
    server.Server.impl.descriptor_etag s = .ok s.descriptor_etag := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem direct (c : descriptor.Catalog) (p : Policy) :
    server.Server.new c p = (do
      match ← store.Store.new c p .Direct with
      | .Err e => Result.ok (.Err e)
      | .Ok s => server.Server.register s (← server.Handlers.none) .FailClosed) := by
  unfold server.Server.new
  cases store.Store.new c p .Direct with
  | ok r => cases r <;> rfl
  | _ => rfl

end AuthzProof.Construction
