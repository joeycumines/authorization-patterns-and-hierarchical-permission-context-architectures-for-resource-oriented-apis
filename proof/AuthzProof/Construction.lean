module
public import AuthzProof.Policy
public import AuthzProof.Storage

/-! The constructors in the simple deployment preserve the supplied
    spellings and order; no constructor silently supplies authority. -/
@[expose] public section
open Aeneas.Bounded authz
namespace AuthzProof.Construction

theorem class_selector (t : Str) (cls : descriptor.AccessClass) :
    policy.Selector.class t cls = .ok ⟨.Exact t.bytes, .Class cls⟩ := by
  simp only [policy.Selector.class, textFrom, bind_ok]

theorem operation_selector (t op : Str) :
    policy.Selector.operation t op = .ok ⟨.Exact t.bytes, .Operation op.bytes⟩ := by
  simp only [policy.Selector.operation, textFrom, bind_ok]

theorem role (id : Str) (selectors : Slice policy.Selector) :
    store.Role.new id selectors = .ok ⟨id.bytes, selectors⟩ := by
  simp only [store.Role.new, textFrom, bind_ok]

theorem permit (scope : name.Name) (selection : policy.Selection) :
    policy.Grant.permit scope selection =
      .ok ⟨scope, selection, .Permit, .Unrestricted, none, false, false, false⟩ := rfl

theorem forbid (scope : name.Name) (selection : policy.Selection) :
    policy.Grant.forbid scope selection =
      .ok ⟨scope, selection, .Forbid, .Unrestricted, none, false, true, false⟩ := rfl

theorem caller (id session : Str) :
    server.Caller.new id session = .ok ⟨id.bytes, session.bytes, .Unrestricted, ⟨[], by decide⟩⟩ := by
  simp only [server.Caller.new, textFrom, bind_ok]
  rfl

theorem protobuf (path : Str) (body : Slice Std.U8) :
    request.Call.protobuf path body = .ok ⟨path.bytes, .Protobuf body⟩ := by
  simp only [request.Call.protobuf, textFrom, bind_ok]

theorem no_handlers : server.Handlers.none =
    .ok ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩ := rfl

theorem initial : store.Policy.empty =
    .ok ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
      ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩ := rfl

theorem assign (p : store.Policy) (owner : Str) (g : policy.Grant)
    (space : p.bindings.val.length + 1 < UScalarTy.Usize.size) :
    ∃ bindings, store.Policy.assign p owner g = .ok {p with bindings} ∧
      bindings.val = p.bindings.val ++ [⟨.Subject owner.bytes, g⟩] := by
  refine ⟨⟨_, by simpa using space⟩, ?_, rfl⟩
  simp only [store.Policy.assign, textFrom, bind_ok, alloc.vec.Vec.push_of_lt p.bindings _ space]

theorem read_catalog (s : server.Server) : server.Server.impl.catalog s = .ok s.catalog := rfl

theorem direct (c : descriptor.Catalog) (p : store.Policy) :
    server.Server.new c p =
      server.Server.register c p .Direct
        ⟨⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩⟩
        .FailClosed := rfl

end AuthzProof.Construction
