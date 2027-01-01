module
import AuthzProof.Screen

/-! Closed cases compare the translated calls with complete results. -/
open Aeneas.Bounded authz
namespace AuthzProof.Enforcement

private abbrev emptyVec {α : Type} : Slice α := alloc.vec.Vec.new α
private def domain : Str := pb%"widgets.example"
private def root : name.Name := ⟨pb%"", emptyVec⟩
private def resourceType : Str := pb%"widgets.example/Widget"
private def listKey : descriptor.Permission := ⟨pb%"widgets.list", resourceType, pb%"list", .Read, false⟩
private def getKey : descriptor.Permission := ⟨pb%"widgets.get", resourceType, pb%"get", .Read, false⟩
private def listBinding : descriptor.Binding := ⟨.Root, emptyVec, false, emptyVec⟩

private def listMethod : descriptor.Method :=
  ⟨pb%"widgets.Widgets/ListWidgets", pb%"widgets.ListWidgetsRequest", .Requirements, .ReadOnly,
    ⟨[⟨listKey, listBinding, none⟩], by decide⟩, some ⟨.List, resourceType, listBinding⟩,
    none, none, false, none⟩

private def widgets : Slice domain.Pattern :=
  ⟨[⟨⟨[.Literal pb%"widgets", .Id pb%"widget"], by decide⟩⟩], by decide⟩

private def widget : descriptor.Resource :=
  ⟨pb%"widgets.Widget", pb%"widgets.example", pb%"Widget", pb%"name", resourceType, pb%"widgets", widgets⟩

private def catalog : descriptor.Catalog :=
  ⟨pb%"widgets.Widgets", some domain, ⟨[widget], by decide⟩, ⟨[listMethod], by decide⟩, emptyVec,
    ⟨pb%"", ⟨⟨50000, by decide⟩, ⟨50001, by decide⟩, none⟩, false,
      emptyVec, emptyVec, emptyVec, emptyVec, emptyVec, ⟨emptyVec, emptyVec⟩, ⟨emptyVec, emptyVec⟩, ⟨emptyVec, emptyVec⟩,
      ⟨emptyVec, emptyVec, emptyVec, emptyVec, emptyVec, emptyVec, emptyVec⟩⟩⟩

private def srv : server.Server :=
  ⟨pb%"etag", domain, ⟨catalog, ⟨emptyVec, emptyVec, emptyVec, emptyVec, emptyVec, emptyVec, emptyVec⟩,
    ⟨1, by decide⟩, .Direct⟩, ⟨emptyVec, emptyVec, emptyVec, emptyVec, emptyVec, emptyVec⟩, .FailClosed⟩

private def parentCheck : request.Check := ⟨listKey, .Root, listKey.key, pb%"", false, false, .Concrete root, none⟩
private def childCheck : request.Check :=
  ⟨getKey, .Resource pb%"name", getKey.key, pb%"widgets/w1", false, false,
    .Concrete ⟨pb%"widgets/w1", ⟨[pb%"widgets", pb%"w1"], by decide⟩⟩, none⟩

private def permit (key : Str) : policy.Rule :=
  ⟨root, ⟨[key], by change 1 < UScalarTy.Usize.size; decide⟩, .Permit, none, false, false, false, ⟨0, by decide⟩⟩

private def caller : server.Authority :=
  ⟨⟨[permit listKey.key], by decide⟩, emptyVec, pb%"alice", pb%"alice", .Unrestricted, pb%"", pb%"r1"⟩

example :
    server.first_static_denial srv listMethod ⟨[parentCheck], by decide⟩ caller domain false =
      .ok none := rfl

-- A later ceiling failure cannot displace the denial for the first check.
example :
    server.first_static_denial srv listMethod
      ⟨[parentCheck, { childCheck with permission := { getKey with «class» := .Admin } }], by decide⟩
      { caller with rules := emptyVec, credential := .Restricted ⟨[⟨.Any, .Read⟩], by decide⟩ }
      domain false =
    .ok (some ⟨.Single (.Denied (pb%"Permission 'widgets.list' denied (or the resource might not exist).")
      listKey.key pb%""), domain, emptyVec⟩) := rfl

example :
    server.first_static_denial srv listMethod
      ⟨[{ childCheck with address := .Unbound }], by decide⟩ caller domain true = .ok none := rfl

example :
    server.may_disclose_zero catalog ⟨[permit getKey.key], by decide⟩ emptyVec .FailClosed getKey.key widgets =
      .ok true := rfl

example :
    server.may_disclose_zero catalog ⟨[permit getKey.key], by decide⟩ emptyVec .FailClosed getKey.key emptyVec =
      .ok false := rfl

example :
    server.Server.may_report_missing srv caller.rules
      ⟨pb%"widgets/w1", ⟨[pb%"widgets", pb%"w1"], by decide⟩⟩ = .ok true := rfl

end AuthzProof.Enforcement
