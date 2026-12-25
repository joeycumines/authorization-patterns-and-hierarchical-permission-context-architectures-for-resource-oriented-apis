import Generated
import Lean
import Suite
import AuthzProof.KernelReduction
import AuthzProof.ComputationAudit

/-! §4.1 and the ProtoJSON specification. Wrappers, times, masks, dynamic
    values and Empty each have their own JSON form. A create is bound from
    JSON text, and what it writes is read back. A wrapped default and an empty container are
    empty messages, which write nothing (§4.5). A null field is absent, except
    in a Value, where null is a value. The binary form of a Value or an Any fills the same fields. -/
open Aeneas.Bounded authz
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
namespace WellKnownCheck

open Lean Elab Term in
elab "descriptorBytes" : term => do
  let file ← IO.FS.readBinFile "../tests/fixtures/wellknown.pb"
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (file.data.toList.map fun b => mkApp byte (mkNatLit b.toNat))

def fds : Slice Std.U8 := ⟨descriptorBytes, by decide +kernel⟩
def createRpc := t%"wellknown.v1.WidgetService/CreateWidget"

/-- The body fields each JSON widget writes, or why its text is refused. The order of the fields means nothing. -/
def written (widgets : List (Slice Std.U8)) : Result (Option (List (core.result.Result (List (List Str)) wire.DecodeError))) := do
  match ← descriptor.register.Catalog.interpret fds t%"wellknown.v1.WidgetService" with
  | .Err _ => return none
  | .Ok c =>
  match ← descriptor.Catalog.method c createRpc with
  | none => return none
  | some m => return some (← widgets.mapM fun json => do
    let opened ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 b%"{\"parent\":\"teams/a\",\"widget\":" json
    let body ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 opened b%"}"
    match ← request.bind_with_aliases c m ⟨createRpc,.ProtoJson,body⟩ (.Verified ⟨[],by decide⟩) with
    | .Err e => return .Err e
    | .Ok p => return .Ok (← p.writes.val.mapM fun w => do
      return ((← request.WriteSelection.impl.populated w).map (·.val)).getD []))

kernel_reduction special_forms : written [
  b%"{\"archived\":true,\"total\":\"-9223372036854775808\",\"small\":4294967295,\"ratio\":\"NaN\",\"note\":\"n\",\"blob\":\"-_8\",\"ttl\":\"-1.5s\",\"seen\":\"1972-01-01T10:00:20.021Z\",\"watched\":\"ownerName,parent.id\",\"labels\":{\"k\":[null,1,{}]},\"anything\":true,\"rows\":[null],\"marker\":{}}",
  b%"{\"archived\":false,\"total\":\"0\",\"small\":0,\"ratio\":0,\"note\":\"\",\"blob\":\"\",\"ttl\":\"0s\",\"seen\":\"1970-01-01T00:00:00Z\",\"watched\":\"\",\"labels\":{},\"anything\":[],\"rows\":[],\"marker\":{}}",
  b%"{\"archived\":null,\"total\":null,\"small\":null,\"ratio\":null,\"note\":null,\"blob\":null,\"ttl\":null,\"seen\":null,\"watched\":null,\"labels\":null,\"anything\":null,\"rows\":null,\"marker\":null}",
  b%"{\"anything\":[null],\"extra\":{\"@type\":\"type.googleapis.com/google.protobuf.Duration\",\"value\":\"1s\"}}",
  b%"{\"anything\":{\"k\":[]},\"extra\":{\"@type\":\"type.googleapis.com/google.protobuf.Empty\"}}",b%"{\"anything\":{}}"] =
  .ok (some [
    .Ok [[t%"archived.value",t%"total.value",t%"small.value",t%"ratio.value",t%"note.value",t%"blob.value",
      t%"ttl.seconds",t%"ttl.nanos",t%"seen.seconds",t%"seen.nanos",t%"watched.paths",t%"labels.fields",t%"anything.bool_value",t%"rows.values"]],
    .Ok [[t%"anything.list_value"]],
    .Ok [[t%"anything.null_value"]],
    .Ok [[t%"extra.type_url",t%"extra.value",t%"anything.list_value.values"]],
    .Ok [[t%"extra.type_url",t%"anything.struct_value.fields"]],
    .Ok [[t%"anything.struct_value"]]])

/-- The permissions that creating each widget needs. -/
def needs (calls : List (request.Encoding × Slice Std.U8)) : Result (Option (List (Option (List Str)))) := do
  match ← descriptor.register.Catalog.interpret fds t%"wellknown.v1.WidgetService" with
  | .Err _ => return none
  | .Ok c =>
  match ← descriptor.Catalog.method c createRpc with
  | none => return none
  | some m => return some (← calls.mapM fun (encoding,body) => do
    match ← request.bind_with_aliases c m ⟨createRpc,encoding,body⟩ (.Verified ⟨[],by decide⟩) with
    | .Err _ => return none
    | .Ok p => return some (p.operation.val.map (·.permission.key)))

def tagged (field : Nat) (value : List Std.U8) (tag : field < 256 := by decide) (small : value.length < 200 := by decide) : List Std.U8 :=
  ⟨field,tag⟩ :: ⟨value.length,Nat.lt_trans small (by decide)⟩ :: value
def binary (widget : List Std.U8) (small : (tagged 10 (b%"teams/a").val ++ widget).length < 200 := by decide) : Slice Std.U8 :=
  ⟨_,Nat.lt_trans small (by decide)⟩

-- JSON names no field inside a Struct or a ListValue. Its guard still applies,
-- as it does to the binary form, but only where there is something to write.
kernel_reduction guarded_containers : needs [
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{\"labels\":{\"k\":null}}}"),
  (.Protobuf,binary (tagged 18 (tagged 90 (tagged 10 (tagged 10 (b%"k").val))))),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{\"rows\":[null]}}"),
  (.Protobuf,binary (tagged 18 (tagged 106 (tagged 10 [])))),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{\"labels\":{},\"rows\":[]}}"),
  (.Protobuf,binary (tagged 18 (tagged 90 [] ++ tagged 106 [])))] =
  .ok (some [
    some [t%"widgets.create",t%"widgets.setLabels"],some [t%"widgets.create",t%"widgets.setLabels"],
    some [t%"widgets.create",t%"widgets.setRows"],some [t%"widgets.create",t%"widgets.setRows"],
    some [t%"widgets.create"],some [t%"widgets.create"]])

-- An Any says which type it holds. Naming one writes the field, and an Any without a type is empty. A JSON type name has a slash, and the
-- descriptors must have the type. What it holds is not read in either encoding, because no guard can name a field in there.
kernel_reduction any_values : needs [
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{\"extra\":{\"@type\":\"type.googleapis.com/google.protobuf.Duration\",\"value\":\"1s\"}}}"),
  (.Protobuf,binary (tagged 18 (tagged 122 (tagged 10 (b%"type.googleapis.com/google.protobuf.Duration").val)))),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{\"extra\":{\"@type\":\"type.googleapis.com/google.protobuf.Duration\",\"value\":\"1\"}}}"),
  (.Protobuf,binary (tagged 18 (tagged 122 (tagged 10 (b%"type.googleapis.com/google.protobuf.Duration").val ++ tagged 18 [⟨255,by decide⟩])))),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{\"extra\":{}}}"),(.Protobuf,binary (tagged 18 (tagged 122 []))),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{\"extra\":null}}"),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{\"extra\":{\"value\":\"1s\"}}}"),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{\"extra\":{\"@type\":1}}}"),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{\"extra\":{\"@type\":\"google.protobuf.Duration\",\"value\":\"1s\"}}}"),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{\"extra\":{\"@type\":\"type.googleapis.com/none.v1.None\"}}}"),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{\"extra\":{\"@type\":\"type.googleapis.com/google.protobuf.Empty\",\"@type\":\"type.googleapis.com/google.protobuf.Empty\"}}}"),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{\"extra\":[]}}")] =
  .ok (some (List.replicate 4 (some [t%"widgets.create",t%"widgets.setExtra"]) ++ List.replicate 3 (some [t%"widgets.create"]) ++
    List.replicate 6 none))

/-- A create whose rows are lists inside each other. The request and the widget are two more containers. -/
def rowsWithin (depth : Nat) (small : depth < 100 := by decide) : Slice Std.U8 :=
  ⟨(b%"{\"parent\":\"teams/a\",\"widget\":{\"rows\":").val ++ (List.replicate depth ⟨91,by decide⟩ ++ (List.replicate depth ⟨93,by decide⟩ ++ (b%"}}").val)),by
    have opened : (b%"{\"parent\":\"teams/a\",\"widget\":{\"rows\":").val.length = 37 := rfl
    have closed : (b%"}}").val.length = 2 := rfl
    simp only [List.length_append,List.length_replicate,opened,closed]
    exact Nat.lt_trans (by omega : _ < 300) (by decide)⟩

-- An object gives each field at most once, and only fields of its message. 64 containers may be open at once.
kernel_reduction objects : needs [
  (.ProtoJson,b%"{\"widget\":{\"note\":\"n\"},\"parent\":\"teams/a\"}"),(.ProtoJson,rowsWithin 62),(.ProtoJson,rowsWithin 63),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{\"note\":\"n\",\"note\":\"n\"}}"),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"parent\":\"teams/a\",\"widget\":{}}"),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{\"colour\":1}}"),(.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{},\"colour\":1}"),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":[]}"),(.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":\"w\"}"),
  (.ProtoJson,b%"{\"parent\":1,\"widget\":{}}"),(.ProtoJson,b%"[]"),(.ProtoJson,b%"null"),(.ProtoJson,b%""),
  (.ProtoJson,b%"{\"parent\":\"teams/a\",\"widget\":{}")] =
  .ok (some ([some [t%"widgets.create"],some [t%"widgets.create",t%"widgets.setRows"]] ++ List.replicate 12 none))

-- Each form refuses what its type cannot hold. The thirteenth is a field mask, whose paths JSON spells in lowerCamelCase.
kernel_reduction refused_forms : written [
  b%"{\"archived\":\"false\"}",b%"{\"archived\":{\"value\":true}}",
  b%"{\"total\":\"9223372036854775808\"}",b%"{\"total\":1.5}",b%"{\"small\":-1}",b%"{\"ratio\":\"nan\"}",
  b%"{\"note\":1}",b%"{\"blob\":\"*\"}",
  b%"{\"ttl\":\"1\"}",b%"{\"ttl\":\"315576000001s\"}",
  b%"{\"seen\":\"1972-01-01T10:00:20\"}",b%"{\"seen\":\"1972-02-30T00:00:00Z\"}",
  b%"{\"watched\":\"owner_name\"}",b%"{\"labels\":[]}",b%"{\"rows\":{}}",b%"{\"marker\":{\"x\":1}}"] =
  .ok (some (List.replicate 12 (.Err .Malformed) ++ [.Err .InvalidMask] ++ List.replicate 3 (.Err .Malformed)))

#print axioms special_forms
#print axioms guarded_containers
#print axioms any_values
#print axioms objects
#print axioms refused_forms
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``written,``needs])
end WellKnownCheck
