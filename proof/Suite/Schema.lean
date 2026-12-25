import Suite

/-! Expected schema data for suite.proto and its imports. File order, field numbers,
JSON names and options are from the Buf-generated FileDescriptorSet with the pinned
googleapis dependency.
The metamodel contributes a file but no application symbols. Messages are
in breadth-first declaration order. The suite uses Editions explicit presence
except for summary and repeated fields. The imports use proto3. -/
open Aeneas.Bounded authz descriptor.schema
namespace Suite
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def noOpts : descriptor.record.Record := ⟨⟨[], by decide⟩⟩

def authz_v1_ServiceAuthzFields : Slice Column :=
  ⟨[
    ⟨t%"api_service", t%"apiService", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"required", t%"required", ⟨2, by decide⟩, ⟨8, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"imported_methods", t%"importedMethods", ⟨3, by decide⟩, ⟨11, by decide⟩, (some t%"authz.v1.ImportedMethod"), true, none, false, true, false, noOpts⟩], by decide⟩

def authz_v1_ImportedMethodFields : Slice Column :=
  ⟨[
    ⟨t%"method", t%"method", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"authz", t%"authz", ⟨2, by decide⟩, ⟨11, by decide⟩, (some t%"authz.v1.MethodAuthz"), false, none, true, true, false, noOpts⟩,
    ⟨t%"no_side_effects", t%"noSideEffects", ⟨3, by decide⟩, ⟨8, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"unimplemented", t%"unimplemented", ⟨4, by decide⟩, ⟨8, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def authz_v1_MethodAuthzFields : Slice Column :=
  ⟨[
    ⟨t%"standard", t%"standard", ⟨1, by decide⟩, ⟨11, by decide⟩, (some t%"authz.v1.Standard"), false, (some t%"form"), true, true, false, noOpts⟩,
    ⟨t%"handler_policy", t%"handlerPolicy", ⟨2, by decide⟩, ⟨9, by decide⟩, none, false, (some t%"form"), true, true, false, noOpts⟩,
    ⟨t%"requirements", t%"requirements", ⟨3, by decide⟩, ⟨11, by decide⟩, (some t%"authz.v1.Requirement"), true, none, false, true, false, noOpts⟩,
    ⟨t%"item_filter", t%"itemFilter", ⟨4, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"partial_success", t%"partialSuccess", ⟨5, by decide⟩, ⟨14, by decide⟩, (some t%"authz.v1.MethodAuthz.PartialSuccess"), false, none, false, true, false, noOpts⟩], by decide⟩

def authz_v1_RequirementFields : Slice Column :=
  ⟨[
    ⟨t%"access_class", t%"accessClass", ⟨1, by decide⟩, ⟨14, by decide⟩, (some t%"authz.v1.Requirement.AccessClass"), false, none, false, true, false, noOpts⟩,
    ⟨t%"operation", t%"operation", ⟨2, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"target_field", t%"targetField", ⟨3, by decide⟩, ⟨9, by decide⟩, none, false, (some t%"target"), true, true, false, noOpts⟩,
    ⟨t%"service_root", t%"serviceRoot", ⟨4, by decide⟩, ⟨11, by decide⟩, (some t%"authz.v1.ServiceRoot"), false, (some t%"target"), true, true, false, noOpts⟩,
    ⟨t%"resource_type", t%"resourceType", ⟨5, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"condition", t%"condition", ⟨6, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"explicit_grant_only", t%"explicitGrantOnly", ⟨7, by decide⟩, ⟨8, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"wildcard_variables", t%"wildcardVariables", ⟨8, by decide⟩, ⟨9, by decide⟩, none, true, none, false, true, false, noOpts⟩,
    ⟨t%"parent_target", t%"parentTarget", ⟨9, by decide⟩, ⟨8, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def authz_v1_StandardFields : Slice Column :=
  ⟨[
    ⟨t%"wildcard_variables", t%"wildcardVariables", ⟨1, by decide⟩, ⟨9, by decide⟩, none, true, none, false, true, false, noOpts⟩], by decide⟩

def authz_v1_ServiceRootFields : Slice Column :=
  ⟨[
    ], by decide⟩

def authz_v1_FieldAuthzFields : Slice Column :=
  ⟨[
    ⟨t%"access_class", t%"accessClass", ⟨1, by decide⟩, ⟨14, by decide⟩, (some t%"authz.v1.FieldAuthz.AccessClass"), false, none, false, true, false, noOpts⟩,
    ⟨t%"operation", t%"operation", ⟨2, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"explicit_grant_only", t%"explicitGrantOnly", ⟨3, by decide⟩, ⟨8, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def google_api_ResourceDescriptorFields : Slice Column :=
  ⟨[
    ⟨t%"type", t%"type", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"pattern", t%"pattern", ⟨2, by decide⟩, ⟨9, by decide⟩, none, true, none, false, true, false, noOpts⟩,
    ⟨t%"name_field", t%"nameField", ⟨3, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"history", t%"history", ⟨4, by decide⟩, ⟨14, by decide⟩, (some t%"google.api.ResourceDescriptor.History"), false, none, false, true, false, noOpts⟩,
    ⟨t%"plural", t%"plural", ⟨5, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"singular", t%"singular", ⟨6, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"style", t%"style", ⟨10, by decide⟩, ⟨14, by decide⟩, (some t%"google.api.ResourceDescriptor.Style"), true, none, false, true, false, noOpts⟩], by decide⟩

def google_api_ResourceReferenceFields : Slice Column :=
  ⟨[
    ⟨t%"type", t%"type", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"child_type", t%"childType", ⟨2, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def google_protobuf_AnyFields : Slice Column :=
  ⟨[
    ⟨t%"type_url", t%"typeUrl", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"value", t%"value", ⟨2, by decide⟩, ⟨12, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def google_protobuf_DurationFields : Slice Column :=
  ⟨[
    ⟨t%"seconds", t%"seconds", ⟨1, by decide⟩, ⟨3, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"nanos", t%"nanos", ⟨2, by decide⟩, ⟨5, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def google_protobuf_EmptyFields : Slice Column :=
  ⟨[
    ], by decide⟩

def google_protobuf_FieldMaskFields : Slice Column :=
  ⟨[
    ⟨t%"paths", t%"paths", ⟨1, by decide⟩, ⟨9, by decide⟩, none, true, none, false, true, false, noOpts⟩], by decide⟩

def google_protobuf_StructFields : Slice Column :=
  ⟨[
    ⟨t%"fields", t%"fields", ⟨1, by decide⟩, ⟨11, by decide⟩, (some t%"google.protobuf.Struct.FieldsEntry"), true, none, false, true, false, noOpts⟩], by decide⟩

def google_protobuf_ValueFields : Slice Column :=
  ⟨[
    ⟨t%"null_value", t%"nullValue", ⟨1, by decide⟩, ⟨14, by decide⟩, (some t%"google.protobuf.NullValue"), false, (some t%"kind"), true, true, false, noOpts⟩,
    ⟨t%"number_value", t%"numberValue", ⟨2, by decide⟩, ⟨1, by decide⟩, none, false, (some t%"kind"), true, true, false, noOpts⟩,
    ⟨t%"string_value", t%"stringValue", ⟨3, by decide⟩, ⟨9, by decide⟩, none, false, (some t%"kind"), true, true, false, noOpts⟩,
    ⟨t%"bool_value", t%"boolValue", ⟨4, by decide⟩, ⟨8, by decide⟩, none, false, (some t%"kind"), true, true, false, noOpts⟩,
    ⟨t%"struct_value", t%"structValue", ⟨5, by decide⟩, ⟨11, by decide⟩, (some t%"google.protobuf.Struct"), false, (some t%"kind"), true, true, false, noOpts⟩,
    ⟨t%"list_value", t%"listValue", ⟨6, by decide⟩, ⟨11, by decide⟩, (some t%"google.protobuf.ListValue"), false, (some t%"kind"), true, true, false, noOpts⟩], by decide⟩

def google_protobuf_ListValueFields : Slice Column :=
  ⟨[
    ⟨t%"values", t%"values", ⟨1, by decide⟩, ⟨11, by decide⟩, (some t%"google.protobuf.Value"), true, none, false, true, false, noOpts⟩], by decide⟩

def google_protobuf_Struct_FieldsEntryFields : Slice Column :=
  ⟨[
    ⟨t%"key", t%"key", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"value", t%"value", ⟨2, by decide⟩, ⟨11, by decide⟩, (some t%"google.protobuf.Value"), false, none, true, true, false, noOpts⟩], by decide⟩

def google_protobuf_TimestampFields : Slice Column :=
  ⟨[
    ⟨t%"seconds", t%"seconds", ⟨1, by decide⟩, ⟨3, by decide⟩, none, false, none, false, true, false, noOpts⟩,
    ⟨t%"nanos", t%"nanos", ⟨2, by decide⟩, ⟨5, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def google_protobuf_DoubleValueFields : Slice Column :=
  ⟨[
    ⟨t%"value", t%"value", ⟨1, by decide⟩, ⟨1, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def google_protobuf_FloatValueFields : Slice Column :=
  ⟨[
    ⟨t%"value", t%"value", ⟨1, by decide⟩, ⟨2, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def google_protobuf_Int64ValueFields : Slice Column :=
  ⟨[
    ⟨t%"value", t%"value", ⟨1, by decide⟩, ⟨3, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def google_protobuf_UInt64ValueFields : Slice Column :=
  ⟨[
    ⟨t%"value", t%"value", ⟨1, by decide⟩, ⟨4, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def google_protobuf_Int32ValueFields : Slice Column :=
  ⟨[
    ⟨t%"value", t%"value", ⟨1, by decide⟩, ⟨5, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def google_protobuf_UInt32ValueFields : Slice Column :=
  ⟨[
    ⟨t%"value", t%"value", ⟨1, by decide⟩, ⟨13, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def google_protobuf_BoolValueFields : Slice Column :=
  ⟨[
    ⟨t%"value", t%"value", ⟨1, by decide⟩, ⟨8, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def google_protobuf_StringValueFields : Slice Column :=
  ⟨[
    ⟨t%"value", t%"value", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def google_protobuf_BytesValueFields : Slice Column :=
  ⟨[
    ⟨t%"value", t%"value", ⟨1, by decide⟩, ⟨12, by decide⟩, none, false, none, false, true, false, noOpts⟩], by decide⟩

def suite_v1_WidgetFields : Slice Column :=
  ⟨[
    ⟨t%"name", t%"name", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, ⟨⟨[⟨⟨1052, by decide⟩, .Bytes (Str.ofBytes [8]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"display_name", t%"displayName", ⟨2, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, ⟨⟨[⟨⟨51003, by decide⟩, .Bytes (Str.ofBytes [8, 1, 18, 14, 115, 101, 116, 68, 105, 115, 112, 108, 97, 121, 78, 97, 109, 101]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"summary", t%"summary", ⟨3, by decide⟩, ⟨9, by decide⟩, none, false, none, false, true, false, ⟨⟨[⟨⟨51003, by decide⟩, .Bytes (Str.ofBytes [8, 1, 18, 10, 115, 101, 116, 83, 117, 109, 109, 97, 114, 121]).bytes⟩, ⟨⟨21, by decide⟩, .Bytes (Str.ofBytes [8, 2]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"slot", t%"slot", ⟨4, by decide⟩, ⟨9, by decide⟩, none, false, (some t%"placement"), true, true, false, noOpts⟩,
    ⟨t%"owner", t%"owner", ⟨5, by decide⟩, ⟨9, by decide⟩, none, false, (some t%"placement"), true, true, false, ⟨⟨[⟨⟨51003, by decide⟩, .Bytes (Str.ofBytes [8, 2, 18, 8, 115, 101, 116, 79, 119, 110, 101, 114]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"items", t%"items", ⟨6, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.Widget.ItemsEntry"), true, none, false, true, false, noOpts⟩,
    ⟨t%"create_time", t%"createTime", ⟨7, by decide⟩, ⟨11, by decide⟩, (some t%"google.protobuf.Timestamp"), false, none, true, true, false, ⟨⟨[⟨⟨1052, by decide⟩, .Bytes (Str.ofBytes [3]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"metadata", t%"metadata", ⟨8, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.Widget.Metadata"), false, none, true, true, false, noOpts⟩,
    ⟨t%"policy", t%"policy", ⟨9, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.Widget.AccessPolicy"), false, none, true, true, false, noOpts⟩], by decide⟩

def suite_v1_GetWidgetRequestFields : Slice Column :=
  ⟨[
    ⟨t%"name", t%"name", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, ⟨⟨[⟨⟨1052, by decide⟩, .Bytes (Str.ofBytes [2]).bytes⟩, ⟨⟨1055, by decide⟩, .Bytes (Str.ofBytes [10, 22, 119, 105, 100, 103, 101, 116, 115, 46, 101, 120, 97, 109, 112, 108, 101, 47, 87, 105, 100, 103, 101, 116]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"signed_count", t%"signedCount", ⟨2, by decide⟩, ⟨3, by decide⟩, none, false, none, true, true, false, noOpts⟩,
    ⟨t%"unsigned_count", t%"unsignedCount", ⟨3, by decide⟩, ⟨4, by decide⟩, none, false, none, true, true, false, noOpts⟩,
    ⟨t%"counts", t%"counts", ⟨4, by decide⟩, ⟨5, by decide⟩, none, true, none, false, true, false, noOpts⟩,
    ⟨t%"state", t%"state", ⟨5, by decide⟩, ⟨14, by decide⟩, (some t%"suite.v1.State"), false, none, true, true, false, noOpts⟩,
    ⟨t%"payload", t%"payload", ⟨6, by decide⟩, ⟨11, by decide⟩, (some t%"google.protobuf.Any"), false, none, true, true, false, noOpts⟩,
    ⟨t%"value", t%"value", ⟨7, by decide⟩, ⟨11, by decide⟩, (some t%"google.protobuf.Value"), false, none, true, true, false, noOpts⟩,
    ⟨t%"ratio", t%"ratio", ⟨8, by decide⟩, ⟨1, by decide⟩, none, false, none, true, true, false, noOpts⟩,
    ⟨t%"time", t%"time", ⟨9, by decide⟩, ⟨11, by decide⟩, (some t%"google.protobuf.Timestamp"), false, none, true, true, false, noOpts⟩,
    ⟨t%"note", t%"note", ⟨10, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, noOpts⟩,
    ⟨t%"signed_values", t%"signedValues", ⟨11, by decide⟩, ⟨3, by decide⟩, none, true, none, false, true, false, noOpts⟩,
    ⟨t%"unsigned_values", t%"unsignedValues", ⟨12, by decide⟩, ⟨4, by decide⟩, none, true, none, false, true, false, noOpts⟩,
    ⟨t%"fixed32_value", t%"fixed32Value", ⟨13, by decide⟩, ⟨7, by decide⟩, none, false, none, true, true, false, noOpts⟩,
    ⟨t%"fixed64_value", t%"fixed64Value", ⟨14, by decide⟩, ⟨6, by decide⟩, none, false, none, true, true, false, noOpts⟩,
    ⟨t%"data", t%"data", ⟨15, by decide⟩, ⟨12, by decide⟩, none, false, none, true, true, false, noOpts⟩,
    ⟨t%"flags", t%"flags", ⟨16, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.GetWidgetRequest.FlagsEntry"), true, none, false, true, false, noOpts⟩,
    ⟨t%"duration", t%"duration", ⟨17, by decide⟩, ⟨11, by decide⟩, (some t%"google.protobuf.Duration"), false, none, true, true, false, noOpts⟩,
    ⟨t%"mask", t%"mask", ⟨18, by decide⟩, ⟨11, by decide⟩, (some t%"google.protobuf.FieldMask"), false, none, true, true, false, noOpts⟩,
    ⟨t%"wrapped", t%"wrapped", ⟨19, by decide⟩, ⟨11, by decide⟩, (some t%"google.protobuf.Int32Value"), false, none, true, true, false, noOpts⟩,
    ⟨t%"empty_payload", t%"emptyPayload", ⟨20, by decide⟩, ⟨11, by decide⟩, (some t%"google.protobuf.Empty"), false, none, true, true, false, noOpts⟩], by decide⟩

def suite_v1_ListWidgetsRequestFields : Slice Column :=
  ⟨[
    ⟨t%"parent", t%"parent", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, ⟨⟨[⟨⟨1052, by decide⟩, .Bytes (Str.ofBytes [2]).bytes⟩, ⟨⟨1055, by decide⟩, .Bytes (Str.ofBytes [18, 22, 119, 105, 100, 103, 101, 116, 115, 46, 101, 120, 97, 109, 112, 108, 101, 47, 87, 105, 100, 103, 101, 116]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"page_size", t%"pageSize", ⟨2, by decide⟩, ⟨5, by decide⟩, none, false, none, true, true, false, noOpts⟩,
    ⟨t%"page_token", t%"pageToken", ⟨3, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, noOpts⟩], by decide⟩

def suite_v1_ListWidgetsResponseFields : Slice Column :=
  ⟨[
    ⟨t%"widgets", t%"widgets", ⟨1, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.Widget"), true, none, false, true, false, noOpts⟩,
    ⟨t%"next_page_token", t%"nextPageToken", ⟨2, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, noOpts⟩], by decide⟩

def suite_v1_UpdateWidgetRequestFields : Slice Column :=
  ⟨[
    ⟨t%"widget", t%"widget", ⟨1, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.Widget"), false, none, true, true, false, noOpts⟩,
    ⟨t%"update_mask", t%"updateMask", ⟨2, by decide⟩, ⟨11, by decide⟩, (some t%"google.protobuf.FieldMask"), false, none, true, true, false, noOpts⟩,
    ⟨t%"allow_missing", t%"allowMissing", ⟨3, by decide⟩, ⟨8, by decide⟩, none, false, none, true, true, false, noOpts⟩], by decide⟩

def suite_v1_CreateWidgetRequestFields : Slice Column :=
  ⟨[
    ⟨t%"parent", t%"parent", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, ⟨⟨[⟨⟨1055, by decide⟩, .Bytes (Str.ofBytes [18, 22, 119, 105, 100, 103, 101, 116, 115, 46, 101, 120, 97, 109, 112, 108, 101, 47, 87, 105, 100, 103, 101, 116]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"widget", t%"widget", ⟨2, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.Widget"), false, none, true, true, false, noOpts⟩], by decide⟩

def suite_v1_InspectWidgetRequestFields : Slice Column :=
  ⟨[
    ⟨t%"history", t%"history", ⟨1, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.Widget"), true, none, false, true, false, noOpts⟩,
    ⟨t%"widget", t%"widget", ⟨2, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.Widget"), false, none, true, true, false, noOpts⟩,
    ⟨t%"other", t%"other", ⟨3, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, ⟨⟨[⟨⟨1055, by decide⟩, .Bytes (Str.ofBytes [10, 22, 119, 105, 100, 103, 101, 116, 115, 46, 101, 120, 97, 109, 112, 108, 101, 47, 87, 105, 100, 103, 101, 116]).bytes⟩], by decide⟩⟩⟩], by decide⟩

def suite_v1_SearchWidgetsRequestFields : Slice Column :=
  ⟨[
    ⟨t%"parent", t%"parent", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, ⟨⟨[⟨⟨1055, by decide⟩, .Bytes (Str.ofBytes [18, 22, 119, 105, 100, 103, 101, 116, 115, 46, 101, 120, 97, 109, 112, 108, 101, 47, 87, 105, 100, 103, 101, 116]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"query", t%"query", ⟨2, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, noOpts⟩], by decide⟩

def suite_v1_BatchGetWidgetsRequestFields : Slice Column :=
  ⟨[
    ⟨t%"requests", t%"requests", ⟨1, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.GetWidgetRequest"), true, none, false, true, false, noOpts⟩], by decide⟩

def suite_v1_BatchGetWidgetsResponseFields : Slice Column :=
  ⟨[
    ⟨t%"widgets", t%"widgets", ⟨1, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.Widget"), true, none, false, true, false, noOpts⟩], by decide⟩

def suite_v1_BatchUpdateWidgetsRequestFields : Slice Column :=
  ⟨[
    ⟨t%"requests", t%"requests", ⟨1, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.UpdateWidgetRequest"), true, none, false, true, false, noOpts⟩,
    ⟨t%"update_mask", t%"updateMask", ⟨2, by decide⟩, ⟨11, by decide⟩, (some t%"google.protobuf.FieldMask"), false, none, true, true, false, noOpts⟩,
    ⟨t%"allow_missing", t%"allowMissing", ⟨3, by decide⟩, ⟨8, by decide⟩, none, false, none, true, true, false, noOpts⟩], by decide⟩

def suite_v1_BatchUpdateWidgetsResponseFields : Slice Column :=
  ⟨[
    ⟨t%"widgets", t%"widgets", ⟨1, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.Widget"), true, none, false, true, false, noOpts⟩], by decide⟩

def suite_v1_Widget_ItemsEntryFields : Slice Column :=
  ⟨[
    ⟨t%"key", t%"key", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, noOpts⟩,
    ⟨t%"value", t%"value", ⟨2, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.Widget.Item"), false, none, true, true, false, noOpts⟩], by decide⟩

def suite_v1_Widget_ItemFields : Slice Column :=
  ⟨[
    ⟨t%"owner", t%"owner", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, ⟨⟨[⟨⟨51003, by decide⟩, .Bytes (Str.ofBytes [8, 2, 18, 12, 115, 101, 116, 73, 116, 101, 109, 79, 119, 110, 101, 114]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"label", t%"label", ⟨2, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, ⟨⟨[⟨⟨51003, by decide⟩, .Bytes (Str.ofBytes [8, 1, 18, 12, 115, 101, 116, 73, 116, 101, 109, 76, 97, 98, 101, 108]).bytes⟩], by decide⟩⟩⟩], by decide⟩

def suite_v1_Widget_MetadataFields : Slice Column :=
  ⟨[
    ⟨t%"review_owner", t%"reviewOwner", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, ⟨⟨[⟨⟨51003, by decide⟩, .Bytes (Str.ofBytes [8, 1, 18, 11, 115, 101, 116, 82, 101, 118, 105, 101, 119, 101, 114]).bytes⟩], by decide⟩⟩⟩], by decide⟩

def suite_v1_Widget_AccessPolicyFields : Slice Column :=
  ⟨[
    ⟨t%"reader", t%"reader", ⟨1, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.Widget.AccessPolicy.Reader"), false, (some t%"access"), true, true, false, noOpts⟩,
    ⟨t%"writer", t%"writer", ⟨2, by decide⟩, ⟨11, by decide⟩, (some t%"suite.v1.Widget.AccessPolicy.Writer"), false, (some t%"access"), true, true, false, noOpts⟩], by decide⟩

def suite_v1_GetWidgetRequest_FlagsEntryFields : Slice Column :=
  ⟨[
    ⟨t%"key", t%"key", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, noOpts⟩,
    ⟨t%"value", t%"value", ⟨2, by decide⟩, ⟨8, by decide⟩, none, false, none, true, true, false, noOpts⟩], by decide⟩

def suite_v1_Widget_AccessPolicy_ReaderFields : Slice Column :=
  ⟨[
    ⟨t%"owner", t%"owner", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, ⟨⟨[⟨⟨51003, by decide⟩, .Bytes (Str.ofBytes [8, 2, 18, 14, 115, 101, 116, 82, 101, 97, 100, 101, 114, 79, 119, 110, 101, 114]).bytes⟩], by decide⟩⟩⟩], by decide⟩

def suite_v1_Widget_AccessPolicy_WriterFields : Slice Column :=
  ⟨[
    ⟨t%"label", t%"label", ⟨1, by decide⟩, ⟨9, by decide⟩, none, false, none, true, true, false, noOpts⟩], by decide⟩

def files : Slice File :=
  ⟨[
    ⟨t%"google/protobuf/descriptor.proto", t%"google.protobuf", ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨⟨[⟨⟨1, by decide⟩, .Bytes b%"com.google.protobuf"⟩, ⟨⟨8, by decide⟩, .Bytes b%"DescriptorProtos"⟩, ⟨⟨9, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨11, by decide⟩, .Bytes b%"google.golang.org/protobuf/types/descriptorpb"⟩, ⟨⟨31, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨36, by decide⟩, .Bytes b%"GPB"⟩, ⟨⟨37, by decide⟩, .Bytes b%"Google.Protobuf.Reflection"⟩], by decide⟩⟩⟩,
    ⟨t%"authz/v1/annotations.proto", t%"authz.v1", ⟨[t%"google/protobuf/descriptor.proto"], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨⟨[⟨⟨1, by decide⟩, .Bytes b%"io.github.joeycumines.authz.v1"⟩, ⟨⟨8, by decide⟩, .Bytes b%"AnnotationsProto"⟩, ⟨⟨10, by decide⟩, .Varint ⟨1, by decide⟩⟩], by decide⟩⟩⟩,
    ⟨t%"authz/v1/field_guards.proto", t%"authz.v1", ⟨[t%"google/protobuf/descriptor.proto"], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨⟨[⟨⟨1, by decide⟩, .Bytes b%"io.github.joeycumines.authz.v1"⟩, ⟨⟨8, by decide⟩, .Bytes b%"FieldGuardsProto"⟩, ⟨⟨10, by decide⟩, .Varint ⟨1, by decide⟩⟩], by decide⟩⟩⟩,
    ⟨t%"google/api/field_behavior.proto", t%"google.api", ⟨[t%"google/protobuf/descriptor.proto"], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨⟨[⟨⟨1, by decide⟩, .Bytes b%"com.google.api"⟩, ⟨⟨8, by decide⟩, .Bytes b%"FieldBehaviorProto"⟩, ⟨⟨10, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨11, by decide⟩, .Bytes b%"google.golang.org/genproto/googleapis/api/annotations;annotations"⟩, ⟨⟨36, by decide⟩, .Bytes b%"GAPI"⟩], by decide⟩⟩⟩,
    ⟨t%"google/api/resource.proto", t%"google.api", ⟨[t%"google/protobuf/descriptor.proto"], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨⟨[⟨⟨1, by decide⟩, .Bytes b%"com.google.api"⟩, ⟨⟨8, by decide⟩, .Bytes b%"ResourceProto"⟩, ⟨⟨10, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨11, by decide⟩, .Bytes b%"google.golang.org/genproto/googleapis/api/annotations;annotations"⟩, ⟨⟨36, by decide⟩, .Bytes b%"GAPI"⟩], by decide⟩⟩⟩,
    ⟨t%"google/protobuf/any.proto", t%"google.protobuf", ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨⟨[⟨⟨1, by decide⟩, .Bytes b%"com.google.protobuf"⟩, ⟨⟨8, by decide⟩, .Bytes b%"AnyProto"⟩, ⟨⟨10, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨11, by decide⟩, .Bytes b%"google.golang.org/protobuf/types/known/anypb"⟩, ⟨⟨36, by decide⟩, .Bytes b%"GPB"⟩, ⟨⟨37, by decide⟩, .Bytes b%"Google.Protobuf.WellKnownTypes"⟩], by decide⟩⟩⟩,
    ⟨t%"google/protobuf/duration.proto", t%"google.protobuf", ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨⟨[⟨⟨1, by decide⟩, .Bytes b%"com.google.protobuf"⟩, ⟨⟨8, by decide⟩, .Bytes b%"DurationProto"⟩, ⟨⟨10, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨11, by decide⟩, .Bytes b%"google.golang.org/protobuf/types/known/durationpb"⟩, ⟨⟨31, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨36, by decide⟩, .Bytes b%"GPB"⟩, ⟨⟨37, by decide⟩, .Bytes b%"Google.Protobuf.WellKnownTypes"⟩], by decide⟩⟩⟩,
    ⟨t%"google/protobuf/empty.proto", t%"google.protobuf", ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨⟨[⟨⟨1, by decide⟩, .Bytes b%"com.google.protobuf"⟩, ⟨⟨8, by decide⟩, .Bytes b%"EmptyProto"⟩, ⟨⟨10, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨11, by decide⟩, .Bytes b%"google.golang.org/protobuf/types/known/emptypb"⟩, ⟨⟨31, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨36, by decide⟩, .Bytes b%"GPB"⟩, ⟨⟨37, by decide⟩, .Bytes b%"Google.Protobuf.WellKnownTypes"⟩], by decide⟩⟩⟩,
    ⟨t%"google/protobuf/field_mask.proto", t%"google.protobuf", ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨⟨[⟨⟨1, by decide⟩, .Bytes b%"com.google.protobuf"⟩, ⟨⟨8, by decide⟩, .Bytes b%"FieldMaskProto"⟩, ⟨⟨10, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨11, by decide⟩, .Bytes b%"google.golang.org/protobuf/types/known/fieldmaskpb"⟩, ⟨⟨31, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨36, by decide⟩, .Bytes b%"GPB"⟩, ⟨⟨37, by decide⟩, .Bytes b%"Google.Protobuf.WellKnownTypes"⟩], by decide⟩⟩⟩,
    ⟨t%"google/protobuf/struct.proto", t%"google.protobuf", ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨⟨[⟨⟨1, by decide⟩, .Bytes b%"com.google.protobuf"⟩, ⟨⟨8, by decide⟩, .Bytes b%"StructProto"⟩, ⟨⟨10, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨11, by decide⟩, .Bytes b%"google.golang.org/protobuf/types/known/structpb"⟩, ⟨⟨31, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨36, by decide⟩, .Bytes b%"GPB"⟩, ⟨⟨37, by decide⟩, .Bytes b%"Google.Protobuf.WellKnownTypes"⟩], by decide⟩⟩⟩,
    ⟨t%"google/protobuf/timestamp.proto", t%"google.protobuf", ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨⟨[⟨⟨1, by decide⟩, .Bytes b%"com.google.protobuf"⟩, ⟨⟨8, by decide⟩, .Bytes b%"TimestampProto"⟩, ⟨⟨10, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨11, by decide⟩, .Bytes b%"google.golang.org/protobuf/types/known/timestamppb"⟩, ⟨⟨31, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨36, by decide⟩, .Bytes b%"GPB"⟩, ⟨⟨37, by decide⟩, .Bytes b%"Google.Protobuf.WellKnownTypes"⟩], by decide⟩⟩⟩,
    ⟨t%"google/protobuf/wrappers.proto", t%"google.protobuf", ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨⟨[⟨⟨1, by decide⟩, .Bytes b%"com.google.protobuf"⟩, ⟨⟨8, by decide⟩, .Bytes b%"WrappersProto"⟩, ⟨⟨10, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨11, by decide⟩, .Bytes b%"google.golang.org/protobuf/types/known/wrapperspb"⟩, ⟨⟨31, by decide⟩, .Varint ⟨1, by decide⟩⟩, ⟨⟨36, by decide⟩, .Bytes b%"GPB"⟩, ⟨⟨37, by decide⟩, .Bytes b%"Google.Protobuf.WellKnownTypes"⟩], by decide⟩⟩⟩,
    ⟨t%"suite.proto", t%"suite.v1", ⟨[t%"authz/v1/annotations.proto", t%"authz/v1/field_guards.proto", t%"google/api/field_behavior.proto", t%"google/api/resource.proto", t%"google/protobuf/any.proto", t%"google/protobuf/duration.proto", t%"google/protobuf/empty.proto", t%"google/protobuf/field_mask.proto", t%"google/protobuf/struct.proto", t%"google/protobuf/timestamp.proto", t%"google/protobuf/wrappers.proto"], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, noOpts⟩], by decide⟩

def messages : Slice Message :=
  ⟨[
    ⟨⟨1, by decide⟩, t%"authz.v1.ServiceAuthz", authz_v1_ServiceAuthzFields, false, noOpts⟩,
    ⟨⟨1, by decide⟩, t%"authz.v1.ImportedMethod", authz_v1_ImportedMethodFields, false, noOpts⟩,
    ⟨⟨1, by decide⟩, t%"authz.v1.MethodAuthz", authz_v1_MethodAuthzFields, false, noOpts⟩,
    ⟨⟨1, by decide⟩, t%"authz.v1.Requirement", authz_v1_RequirementFields, false, noOpts⟩,
    ⟨⟨1, by decide⟩, t%"authz.v1.Standard", authz_v1_StandardFields, false, noOpts⟩,
    ⟨⟨1, by decide⟩, t%"authz.v1.ServiceRoot", authz_v1_ServiceRootFields, false, noOpts⟩,
    ⟨⟨2, by decide⟩, t%"authz.v1.FieldAuthz", authz_v1_FieldAuthzFields, false, noOpts⟩,
    ⟨⟨4, by decide⟩, t%"google.api.ResourceDescriptor", google_api_ResourceDescriptorFields, false, noOpts⟩,
    ⟨⟨4, by decide⟩, t%"google.api.ResourceReference", google_api_ResourceReferenceFields, false, noOpts⟩,
    ⟨⟨5, by decide⟩, t%"google.protobuf.Any", google_protobuf_AnyFields, false, noOpts⟩,
    ⟨⟨6, by decide⟩, t%"google.protobuf.Duration", google_protobuf_DurationFields, false, noOpts⟩,
    ⟨⟨7, by decide⟩, t%"google.protobuf.Empty", google_protobuf_EmptyFields, false, noOpts⟩,
    ⟨⟨8, by decide⟩, t%"google.protobuf.FieldMask", google_protobuf_FieldMaskFields, false, noOpts⟩,
    ⟨⟨9, by decide⟩, t%"google.protobuf.Struct", google_protobuf_StructFields, false, noOpts⟩,
    ⟨⟨9, by decide⟩, t%"google.protobuf.Value", google_protobuf_ValueFields, false, noOpts⟩,
    ⟨⟨9, by decide⟩, t%"google.protobuf.ListValue", google_protobuf_ListValueFields, false, noOpts⟩,
    ⟨⟨9, by decide⟩, t%"google.protobuf.Struct.FieldsEntry", google_protobuf_Struct_FieldsEntryFields, true, ⟨⟨[⟨⟨7, by decide⟩, .Varint ⟨1, by decide⟩⟩], by decide⟩⟩⟩,
    ⟨⟨10, by decide⟩, t%"google.protobuf.Timestamp", google_protobuf_TimestampFields, false, noOpts⟩,
    ⟨⟨11, by decide⟩, t%"google.protobuf.DoubleValue", google_protobuf_DoubleValueFields, false, noOpts⟩,
    ⟨⟨11, by decide⟩, t%"google.protobuf.FloatValue", google_protobuf_FloatValueFields, false, noOpts⟩,
    ⟨⟨11, by decide⟩, t%"google.protobuf.Int64Value", google_protobuf_Int64ValueFields, false, noOpts⟩,
    ⟨⟨11, by decide⟩, t%"google.protobuf.UInt64Value", google_protobuf_UInt64ValueFields, false, noOpts⟩,
    ⟨⟨11, by decide⟩, t%"google.protobuf.Int32Value", google_protobuf_Int32ValueFields, false, noOpts⟩,
    ⟨⟨11, by decide⟩, t%"google.protobuf.UInt32Value", google_protobuf_UInt32ValueFields, false, noOpts⟩,
    ⟨⟨11, by decide⟩, t%"google.protobuf.BoolValue", google_protobuf_BoolValueFields, false, noOpts⟩,
    ⟨⟨11, by decide⟩, t%"google.protobuf.StringValue", google_protobuf_StringValueFields, false, noOpts⟩,
    ⟨⟨11, by decide⟩, t%"google.protobuf.BytesValue", google_protobuf_BytesValueFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.Widget", suite_v1_WidgetFields, false, ⟨⟨[⟨⟨1053, by decide⟩, .Bytes (Str.ofBytes [10, 22, 119, 105, 100, 103, 101, 116, 115, 46, 101, 120, 97, 109, 112, 108, 101, 47, 87, 105, 100, 103, 101, 116, 18, 49, 99, 111, 109, 112, 97, 110, 105, 101, 115, 47, 123, 99, 111, 109, 112, 97, 110, 121, 125, 47, 116, 101, 97, 109, 115, 47, 123, 116, 101, 97, 109, 125, 47, 119, 105, 100, 103, 101, 116, 115, 47, 123, 119, 105, 100, 103, 101, 116, 125, 42, 7, 119, 105, 100, 103, 101, 116, 115, 50, 6, 119, 105, 100, 103, 101, 116]).bytes⟩], by decide⟩⟩⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.GetWidgetRequest", suite_v1_GetWidgetRequestFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.ListWidgetsRequest", suite_v1_ListWidgetsRequestFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.ListWidgetsResponse", suite_v1_ListWidgetsResponseFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.UpdateWidgetRequest", suite_v1_UpdateWidgetRequestFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.CreateWidgetRequest", suite_v1_CreateWidgetRequestFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.InspectWidgetRequest", suite_v1_InspectWidgetRequestFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.SearchWidgetsRequest", suite_v1_SearchWidgetsRequestFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.BatchGetWidgetsRequest", suite_v1_BatchGetWidgetsRequestFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.BatchGetWidgetsResponse", suite_v1_BatchGetWidgetsResponseFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.BatchUpdateWidgetsRequest", suite_v1_BatchUpdateWidgetsRequestFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.BatchUpdateWidgetsResponse", suite_v1_BatchUpdateWidgetsResponseFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.Widget.ItemsEntry", suite_v1_Widget_ItemsEntryFields, true, ⟨⟨[⟨⟨7, by decide⟩, .Varint ⟨1, by decide⟩⟩], by decide⟩⟩⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.Widget.Item", suite_v1_Widget_ItemFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.Widget.Metadata", suite_v1_Widget_MetadataFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.Widget.AccessPolicy", suite_v1_Widget_AccessPolicyFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.GetWidgetRequest.FlagsEntry", suite_v1_GetWidgetRequest_FlagsEntryFields, true, ⟨⟨[⟨⟨7, by decide⟩, .Varint ⟨1, by decide⟩⟩], by decide⟩⟩⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.Widget.AccessPolicy.Reader", suite_v1_Widget_AccessPolicy_ReaderFields, false, noOpts⟩,
    ⟨⟨12, by decide⟩, t%"suite.v1.Widget.AccessPolicy.Writer", suite_v1_Widget_AccessPolicy_WriterFields, false, noOpts⟩], by change 46 < UScalarTy.Usize.size; decide⟩

def enums : Slice Enum :=
  ⟨[
    ⟨t%"authz.v1.MethodAuthz.PartialSuccess", ⟨[(t%"PARTIAL_SUCCESS_UNSPECIFIED", ⟨0, by decide⟩), (t%"NEVER", ⟨1, by decide⟩), (t%"ALWAYS", ⟨2, by decide⟩), (t%"REQUEST_SELECTED", ⟨3, by decide⟩)], by decide⟩, false⟩,
    ⟨t%"authz.v1.Requirement.AccessClass", ⟨[(t%"ACCESS_CLASS_UNSPECIFIED", ⟨0, by decide⟩), (t%"READ", ⟨1, by decide⟩), (t%"CREATE", ⟨2, by decide⟩), (t%"UPDATE", ⟨3, by decide⟩), (t%"DELETE", ⟨4, by decide⟩), (t%"ADMIN", ⟨5, by decide⟩), (t%"EXECUTE", ⟨6, by decide⟩)], by decide⟩, false⟩,
    ⟨t%"authz.v1.FieldAuthz.AccessClass", ⟨[(t%"ACCESS_CLASS_UNSPECIFIED", ⟨0, by decide⟩), (t%"UPDATE", ⟨1, by decide⟩), (t%"ADMIN", ⟨2, by decide⟩)], by decide⟩, false⟩,
    ⟨t%"google.api.FieldBehavior", ⟨[(t%"FIELD_BEHAVIOR_UNSPECIFIED", ⟨0, by decide⟩), (t%"OPTIONAL", ⟨1, by decide⟩), (t%"REQUIRED", ⟨2, by decide⟩), (t%"OUTPUT_ONLY", ⟨3, by decide⟩), (t%"INPUT_ONLY", ⟨4, by decide⟩), (t%"IMMUTABLE", ⟨5, by decide⟩), (t%"UNORDERED_LIST", ⟨6, by decide⟩), (t%"NON_EMPTY_DEFAULT", ⟨7, by decide⟩), (t%"IDENTIFIER", ⟨8, by decide⟩)], by decide⟩, false⟩,
    ⟨t%"google.api.ResourceDescriptor.History", ⟨[(t%"HISTORY_UNSPECIFIED", ⟨0, by decide⟩), (t%"ORIGINALLY_SINGLE_PATTERN", ⟨1, by decide⟩), (t%"FUTURE_MULTI_PATTERN", ⟨2, by decide⟩)], by decide⟩, false⟩,
    ⟨t%"google.api.ResourceDescriptor.Style", ⟨[(t%"STYLE_UNSPECIFIED", ⟨0, by decide⟩), (t%"DECLARATIVE_FRIENDLY", ⟨1, by decide⟩)], by decide⟩, false⟩,
    ⟨t%"google.protobuf.NullValue", ⟨[(t%"NULL_VALUE", ⟨0, by decide⟩)], by decide⟩, false⟩,
    ⟨t%"suite.v1.State", ⟨[(t%"STATE_UNSPECIFIED", ⟨0, by decide⟩), (t%"READY", ⟨1, by decide⟩)], by decide⟩, false⟩], by decide⟩

def services : Slice Service :=
  ⟨[
    ⟨⟨12, by decide⟩, t%"suite.v1.WidgetService", ⟨[
    ⟨t%"GetWidget", t%"suite.v1.GetWidgetRequest", t%"suite.v1.Widget", false, false, ⟨⟨[⟨⟨51001, by decide⟩, .Bytes (Str.ofBytes [10, 0]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"ListWidgets", t%"suite.v1.ListWidgetsRequest", t%"suite.v1.ListWidgetsResponse", false, false, ⟨⟨[⟨⟨51001, by decide⟩, .Bytes (Str.ofBytes [10, 6, 10, 4, 116, 101, 97, 109]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"CreateWidget", t%"suite.v1.CreateWidgetRequest", t%"suite.v1.Widget", false, false, ⟨⟨[⟨⟨51001, by decide⟩, .Bytes (Str.ofBytes [10, 0]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"UpdateWidget", t%"suite.v1.UpdateWidgetRequest", t%"suite.v1.Widget", false, false, ⟨⟨[⟨⟨51001, by decide⟩, .Bytes (Str.ofBytes [10, 0]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"InspectWidget", t%"suite.v1.InspectWidgetRequest", t%"suite.v1.Widget", false, false, ⟨⟨[⟨⟨51001, by decide⟩, .Bytes (Str.ofBytes [26, 11, 8, 1, 18, 7, 105, 110, 115, 112, 101, 99, 116, 26, 42, 8, 1, 18, 7, 99, 111, 109, 112, 97, 114, 101, 42, 22, 119, 105, 100, 103, 101, 116, 115, 46, 101, 120, 97, 109, 112, 108, 101, 47, 87, 105, 100, 103, 101, 116, 26, 5, 111, 116, 104, 101, 114]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"SearchWidgets", t%"suite.v1.SearchWidgetsRequest", t%"suite.v1.ListWidgetsResponse", false, false, ⟨⟨[⟨⟨51001, by decide⟩, .Bytes (Str.ofBytes [26, 18, 8, 1, 18, 6, 115, 101, 97, 114, 99, 104, 26, 6, 112, 97, 114, 101, 110, 116, 34, 3, 103, 101, 116]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"BatchGetWidgets", t%"suite.v1.BatchGetWidgetsRequest", t%"suite.v1.BatchGetWidgetsResponse", false, false, ⟨⟨[⟨⟨51001, by decide⟩, .Bytes (Str.ofBytes [10, 0]).bytes⟩], by decide⟩⟩⟩,
    ⟨t%"BatchUpdateWidgets", t%"suite.v1.BatchUpdateWidgetsRequest", t%"suite.v1.BatchUpdateWidgetsResponse", false, false, ⟨⟨[⟨⟨51001, by decide⟩, .Bytes (Str.ofBytes [10, 0]).bytes⟩], by decide⟩⟩⟩], by decide⟩, ⟨⟨[⟨⟨51002, by decide⟩, .Bytes (Str.ofBytes [16, 1]).bytes⟩], by decide⟩⟩⟩], by decide⟩

def extensions : Slice Extension :=
  ⟨[
    ⟨⟨1, by decide⟩, t%"authz.v1.method", t%"google.protobuf.MethodOptions", ⟨t%"method", t%"method", ⟨51001, by decide⟩, ⟨11, by decide⟩, (some t%"authz.v1.MethodAuthz"), false, none, true, true, false, noOpts⟩⟩,
    ⟨⟨1, by decide⟩, t%"authz.v1.service", t%"google.protobuf.ServiceOptions", ⟨t%"service", t%"service", ⟨51002, by decide⟩, ⟨11, by decide⟩, (some t%"authz.v1.ServiceAuthz"), false, none, true, true, false, noOpts⟩⟩,
    ⟨⟨2, by decide⟩, t%"authz.v1.field", t%"google.protobuf.FieldOptions", ⟨t%"field", t%"field", ⟨51003, by decide⟩, ⟨11, by decide⟩, (some t%"authz.v1.FieldAuthz"), false, none, true, true, false, noOpts⟩⟩,
    ⟨⟨3, by decide⟩, t%"google.api.field_behavior", t%"google.protobuf.FieldOptions", ⟨t%"field_behavior", t%"fieldBehavior", ⟨1052, by decide⟩, ⟨14, by decide⟩, (some t%"google.api.FieldBehavior"), true, none, false, true, false, noOpts⟩⟩,
    ⟨⟨4, by decide⟩, t%"google.api.resource_reference", t%"google.protobuf.FieldOptions", ⟨t%"resource_reference", t%"resourceReference", ⟨1055, by decide⟩, ⟨11, by decide⟩, (some t%"google.api.ResourceReference"), false, none, true, true, false, noOpts⟩⟩,
    ⟨⟨4, by decide⟩, t%"google.api.resource_definition", t%"google.protobuf.FileOptions", ⟨t%"resource_definition", t%"resourceDefinition", ⟨1053, by decide⟩, ⟨11, by decide⟩, (some t%"google.api.ResourceDescriptor"), true, none, false, true, false, noOpts⟩⟩,
    ⟨⟨4, by decide⟩, t%"google.api.resource", t%"google.protobuf.MessageOptions", ⟨t%"resource", t%"resource", ⟨1053, by decide⟩, ⟨11, by decide⟩, (some t%"google.api.ResourceDescriptor"), false, none, true, true, false, noOpts⟩⟩], by decide⟩

/-! The search trees over the names have the layout that `src/descriptor/schema/table.rs` describes. Each name after the first adds a
copy of the node it displaces, then its own, and forks at the first bit where it leaves every earlier name. -/

def fileNodes : Slice table.Node := ⟨[
    .Fork ⟨4, by decide⟩ ⟨12, by decide⟩ ⟨23, by decide⟩ ⟨24, by decide⟩, .Fork ⟨67, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩ ⟨5, by decide⟩, .Fork ⟨87, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩,
    .Key ⟨1, by decide⟩, .Key ⟨2, by decide⟩, .Fork ⟨148, by decide⟩ ⟨9, by decide⟩ ⟨17, by decide⟩ ⟨18, by decide⟩,
    .Fork ⟨103, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩, .Key ⟨3, by decide⟩, .Key ⟨4, by decide⟩,
    .Fork ⟨151, by decide⟩ ⟨7, by decide⟩ ⟨13, by decide⟩ ⟨14, by decide⟩, .Key ⟨5, by decide⟩, .Key ⟨0, by decide⟩,
    .Key ⟨6, by decide⟩, .Fork ⟨157, by decide⟩ ⟨6, by decide⟩ ⟨11, by decide⟩ ⟨12, by decide⟩, .Fork ⟨152, by decide⟩ ⟨8, by decide⟩ ⟨15, by decide⟩ ⟨16, by decide⟩,
    .Key ⟨7, by decide⟩, .Key ⟨8, by decide⟩, .Fork ⟨150, by decide⟩ ⟨5, by decide⟩ ⟨10, by decide⟩ ⟨9, by decide⟩,
    .Fork ⟨149, by decide⟩ ⟨11, by decide⟩ ⟨21, by decide⟩ ⟨22, by decide⟩, .Key ⟨9, by decide⟩, .Key ⟨10, by decide⟩,
    .Fork ⟨152, by decide⟩ ⟨10, by decide⟩ ⟨19, by decide⟩ ⟨20, by decide⟩, .Key ⟨11, by decide⟩, .Fork ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩,
    .Key ⟨12, by decide⟩], by change 25 < UScalarTy.Usize.size; decide⟩

/-- Files are numbered in the order of the set. -/
def fileNames : table.Table := ⟨⟨files.val.map (·.name.bytes), by decide⟩, fileNodes⟩

def symbolNodes : Slice table.Node := ⟨[
    .Fork ⟨4, by decide⟩ ⟨27, by decide⟩ ⟨53, by decide⟩ ⟨54, by decide⟩, .Fork ⟨87, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩ ⟨5, by decide⟩, .Fork ⟨86, by decide⟩ ⟨6, by decide⟩ ⟨12, by decide⟩ ⟨11, by decide⟩,
    .Key ⟨1, by decide⟩, .Fork ⟨183, by decide⟩ ⟨47, by decide⟩ ⟨93, by decide⟩ ⟨94, by decide⟩, .Fork ⟨94, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩,
    .Fork ⟨183, by decide⟩ ⟨48, by decide⟩ ⟨95, by decide⟩ ⟨96, by decide⟩, .Fork ⟨148, by decide⟩ ⟨5, by decide⟩ ⟨9, by decide⟩ ⟨10, by decide⟩, .Key ⟨4, by decide⟩,
    .Key ⟨0, by decide⟩, .Key ⟨5, by decide⟩, .Fork ⟨87, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩,
    .Fork ⟨174, by decide⟩ ⟨49, by decide⟩ ⟨97, by decide⟩ ⟨98, by decide⟩, .Fork ⟨85, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩, .Fork ⟨67, by decide⟩ ⟨9, by decide⟩ ⟨17, by decide⟩ ⟨18, by decide⟩,
    .Fork ⟨264, by decide⟩ ⟨51, by decide⟩ ⟨101, by decide⟩ ⟨102, by decide⟩, .Key ⟨8, by decide⟩, .Fork ⟨103, by decide⟩ ⟨50, by decide⟩ ⟨100, by decide⟩ ⟨99, by decide⟩,
    .Fork ⟨148, by decide⟩ ⟨13, by decide⟩ ⟨25, by decide⟩ ⟨26, by decide⟩, .Fork ⟨152, by decide⟩ ⟨24, by decide⟩ ⟨47, by decide⟩ ⟨48, by decide⟩, .Fork ⟨151, by decide⟩ ⟨11, by decide⟩ ⟨21, by decide⟩ ⟨22, by decide⟩,
    .Fork ⟨159, by decide⟩ ⟨18, by decide⟩ ⟨36, by decide⟩ ⟨35, by decide⟩, .Fork ⟨152, by decide⟩ ⟨12, by decide⟩ ⟨23, by decide⟩ ⟨24, by decide⟩, .Key ⟨11, by decide⟩,
    .Fork ⟨159, by decide⟩ ⟨19, by decide⟩ ⟨37, by decide⟩ ⟨38, by decide⟩, .Fork ⟨149, by decide⟩ ⟨15, by decide⟩ ⟨29, by decide⟩ ⟨30, by decide⟩, .Fork ⟨151, by decide⟩ ⟨14, by decide⟩ ⟨27, by decide⟩ ⟨28, by decide⟩,
    .Fork ⟨152, by decide⟩ ⟨17, by decide⟩ ⟨33, by decide⟩ ⟨34, by decide⟩, .Fork ⟨152, by decide⟩ ⟨21, by decide⟩ ⟨42, by decide⟩ ⟨41, by decide⟩, .Fork ⟨150, by decide⟩ ⟨10, by decide⟩ ⟨19, by decide⟩ ⟨20, by decide⟩,
    .Fork ⟨150, by decide⟩ ⟨20, by decide⟩ ⟨40, by decide⟩ ⟨39, by decide⟩, .Key ⟨13, by decide⟩, .Key ⟨16, by decide⟩,
    .Fork ⟨175, by decide⟩ ⟨25, by decide⟩ ⟨50, by decide⟩ ⟨49, by decide⟩, .Key ⟨17, by decide⟩, .Key ⟨10, by decide⟩,
    .Key ⟨18, by decide⟩, .Key ⟨12, by decide⟩, .Key ⟨19, by decide⟩,
    .Fork ⟨151, by decide⟩ ⟨53, by decide⟩ ⟨105, by decide⟩ ⟨106, by decide⟩, .Fork ⟨178, by decide⟩ ⟨22, by decide⟩ ⟨44, by decide⟩ ⟨43, by decide⟩, .Key ⟨14, by decide⟩,
    .Fork ⟨187, by decide⟩ ⟨23, by decide⟩ ⟨46, by decide⟩ ⟨45, by decide⟩, .Key ⟨20, by decide⟩, .Key ⟨22, by decide⟩,
    .Key ⟨21, by decide⟩, .Key ⟨23, by decide⟩, .Key ⟨9, by decide⟩,
    .Fork ⟨158, by decide⟩ ⟨26, by decide⟩ ⟨51, by decide⟩ ⟨52, by decide⟩, .Fork ⟨201, by decide⟩ ⟨16, by decide⟩ ⟨31, by decide⟩ ⟨32, by decide⟩, .Key ⟨25, by decide⟩,
    .Key ⟨24, by decide⟩, .Key ⟨26, by decide⟩, .Fork ⟨5, by decide⟩ ⟨7, by decide⟩ ⟨13, by decide⟩ ⟨14, by decide⟩,
    .Fork ⟨85, by decide⟩ ⟨28, by decide⟩ ⟨56, by decide⟩ ⟨55, by decide⟩, .Fork ⟨86, by decide⟩ ⟨31, by decide⟩ ⟨62, by decide⟩ ⟨61, by decide⟩, .Fork ⟨86, by decide⟩ ⟨32, by decide⟩ ⟨64, by decide⟩ ⟨63, by decide⟩,
    .Fork ⟨88, by decide⟩ ⟨33, by decide⟩ ⟨65, by decide⟩ ⟨66, by decide⟩, .Fork ⟨204, by decide⟩ ⟨30, by decide⟩ ⟨59, by decide⟩ ⟨60, by decide⟩, .Key ⟨29, by decide⟩,
    .Key ⟨30, by decide⟩, .Fork ⟨137, by decide⟩ ⟨46, by decide⟩ ⟨91, by decide⟩ ⟨92, by decide⟩, .Fork ⟨88, by decide⟩ ⟨34, by decide⟩ ⟨68, by decide⟩ ⟨67, by decide⟩,
    .Fork ⟨87, by decide⟩ ⟨29, by decide⟩ ⟨57, by decide⟩ ⟨58, by decide⟩, .Fork ⟨87, by decide⟩ ⟨35, by decide⟩ ⟨70, by decide⟩ ⟨69, by decide⟩, .Fork ⟨228, by decide⟩ ⟨43, by decide⟩ ⟨85, by decide⟩ ⟨86, by decide⟩,
    .Key ⟨33, by decide⟩, .Key ⟨31, by decide⟩, .Fork ⟨94, by decide⟩ ⟨54, by decide⟩ ⟨107, by decide⟩ ⟨108, by decide⟩,
    .Key ⟨32, by decide⟩, .Fork ⟨130, by decide⟩ ⟨37, by decide⟩ ⟨73, by decide⟩ ⟨74, by decide⟩, .Key ⟨35, by decide⟩,
    .Key ⟨36, by decide⟩, .Fork ⟨240, by decide⟩ ⟨36, by decide⟩ ⟨71, by decide⟩ ⟨72, by decide⟩, .Fork ⟨267, by decide⟩ ⟨38, by decide⟩ ⟨75, by decide⟩ ⟨76, by decide⟩,
    .Key ⟨37, by decide⟩, .Key ⟨38, by decide⟩, .Key ⟨27, by decide⟩,
    .Fork ⟨149, by decide⟩ ⟨42, by decide⟩ ⟨84, by decide⟩ ⟨83, by decide⟩, .Key ⟨39, by decide⟩, .Key ⟨40, by decide⟩,
    .Fork ⟨182, by decide⟩ ⟨40, by decide⟩ ⟨80, by decide⟩ ⟨79, by decide⟩, .Key ⟨41, by decide⟩, .Fork ⟨150, by decide⟩ ⟨41, by decide⟩ ⟨81, by decide⟩ ⟨82, by decide⟩,
    .Fork ⟨255, by decide⟩ ⟨44, by decide⟩ ⟨87, by decide⟩ ⟨88, by decide⟩, .Key ⟨28, by decide⟩, .Key ⟨43, by decide⟩,
    .Key ⟨42, by decide⟩, .Fork ⟨266, by decide⟩ ⟨45, by decide⟩ ⟨89, by decide⟩ ⟨90, by decide⟩, .Key ⟨44, by decide⟩,
    .Key ⟨45, by decide⟩, .Fork ⟨138, by decide⟩ ⟨39, by decide⟩ ⟨77, by decide⟩ ⟨78, by decide⟩, .Key ⟨46, by decide⟩,
    .Key ⟨2, by decide⟩, .Key ⟨47, by decide⟩, .Key ⟨3, by decide⟩,
    .Key ⟨48, by decide⟩, .Key ⟨6, by decide⟩, .Key ⟨49, by decide⟩,
    .Fork ⟨175, by decide⟩ ⟨8, by decide⟩ ⟨15, by decide⟩ ⟨16, by decide⟩, .Key ⟨50, by decide⟩, .Key ⟨7, by decide⟩,
    .Fork ⟨274, by decide⟩ ⟨52, by decide⟩ ⟨103, by decide⟩ ⟨104, by decide⟩, .Key ⟨51, by decide⟩, .Key ⟨52, by decide⟩,
    .Key ⟨15, by decide⟩, .Key ⟨53, by decide⟩, .Key ⟨34, by decide⟩,
    .Key ⟨54, by decide⟩], by change 109 < UScalarTy.Usize.size; decide⟩

/-- One name space: messages, then services, then enumerations. -/
def symbols : table.Table :=
  ⟨⟨messages.val.map (·.name.bytes) ++ services.val.map (·.name.bytes) ++ enums.val.map (·.name.bytes), by decide⟩, symbolNodes⟩

def at_ (i : Nat) (h : i < UScalarTy.Usize.size := by decide) : Std.Usize := ⟨i, h⟩

/-- Each file's dependencies by position. The files without any come first in the order, then each as soon as its last one is placed. -/
def links : imports.Links :=
  ⟨⟨[⟨[], by decide⟩, ⟨[at_ 0], by decide⟩, ⟨[at_ 0], by decide⟩, ⟨[at_ 0], by decide⟩, ⟨[at_ 0], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
      ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩, ⟨[], by decide⟩,
      ⟨[at_ 1, at_ 2, at_ 3, at_ 4, at_ 5, at_ 6, at_ 7, at_ 8, at_ 9, at_ 10, at_ 11], by decide⟩], by decide⟩,
    ⟨[at_ 0, at_ 5, at_ 6, at_ 7, at_ 8, at_ 9, at_ 10, at_ 11, at_ 1, at_ 2, at_ 3, at_ 4, at_ 12], by decide⟩⟩

/-- The declaring file and `suite.proto`, the only file that imports it, can set an option. -/
def setBy (declaring : Nat) : Slice Bool := ⟨(List.range 13).map fun i => i == declaring || i == 12, by simp; decide⟩

/-- Nothing declares `google.longrunning.operation_info`. -/
def annotators : descriptor.extensions.Annotators :=
  ⟨setBy 1, setBy 1, setBy 2, setBy 4, setBy 4, setBy 4, ⟨List.replicate 13 false, by decide⟩⟩

def schema : Schema :=
  ⟨t%"authz.v1", ⟨⟨51001, by decide⟩, ⟨51002, by decide⟩, some ⟨51003, by decide⟩⟩,
   false, files, messages, enums, services, extensions, fileNames, symbols, links, annotators⟩
end Suite
