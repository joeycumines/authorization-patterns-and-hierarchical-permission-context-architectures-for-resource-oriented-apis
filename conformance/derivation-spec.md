# Descriptor Interpretation Derivation Specification

Status: pre-committed artifact for total byte-level Lean ingestion. This
document states the interpretation derivation independently of
`Authz.Descriptor.valid`; the Lean decoder is later checked sound and
complete against it. It restates the normative rules of `index.html` §4.2 and
names the derivation function's inputs and outputs without reference to any
implementation.

## 1. Purpose and independence

The derivation function

    derive : DescriptorSetView -> Except DerivationError Interpretation

takes the validated protobuf view of a `FileDescriptorSet` (plus the imported
descriptors it references) and produces the interpretation: the API service
name, the resource catalog, the method roster with dispositions, and the
requirement/binding tables. This specification defines `derive` by the rules
below. It is written from the normative prose, not by transcribing
`Descriptor.valid`, so that a decoder proved sound and complete against it is
evidence about the prose rather than about itself.

## 2. Inputs

- `files`: the `FileDescriptorProto` sequence in wire order, each carrying
  `syntax` or `edition`, services, messages, enums, extensions, and options.
- `imported`: the descriptors named by `dependency` entries, resolved by the
  consumer; an unresolvable import is a derivation error.
- `authz`: the `ServiceAuthz` service option(s) of the local services.
- `field_guards`: the `FieldAuthz` extension options when the extension is
  enabled.

The view is *validated* before derivation: every file is proto3 or a released
Protobuf Edition (proto2 rejected, §4.2 "Protobuf revision"), all strings are
valid UTF-8, no group wire type appears, and no truncated field exists.

## 3. Derivation phases

### 3.1 Revision gate

For each file: `syntax = "proto2"`, or neither `syntax` nor `edition` present,
or `edition` in {`EDITION_PROTO2`, `EDITION_LEGACY`}, or any proto2-only
construct (required field, field default, group, `LEGACY_REQUIRED` presence)
is `Proto2Unsupported` with the named reason. Edition features resolve
`FileDescriptorProto -> DescriptorProto -> FieldDescriptorProto` (enum
features file-to-enum) for `field_presence`, `enum_type`, `message_encoding`,
and `utf8_validation`. A `proto3_optional` synthetic oneof is never a real
oneof.

### 3.2 API service name

Every service other than a pure `handler_policy` service has exactly one
logical API service name: an AIP-9 DNS name (lowercase dot-separated labels of
1-63 letters, digits, or interior hyphens, total at most 253 characters, a
label may start with a digit). If local resource types exist, the name is the
shared `{Service Name}` prefix of every message-level `google.api.resource`
option defined in the service's own package (file-level
`resource_definition` imports excluded); an explicit `ServiceAuthz.api_service`
must match it or the derivation rejects. If no local resource type exists,
`api_service` is required except for a pure `handler_policy` service (at
least one `handler_policy` RPC, no requirement-bearing or undeclared RPC,
every imported RPC listed as `handler_policy` or `unimplemented`), which may
omit it. `google.api.default_host` is never consulted. An empty value is the
omitted value (no presence).

### 3.3 Resource catalog

For each `google.api.resource` message option (and each referenced
`google.api.resource_definition` import): a resource type
`{Service}/{Type}`, a `plural`, and a set of AIP-122 patterns. Patterns
alternate literal collection segments with whole-segment, non-repeating ID
variables and may end in a trailing literal (AIP-156 singleton). Local
resource types and referenced imports must satisfy §4.2 rule 6; unreferenced
imports need not declare a plural.

### 3.4 Method roster and dispositions

For every RPC of every interpreted service, exactly one disposition:
`standard`, `requirements`, `handler_policy`, `unimplemented` (imports only),
or `undeclared`. `required` services force exactly one form of `MethodAuthz`
on every local RPC and an imported entry for every implemented imported RPC.
Imported entries are full names `service/Rpc`, collected across sibling
services sharing the API name with duplicate/conflict rejection.

### 3.5 Requirement derivation

For each declared requirement:

1. *Target binding*: `target_field`, else `parent` (when the request has it),
   else `name`, else the first singular message field (declaration order)
   carrying `google.api.resource`. `service_root` binds the root directly.
   Every target path expands at most one repeated field and ends at a
   singular string.
2. *Resource type*: the target field's `google.api.resource_reference`
   (`type` names the resource, `child_type` names the resource whose parent
   the field holds); a message's own name field supplies its type; a
   top-level List uses the response's repeated resource field and a top-level
   Create uses the request's resource field. Without any of these an explicit
   `resource_type` is required and must agree with the annotation. Root-bound
   requirements without a type use `{api_service}/service`.
3. *Binding patterns*: the resource's patterns, or the parent patterns for a
   parent target (drop each pattern's trailing collection and ID, mapping a
   top-level pattern to the root), or `[[]]` for the root. A key required by
   multiple methods binds the union of their patterns.
4. *Permission key*: `plural ++ "." ++ lower-camel(operation)`.
5. *Access class and explicit grants*: `standard` fixes the class by kind;
   custom requirements must state it. All requirements sharing a key agree on
   resource type, class, and `explicit_grant_only`.
6. *Conditions and upserts*: a conditional requirement applies only when the
   named bool request field is true; `allow_missing` on a standard Update
   activates `create` on the bound resource's parent.
7. *Effect*: `READ_ONLY` if every declared/derived requirement is READ (or
   `NO_SIDE_EFFECTS`/`no_side_effects` with no CREATE/UPDATE/DELETE/EXECUTE),
   else `DESTRUCTIVE` if any is DELETE, else `MUTATING`; `handler_policy`
   without `no_side_effects` is `UNKNOWN`.
8. *Partial success*: explicit mode; otherwise `REQUEST_SELECTED` when the
   request declares bool `return_partial_success`, else `ALWAYS` when the
   operation metadata declares `failed_requests`, else `NEVER`.

### 3.6 Descriptor ETag

`descriptor_etag` is an opaque RFC 7232 ETag over the interpretation. Any
change to the served roster, dispositions, requirements, keys, patterns,
effects, or enabled extensions produces a different value. The derivation
does not specify the digest; it specifies only that it is a function of the
interpretation.

## 4. Build-rejection arms

Every row of §4.2's "What the build rejects" table is a named
`DerivationError`. Each arm is tested by a negative fixture paired with a
valid twin differing only in that arm's condition.

## 5. Relation to the Lean implementation

`Authz.Descriptor.valid` is the current executable interpretation check.
Rule 4 (this document) is independent of it; the byte-ingestion task proves
the Lean decoder sound and complete against this document over the
inventoried subset, and a divergence between the two is a defect in one of
them, never a silently preferred behavior.
