# Public entry point coverage map

This map names the normative rule, generated definition, universal law and
closed reduction for each public entry point family. Paths are relative to
`proof/`. "Closed" means a theorem proved by `rfl` on the unedited generated
entry point; `#reduce` lines are diagnostics only. The exact evidence for
translation pins, builds and axioms is in `README.md`.

## Closed reduction files

| File | What reduces by `rfl` | Axioms |
|---|---|---|
| `DescriptorCheck.lean` | decoder of the five independently delimited descriptor files | reviewed foundations |
| `GetWidget.lean` | `Catalog.interpret` -> `Server.new` -> `authorize` -> `Read.finish` full `Trace`/`Proceed`/`Outcome` | reviewed foundations |
| `ListWidgets.lean` | before/after catalogs, `capability_diff` full report, registered `ListWidgets` authorization | reviewed foundations |
| `Archetype{Core,Custom,Batch,Ops}Check.lean` | four lite descriptor sets covering the twelve §4.1 archetypes through `Catalog.interpret` and canonical field summaries (services, resources, key entries with binding patterns, methods, requirement targets/wildcards/conditions and requirement binding patterns, effects, dispositions, batches, filter keys, address operation/resource type/binding patterns, writers, guard fields) | reviewed foundations |
| `WalkthroughCheck.lean` | real `walkthrough.pb` descriptor set (same Get/List/Update Widget schema as §4.6): root Grant-Shaped discovery, update allow, Team B listing/update, Team C read deny, revocation deny, stale allow, authoritative-denial eviction, refresh DenyPolicy, final history; plus `query_permission_contexts` success/full response and invalid-query refusal | reviewed foundations |

## Public API families

| Public entry points | Universal laws / invariants (modules) | Closed reductions |
|---|---|---|
| `Text::{parse,as_bytes,is_empty}`, `Name::{parse,root,segments,is_root,to_bytes,covers}`, `Pattern::{reaches,matches,overlaps}`, `Region::{covers,intersects}` | `Utf8`, `NameParse`, `NameBytes`, `Prefix`, `Pattern`, `Region`, `Text`, `Laws` (exact acceptance/refusal, bounds, capacities, UTF-8 preservation) | `Utf8`, `NameParse.Checks` (named), `NameBytes`, `Prefix`, `Pattern`, `Region`, `Reduction` |
| `Catalog::interpret`, `Catalog::{service,methods,keys,method,key,is_resource,etag}`, `Key::reaches` | `Lookup` (view/method/key first-match), `Pattern` (catalog resource/pattern/key), `Record`, `Symbol`, `Authoring`, `Ceiling`, `Service`, `Registration`, `Server` (etag empty), `FreshnessLaws`/`ContextLaws`/`WalkthroughCheck` use etag | `GetWidget`, `ListWidgets`, `Archetype*Check`, `WalkthroughCheck`, `DescriptorCheck`; `Server.catalog_etag_reduce` (empty); **no universal `Catalog::interpret` or full `Catalog::etag` representation theorem** |
| `Policy::Facts::{unknown,predicate_result,evaluation_result}`, `Selector::{class,operation,selects}`, `Ceiling::{permits,read_only,validate}`, `Grant::{permit,forbid}`, `Policy::{empty,assign,validate,validate_selectors,capability_diff}`, `Role::{new}` | `Evidence`, `Selectors`, `Decision`, `Preview`, `Policy`, `Construction`, `Authoring`, `Ceiling`, `Roles`, `RoleDiff`, `Evolution`, `Registration`, `Assignments`, `Resolver`, `Expansion` | `Evidence`, `Authoring`, `RoleDiff`, `Roles`, `Registration` (examples/private reductions), `ListWidgets` capability full report |
| `Store::{new,policy,revision,replace,upsert_role,remove_role,add_assignment,remove_assignment,add_membership,remove_membership,add_ceiling,add_boundary}` | `StorePrivacy` (replace error/overflow state preservation, revision increment, direct private refusal); `StoreLaws` (`new` ok/error exact); mutations delegate to `replace`/`policy.expand.validate` laws | `StorePrivacy.store_new_and_replace_reduce`; `StoreLaws` full result/state reductions for all eight mutations, replace error/overflow and new refusal |
| `request::Call::{protobuf,proto_json}`, `request::Body`, `request::Message::field`, `request::Gateway::{with_body,parse,route,normalize}` | `Construction` (`protobuf`), `Field`/`Frame`/`Varint`/`Fixed`/`Record` binary frame laws, `Binary`/`ProtoJson`/`Json` (limits, UTF-8, malformed), `RequestBind` (`route` wrong-method/oversized refusals) | `RequestBind` malformed parse/normalize checks, `GetWidget`/`WalkthroughCheck` request binding; **full `Gateway`/`GatewayRequest` success reductions and universal route/normalize exactness remain partial** |
| `guards` writers/field guards through `Descriptor` and `Request` | `FieldGuards` (column behavior flags, output-only/identifier rejection), `Guards` (writer selection, split paths, wildcard/segment exactness, pre-scan bounds), `Field`/`Frame`/`Record` | `FieldGuards`, `Guards`, `WalkthroughCheck` writer/update policy |
| `Server::{new,register,register_with_handlers,catalog,authorize,authorize_with_aliases,query_permission_contexts}`, `Caller::new`, `Handlers::{none}`, `Status` constructors, `Proceed::{obligations,begin}`, `Read::finish`, `Outcome::{effects,failed_requests}`, `Read` getters | `Registration` (new/register/handler validation exact), `Construction` (`caller/no_handlers/direct/read_catalog`), `Policy` (`Handler` simple-read completion exact), `Server` (authorize empty aliases, read-kind mapping, finish_allow refusal/validate-only), `ServerLaws` (all status constructor exact values, handler-policy obligations/begin), `Alias` (`valid_canonical_iff`, find/valid reductions) | `GetWidget`, `ListWidgets`, `WalkthroughCheck` (authorize deny status, register), `Server` (unknown RPC, malformed alias, empty etag), `ServerLaws` (invalid_argument, handler-policy `Proceed.begin`), `WalkthroughCheck` `query_permission_contexts` success/refusal; **general `authorize` branch matrix and non-simple `Read::finish` effects/refusals not universal** |
| `context::Profile::negotiate`, `encode/decode_response_{protobuf,protojson}`, context projection | `Context` (negotiation total/non-widening/commutative, UTF-16 compare, 4 MiB pre-decode limits, `classify`), `ContextLaws` (malformed-wire refusal, decode/encode round trips), `WalkthroughCheck` projection via generated `context.project` | `Context` negotiation/UTF16, `ContextLaws` full protobuf/ProtoJSON encode bytes, full decode Response round trips, malformed/unknown-profile/missing-timestamp refusals; `WalkthroughCheck` full `query_permission_contexts` Response reduction, **projection universal laws (claims/holes/privacy/budget) not yet proved** |
| `freshness::{Revision,Source,Timestamp,CacheKey}`, `restamp`, `non_repeating`, `accept_snapshot` | `Time` (Timestamp valid/new/millis/getters/clone/eq bounds), `Freshness` (earlier/is_expired/current fence), `FreshnessLaws` (revision validity eval/conditional exact, token cache/restamp/non-repeating/fence conditional laws, accept_snapshot eval) | `Time`, `Freshness`, `FreshnessLaws` concrete reductions: tokens, revision valid/invalid/forbidden-whitespace, all fencing boundary classes, cache key full bytes + missing field, restamp early/late/missing/empty, non-repeating absent/present/empty, accept snapshot match/mismatch/malformed |
| `client::{Client,Method,Unavailable,Offer,UsableMethod,Verdict,Receipt,Ticket}`, `Client::{new,dispatch,sign_in,refresh_catalog,receive,offer,offer_with_aliases,usable_methods,allowed_keys,note_authoritative_denial}`, `Method::availability` | `Client` (new initializes all fields, dispatch NoService/EmptyAnchors, denial floor preservation, consumed ticket, profile/timestamp bounds, empty winning token), `ClientLaws` (offer alias equivalence, exact denial state, exact consumed receive, refresh_catalog none/loaded exact), `Selectors` (`availability` and reasons exact) | `Client` reductions (new/unknown offers/sign-in/initial listings), `ClientLaws` refresh changed/same/consumed ticket, `WalkthroughCheck` full dispatch/receive/receipt/offer/usable-method/denial/refresh trace, `Selectors` availability reductions; **full universal `receive`/`offer`/`usable_methods`/`allowed_keys` decision laws not yet proved** |
| `store::{Store,Policy,Role,Assignment,Membership,Boundary,VisibleParent,Recipient}` constructors and additive `Policy::assign` | `Construction`, `Assignments`, `Roles`, `RoleDiff`, `Registration`, `StorePrivacy`, `StoreLaws` | `StorePrivacy`, `StoreLaws` reductions |
| `NameError`, `PolicyError`, `ContextError`, `DecodeError`, `RegistrationError`, `FenceError`, `ClientError` etc. | inert data/enums; discriminant equality laws in `Primitives` for representative fieldless enums | `Primitives` discriminant/equality reductions |

## First missing implications (honest boundary)

The following Task-3 surfaces have partial but not complete universal/closed
coverage and must not be overstated as complete:

1. Full universal `Catalog::interpret` (all descriptor bytes/malformed cases),
   full universal `Catalog::etag` representation/change-sensitivity, and a
   kernel reduction of `etag` for the large `suite.pb` catalog. The suite.pb
   kernel `interpret + etag` reduction exceeded 11 GB RSS and was not completed
   in practical time; `walkthrough.pb` (a real protoc-compiled minimal suite
   descriptor) provides the §4.6 kernel reduction, while `suite.pb` is exercised
   by the Rust adopter and supplemental tests. The empty-catalog and several
   fixture catalog etags are checked through downstream projections and
   `Server.catalog_etag_reduce`.
2. Universal `context.project` / `Server::query_permission_contexts`
   claim/hole/privacy/budget laws; closed reductions include the full root
   response and §4.6 trace via `context.project`, but the source-critical
   universal projection proof is not present.
3. Full universal `Server::authorize` outcome/read-finish branch matrix
   (writes, deletes, batches, guards, custom methods, obligations beyond the
   simple-read proof), `Server::register_with_handlers`, and full
   `Context` decoder acceptance beyond malformed/size/round-trip reductions.
4. Universal `Client::{receive,offer,offer_with_aliases,usable_methods,
   allowed_keys}` decision/advice laws and full next-state equality reductions
   beyond the recorded walkthrough/consumed/refresh checks; `Gateway`
   success/merge full-result reductions and universals; `Catalog::etag`/record
   schema `parse/messages/merged/option` and `Schema::decode` universals.
5. Capacity/allocation call-site integration described in `PRIMITIVES.md`;
   allocator success, nested allocation failure and drop glue remain runtime
   assumptions rather than kernel arithmetic.
