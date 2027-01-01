# Checking the Rust library

Using `authz` only requires Rust. The steps below are for working on the
translation and its proofs. Run them from the repository root in a fresh
checkout. Use GNU Make (`gmake` on macOS).

## Source dependencies

```sh
gmake toolchain.submodules
gmake toolchain
```

The second command installs the pinned Rust nightly and OCaml switch if they
are missing, builds both translators and runs `gmake toolchain.check`. All of
it is in `make/toolchain.mk`.

The gitlinks pin the tools. Each local change to a tool's source has a
patch in `toolchain/patches`, listed in order in `make/toolchain.mk`:

| Tool | Upstream | Local commits |
|---|---|---|
| Aeneas `643488ff` | `ab0f2177` | the `-lean-bounded` mode; shared suffixes and prefixes; stack pops from a shared reverse view; bounded strings, membership and skew-list storage; constant-cost pushes; an index of a slice's elements, and its tests; a compiled layout that keeps a slice's parts as thunks; the bitwise operators on bounded scalars; `Clone` and `PartialEq` for every bounded integer type |
| Charon `a844f686` | `a6031c2cc` | borrowed constant arrays become globals (`e9543fedb`); expected test output, without a patch |

`gmake toolchain.check` compares every patch byte-for-byte with its commit
diff and rejects any local source change or untracked file in either checkout.
The bounded backend is part of the pinned commits; do not apply the patches
again. To change a translator, commit in its submodule, stage the gitlink, add
the patch's name to the list in `make/toolchain.mk` and run
`gmake toolchain.patches toolchain`. `gmake toolchain.test` builds the backend's
laws, its kernel regressions and the upstream tests that cover it.

`toolchain/aeneas/charon-pin` and its `flake.lock` pin the
same Charon commit. The Charon submodule may sit ahead of that pin only by
changes to Charon's own tests, which `gmake toolchain.check` also checks.
Rebuild both tools from these sources before extracting; `gmake toolchain.check`
rejects mismatched binaries.

Aeneas builds against Charon's OCaml reader through `src/charon`. The
relative link is local to the checkout; `gmake toolchain.links` creates it.
Aeneas's own `make setup-charon` would manage a different checkout. Lake uses
`toolchain/aeneas/backends/lean` directly, so changes to the translator and its Lean library travel together.

Install rustup, elan, GMP, pkg-config, jq, shasum, Python 3 and opam 2.6 first.
`gmake toolchain.rust` installs the nightly with the components Charon needs;
elan reads the Lean version from `proof/lean-toolchain`. `gmake toolchain.ocaml`
imports `proof/ocaml.export` as the opam switch `authz` from a pinned commit of
the package repository, and fails if an existing switch of that name has other
packages. Set `OPAM_SWITCH` in `config.mk` to use another name.

The opam export pins the versions resolved for `charon.opam`, `name_matcher_parser.opam`,
`src/aeneas.opam` and `tests/test_runner/aeneas_test_runner.opam`, including
test dependencies. Keep it in sync with both upstream projects. Rebuild
from clean sources after a tool change: version strings alone cannot
distinguish edits at the same revision.

## Translation

```sh
gmake extract
gmake proof
gmake proof.audit
gmake proof.checks
```

The first Miri setup fetches dependencies. `gmake extract` builds a fresh
sysroot offline in `proof/.lake/translation/` and refuses to reuse one.
It compares the installed tools with the compiler and driver build outputs
and prints their digests, the sysroot build fingerprint and the Rust command.
Use a clean Cargo home and check the verbose flags against the ordinary
library build. The extraction target checks the LLBC header and screens for
unresolved definitions; checking the Lean dependency closure is a separate
proof obligation. `authz.llbc` and `Generated.lean` are build outputs.
Recreate them after changes rather than editing them. The target selects the
host target and default Cargo build profile; other configurations need their
own extraction.

`inputs.py` compares the embedded sources with `src/` and Aeneas's
`translation.json` with Charon's local declaration IDs. The map refers to
`Authz.lean`, renamed to `Generated.lean` without editing its contents.
`layouts.tsv` records the chosen byte sizes and alignments on this target.
`external.tsv` lists direct external calls in translated function bodies.
`storage.tsv` records collection element layouts at explicit collection
operations. `layouts.rs` checks scalar and tuple layouts against the
ordinary Cargo metadata. Nested clones, generated glue and intrinsics
still need separate review. `Storage.lean` uses the upper user address
bound from the arm64 Darwin SDK, checked during extraction. The OS and
compiler must respect that limit. A valid layout does not guarantee that
the allocation succeeds.
The report distinguishes compiler-generated drop glue, anonymous constants
and type aliases. Counting them does not prove that erasing or inlining
them preserves behavior.

## Kernels

The released Lean kernel of `proof/lean-toolchain` checks every theorem. It is
the default for the closed checks and the only one the claims in this file rest
on. A reduction of a large input can also run on an additional kernel:

```sh
gmake kernels                         # list them; * marks the selected one
gmake kernel.build.evaluator          # build one from its pinned source
gmake proof.checks KERNEL=evaluator   # run the closed checks on it
```

`evaluator` is Lean 4.36.0 with one change, recorded in the
`toolchain/patches/lean4-closed-evaluator*.patch` files: it evaluates closed
terms by need instead of substituting, so a long computation keeps only the data
it still uses. It is more code to trust than the released kernel. It reads what the
released kernel built and writes only below `proof/.lake/checks/evaluator`, so
nothing it accepts is an input to a proof or to a result of the released kernel.
Every check prints the kernel it ran on, and `gmake proof.kernel` first asks the
program which Lean commit it loaded. `gmake kernel.check` compares the build
with its pin and its patch, and `gmake kernel.test` runs Lean's own test suite.
`make/kernel.mk` says how to add another.

## Reading the proofs

Each row starts from a public operation. The theorem says what the generated
definition of the same name returns for every input that meets its premises;
the check has the kernel compute whole results, refusals included. Theorem
names omit the leading `AuthzProof`. File names are in `AuthzProof/`.

| Public operation | Rule | Theorem | File | Closed check |
|---|---|---|---|---|
| `Catalog::interpret`, `interpret_with` | §4.2 | `SchemaRules.interpret_exact`, `SchemaRules.interpret_with_iff` | `InterpretReads` | `SuiteCatalogCheck`, `Archetype*Check`, `PartialBatchCheck` |
| `Server::new`, `register` | §4.2, §4.3 | `Publication.new_server`, `Deployment.register_exact` | `Publication`, `Install` | `PublicSurfaceCheck`, `RefusalsCheck` |
| `Server::replace_policy`, `Store::replace` | §3.6 | `Publication.replace_policy`, `Publication.publish` | `Publication` | `PublicationCheck`, `PublicSurfaceCheck` |
| `Call::protobuf` bodies | §4.1 | `BinaryRules.decode_exact`, `BinaryRules.refuse_exact` | `BinaryExact` | `ServerFlowCheck` |
| `Call::proto_json` bodies | §4.1 | `ProtoJson.decode_accepts_iff`, `ProtoJson.decode_refuses_iff` | `ProtoJsonTaskExact` | `JsonCheck`, `WellKnownCheck` |
| `Gateway::new`, `normalize` | §4.1, AIP-127 | `Transcoding.new_accepts`, `Transcoding.normalize_accepts`, `Transcoding.serve_exact` | `GatewayNew`, `GatewayNormalize`, `GatewayServe` | `GatewayCheck` |
| `Pin::authorize`, `authorize_with_aliases` | §4.3 | `Authorization.authorize_exact` | `Authorization` | `GetWidget`, `ListWidgetsCheck`, `ServerFlowCheck` |
| `Pending::resume`, `Step::require_ready` | §4.3 | `Enforcement.resume_pending`, `Enforcement.require_ready_after_history` | `Resume`, `ResumeHistory` | `ServerFlowCheck`, `SuiteReadCheck`, `RefusalsCheck` |
| `Pin::authorize_with_aliases`, then `Pending::resume` to the end, on a name whose absence the caller may not learn | §4.3 | `Released.unseen_call`: resume one call on one resource with two histories of evidence, each of which leaves a permission of the call ungranted. The two replies are the same, except in the notices for the operator. So a call that finds nothing, one that finds several rows and one that finds a row which refuses the caller at the first or a later requirement all read the same. See [what the theorems assume](#what-the-theorems-assume) | `UnseenCall` | `ServerFlowCheck` |
| `Pin::authorize_with_aliases`, then `Pending::resume` to the end, on an alias whose target the caller may not see | §4.3 | `Released.hidden_call`: send one call on one resource twice, once with aliases under which the names lead nowhere and once with aliases under which they lead to targets that the caller may not see. The two replies are the same, except in the notices for the operator, unless the evidence grants every permission of the second call. `Released.swapped_unseen` says which two lists of aliases are such a pair. See [what the theorems assume](#what-the-theorems-assume) | `HiddenCall` | `ServerFlowCheck` |
| `Pending::resume` on a row the caller may not see | §4.3 | `Enforcement.unseen_row`: where some requirement keeps absence from the caller, a missing row, a row outside the addressed collection and a row that refuses the caller all give the same step. `Enforcement.refused_row` says so of an upsert, `Enforcement.unmatched_row` and `Enforcement.crowded_row` of a lookup that finds nothing, a row it refuses, or several. See [what the theorems assume](#what-the-theorems-assume) | `HiddenRow` | `ServerFlowCheck` |
| `Ready::effect_of`, `failed_requests` | §4.3 | `Enforcement.effect_of_exact`, `Enforcement.failures_exact` | `EffectOf` | `ServerFlowCheck` |
| `Pin::authorize_with_aliases`, then `Pending::resume` to a release | §4.3 | `Released.release_proven`: a call is released only when each permission its method declares for that request was granted, on the rules alone or on evidence given for this call, and so was each guard and each name to be listed. `Released.life_proven` says the same of every call in a service's life, under the policy current when it arrived. `PlanRequires.plan_requires` is the step from a declared permission to a check. See [what the theorems assume](#what-the-theorems-assume) | `ReleasedCall`, `ReleasedRun`, `PlanRequires` | `ServerFlowCheck`, `SuiteReadCheck`, `PartialBatchCheck` |
| `Pin::authorize_with_aliases` and `Pending::resume`, when they answer INVALID_ARGUMENT, NOT_FOUND, ALREADY_EXISTS or ABORTED | §4.3 | `Released.finding_examined`: a finding about the request or its resources is given only after each permission the method declares for that request was granted. See [what the theorems assume](#what-the-theorems-assume) | `ValidatedCall` | `ServerFlowCheck`, `RefusalsCheck` |
| `Catalog::interpret`: which methods get guards | §4.5 | `SchemaRules.catalog_watched`: a method with declared permissions, whether `standard` or explicit, local or imported, that is a standard Create or Update of a resource of its own package has that resource's writer, or no path it can write has a guard | `WritersMatched` | `WellKnownCheck` |
| `Server::authorize`: a guarded write | §4.5 | `GuardsEnforced.guarded_write`: every writable field a request writes has its guard checked on each target, and on the parent of an upsert; a guard the caller does not hold refuses the call, or its own request in a partial batch. `SchemaRules.catalog_watched` says which methods have a writer | `GuardsEnforced` | `WellKnownCheck` |
| `Pin::check`, `PointRead::finish` | §3.2, §3.3 | `FromDescriptors.point_exact`, `PointFinish.exact_answer` | `FromDescriptors`, `PointFinish` | `PolicyPartsCheck` |
| `Server::authorize`, and a server over any sequence of calls | §3.2, §4.3 | `Authorization.service_exact` | `Authorization` | `WalkthroughCheck` |
| expanded grants against the rule they stand for | Proposition 3.1 | `Resolver.expanded_decision` | `Resolver` | `PolicyPartsCheck`, `SessionCheck` |
| `query_permission_contexts` | §3.6, §3.7 | `ProjectionServer.query_permission_contexts_exact` | `ProjectionServer` | `ProjectionCheck`, `RefusalsCheck` |
| `query_permission_contexts`, before and after a private grant changes | §3.6 | `PrivateChange.stored_unseen`: take two servers that differ only in stored grants, and a caller who supplies none. At every anchor strictly above the privacy boundary of each permission the differing grants carry, both give the same claims in the same order, the same holes, keys and requested anchors, and the same word on omitted descendants; and one refuses only when the other gives the same refusal. `PrivateChange.private_unseen` says it of the answers to a caller who also supplies grants, when neither answer notifies the operator. `PrivateUnseen.budget_disclosable` says that a budget counts no private rule | `PrivateChange`, `PrivateUnseen` | `ProjectionCheck` |
| `Pin::query_with_proofs`, `QueryOutput::shared_proofs` | §3.8 | `ProjectionCache.shared_exact`: whatever proofs of earlier replies a query is handed, it is refused exactly when a fresh projection is and with the same refusal, or its answer says at each anchor what a fresh projection says, until the earliest deadline of the snapshot and of each proof it uses. `ProjectionCache.lent_speaks` says that each proof a reply lends holds for every later query that rests on the same inputs. See [what the theorems assume](#what-the-theorems-assume) | `ProjectionCache`, `ContextReuse`, `ProofBasis` | `ReuseCheck` |
| `Pin::cache_keys`, `SharedProof::key` | §3.8 | `ProjectionCache.cache_keys_exact`, `ProjectionCache.keys_apart`: two lent proofs share a key only when they rest on the same inputs and the same anchor. `ProofBasis.key_tells` shows that the key's text tells two sets of inputs apart, and two sessions if their digests differ. `SessionSpelling.session_tells` shows that what is digested tells two sessions apart | `ProjectionCache`, `ProofBasis`, `SessionSpelling` | `ReuseCheck` |
| `Evidence::Policy`: the outcome of a policy that the handler decides | §4.3 | `NamedPolicy.denial_exact`: the refusal names a permission only when it is a denial of that permission by this service. Any other status given as the reason is a server fault | `NamedPolicy` | `ServerFlowCheck`, `HandlerPolicyCheck` |
| `Query` and `Response` codecs | §4.1 | `ContextWire.response_decode_exact`, `ContextJson.response_json_exact`, `ContextJson.encodings_agree` | `ContextWireMessages`, `ContextJsonMessages`, `ContextJsonTrip` | `ContextWireCheck`, `ReplyCheck` |
| `Client` over any sequence of replies | §4.4 | `ClientDecoded.wire_history`, `ClientHistory.no_resurrection` | `ClientDecoded`, `ClientHistory` | `ClientHistoryCheck`, `RejectedReplyCheck` |
| `Advice::offer`, `offer_with_aliases` | §4.4 | `AdviceAgreed.offer_agrees`, `AdviceAgreed.hinted_agrees` | `AdviceAgreed` | `OfferCheck`, `RefusalsCheck` |
| `root_snapshot`, `discover`, `usable_methods_at`, `allowed_keys` | §4.4 | `AdviceSnapshot.root_snapshot`, `AdviceSnapshot.informed_listings` | `AdviceSnapshot` | `RootCheck`, `RejectedReplyCheck` |
| `descriptor_etag` | §3.7, §4.2 | `Etag.exact_tag`: the tag is the quoted SHA-256 digest of the catalog's canonical spelling. `Etag.same_tag`: catalogs that say the same have the same tag. See [what the theorems assume](#what-the-theorems-assume) | `Install`, `CanonicalExact`, `Canonical`, `Sha256` | `SuiteEtagCheck` |
| `capability_diff`, `expand_role` | §3.7 | `Evolution.release_exact`, `Evolution.expand_exact` | `Evolution` | `EvolutionCheck`, `ListWidgets` |
| `Source`, `Revision`, `SnapshotToken` | §3.8 | `FreshnessComplete.source_fence`, `FreshnessLaws.non_repeating_exact` | `Fencing`, `FreshnessLaws` | `EvolutionCheck`, `RefusalsCheck` |
| `Name`, `Pattern`, `Region` | §3.1, §3.4 | `NameParse.exact_result`, `Hierarchy.pattern_reaches_iff_realizes`, `Region.covers_true_iff` | `NameParse`, `Pattern`, `Region` | `NameBoundaryCheck`, `PublicValuesCheck` |
| a service and its clients, over any sequence of events | §1.1, §1.4, §3.8, §4.4 | `Lifetime.deployment_exact`, `Lifetime.asked_heard` | `Lifetime`, `AdviceInformed` | `WalkthroughCheck` |
| accessors, builders and status constructors, one theorem for each type, such as | | `PublicViews.method`, `PublicViews.grant_builders`, `Construction.caller`, `Construction.permit`, `Handler.status_views`, `Handler.observable` | `PublicViews`, `Construction`, `Status` | `PublicSurfaceCheck`, `PolicyPartsCheck` |

`WalkthroughCheck.lean` follows §4.6 on both sides: a root query, an offered
update, a revocation, the refusal and the refresh. [Suite.md](Suite.md)
says what the closed checks compute and cost, and how large an input finishes on
each kernel.

`Check.lean` walks the dependencies of every imported declaration. It accepts
only `propext`, `Classical.choice` and `Quot.sound`, and rejects opaque or
unsafe data in anything that is computed. Each closed check does the same for
its own roots. `gmake proof proof.audit` does not run the closed checks:
`gmake proof.checks` does, and `gmake release` runs both.

Results belong to one translation. Any change to `src/`, the Cargo inputs or
the pinned tools, comments included, means a fresh `gmake extract` and a rerun
of all three targets.

### What the theorems assume

- Values fit in a 64-bit address space, and a value the caller holds satisfies
  what its safe constructor guarantees. The premises `PolicyInput`, `Resident`,
  `Supplied` and `Fits` say so for a policy, a catalog, a sequence of events and
  a call.
- Names returned by the host's alias lookup are canonical.
- `Enforcement.checked_immediate` and `checked_pin` take the meaning of the
  request body as a premise, `BindingLaw`. `Binder.call_binding` proves that
  premise for every body in either encoding. `authorize_exact` and
  `service_exact` include it.
- `offer_agrees` and `hinted_agrees` need `Faithful`: the client's descriptors
  are genuine, each reply is the server's own or cannot be decoded, and no
  ticket is used twice. `hinted_agrees` also needs the hints to agree with the
  aliases the server uses.
- `offer_agrees` and `hinted_agrees` compare the client with a server that still
  has the policy the replies came from. A stale client may offer a call that the
  server then refuses.
- `deployment_exact` takes the client's knowledge from the run instead of
  assuming it; [its premises](#what-deployment_exact-assumes) are listed below. It
  states both directions. Every verdict a client
  gives is what the service answers. Every call the rules allow is offered,
  once the client's last answer about each place in it is live, comes from one
  snapshot and states the key there; `asked_heard` shows that asking for the
  anchor is enough. An answer does not state a key when a private rule may sit
  under the anchor, when the key has more rule scopes there than the store
  lists, or when the profile is Grant-Shaped and no rule scope over the place
  is allowed throughout. A client also defers a wildcard whose rows only the server can
  filter.
- `release_proven` and `life_proven` let one thing through without its permission: an idempotent
  delete whose resource is not there, as a call of its own or as a request of a
  BatchDelete. The caller may learn that it is missing, and
  nothing is changed. A name that led where the caller may not see counts as not there,
  unless its permission was granted. In a partial batch they speak of the requests not reported as
  failed. Permissions declared for each request are stated for a batch field that
  is not empty; a batch without a request is never released. When the handler or the
  deployment decides a method's permissions, they say only that the host answered yes.
- `unseen_call` is about a call on one resource. It takes the first requirement that keeps from the caller that the
  addressed name is missing, and assumes that none before it is on a parent derived from the name. It allows a
  different reply only where the host gave an answer that the question does not allow, such as a row of another name.
- `hidden_call` makes the same assumptions, of the call through the unknown name. `swapped_unseen` takes two lists that
  differ in this: the first has `Alias::Missing` where the second has a target with `Visibility::Hidden`. It also takes
  each alias to be spelled as the caller wrote it, not under the target of another alias.
- `unseen_row`, `refused_row`, `unmatched_row` and `crowded_row` each compare two pieces of evidence at one step. They
  also hold for the requests of a batch, about which there is no law over two whole calls.
  `tests/supplemental/disclosure.rs` checks those answers for every order of three requirements, each held in one of
  five ways, over each kind of lookup.
- `finding_examined` speaks of the operation's own permissions in a partial batch, and of each request that is not
  reported as failed. Each permission was granted, or what it is about is not there and the caller may learn that. A name
  that led where the caller may not see counts as not there. That a call through such a name reads the same as one
  through an unknown name is proved by `hidden_call` where the caller may not learn that the name is unknown. Where the
  caller may learn it, and for batches, it is tested (`tests/supplemental/hidden.rs`), not proved.
- `stored_unseen` is about a caller who supplies neither grants nor scoped ceilings. A scoped ceiling must not lie
  below a private permit (§3.3), so a session that brings one there is refused, and learns that the permit is there.
- No theorem covers these operations yet: `Pin::resolve_batch`, `Pin::check_served_read`,
  `Pin::may_report_missing`, `Pin::named_call`, `Catalog::manifest`, `Catalog::diagnose`, and the endings of a
  `Delivery` other than a reply. `HandlerPolicyCheck`, `SessionCheck`, `ManifestCheck` and `ClientHistoryCheck`
  reduce closed calls of all but `diagnose`, and the tests and the fuzzing cover each. The laws of
  `Pin::authorize_with_aliases` hold for a call that is given its aliases at the start.
- `private_unseen` needs answers without an operator notice because of one case. A
  private forbid can take a name from a caller. A grant the caller supplies at that
  name is then hidden, and if no boundary covers it, its permission is withheld above
  it, which can be seen. The library raises `AlertKind::PrivateRule` for such a grant.
- `catalog_watched` is about the resources of the package that declares the RPC. An RPC that
  writes a resource of another package is a custom method (§4.2). It gets no writer, and §4.5
  makes its author list the guard's operation among its requirements.
- `same_tag` compares what `Canonical.Same` lists: the service, the resources, the
  methods and the types that a request can hold. A descriptor change that leaves
  all of these alone leaves the tag alone. Catalogs that differ in one of them have
  different tags unless their spellings collide under SHA-256. That nobody can find
  such a collision is an assumption, not a theorem.
- An accepted or refused JSON body is characterized exactly; which refusal label
  the decoder reports is not. Enforcement answers every such refusal alike.
- The contents of a `google.protobuf.Any` are not read, in either encoding, so a body
  can be accepted whose `Any` does not hold what its type says. No guard can name a
  field in there, and the guard on the `Any` itself applies either way.

### What `deployment_exact` assumes

The host's part:

- `Vouched`: a snapshot token shown to one subject context names one publication
  and one caller.
- `Borrowed`: a proof that a query is handed came from a reply of a server that shares the
  cache, and those servers have one history (`OneHistory`): where two of them report the same
  descriptor tag and the same publication, they hold the same policy, declarations and boundaries.
  Two of their callers whose sessions add different ceilings or grants to the policy do not have
  the same SHA-256 digest of them (`Unmistaken`), since a cache key holds only that digest.
  A snapshot's revision is one that `Revision::new` accepts.
- `Hears`: a client is given the service's own descriptors, and only bytes the
  service wrote or bytes that do not decode. No ticket is answered twice.
- `Question`: the aliases the host verified are valid for the catalog, and the
  client's hints do not contradict them.

What safe Rust values already satisfy: names are canonical, text is UTF-8 and
times are in range (`PolicyInput`, `CallerData`, `Asks`, `Targets`).

What memory already limits: the catalog (`Resident`), a caller's rules
(`CoResident`), a request's checks (`PlanResident`, `Question`) and the claims a
client holds (`InMemory`) have addresses. The entries of an answer, one for each
key, rule and anchor, can be counted in 64 bits (`Presentable`). The parts of a cache
key are live together, so their text has an address too. A route template
is shorter than 4 GiB, and a client meets at most 2^38 events.

The table of key sets in an answer is numbered in a 32-bit field. The theorems do
not ask the host to keep it small: `Table` gives the numbers at every size, and
`written_sets` shows that an answer that fits a message is far too short for them
to repeat. Only the laws of shared proofs need fewer than 2^31 sets in the answer that a
proof comes from. A longer table alone would take 64 GB of memory.

## Trust, assumptions and host duties

Kernel-checked facts are the Lean theorems and `rfl` reductions in
`AuthzProof` and the check files, over the exact `Generated.lean` produced by
the pinned translator. They are facts about that translation, not about a
compiler binary, deployed native binary or host. Separately:

**Translation/compiler/target assumptions (pins and risk):**

- Rust `nightly-2026-11-25`, rustc `739adecd444342128b4ef32cbbd8352856cb1651`,
  Miri sysroot freshly built per extraction, `aarch64-apple-darwin`, 8-byte
  pointers, little-endian, dev profile with overflow and UB checks, panic
  `Unwind`. Risk: the nightly toolchain and Miri sysroot can change codegen/MIR;
  extraction rejects mismatched commits, target flags and fresh sysroot use.
  Release-mode optimization is a separate unproved configuration.
- Charon `a844f686` over upstream `a6031c2cc`. Its one change to the translator, `e9543fedb`, promotes
  borrowed constant arrays (patch `toolchain/patches/charon-e9543fedb-borrowed-arrays.patch`).
  Risk: local delta not in a public upstream release; verified by exact patch
  bytes and binary build comparison; rerun extraction after any rebase.
- Aeneas `643488ff` adds bounded strings, collection sharing, a reverse view
  for stack pops, lazily built slice parts in compiled code and the bitwise, `Clone` and `PartialEq`
  operations of bounded integers to upstream `ab0f2177`. `Vec.pop_eq` and `Slice.rest_val` prove
  the shared forms equal to the plain list definitions. Risk: the local changes
  are in no public release. A change there needs a rebuilt binary and library,
  a clean extraction and every proof that imports it.
- Lean `v4.36.0`, mathlib manifest `fc4f59...`, OCaml 5.3.0/opam export
  `proof/ocaml.export`; pinned in lockfiles. Risk: Lean kernel version and
  mathlib dependency drift; rebuilt with no cache.
- Translation assumptions include Charon/Aeneas lowering of `?`, checked
  arithmetic, loops with explicit bounded fuel, static arrays, elided drops,
  and erasure of the blanket `IntoIterator::into_iter` identity conversion.
  The bounded backend models Rust overflow/panic as `.fail`; the extracted
  subset is safe Rust with `#![forbid(unsafe_code)]`, zero runtime dependencies,
  and only compiler-generated drop glue.

**Primitive/model assumptions:** `Slice`/`Vec` are live-element lists with a
`usize` length bound, not addresses/capacity; allocation failure, OOM, abort,
unwinding, deallocation and old-element drops are not modelled. Capacity
arithmetic and layouts are checked separately (`PRIMITIVES.md`), and runtime
resource success remains an assumption. `Str` carries bytes without a Lean
UTF-8 invariant; `Formatter` records host replies/calls; scalar panic vs
`.fail` correspondence is stated in `PRIMITIVES.md`.

**Host duties (outside the kernel):** authentication of the caller and
subject context; trusted descriptor delivery and service selection; coherent
policy and row observations at the claimed revision; an authoritative time
source for `now`/expiry comparisons; revision fencing and snapshot authority;
a handler that reads the request as protobuf specifies; and actual
transaction/effect enforcement and audit logging. The library's client offers
confer no authority, and `PROCEED` never discharges pending obligations without
the host's row facts and effects.

**Tested Rust behavior:** the library, integration, supplemental and
documentation tests (`cargo test --locked --offline`) and the outside-consumer
run. Tests and examples do not establish laws; kernel checks do not establish
native compilation or host behavior.
