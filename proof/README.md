# Checking the Rust library

Using `authz` only requires Rust. The steps below are for working on the
translation and its proofs. Run them from the repository root in a fresh
checkout. Use GNU Make (`gmake` on macOS).

## Source dependencies

```sh
set -eu
git submodule update --init --recursive
git -C toolchain/charon merge-base --is-ancestor "$(tail -1 toolchain/aeneas/charon-pin)" HEAD
ln -s ../charon toolchain/aeneas/charon
```

The pinned Aeneas gitlink is `448b26f4` over `2e0d312a`, `bd4f5e26`,
`a0bd042e` and upstream `ab0f2177`. Its four patches in order are
`toolchain/patches/aeneas-a0bd042e-lean-bounded.patch`,
`toolchain/patches/aeneas-reduction-scale.patch`,
`toolchain/patches/aeneas-stack-reduction.patch` and
`toolchain/patches/aeneas-bounded-collections.patch`. The last records the
full indexed diff of `448b26f4` against `2e0d312a`, including bounded
strings, UTF-8 operations, membership and skew-list storage. The Charon
translator pin is `e9543fedb` over `a6031c2cc`, with delta
`toolchain/patches/charon-e9543fedb-borrowed-arrays.patch`.
`gmake toolchain.check` compares every patch byte-for-byte with its commit
diff and rejects any local source change or untracked file in either checkout.
The bounded backend is part of the pinned commits; do not apply the patch
again.

`toolchain/aeneas/charon-pin` and its `flake.lock` pin the
same Charon commit. The Charon submodule may sit ahead of that pin only by
changes to Charon's own tests, which `gmake toolchain.check` also checks.
Rebuild both tools from these sources before extracting; `gmake toolchain.check`
rejects mismatched binaries.

Aeneas builds against Charon's OCaml reader through `src/charon`. The
relative link is local to the checkout; create it once. `make setup-charon`
would manage a different checkout. Lake uses `toolchain/aeneas/backends/lean`
directly, so changes to the translator and its Lean library travel together.

Use the Rust components in `toolchain/charon/charon/rust-toolchain` and
the Lean version in `proof/lean-toolchain`. With rustup, elan, GMP,
pkg-config, jq, shasum, Python 3 and opam 2.6 installed, import the dependencies into
an isolated opam root. Keep `OPAMROOT` and `OPAMSWITCH` set for the build.

```sh
unset OPAMSWITCH
build=$(mktemp -d)
export OPAMROOT="$build/opam"
opam init --bare --no-setup --no-opamrc default \
  'git+https://github.com/ocaml/opam-repository.git#75ac149cb6ddb07d8995da720498435a3ec008f9'
opam switch import --switch=authz proof/ocaml.export
export OPAMSWITCH=authz

export RUSTUP_TOOLCHAIN=nightly-2026-11-25
rustup toolchain install "$RUSTUP_TOOLCHAIN" --profile minimal \
  --component rustc-dev,llvm-tools,rust-src,miri,rustfmt,clippy
unset CARGO_TARGET_DIR IN_CI CHARON_GIT_COMMIT AENEAS_VERSION CHARON_TOOLCHAIN_IS_IN_PATH
(
  cd toolchain/charon/charon
  cargo build --locked --release --bin charon --bin charon-driver
  mkdir -p ../bin
  cp target/release/charon target/release/charon-driver ../bin/
)
(cd toolchain/aeneas && opam exec -- gmake build)
(cd proof && CI=1 lake --no-cache check-build)
```

`check-build` checks only that a default target is configured. The opam export
pins the versions resolved for `charon.opam`, `name_matcher_parser.opam`,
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

## Reading the proofs

Each row starts from a public operation. The theorem says what the generated
definition of the same name returns for every input that meets its premises;
the check has the kernel compute whole results, refusals included. Theorem
names omit the leading `AuthzProof`. File names are in `AuthzProof/`.

| Public operation | Rule | Theorem | File | Closed check |
|---|---|---|---|---|
| `Catalog::interpret`, `interpret_with` | §4.2 | `SchemaRules.interpret_exact`, `SchemaRules.interpret_with_iff` | `InterpretReads` | `SuiteCatalogCheck`, `Archetype*Check`, `PartialBatchCheck` |
| `Server::new`, `register` | §4.2, §4.3 | `Publication.new_server`, `Deployment.register_exact` | `Publication`, `Install` | `PublicSurfaceCheck` |
| `Server::replace_policy`, `Store::replace` | §3.6 | `Publication.replace_policy`, `Publication.publish` | `Publication` | `PublicationCheck`, `PublicSurfaceCheck` |
| `Call::protobuf` bodies | §4.1 | `BinaryRules.decode_exact`, `BinaryRules.refuse_exact` | `BinaryExact` | `ServerFlowCheck` |
| `Call::proto_json` bodies | §4.1 | `ProtoJson.decode_accepts_iff`, `ProtoJson.decode_refuses_iff` | `ProtoJsonTaskExact` | `WellKnownCheck` |
| `Gateway::new`, `normalize` | §4.1, AIP-127 | `Transcoding.new_accepts`, `Transcoding.normalize_accepts`, `Transcoding.serve_exact` | `GatewayNew`, `GatewayNormalize`, `GatewayServe` | `GatewayCheck` |
| `Pin::authorize`, `authorize_with_aliases` | §4.3 | `Authorization.authorize_exact` | `Authorization` | `GetWidget`, `ListWidgetsCheck`, `ServerFlowCheck` |
| `Pending::resume`, `Step::require_ready` | §4.3 | `Enforcement.resume_pending`, `Enforcement.require_ready_after_history` | `Resume`, `ResumeHistory` | `ServerFlowCheck`, `SuiteReadCheck` |
| `Pin::check`, `PointRead::finish` | §3.2, §3.3 | `FromDescriptors.point_exact`, `PointFinish.exact_answer` | `FromDescriptors`, `PointFinish` | `PolicyPartsCheck` |
| `Server::authorize`, and a server over any sequence of calls | §3.2, §4.3 | `Authorization.service_exact` | `Authorization` | `WalkthroughCheck` |
| expanded grants against the rule they stand for | Proposition 3.1 | `Resolver.expanded_decision` | `Resolver` | `PolicyPartsCheck` |
| `query_permission_contexts` | §3.6, §3.7 | `ProjectionServer.query_permission_contexts_exact` | `ProjectionServer` | `ProjectionCheck` |
| `Pin::restamp`, `QueryOutput::shared_proof` | §3.8 | `ProjectionCache.restamp_exact`, `ProjectionCache.shared_proof_exact` | `ProjectionCache` | `ReuseCheck` |
| `Query` and `Response` codecs | §4.1 | `ContextWire.response_decode_exact`, `ContextJson.response_json_exact`, `ContextJson.encodings_agree` | `ContextWireMessages`, `ContextJsonMessages`, `ContextJsonTrip` | `ContextWireCheck` |
| `Client` over any sequence of replies | §4.4 | `ClientDecoded.wire_history`, `ClientHistory.no_resurrection` | `ClientDecoded`, `ClientHistory` | `ClientHistoryCheck`, `RejectedReplyCheck` |
| `Advice::offer`, `offer_with_aliases` | §4.4 | `AdviceAgreed.offer_agrees`, `AdviceAgreed.hinted_agrees` | `AdviceAgreed` | `OfferCheck` |
| `root_snapshot`, `discover`, `usable_methods_at`, `allowed_keys` | §4.4 | `AdviceSnapshot.root_snapshot`, `AdviceSnapshot.informed_listings` | `AdviceSnapshot` | `RootCheck`, `RejectedReplyCheck` |
| `descriptor_etag` | §3.7 | `CatalogEtagNested.descriptor_etag_iff` | `CatalogEtagNested` | `SuiteEtagCheck` |
| `capability_diff`, `expand_role` | §3.7 | `Evolution.release_exact`, `Evolution.expand_exact` | `Evolution` | `EvolutionCheck`, `ListWidgets` |
| `Source`, `Revision`, `SnapshotToken` | §3.8 | `FreshnessComplete.source_fence`, `FreshnessLaws.non_repeating_exact` | `Fencing`, `FreshnessLaws` | `EvolutionCheck` |
| `Name`, `Pattern`, `Region` | §3.1, §3.4 | `NameParse.exact_result`, `Hierarchy.pattern_reaches_iff_realizes`, `Region.covers_true_iff` | `NameParse`, `Pattern`, `Region` | `NameBoundaryCheck`, `PublicValuesCheck` |
| accessors, builders, status constructors | | `PublicViews`, `Construction`, `Handler` | `PublicViews`, `Construction`, `Status` | `PublicSurfaceCheck`, `PolicyPartsCheck` |

`WalkthroughCheck.lean` follows §4.6 on both sides: a root query, an offered
update, a revocation, the refusal and the refresh. [Suite.md](Suite.md)
describes how the closed checks stay affordable.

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
- `descriptor_etag_iff` covers what the interpreter reads. A descriptor change
  the interpreter ignores leaves the tag alone.
- An accepted or refused JSON body is characterized exactly; which refusal label
  the decoder reports is not. Enforcement answers every such refusal alike.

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
- Charon `e9543fedb` over upstream `a6031c2cc` (one local delta commit promoting
  borrowed constant arrays; patch `toolchain/patches/charon-e9543fedb-borrowed-arrays.patch`).
  Risk: local delta not in a public upstream release; verified by exact patch
  bytes and binary build comparison; rerun extraction after any rebase.
- Aeneas `448b26f4` adds bounded strings, collection sharing and a reverse view
  for stack pops to upstream `ab0f2177`. `Vec.pop_eq` and `suffix_eq_drop` prove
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
and actual transaction/effect enforcement and audit logging. The library's
client offers confer no authority, and `PROCEED` never discharges pending
obligations without the host's row facts and effects.

**Tested Rust behavior:** the library, integration, supplemental and
documentation tests (`cargo test --locked --offline`) and the outside-consumer
run. Tests and examples do not establish laws; kernel checks do not establish
native compilation or host behavior.
