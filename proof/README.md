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

The staged Aeneas gitlink is `2e0d312a` over `bd4f5e26`, `a0bd042e` and upstream
`ab0f2177`. Its three patches in order are
`toolchain/patches/aeneas-a0bd042e-lean-bounded.patch`,
`toolchain/patches/aeneas-reduction-scale.patch` and
`toolchain/patches/aeneas-stack-reduction.patch`. The Charon translator pin
is `e9543fedb` over `a6031c2cc`, with delta
`toolchain/patches/charon-e9543fedb-borrowed-arrays.patch`.
`proof/extract.sh` compares each of those patches byte-for-byte with `git format-patch -1`.
The bounded collection, string and trait changes are an additional source
overlay, not part of `2e0d312a`. Apply it **once**, before building, in a
fresh checkout:

```sh
patch -d toolchain/aeneas -p1 < toolchain/patches/aeneas-bounded-collections.patch
```

Extraction compares the complete working-tree delta with the overlay,
including its new files, without requiring that any changes be staged.
`toolchain/aeneas/charon-pin` and its `flake.lock` pin the
same Charon commit. The Charon submodule may sit ahead of that pin only by
changes to Charon's own tests, which the script also checks. Rebuild both tools from these sources before extracting;
the version check in `extract.sh` rejects mismatched binaries.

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
set -eu
cargo fetch --locked
unset MIRI_SYSROOT
cargo miri setup --print-sysroot
proof/extract.sh
(
  cd proof
  export CI=1 MATHLIB_NO_CACHE_ON_UPDATE=1
  lake -R --no-cache --rehash --wfail build Generated AuthzProof
  lake --no-cache env lean Check.lean
  lake --no-cache env lean -s 262144 DescriptorCheck.lean
  lake --no-cache env lean -s 262144 GetWidget.lean
  lake --no-cache env lean -s 262144 ListWidgets.lean
  for f in ArchetypeCoreCheck ArchetypeCustomCheck ArchetypeBatchCheck \
           ArchetypeOpsCheck WalkthroughCheck ServerFlowCheck; do
    lake --no-cache env lean -s 262144 "$f.lean"
  done
)
```

The first Miri setup fetches dependencies. `extract.sh` builds a fresh
sysroot offline in `proof/.lake/translation/` and refuses to reuse it.
It compares the installed tools with the compiler and driver build outputs
and prints their digests, the sysroot build fingerprint and the Rust command.
Use a clean Cargo home and check the verbose flags against the ordinary
library build. The script checks the LLBC header and screens for external
stubs; checking the Lean dependency closure is a separate proof obligation.
`authz.llbc` and `Generated.lean` are build outputs. Recreate them after
changes rather than editing them. The script selects the host target and
default Cargo build profile; other configurations need their own extraction.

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

`AuthzProof` contains the general laws. `Check.lean` checks dependencies
of imported declarations, including their statements. The descriptor
checks use a larger stack for the actual byte lists. `DescriptorCheck.lean`
compares the whole wire result with five independently delimited files.
`GetWidget.lean` checks the demand and completion in the outside consumer's
example. `ListWidgets.lean` compares the two releases and checks the
new permission and List effect. `ServerFlowCheck.lean` adds closed `rfl`
reductions of generated `Server.authorize`, `Server.authorize_with_aliases`
and `Read.finish` for direct custom streaming, read demand, batch/partial
batch, alias validation, handler-policy refusal and finish outcome/effect/
refusal/disclosure/extra-key cases. `AuthzProof.ServerFlow` states branch
equations for `authorize_with_aliases`/`authorize_without_pending` (and its
custom, list and wildcard helpers) plus batch loop laws; most branches take
helper results as hypotheses, so they are conditional step laws rather than a
totality/panic-freedom theorem for `Server::authorize`. `ServerHelpers` proves
exact equations for `contains`, `is_batch`, `is_partial`, `failed_extra`,
outcome/status constructors, denied-diagnostic/with-permission joins,
`finish_allow`, `finish_absent_allow`, `method_key`, `batch_primary_key`,
the `custom_read_kind`/`read_kind_for_maybe_custom` dispatch branches,
unconditional `policy.Ceiling.permits` totality, first-event
`first_bound_credential_denial`/`first_static_denial` laws conditional on
their per-check permit/preview and `check_denial` results, exact
`pending_index` none/first-index laws conditional on per-check preview
results, and exact `pattern_same`/`same_target`,
`all_pending_share_target` and `extra_pending_keys` laws (the last two
conditional on per-check preview results; the extra-key law
characterizes the exact filtered key list). `Alias.valid_for_catalog_iff`
proves exact acceptance for the shared alias validator. `CheckPreview`
proves totality and exact semantics for `scopes_touch`, `private_touches`,
`search_filter_check`, `campaign_forbid_covers`, `universal`, `check_preview`,
`method_check_preview` and `universal_parent_ok` (including exact preview
classification against `Refused`/`Established` and the wildcard
forbid/permit rule predicates). `ServerScans` proves exact laws for
`in_domain`, `wildcard_get`, `rule_selects_any`, `has_delete_requirement`,
`has_write_requirement`, `item_target`, `item_effect`, `item_supplied`,
`item_unbound`, `item_credential_denied`, `item_has_refusal`,
`item_has_pending`, `item_allowed_static`, `batch_scan_static` and
`batch_all_authorized` (with preview/scan hypotheses discharged through the
exact preview and total credential laws). `Diagnostic` proves totality and
the output-size bound for `Text::diagnostic` and `pattern_diagnostic`;
`Denial` proves total denial/diagnostic status field construction, batch
denial for empty/canonical/wildcard parents, `canonicalParent` and
`check_denial_total` with `CheckDenialResourceSpec`; `Rpc` proves
`rpc_short_total` and exact `contains_rpc_exact`. These theorems state their
explicit word-capacity room premises. `ReadFinish` states the exact
member/absent-like finish laws and `finish_total` under the `ReadRoom`
capacity premise for `with_permission` joins; a theorem connecting every
server-produced `Read` to `ReadRoom` is still missing. `FlowSupport` states
query dispatch, client availability/dispatch/target checks, first-failure
key-set validation and empty query/context validation laws; full acceptance
iff laws for the response validators, `Catalog::interpret`/`etag`, projection,
Gateway and record schema remain open. The closed checks use `rfl`; they do
not replace universal laws.

## Recorded extraction and build evidence

These results are for an earlier source tree, extracted with the earlier pins
`Aeneas 2cf291f3` and `Charon bfaa28653` (local delta patches verified byte for
byte by `proof/extract.sh`; both binaries rebuilt from those checkouts). They do
not cover later changes to `src/`:

- `Generated.lean` (translation output) sha256
  `675e6f3b8b490ce2514f01ac93e2dfc7e34b574b132310ad51a64e90a676e8a1`
- `authz.llbc` sha256
  `3755c4a5ba7984f1ce9bffcac3bd6e990e02101cac0518bcdf1a5cffd41c740f`
- `translation.json` sha256
  `7f01ca839a3413ec19b644e14b3dc83f34d1e1551e39b6e4af4854bb9eecb343`
- tool binaries: `charon` `441288dfa9e152340b9fe638a4a4954b64448895a8a335dd78a6dd361ad12c6`,
  `charon-driver` `4f4b30c3f6fa3e2b3dc5c5795723b940fcf5c669baa9658f7d5f19bb21b90ec5`,
  `aeneas` `82db8c3c312d1910b80314c4192a7a106a40deed9a3d4c3bfd48004142f4646e`
- `inputs.py` cross-check: 27 Rust files matched byte for byte; 8,431 direct
  external calls; 1,507 collection sites (737 storage rows); 1,268 functions;
  154 concrete types; 205 trait implementations; 103 drop bodies; 571
  promoted constants (73 initializer bodies); 4 erased aliases.
- `lake -R --no-cache --rehash --wfail build Generated AuthzProof` passes;
  `Check.lean` reports 13,380 declarations including 3,843 proof theorems,
  5,827 computational roots, 7,874 dependencies and 215 bounded model
  declarations, with only `propext`, `Classical.choice`, `Quot.sound`.
- Closed checks: `DescriptorCheck` (full descriptor decoder), `GetWidget`
  (full authorization/read trace), `ListWidgets` (capability diff + full
  authorization trace), `Archetype{Core,Custom,Batch,Ops}Check` (the §4.1
  twelve archetypes across four real lite descriptor sets), `ServerFlowCheck`
  (custom/read/batch/partial/valid-alias/handler-policy/finish entry-point
  reductions; malformed-alias fault reduction is in `Server.lean`, and the
  unregistered handler-policy state is an internal defensive reduction not
  reachable through `Server::register`), and `WalkthroughCheck` (the §4.6
  update/revocation/refresh walkthrough on `tests/fixtures/walkthrough.pb`,
  plus `query_permission_contexts` success/refusal reductions). Each
  completes with only the reviewed axioms.
- Primitive/upstream checks: `PRIMITIVES.md` records the 33 reachable external
  operations, 154 layouts / 83 storage element types, models, laws and
  assumptions. `Aeneas.Bounded.Simulation` and the upstream use-site proofs
  (`Bounded`, `BoundedSlices`, `LoopPrefix`, `LoopExits`, `BorrowedArrays`)
  were built from the pinned toolchain sources and passed.

`WalkthroughCheck` uses a minimal protoc-compiled descriptor set
(`tests/fixtures/walkthrough.pb`) with the same `suite.v1.WidgetService`
Get/List/Update `Widget` schema and §4.6 policy/requests. The historical attempt
at the larger `suite.pb` exceeded 11 GB RSS. See [the suite reduction
checks](Suite.md) for the separate experiment on the current translation.
The delivered universal laws cover
the conditional server-flow branch equations and helper subset above, the
read lifecycle with its `ReadRoom` premise, and the existing
policy/registration/store, freshness, wire/parser/name/pattern/privacy and
client state/availability laws; a full totality/panic-freedom proof for
`Server::authorize` (including exact laws for its remaining helper scans), a
reachable `ReadRoom` bound, and full universal models of
`Catalog::interpret`/`etag`, projection, Gateway, response-decoder and
record-schema internals remain proof obligations, not asserted results.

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
- Aeneas `2e0d312a` uses the reverse view for stack pops. `Vec.pop_eq` proves
  equality with the former forward-list result for every vector.
  Its parent `bd4f5e26` adds bounded collection sharing to `a0bd042e`.
  Both local changes require patch verification, a rebuilt binary and
  clean extraction. The sharing change also requires rebuilding the Lean
  backend and every proof that imports it.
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
