# Checking the Rust library

Using `authz` only requires Rust. The steps below are for working on the
translation and its proofs. Run them from the repository root in a fresh
checkout. Use GNU Make (`gmake` on macOS).

## Source dependencies

```sh
set -eu
git submodule update --init --recursive
test "$(git -C toolchain/charon rev-parse HEAD)" = "$(tail -1 toolchain/aeneas/charon-pin)"
ln -s ../charon toolchain/aeneas/charon
```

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
new permission and List effect. These checks use `rfl`; they do not
establish universal laws.
