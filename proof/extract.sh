#!/bin/sh
# Use the same Aeneas checkout for the translator and Lake's Lean backend.
set -eu
CDPATH='' cd -- "$(dirname "$0")/.."
die() { printf '%s\n' "$*" >&2; exit 1; }
[ "$#" -le 1 ] || die 'usage: proof/extract.sh [fresh-directory-name]'
# A second extraction can be compared with an active Lake build without
# mutating its sources. Only a fresh child of proof/.lake is accepted.
destination=${1-translation}
case "$destination" in
    ''|.*|*[!A-Za-z0-9_-]*) die 'Expected a directory name, not a path' ;;
esac

aeneas=toolchain/aeneas
charon=toolchain/charon
for repo in "$aeneas" "$charon"; do
    [ -f "$repo/.git" ] && [ "$(git -C "$repo" rev-parse HEAD)" = "$(git rev-parse ":$repo")" ] ||
        die "Initialize $repo at its staged gitlink"
done
pin=$(tail -n 1 "$aeneas/charon-pin")
[ "$pin" = "$(jq -er '.nodes.charon.locked.rev' "$aeneas/flake.lock")" ] || die 'Charon pin/lock mismatch'
charon_head=$(git -C "$charon" rev-parse HEAD)
# The gitlink may add commits to the pin, but only in Charon's own tests.
git -C "$charon" merge-base --is-ancestor "$pin" "$charon_head" &&
    git -C "$charon" diff --quiet "$pin" "$charon_head" -- . ':!charon/tests' ||
    die 'Charon pin/gitlink mismatch'
[ "$(git -C "$charon" rev-parse "$pin^")" = "a6031c2cc17e5e9612bcaa7257c715e2d3d49a61" ] ||
    die 'Charon local delta is not on the declared upstream base'
git -C "$charon" format-patch -1 --stdout "$pin" |
    cmp - "$charon/../patches/charon-e9543fedb-borrowed-arrays.patch" ||
    die 'Charon local delta differs from toolchain/patches'
[ "$(git -C "$aeneas" rev-parse HEAD^^)" = "a0bd042e31e1cbdf12cac376b204619612fd403a" ] ||
    die 'Unexpected Aeneas reduction patch base'
git -C "$aeneas" format-patch -1 --stdout HEAD^^ |
    cmp - "$aeneas/../patches/aeneas-a0bd042e-lean-bounded.patch" ||
    die 'Aeneas local delta differs from toolchain/patches'
git -C "$aeneas" format-patch -1 --stdout HEAD^ |
    cmp - "$aeneas/../patches/aeneas-reduction-scale.patch" ||
    die 'Aeneas reduction delta differs from toolchain/patches'
git -C "$aeneas" format-patch -1 --stdout HEAD |
    cmp - "$aeneas/../patches/aeneas-stack-reduction.patch" ||
    die 'Aeneas stack reduction delta differs from toolchain/patches'

# The bounded backend overlay is distributed separately from the gitlink.
# Reconstruct the complete delta, including files added by patch(1) that
# need not be in the index. Never change either checkout or its index.
overlay() (
    cd "$1"
    export LC_ALL=C
    { git diff --no-renames --name-only HEAD; git ls-files --others --exclude-standard; } |
        sort -u | while IFS= read -r file; do
            set -- --no-ext-diff --no-textconv --no-renames --full-index --binary --no-color \
                --src-prefix=a/ --dst-prefix=b/
            if git ls-files --error-unmatch -- "$file" >/dev/null 2>&1 ||
                    git cat-file -e "HEAD:$file" 2>/dev/null; then
                git diff "$@" HEAD -- "$file"
            else
                git diff "$@" --no-index -- /dev/null "$file" || test "$?" = 1
            fi
        done
)
overlay "$aeneas" | cmp - toolchain/patches/aeneas-bounded-collections.patch ||
    die 'The Aeneas sources differ from the pinned bounded backend overlay'
overlay "$charon" | cmp - /dev/null || die 'Unexpected local Charon source changes'
[ "$aeneas/src/charon" -ef "$charon" ] || die 'Link toolchain/aeneas/charon to ../charon'
for exe in charon charon-driver; do
    cmp "$charon/bin/$exe" "$charon/charon/target/release/$exe" || die "Rebuild $exe from source"
done
cmp "$aeneas/bin/aeneas" "$aeneas/src/_build/default/main.exe" || die 'Rebuild Aeneas from source'

export RUSTUP_TOOLCHAIN=nightly-2026-11-25 RUSTUP_AUTO_INSTALL=0 RUSTUP_NO_UPDATE_CHECK=1
export CARGO_NET_OFFLINE=true
if env | grep -Eq '^(RUSTFLAGS|RUSTC[^=]*|CARGO_(ENCODED_RUSTFLAGS|PROFILE_[^=]+|BUILD_[^=]+|TARGET_[^=]+_RUSTFLAGS)|CHARON_TOOLCHAIN_IS_IN_PATH|MIRI_SYSROOT)='; then
    die 'Remove compiler, profile and sysroot overrides before extracting'
fi
# build.rs embeds the actual checkout HEAD. The ancestry and tests-only
# difference check above is what relates that checkout to the translator pin.
[ "$("$charon/bin/charon" version)" = "0.1.343 ($charon_head)" ] || die 'Wrong Charon build'
[ "$("$charon/bin/charon" toolchain-version)" = "$RUSTUP_TOOLCHAIN" ] || die 'Wrong Rust toolchain'
[ "$("$aeneas/bin/aeneas" -version)" = "aeneas $(git -C "$aeneas" describe --always --dirty)" ] ||
    die 'Rebuild Aeneas from this checkout'
compiler=$(rustup run "$RUSTUP_TOOLCHAIN" rustc -vV)
printf '%s\n' "$compiler" | grep -qx 'commit-hash: 739adecd444342128b4ef32cbbd8352856cb1651' ||
    die 'Wrong rustc build'
target=$(printf '%s\n' "$compiler" | sed -n 's/^host: //p')
[ "$target" = aarch64-apple-darwin ] || die 'Review the target model before changing targets'
# Storage.lean derives a bound for every real (non-ZST) input interval
# from the system-wide address ceiling, not an assumed process RAM limit.
printf '%s\n' '#include <mach/vm_param.h>' \
    '_Static_assert(MACH_VM_MAX_ADDRESS_RAW == 0x00007FFFFE000000ULL, "Review user address limit");' |
    xcrun clang -arch arm64 -x c -fsyntax-only - || die 'Unexpected Darwin user address space'

out="$(pwd -P)/proof/.lake/$destination"
mkdir -p proof/.lake
mkdir "$out" || die 'Use a fresh proof build directory'
sysroot=$(MIRI_SYSROOT="$out/sysroot" rustup run "$RUSTUP_TOOLCHAIN" cargo miri setup --target "$target" --print-sysroot)
[ "$sysroot" -ef "$out/sysroot" ] && [ -d "$sysroot/lib/rustlib/$target/lib" ] ||
    die 'Expected a fresh Miri sysroot for the extraction target'
printf '%s\n' "$compiler" "profile: dev; target: $target; sysroot: $sysroot"
shasum -a 256 "$charon/bin/charon" "$charon/bin/charon-driver" "$aeneas/bin/aeneas" \
    "$sysroot/lib/rustlib/$target/.rustc-build-sysroot-hash"

export CARGO_ENCODED_RUSTFLAGS=''
CARGO_TARGET_DIR="$out/ordinary" cargo build --locked --offline --lib --profile dev \
    --target "$target" -v --message-format=json-render-diagnostics >"$out/cargo.jsonl"
metadata=$(jq -ser '[.[] | select(.reason == "compiler-artifact" and .target.name == "authz")
                     | .filenames[] | select(endswith(".rmeta"))] | unique
                   | if length == 1 then .[0] else error("Expected one authz rmeta") end' "$out/cargo.jsonl")
rustc --crate-type lib --edition 2024 --emit metadata --target "$target" \
    --extern "authz=$metadata" --out-dir "$out" proof/layouts.rs
export CARGO_TARGET_DIR="$out/target"
"$charon/bin/charon" cargo --sysroot "$sysroot" --preset aeneas --error-on-warnings \
    --no-dedup-serialized-ast \
    --dest-file "$out/authz.llbc" -- --locked --offline --lib --target "$target" --profile dev -v
jq -e --arg target "$target" '
    .has_errors == false and .charon_version == "0.1.343" and
    .translated.crate_name == "authz" and .translated.preset == "Aeneas" and
    [.translated.target_information[].key] == [$target] and
    (.translated.target_information[0].value |
        .target_pointer_size == 8 and .is_little_endian and .panic_strategy == "Unwind") and
    .translated.runtime_checks == {overflow_checks: true, ub_checks: true, contract_checks: false}
' "$out/authz.llbc" >/dev/null || die 'Incomplete or mismatched LLBC'

"$aeneas/bin/aeneas" -backend lean -lean-bounded -sequential -emit-json -print-error-emitters -warnings-as-errors \
    -dest "$out" "$out/authz.llbc"
# Aeneas can report unknown external definitions without a failing exit code.
test -s "$out/Authz.lean" || die 'No translation'
awk '/^[[:space:]]*(axiom|opaque|sorry|noncomputable section|partial_fixpoint)([[:space:]]|$)/ {print; bad=1}
     END {exit bad}' "$out/Authz.lean" || die 'Unresolved definitions in translation'
python3 proof/inputs.py "$out"
mv "$out/Authz.lean" "$out/Generated.lean"
