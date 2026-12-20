# Closed reductions on suite.pb

Run `proof/reduce-suite.sh` on macOS after the [toolchain build and clean
extraction](README.md). It needs GNU timeout (`gtimeout`). Each check reads
the 24,375 bytes from disk and runs in a fresh process. The expected values
never supply arguments to the calls under test.

* `SuiteCatalogCheck.lean` compares the entire interpreted catalog with
  constructor data in `Suite/Catalog.lean` and `Suite/Schema.lean`. The schema
  literals come from the protobuf descriptors, including raw option values.
  The expected resource, permissions, bindings, method order and write
  shapes follow the declarations in `tests/fixtures/suite.proto`.
* `SuiteEtagCheck.lean` compares the complete quoted byte sequence with
  literal v1 segments. It also checks the byte count, opening marker and
  offsets of the key and method sections. This freezes the current v1
  representation for this regression. The protocol treats the tag as opaque.
* `SuiteReadCheck.lean` constructs the server from the interpreted catalog
  and a team grant. It passes Alice's protobuf GetWidget through authorization,
  begins the returned step and supplies a matching read observation. Equality
  includes the entire pending state, disclosure fields and final effects.

Each theorem is checked by kernel conversion against `Eq.refl`.
`#reduce` independently displays the computation, with structure constructor
notation so the implicit reverse view does not obscure the live bytes.
`#print axioms` includes supporting proofs. The same dependency walk used by
`Check.lean` rejects unsafe, opaque and axiomatic data dependencies on both
sides of each check. The meta code embeds literals or inspects declarations.
It never evaluates a Rust call.

## Why the earlier run grew

A descriptor loop splits the same input at increasing offsets. Reducing
`List.drop n xs` recurses with both a smaller index and a shorter list.
The next offset starts a different chain. The bounded model now recurses
on the index alone and takes a tail on return. This exposes shared prefixes
to the kernel for both splitting and indexing. `suffix_eq_drop` proves the
identity for every list and offset.

The former push and extend operations traversed every old prefix for
length checks and appended at the end. Quoting a tag adds one or more
bytes per input byte. The model now maintains a reverse list whose equality
to the reverse of the live list is a constructor invariant. Push conses
onto this view. Extend prepends only the reversed new elements. Reading
the live list restores forward order. The view is unique, so `Slice.val_inj`
continues to hold. A bulk clone additionally requires a pointwise proof
that the element clone always returns that element. `copyElements_eq`
proves equality to the original forward traversal, including failures
and exhaustion. Loop bodies, fuel, size checks and Rust source are unchanged.

For a standalone 512-element producer and scan, run the following in
`proof/` after building the suite dependencies.

```sh
CI=1 lake --no-cache env bash -ec '
  cd ../toolchain/aeneas/backends/lean
  gtimeout -k 5 120 /usr/bin/time -l lean -s 262144 -M 4096 Aeneas/Bounded/Reduction.lean'
```

These are closed checks. The [primitive assumptions](PRIMITIVES.md) still
apply, including allocation, layout and compiler assumptions. The host
supplies authenticated identity, trusted descriptors, coherent policy and
row facts and revision fencing. The kernel checks the returned effects.
The host enforces them. No universal input-size or runtime bound follows
from these measurements.

## Measurement setup

The input SHA-256 is
`3063e6063a98fc049731069e1942e40def0f8bfd89fb46f6fda297c288ee7bbe`.
On aarch64-apple-darwin, rebuilding Aeneas at `bd4f5e26` and running
`gmake -f config.mk extract` with an empty translation destination matched
27 Rust source files. The new translation and the one from `a0bd042e`
both have SHA-256
`c40615a58cc3158399f8812221a30a43996354c603ed2a5f1fc8516bea495dd4`.
Extraction took 345.07 s at 6,053,036,032 bytes peak RSS, with a 21,500 MiB
process group guard and a 1,200 s timeout.

The initial profiles used `LEAN_NUM_THREADS=1` in the Lake environment
with `gtimeout -k 5 600 /usr/bin/time -l lean -s 262144 -M 7000 FILE.lean`.
The diagnostic goal only asked whether the returned variant was
`.ok (.Ok _)`. It was deliberately cheaper than the final equality.

| Original probe | Wall seconds | Peak RSS bytes | Outcome |
| --- | ---: | ---: | --- |
| Interpret via elaborator `rfl` | 62.24 | 8,806,105,088 | stopped |
| Decode via kernel | 22.43 | 7,340,163,072 | stopped |
| Interpret via kernel | 22.13 | 7,340,146,688 | stopped |

The explicit RSS monitor started during the first run, after it had
passed the threshold. The Lean memory option alone did not cap RSS.
The outer `Record.parse` probe finished in 18.54 s at 4,313,137,152
bytes with `-M 16000`. Sharing suffixes reduced this to 8.32 s and
2,780,348,416 bytes. Adding witnessed bulk copies brought it to 6.58 s
and 2,360,754,176 bytes, both with `-M 7000`. At that point the complete
read trace already passed but the four ETag projections alone still
reached 11,139,629,056 bytes RSS (17,080,806,616 bytes peak footprint)
before being stopped at 94.53 s with `-M 22000`. Adding the reverse view
and shared indexing completed that same projection probe in 41.75 s at
8,665,726,976 bytes with `-M 20000`. These intermediate probes exclude
normal-form printing.
