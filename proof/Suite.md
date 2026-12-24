# Closed reductions on suite.pb

Run `gmake proof.checks` on macOS after the [toolchain build and clean
extraction](README.md). They run on the released Lean kernel unless `KERNEL`
names [another](README.md#kernels). Each suite check reads the fixture from
disk and runs in a fresh process. The expected values never supply arguments to the calls under
test.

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

Three checks cover JSON, with expected values taken from RFC 8259, the ProtoJSON
specification and §4.1:

* `JsonCheck.lean` reads whole documents, every escape, malformed text and
  nesting on both sides of 64. It then reads each scalar form at the bounds of its
  type: integers, floating-point numbers, times, durations, base64 and field masks.
* `WellKnownCheck.lean` binds requests. It covers the well-known types, the
  guards on the containers among them, and objects that repeat a field or name
  one their message does not have.
* `ReplyCheck.lean` reads and writes one Scoped Claims reply that uses every
  field. `buf convert` wrote the expected protobuf bytes from the JSON and
  `proto/authz/v1`. It then separates what refuses a reply from what drops
  one context.

`gmake proof.sizes` reduces one input of a chosen size, and asks for a refusal
when the size is over a limit. See [larger inputs](#larger-inputs).

Each theorem is checked by kernel conversion against `Eq.refl`.
`#reduce` independently displays the computation, with structure constructor
notation so the implicit reverse view does not obscure the live bytes.
`#print axioms` includes supporting proofs. The same dependency walk used by
`Check.lean` rejects unsafe, opaque and axiomatic data dependencies on both
sides of each check. The meta code embeds literals or inspects declarations.
It never evaluates a Rust call.

## Nested stack regression

`GroupStackCheck.lean` separately exercises the generated wire decoder under
`-M 4096`. The 512 opening tags and 512 closing tags require linear stack
work in Rust. Previously each pop traversed the forward list to find its
last element and rebuilt the prefix. Draining a stack of depth d exposed
prefixes of lengths d through 1, for a total of d(d+1)/2 positions.

Aeneas `2e0d312a` takes the head and tail of the reverse view. Each pop
constructs the next reverse view directly from that tail. `Vec.pop_eq`
proves the observation and remaining vector agree with the previous
definition for every vector. `Capacity.vec_pop` preserves the capacity
argument. The regression checks all 1,024 fields in order and a refusal
when only the last field number changes. This addresses the stack path.
It leaves open the cost of forcing forward views of successive versions
and the cost of kernel conversion across the full program.

## Why the earlier run grew

A descriptor loop splits the same input at increasing offsets. Reducing
`List.drop n xs` recurses with both a smaller index and a shorter list, and the
next offset starts a different chain. A slice now carries a skew index of its
elements, so a read takes a logarithmic walk and `split_at` drops elements from
the index a branch at a time. `Slice.rest_val` proves that the right half is
`List.drop` for every slice and offset.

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

## Cost

One run of `gmake proof.checks` on aarch64-apple-darwin, up to four checks at a
time beside other work, so the wall times are high. They include elaboration,
the kernel equality, the axiom and computation audits and printing the full
normal forms. Memory is the maximum resident set reported by `time -l`. Read
them as an order of magnitude; the logs of your own run are in
`proof/.lake/checks/logs/`.

| Check | Wall seconds | Peak GB |
| --- | ---: | ---: |
| `NameBoundaryCheck` | 367 | 12.3 |
| `ArchetypeOpsCheck` | 181 | 5.8 |
| `SuiteEtagCheck` | 175 | 7.1 |
| `PartialBatchCheck` | 171 | 6.2 |
| `SuiteCatalogCheck` | 156 | 5.5 |
| `ServerFlowCheck` | 147 | 7.1 |
| `WellKnownCheck` | 141 | 4.9 |
| `ProjectionCheck` | 135 | 4.4 |
| `WalkthroughCheck` | 131 | 8.9 |
| `DescriptorCheck` | 107 | 4.0 |
| `ClientDescriptorsCheck` | 99 | 5.9 |
| `ListWidgets` | 82 | 6.0 |
| `OfferCheck` | 81 | 4.2 |
| `ReuseCheck` | 74 | 6.3 |
| `SuiteReadCheck` | 71 | 7.5 |
| `PublicSurfaceCheck` | 61 | 4.0 |
| `PolicyPartsCheck` | 54 | 3.2 |
| `ArchetypeCoreCheck` | 45 | 3.9 |
| `ArchetypeCustomCheck` | 43 | 4.0 |
| `PublicValuesCheck` | 43 | 5.8 |
| `ArchetypeBatchCheck` | 40 | 4.0 |
| `RootCheck` | 38 | 3.7 |
| `ListWidgetsCheck` | 38 | 4.0 |
| `GatewayCheck` | 38 | 3.4 |
| `GetWidget` | 34 | 3.9 |
| `PublicationCheck` | 17 | 1.8 |
| `GroupStackCheck` | 10 | 1.7 |
| `ContextWireCheck` | 6 | 1.5 |
| `EvolutionCheck` | 3 | 1.4 |
| `ClientHistoryCheck` | 2 | 1.4 |
| `RejectedReplyCheck` | 2 | 1.4 |

`NameBoundaryCheck` is the largest because it parses names at the 65,536-byte
limit and at one byte more.

### Larger inputs

Every input is bounded, and the requirement is that the largest allowed one
finishes in the kernel with its complete result. How the time grows on the way
there is not a requirement. Except for names, the sizes below are well under
the limits, so they do not show that inputs at the limits finish; for protobuf
and JSON messages near 4 MiB that is not yet established.

These are single kernel reductions, timed one at a time on the same machine
with an earlier translation. Deploying the suite's server accounts for about
9 s of each row that authorizes a call. `gmake proof.sizes` reduces longer JSON
containers on the current one.

| Input | Sizes | Kernel seconds |
| --- | --- | --- |
| Name, one long segment | 1,000 to 8,000 bytes | 0.5 to 4.6 |
| Name, many segments | 10 to 100 segments | 0.04 to 0.46 |
| Protobuf record | 500 to 4,000 fields | 0.8 to 6.9 |
| JSON string | 1,000 to 8,000 bytes | 0.7 to 6.7 |
| JSON number | 1,000 to 4,000 digits | 0.3 to 1.5 |
| JSON array of numbers | 500, 1,000, 2,000 items | 2.3, 5.4, 14.9 |
| Client dispatch and invalidate | 40 to 320 rounds | 0.03 to 0.29 |
| Policy replacements, then an update | 0 to 64 | 9.0 to 9.8 |
| Bindings in the policy | 0 to 160 | 9.1 to 9.5 |
| Update with a long text field | 200 to 6,400 bytes | 8.6 to 10.2 |
| Batch get | 1, 20, 40, 80 items | 9.1, 10.9, 14.5, 25.4 |
