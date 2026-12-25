# Closed reductions

A closed check gives a generated entry point concrete arguments and has the
kernel compute its complete result, refusals included. `gmake proof.checks` runs
all of them on macOS after the [toolchain build and clean extraction](README.md),
each in a process of its own. They run on the released Lean kernel unless
`KERNEL` names [another](README.md#kernels).

Expected values are written from the contract, and never supply arguments to
the calls under test. Each check states an equality and proves it with
`Eq.refl`, so the kernel decides it by conversion. `#reduce` displays some of
the results as well. `#print axioms` includes the supporting proofs, and the
dependency walk of `Check.lean` rejects unsafe, opaque and axiomatic data on
both sides of a check. The meta code embeds fixtures and inspects declarations.
It never evaluates a Rust call.

[README.md](README.md#reading-the-proofs) names the checks of each public
operation. These need a word more:

* `SuiteCatalogCheck.lean` compares the whole interpreted catalog of
  `tests/fixtures/suite.pb` with constructor data in `Suite/Catalog.lean` and
  `Suite/Schema.lean`. The schema literals come from the protobuf descriptors,
  including raw option values. The resource, permissions, bindings, method order
  and write shapes follow the declarations in `suite.proto`.
* `SuiteEtagCheck.lean` compares the quoted tag with literal v1 segments, byte
  for byte. It freezes the v1 representation for this regression. The protocol
  treats the tag as opaque.
* `SuiteReadCheck.lean` builds the server from that catalog and a team grant,
  passes Alice's protobuf GetWidget through authorization and answers the row
  read. The equality covers the pending state, the disclosure fields and the
  effects.
* `JsonCheck.lean` reads whole JSON documents, every escape, malformed text and
  nesting on both sides of 64. It then reads each scalar form at the bounds of
  its type: integers, floating-point numbers, times, durations, base64 and field
  masks. The expected values come from RFC 8259 and the ProtoJSON specification.
* `WellKnownCheck.lean` binds ProtoJSON requests: the well-known types, the
  guards on the containers among them, and objects that repeat a field or name
  one their message does not have.
* `ReplyCheck.lean` reads and writes one Scoped Claims reply that uses every
  field. `buf convert` wrote the expected protobuf bytes from the JSON and
  `proto/authz/v1`. It then separates what refuses a reply from what drops one
  context.
* `GroupStackCheck.lean` decodes 512 nested groups, all 1,024 fields in order,
  and refuses the same bytes when only the last field number changes.

## What keeps a reduction small

The bounded library in `toolchain/aeneas` represents data so that the kernel
does not walk or rebuild a whole list for one Rust step. Each representation
comes with a proof that it is the plain list:

* A slice carries a skew index of its elements. A read walks the index in
  logarithmic time, and `split_at` drops elements from it a branch at a time.
  `Slice.rest_val` proves that the right half is `List.drop`, for every slice and
  offset.
* A vector also holds its elements in reverse, and a constructor invariant ties
  the two views. Push, pop and extend work at the head of the reverse.
  `Vec.pop_eq` and `Slice.val_inj` show that nothing else can be observed.
* A clone of plain data copies the list as a whole. `copyElements_eq` proves
  that equal to cloning element by element, failures included.

The generated definitions do not change for this. The library's own regression
is `Aeneas/Bounded/Reduction.lean`, which `gmake toolchain.test` builds.

These are closed checks: they say nothing about an input that was not run. The
universal theorems do. The [primitive assumptions](PRIMITIVES.md) apply to both,
including allocation, layout and compiler assumptions, and the host duties are
those of [README.md](README.md#what-the-theorems-assume).

## Cost

One run of `gmake proof.checks` on each kernel, one check at a time, on an M2 Pro
with 32 GB (aarch64-apple-darwin), at commit c429e3a. The times include
elaboration, the axiom and computation audits and printing normal forms. Memory is
the maximum resident set that `time -l` reports. Read both as an order of
magnitude. The logs of your own run are in `proof/.lake/checks/<kernel>/logs/`.

| Check | Released kernel, s | GB | `evaluator`, s | GB |
| --- | ---: | ---: | ---: | ---: |
| `RefusalsCheck` | 169 | 4.9 | 106 | 4.1 |
| `ProjectionCheck` | 138 | 5.2 | 82 | 3.6 |
| `NameBoundaryCheck` | 127 | 12.2 | 12 | 1.9 |
| `WalkthroughCheck` | 111 | 9.0 | 75 | 8.5 |
| `ServerFlowCheck` | 108 | 4.8 | 63 | 3.2 |
| `PolicyPartsCheck` | 99 | 5.2 | 39 | 4.4 |
| `SuiteEtagCheck` | 94 | 10.4 | 57 | 5.3 |
| `ReuseCheck` | 92 | 7.1 | 61 | 6.1 |
| `SuiteReadCheck` | 90 | 10.2 | 53 | 5.3 |
| `OfferCheck` | 89 | 5.8 | 51 | 3.6 |
| `ClientDescriptorsCheck` | 88 | 7.5 | 67 | 5.9 |
| `DescriptorCheck` | 84 | 8.6 | 84 | 8.6 |
| `WellKnownCheck` | 80 | 6.4 | 8 | 1.5 |
| `SuiteCatalogCheck` | 62 | 7.2 | 38 | 3.7 |
| `ArchetypeOpsCheck` | 59 | 8.0 | 38 | 6.1 |
| `PublicSurfaceCheck` | 58 | 6.5 | 40 | 5.8 |
| `ListWidgets` | 55 | 6.7 | 35 | 3.5 |
| `GatewayCheck` | 43 | 4.8 | 26 | 3.2 |
| `RootCheck` | 42 | 5.3 | 27 | 3.7 |
| `ArchetypeBatchCheck` | 35 | 5.3 | 21 | 4.1 |
| `GetWidget` | 34 | 4.9 | 21 | 2.7 |
| `ArchetypeCoreCheck` | 34 | 5.2 | 22 | 4.0 |
| `ListWidgetsCheck` | 34 | 5.0 | 20 | 2.8 |
| `ArchetypeCustomCheck` | 33 | 5.2 | 21 | 4.0 |
| `PublicValuesCheck` | 33 | 7.6 | 9 | 1.5 |
| `PartialBatchCheck` | 33 | 8.2 | 6 | 1.6 |
| `ReplyCheck` | 14 | 2.1 | 3 | 1.3 |
| `PublicationCheck` | 14 | 1.7 | 14 | 1.8 |
| `GroupStackCheck` | 8 | 1.7 | 5 | 1.5 |
| `ContextWireCheck` | 4 | 1.5 | 3 | 1.4 |
| `JsonCheck` | 3 | 1.5 | 2 | 1.3 |
| `EvolutionCheck` | 2 | 1.3 | 2 | 1.3 |
| `RejectedReplyCheck` | 1 | 1.3 | 1 | 1.3 |
| `ClientHistoryCheck` | 1 | 1.3 | 1 | 1.3 |

### Larger inputs

`gmake proof.sizes` reduces one input of a chosen size through an entry point
and prints what it took. `Sizes.lean` states each answer on both sides of the
limit, so a size over the limit has to be refused.

The released kernel substitutes and caches the terms it meets, so memory or time
runs out below most limits. The table gives the largest size that finished on it and
the smallest that did not, with 600 seconds and 14 GB for each. The additional kernel
[`evaluator`](README.md#kernels) finishes at the limits. Those results rest on a
modified kernel, and no claim about the released one depends on them. The limit
of a reply is what a client accepts; a query asks for at most 1,024 contexts.

| Workload | Input | Limit | Released kernel: finished | Released kernel: stopped | `evaluator` at the limit |
| --- | --- | ---: | --- | --- | --- |
| `text` | UTF-8 check, bytes | none | 65,536 in 11 s, 3.7 GB | 1,048,576 by time | 4,194,304 in 20 s, 2.3 GB |
| `record` | protobuf message of two-byte fields, fields | 2,097,152 | 8,000 in 35 s, 5.1 GB | 32,768 by memory | 298 s, 2.6 GB |
| `letters` | JSON text of one string, letters | 4,194,302 | 4,096 in 6 s, 2.3 GB | 65,536 by time | 244 s, 3.3 GB |
| `spaces` | JSON text, spaces before a value | 4,194,302 | 65,536 in 333 s, 12.2 GB | 262,144 by time | 199 s, 2.6 GB |
| `numbers` | JSON array, items | 10,000 | 10,000 in 106 s, 12.0 GB | | 7 s, 1.3 GB |
| `objects` | JSON array of objects, items | 10,000 | 2,000 in 79 s, 6.6 GB | 5,000 by memory | 15 s, 1.4 GB |
| `members` | JSON object, members | 4,096 | 512 in 13 s, 3.5 GB | 4,096 by memory | 11 s, 1.5 GB |
| `note` | read with a long protobuf field, bytes of it | 4,194,264 | 65,536 in 45 s, 9.7 GB | 262,144 by time | 67 s, 3.2 GB |
| `note_json` | the same read in ProtoJSON | 4,194,250 | 4,096 in 26 s, 5.8 GB | 65,536 by memory | 366 s, 2.8 GB |
| `summary` | update with a long protobuf field, bytes of it | 4,194,248 | 65,536 in 154 s, 12.1 GB | 262,144 by time | 150 s, 3.0 GB |
| `batch` | batch read, requests | 1,000 | 100 in 60 s, 13.3 GB | 200 by memory | 216 s, 1.3 GB |
| `contexts` | context query, anchors | 1,024 | 50 in 33 s, 7.6 GB | 100 by memory | 718 s, 1.7 GB |
| `messages` | descriptor set of 16,777,216 bytes, messages beside the suite's | 1,861,353 | 1,000 in 66 s, 13.6 GB | 10,000 by memory | 5,484 s, 9.5 GB |
| `reply` | protobuf context reply, contexts | 4,096 | 100 in 26 s, 6.9 GB | 400 by memory | 1,529 s, 1.7 GB |
| `reply_json` | the same reply in ProtoJSON | 4,096 | 100 in 50 s, 11.6 GB | 400 by memory | 1,024 in 99 s, 1.6 GB |
| `bindings` | bindings in the policy | none | 200 in 76 s, 14.0 GB | 400 by memory | 4,000 in 793 s, 1.5 GB; 10,000 stopped at 1,200 s |

On `evaluator`, each size one past a limit is refused in 6 to 104 seconds.
