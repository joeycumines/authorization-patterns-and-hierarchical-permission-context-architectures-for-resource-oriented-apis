# General Authorization Implementation Patterns & Hierarchical Permission-Context Architectures for Resource-Oriented APIs

Specification: https://joeycumines.github.io/authorization-patterns-and-hierarchical-permission-context-architectures-for-resource-oriented-apis/

tl;dr: Putting two complementary insights together, with AIP/protobuf descriptors as the single source of truth:

1. What businesses need from "roles" frequently maps well to scoped grants selecting resource types and access classes, evaluated (and projected) as pure functions over declared API methods - e.g. these (oversimplified) hypotheticals:
    1. "team member of team A" able to read, create, update, and execute, but not delete or administrate resources, within team A
    2. "company admin of company C" able to administrate company C, but not company B or any other company

2. Advisory client-side checks with near-zero amortised network cost (zero RTTs on cache hit) may be achieved where policy is mostly uniform within coarse scopes, by resolving permission contexts at those low-cardinality per-Actor scopes rather than per leaf resource

Once the runtime and client logic are in place, in most cases all you need to do is mark standard AIP methods as `standard` (or declare an access class and operation for custom methods), and you're done. Services enforce the declarative bits automatically, handlers keep the state-dependent checks, and frontends can cheaply check what's available to call.

## Background

"Uncook authorization, or at least make it not completely terrible and / or broken" - sound familiar?
That, in the context of B2B SaaS, was the first problem I encountered (as a professional) for which I was unable to readily - with moderate time and substantial effort - produce a solution that left me confident it was *at least* sound and defensible.

It irked me, to be honest. *Why* does authz in particular always seem to devolve into poorly-maintained, seemingly ill-conceived series of switching cases, at best distributed across both the frontend *and* backend surfaces? *Why* is it so "obvious" that we'd likely only need company and team level permission scopes?
Surely not, I thought, and after no one was able to help me understand their (to me) nonsensical position, this, too, irked me.
Forced to conclude I was missing something, I settled on mapping the common (B2B) concepts of "company" and "team" to a simple, downwards-propagating, hierarchical permission model.
With my wealth of "wisdom and experience" I'm - now - confident this model is both sound and defensible, and, in many cases, optimal - with the right approach. The right approach is what this project aims to provide.

The primary contents of this repository - [index.html](index.html) - pair a brief taxonomy of general authorization patterns with a deliberately narrow implementation spec tailored for my preferred way to implement APIs - building resource-oriented APIs as per Google's [AIPs](https://google.aip.dev/general).
I conceptualized and refined this approach *multiple times* over the course of my career, yet never had sufficient cause to take it beyond my personal notes.
This has led to *many* "relearning" moments, hence, I figured it was time to formalize the approach. Seriously, I've reached the same conclusion from first principles multiple times.

## Disclaimer

With today's AI models, I've found reliable success in turning my intuition re: problems I previously struggled to solve without an extended period of, well, fixation, into solutions I feel comfortable with and have confidence in even without repeated iterations and trials in real production contexts. In this case, even without having actually rolled it out, yet.

Nevertheless, I caution any reader to heed the following: The AI went ham, above and beyond the core patterns, ideas, and understanding, which I personally provided, and your mileage may vary. If this approach kicks your dog, breaks your favorite mug, or otherwise causes you harm, please seek help from an... appropriately-qualified professional.

## Development verification

Adopters need only Rust; Lean is never a runtime dependency. The library in
`src/` is the executable specification. The repository's build and release
interface is GNU Make 4.x (`gmake` on macOS):

```sh
gmake help       # complete target catalog
gmake adopter    # build and run the outside-consumer example
gmake test       # locked, offline Rust tests
gmake check      # Rust, Buf/api-linter, Playwright spec checks and proof build
gmake release    # check plus closed kernel-reduction checks
```

Adopters can also use Cargo directly:

```sh
cargo test --locked --offline --lib
cargo run --manifest-path tests/adopter/Cargo.toml --offline
```

The outside-consumer example demonstrates the ListWidgets capability diff and
the §4.6 walkthrough: a root query, an update, a revocation and a refresh. The
supplemental end-to-end tests in `tests/supplemental/README.md`
(`cargo test --locked --offline --test supplemental`) exercise the public API
with a consolidated corpus, property tests and deterministic mutation testing;
they are not the source of truth. Pinned toolchain setup, fresh translation,
proof and reduction instructions live in `proof/README.md`; the browser
regression checks in `index.html` run through `gmake spec-check`.

### Limits

Larger inputs are refused. A request over a limit is answered like a malformed
one, with `PERMISSION_DENIED`, so a service that takes large batches should
state the batch limit in its own API.

| Input | Limit |
| --- | --- |
| Descriptor set | 16 MiB, 64 nested messages, 2,048 resource types |
| Request or context message, binary or ProtoJSON | 4 MiB |
| Requests in one batch | 1,000 |
| Entries in any other repeated field | 10,000 |
| ProtoJSON | 64 nested values, 4,096 members in an object |
| Paths in an update mask | 1,024 |
| Resource name | 65,536 bytes, 256 segments |
| Anchors in one context query | 1,024 |

### What is and is not verified

Lean checks laws about a mechanical translation of the library, produced by
pinned versions of rustc, Charon and Aeneas. Those laws cover all inputs, from
raw descriptor and request bytes to decisions, contexts and client advice,
within limits the theorems state, such as 64-bit sizes and values that fit in
memory. Separate checks have the kernel compute whole calls on concrete inputs.

The following are trusted, not proved: rustc, Charon and Aeneas themselves, the
models of `core` and `alloc`, the compiled machine code, and enough memory and
stack. The host answers for authentication, trustworthy descriptors, correct
rows and alias lookups at one revision, clocks, and running each write in the
transaction that was authorized.
