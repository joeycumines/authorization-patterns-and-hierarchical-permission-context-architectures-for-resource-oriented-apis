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

## Building and checking the specification

Use GNU Make 4.3 or newer (`gmake` on macOS). The default target uses Python 3 to extract the three protobuf contracts from `index.html` into `build/proto/`. To run the model checks alone, use `make checks` with Node.js.

The full suite also needs Node.js 18 or newer, npm, Google Chrome, `protoc`, Google's `api-linter`, and Lean 4 (`lake`). Set `GOOGLEAPIS_DIR` to a googleapis checkout containing `google/api/annotations.proto` if that module is missing from the local Buf v3 cache. From the repository root:

```sh
npm ci --prefix hack
make -j check
```

The suite runs the model checks, compares the extracted contracts with `proto/`, compiles and lints them, exercises the local HTML in headless Chrome, and audits the Lean 4 proofs against the reference model. After an intentional contract edit, run `make update-protos` and review the changed copies. `make clean` removes generated contracts and Markdown exports.

Use `make checks-all` for individual model results, `make probe P=calibration` to run a script from `hack/probes/`, `make export-md` to write the Markdown exports to `build/md/`, or `make help` for the full target list. Local tool paths can be overridden via `NODE`, `PYTHON`, `PROTOC`, and `API_LINTER`, with `PROTOBUF_INCLUDE` for well-known protobuf types; keep local overrides and personal targets in a git-ignored `config.mk`.

## Disclaimer

With today's AI models, I've found reliable success in turning my intuition re: problems I previously struggled to solve without an extended period of, well, fixation, into solutions I feel comfortable with and have confidence in even without repeated iterations and trials in real production contexts. In this case, even without having actually rolled it out, yet.

Nevertheless, I caution any reader to heed the following: The AI went ham, above and beyond the core patterns, ideas, and understanding, which I personally provided, and your mileage may vary. If this approach kicks your dog, breaks your favorite mug, or otherwise causes you harm, please seek help from an... appropriately-qualified professional.
