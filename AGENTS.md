# AGENTS.md

## Authority and sources of truth

- This repository is the v1.8 authorization library for Google AIP-style
  resource-oriented APIs. Adopters use the Rust crate alone; Lean is never a
  runtime dependency.
- Handwritten safe Rust in `Cargo.toml` and `src/` is the sole executable
  specification. `scratch/spec.md` is the saved normative product spec,
  `proto/authz/v1/*.proto` are the wire contracts, and `index.html` contains the
  rules and browser regression checks. Read all of them before changing
  behavior.
- Keep the spec prose, inline schemas, `proto/authz/v1`, Rust and Lean laws in
  agreement. Derive laws and test expectations from those contracts, never from
  observed output. When readings disagree, stop and show the user the smallest
  distinguishing input and both outcomes; only the user makes specification or
  policy rulings.
- The Rust code together with its Lean proofs is normative. Every other
  implementation, including the `index.html` model and third-party codecs, is a
  cross-check: useful for finding bugs, never the authority.
- The compiled Lean translation is not another implementation. It is derived
  from the Rust and proved against the laws, so it must always agree with the
  compiled crate. A disagreement is a bug in the trusted base (rustc, LLVM,
  Charon, Aeneas, library models, the Lean compiler or runtime) or in the
  harness. Find the layer and fix it there. Never add an exception to make a
  comparison pass.
- Use neutral examples and configurable numeric extension numbers. Never embed
  organization-specific names, messages or option numbers in code, tests or
  docs; `AuthzExtensions` carries literal method/service/field numbers and the
  package is derived from the supplied descriptors.

## Rust implementation and translation constraints

- Keep the public API idiomatic and suitable for an outside caller. Check how
  the exact pinned Charon/Aeneas pipeline handles an operation before relying
  on it; if necessary, use simpler verifiable Rust internally without changing
  the outward contract.
- Ship `#![no_std]` + `alloc` library code with no test or verification-harness
  dependency. Keep private layers minimal and remove pass-through abstractions.
- Audit every reachable standard-library, intrinsic and dependency operation,
  including failure, panic, allocation, mutation, ordering and capacity
  behavior. A translator model's theorem is not correspondence to Rust. Verify
  unsupported behavior or replace it in Rust; never assume it away or exclude
  it from extraction.
- Fix defects at their root with the smallest sound change; do not paper over
  gaps with duplicate rule logic or compatibility wrappers. Before removing or
  relaxing a check, guard or workaround, identify the contract, extraction
  constraint or proof obligation it protects and preserve coverage for every
  real invariant.
- Never edit generated Lean. Any change to `src/`, Cargo inputs, extraction
  flags or the pinned translators invalidates the translation and all
  downstream proof and reduction evidence.

- Choose limits for adopters alone: high enough never to get in their way.
  Never lower a limit, or narrow an input or a claim, to make a reduction or a
  proof succeed. Fix the Rust, the library model or the translator instead.
- "Fully reduced in the kernel" means that the kernel evaluates the generated
  entry point to its complete result for every input within the limits.
  Nothing in the evaluation may get stuck, and the largest allowed input must
  finish on a real machine, in its memory and in a time someone can wait for.
  Beyond finishing there is no speed target, and how cost grows is irrelevant.
  Inputs are bounded, so a quadratic step is fine if the largest input finishes,
  and a linear one is not enough if it does not. Do not open work, or fail a
  check, because of a growth rate. Ask whether the largest input finishes and,
  if not, what stops it.
  Small inputs finishing does not establish the claim for large ones.

## Build and verification

- GNU Make 4.x (`gmake` on macOS) is the authoritative build, verification and
  release interface; run `gmake help` for the target catalog. `make` on macOS
  may be GNU Make 3.81 and is rejected. Put durable project configuration in
  `project.mk` and machine-local overrides only in gitignored `config.mk`.
- A Make target's prefix names the `make/*.mk` module that defines it.
  `rust.mk` keeps its configurable prefix.
- Do not add ad hoc shell scripts for build, extraction, fixture generation or
  proof workflows. Put those steps in the `make/*.mk` modules. Use Buf (not
  protoc) with the repository configs for protobuf lint/build/fixtures, and
  run Google api-linter against the local `~/dev/google.aip.dev` checkout.
- Run Cargo locked and offline unless fetching a newly agreed dependency. Use
  the real browser regression checks in `index.html` through Playwright
  (`gmake spec-check`), not by copying their logic into another harness.
- Build and verify Lean from the pinned `toolchain/aeneas` and
  `toolchain/charon` sources (clean checkouts; patches belong in
  `toolchain/patches` and must match the recorded commits). Use standard host
  tool homes; do not create project-private tool cache directories. Record
  concrete pins, digests and fresh extraction output for any verification
  claim.
- `proof/` is one Lake project. Extract Lean afresh from the exact library,
  target, dependencies and build configuration into `proof/.lake/translation/`,
  treat it as disposable generated output, and never reimplement algorithms in
  Lean. Handwrite laws, invariants, representation and termination proofs about
  the unedited translation.
- Prove termination, panic freedom, every bound and the full public contract
  from real inputs through successive calls, including malformed bytes and
  boundary sizes. Prove both directions for exact rules, permitted outcomes for
  choices and exact acceptance for checkers.
- For every concrete input and explicit environment, require direct kernel
  reduction of the generated entry point to the complete observable result,
  remaining obligations, permitted effects and next state. Exercise closed
  successes, refusals and boundary cases and inspect actual normal forms.
  Projects about an equivalent function, rewriting proofs, tests, VM evaluation
  or precomputed answers do not substitute for reduction.
- No `sorry`, added axioms, opaque stand-ins, `native_decide`, VM shortcuts or
  excluded reachable behavior. Validate transitive theorem and computational
  dependencies. Separate facts the kernel checked from assumptions about MIR,
  translation, library models, compiler, target, runtime resources and host
  duties (authentication, trusted descriptors, coherent observations, time,
  revision fencing, transaction/effect enforcement).

## Tests, claims and repository hygiene

- Tests verify contracts; they do not define them. Never contort production
  code to satisfy a test asserting a bug or unspecified accidental detail.
  Modify or remove an existing test only when it demonstrably contradicts the
  spec, a proto contract or an invariant; otherwise fix the implementation.
- Every test or proof must fail when the Rust implementation violates its
  contract. Use minimal, self-contained inputs and assert observable behavior.
  Do not add meta-tests over docs, source text, other tests or internal
  declarations to pad coverage (soundness, axiom and extraction-freshness checks
  are distinct).
- Fuzzing exercises the Rust. Guide it by, and report, coverage of the Rust
  only. Never instrument generated Lean or count its coverage.
- Fuzz code is ordinary Rust. The restrictions on `src/` exist for translation
  and do not apply to it.
- Record expected results in `tests/supplemental/traces` only through
  `gmake fuzz.promote`, which requires the Rust and its translation to agree.
- Never reference session-scoped artifacts (task numbers, review-round IDs,
  finding numbers, ephemeral nicknames) in code, proofs, tests, docs or
  commits; cite the spec clause, invariant, behavior or commit instead.
- Keep probes, experiment notes, progress inventories and other session scratch
  work out of tracked repository files, and keep generated outputs and build
  products untracked. Do not modify Git history, branches or tags unless the
  user directs it.
- Modify the toolchain submodules only when the change makes sense in its own
  right and would be suitable to raise as a pull request there.
- Claims such as "proven", "verified", "covered" or "supported" in docs,
  comments or reports must reflect what is reproducible right now against the
  current Rust source, fresh extraction and proofs. State what was run and what
  was not.
