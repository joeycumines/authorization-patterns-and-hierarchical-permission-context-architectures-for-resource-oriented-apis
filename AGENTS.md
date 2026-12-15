Handwritten safe Rust is the sole executable specification of v1.8 and the library adopters run. No Lean runtime.
Read `scratch/v1.8.md`, `index.html` and `proto/authz/v1/`. Derive laws and test expectations from the contracts, never from observed output.
If readings disagree, show Hana the smallest distinguishing input and both outcomes.

Keep the public API idiomatic. Check extraction support first; if necessary, use simpler verifiable Rust internally.
Check every reachable standard-library and dependency operation, including failure behavior. A translator model is not proof of the Rust operation.
Verify unsupported behavior or replace it in Rust. Never assume it away or exclude it from extraction.

Generate Lean afresh with pinned Charon and Aeneas from the exact library, dependencies, target and build configuration.
In `proof/`, handwrite laws, invariants and proofs about the unedited translation. Do not reimplement the algorithms in Lean.
Prove termination, panic freedom and the full public contract from real inputs through successive calls, including malformed bytes.
Prove both directions for exact rules, permitted outcomes for choices, and exact acceptance for checkers.

For every concrete input and explicit environment, the Lean kernel must directly reduce the Rust-derived computation to the full result, remaining obligations, permitted effects and next state.
Prove every bound. Exercise closed successes, refusals and boundary cases. Tests and proofs by rewriting do not substitute for reduction.
No `sorry`, added axioms, opaque stand-ins, `native_decide`, VM results or precomputed answers.
Identify translation, library-model, compiler and runtime assumptions separately from facts the host supplies.

Client offers confer no authority. `PROCEED` does not waive pending checks.

Before delegating, define module boundaries, shared types, APIs and verification tooling. Keep integration and final verification with the lead.
Use only `openai/gpt-6.2-sol#xhigh` for delegated work, including review. Give each worker a rule, interface, owned files, relevant prior source and acceptance checks.
