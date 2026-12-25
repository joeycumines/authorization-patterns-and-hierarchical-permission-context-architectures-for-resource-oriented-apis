# Supplemental implementation tests

This directory is **strictly supplemental**. The Rust library in `src/` is the
executable specification and `proof/` verifies its laws. Together they are
normative. These tests are not: they exercise the public Rust API end to end so
that defects are concrete and reproducible.

Run them with:

```sh
cargo test --locked --offline --test supplemental
```

## Layout

- `main.rs` — test target entry point; modules are grouped by public surface:
  names/freshness, descriptor interpretation, wire codecs, gateway, policy
  store, server enforcement, context/client, and properties.
- `support.rs` — concise fixture, policy, request, response and synthetic
  FileDescriptorSet builders. The synthetic descriptor DSL avoids opaque
  per-case binary blobs and keeps rule-focused cases readable.
- `corpus.rs` — one consolidated corpus used by the table tests, the
  property tests and the deterministic mutation loops. It holds segment and
  name vectors, binary/JSON request cases, response JSON traps, timestamp
  vectors and gateway invalid-segment vectors. Expectations are derived from
  the written contracts, never replayed from older projects' PASS labels.
- `properties.rs` — reproducible byte streams and deterministic mutation
  loops seeded from the corpus. These exercise malformed and truncated bytes across names, revision
  tokens, descriptor sets, response decoders and server request decoding.
- `trace/` — stateful tests. A *world* in `trace/worlds/` turns bytes into a
  sequence of calls on live objects and checks the contract as it goes. Each
  call and its result is written down as one line of text, a *trace*.
  - `calls.rs`, `objects.rs` and `traits.rs` list what a trace can call.
  - `codec.rs` and `val.rs` hold the text form of arguments and results.
  - `transitions.rs` declares the state transitions that each world can make,
    with the reason for each one that is ruled out. A test fails on any other.
  - `worlds/limits.rs` gives each limit in the main README an input of one
    below, at and one above it.
- `traces/` — stored traces, one directory for each world. Together they show
  every transition and every kind of result that the kept fuzzing inputs do,
  and run the code that those run. Code that takes a trace of more than 16 KiB
  is left out.
- `replay.rs` — runs each world on reproducible bytes, then runs the trace
  again from its text and requires the same results. It also runs the stored
  traces and the limits.

The `fuzz/` crate compiles the same `trace/` files. It guides the worlds by the
coverage of the Rust code, and compares what it keeps with other programs: the
compiled Lean translation, the reference model in `index.html`, and
`hack/wire-peer`, which uses protobuf-go and vanguard. Run `gmake fuzz.targets`
for the list of worlds and `gmake fuzz.peers` for the worlds of each program.

A stored trace records what the crate and its translation agreed on, so never
edit one by hand. After an intended change of behaviour, review what
`stored_traces_give_the_same_values` reports, then run `gmake fuzz.promote`.
It chooses traces from the inputs that fuzzing kept, asks the translation
about each, and writes none if the two differ. `gmake fuzz.check` requires the
traces to agree with every one of those programs, and to show a list of faults
put into a copy of the crate. `gmake fuzz.limits` runs the limits on both sides.

## Fixtures and dependencies

`tests/fixtures/suite.proto` is a single consolidated fixture covering standard
reads/writes, field guards, upsert, custom methods, batches, maps, oneofs and
well-known request types. All `.pb` FileDescriptorSet fixtures are generated
with Buf from `proto/authz/v1`, `tests/fixtures` and the pinned
`buf.build/googleapis/googleapis` dependency:

```sh
gmake fixtures
```

`buf.fixtures.yaml` builds the normal fixtures, while `buf.get.yaml` builds
`get.pb` from a Buf-generated `widgets.proto` with ListWidgets removed. Buf
uses the standard protobuf well-known types rather than a local stub; fixture
bytes depend on the pinned `buf.lock` and `tests/fixtures/*.proto`. Do not
check fixture byte sizes in tests or proofs.

The library and its tests have no external crate dependencies.
