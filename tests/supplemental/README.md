# Supplemental implementation tests

This directory is **strictly supplemental**. The Rust library in `src/` is the
executable specification and `proof/` verifies its laws. These tests are not
normative, not an oracle, and not a conformance authority: they exercise the
public Rust API end to end so that defects are concrete and reproducible.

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
