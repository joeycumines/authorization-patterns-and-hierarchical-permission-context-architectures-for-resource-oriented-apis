# General Authorization Implementation Patterns & Hierarchical Permission-Context Architectures for Resource-Oriented APIs

Specification: https://joeycumines.github.io/authorization-patterns-and-hierarchical-permission-context-architectures-for-resource-oriented-apis/

tl;dr: Putting two complementary insights together, with AIP/protobuf descriptors as the single source of truth:

1. What businesses need from "roles" frequently maps well to scoped grants selecting resource types and access classes, evaluated (and projected) as pure functions over declared API methods - e.g. these (oversimplified) hypotheticals:
    1. "team member of team A" able to read, create, update, and execute, but not delete or administrate resources, within team A
    2. "company admin of company C" able to administrate company C, but not company B or any other company

2. Advisory client-side checks with near-zero amortised network cost (zero RTTs on cache hit) may be achieved where policy is mostly uniform within coarse scopes, by resolving permission contexts at those low-cardinality per-Actor scopes rather than per leaf resource

Once the runtime and client logic are in place, in most cases all you need to do is mark standard AIP methods as `standard` (or declare an access class and operation for custom methods), and you're done. Services enforce the declarative bits automatically, handlers keep the state-dependent checks, and frontends can cheaply check what's available to call.

## Using the crate

The `authz` crate is safe Rust, `no_std` with `alloc`, and has no dependencies.
Say what an RPC requires where the RPC is declared. For a standard method, that
is one line:

```proto
rpc ListWidgets(ListWidgetsRequest) returns (ListWidgetsResponse) {
  option (authz.v1.method) = { standard {} };
}
```

The options are defined in [proto/authz/v1](proto/authz/v1). Use those files as
they are, or copy them into your own package under extension numbers of your own
and pass the numbers in `AuthzExtensions`. Build a descriptor set with its
imports, for example with `buf build -o service.pb`. The server and its clients
both derive the permission, here `widgets.list`, from those descriptors.

At startup, load the descriptors and the policy. `Server::new` refuses a policy
that names a permission the service does not have.

```rust
use authz::descriptor::{AccessClass, Catalog};
use authz::policy::{Grant, Policy, Selection, Selector};
use authz::server::Server;

let catalog = Catalog::interpret(&descriptors, "widgets.v1.WidgetService")?;
let mut policy = Policy::new();
policy.assign_subject("alice", Grant::permit(
    "companies/A".parse()?,
    Selection::Selectors(vec![Selector::class("widgets.example/Widget", AccessClass::Read)]),
));
let server = Server::new(catalog, policy)?;
```

On each request, authorize the bytes as they arrived, for the `Caller` that your
authentication established. A call that needs nothing from storage is ready at
once. Any other asks for what it needs, one step at a time:

```rust
use authz::request::Call;
use authz::server::{Evidence, Obligation, Step};

let call = Call::protobuf("widgets.v1.WidgetService/GetWidget", &body);
let mut step = server.pin(&caller, &revision)?.authorize(call)?;
let ready = loop {
    let pending = match step {
        Step::Ready(ready) => break ready,
        Step::Pending(pending) => pending,
    };
    let evidence = match pending.obligation() {
        Obligation::Read(demand) => Evidence::Row(tx.read(demand.target())),
        _ => return Err(pending.deny()),
    };
    step = pending.resume(evidence)?;
};
```

Only `Ready` says what the handler may do, in the transaction that read the
rows. Everything else is an error with the AIP status to send back.

The handler must read the same fields in the request as the crate does. One case
needs care: a closed enum with a number it does not declare. Protobuf calls that
field unset, but prost and protobuf-go keep the number. So the crate runs the
field's guard, as for any written field, and otherwise treats it as unset.

`Catalog::capability_diff` compares the old and new descriptors and lists what
each role gains and loses: keys, and the RPCs they open. Run it in CI, so that
adding `ListWidgets` shows who gets it. It also lists every method, permission
and resource type whose declaration changed. When descriptors are refused,
`Catalog::diagnose` gives each fault with the file and source path it is at.
If you use Buf, [buf-plugin-authz](buf-plugin-authz) does both: it reports
invalid and breaking declarations in `buf lint` and `buf breaking`, and prints
what a release changes for your roles.

For a frontend, `Server::query_permission_contexts` answers with what a caller
may do, and `client::Client` keeps the answer and says which methods to offer
without another round trip. That is advice only: the server still decides every
call.

[tests/adopter](tests/adopter) is a service that does all of this: a role that
gains a method, an update, an upsert, a batch, a revocation and a refresh.

## Larger examples

Three libraries under [examples](examples) do what every service and every
application would otherwise write for itself. Each has an application on top of
it, and all of those share one API
([library.proto](tests/fixtures/library.proto)): a library with its branches,
shelves and books.

| Library | Application |
| --- | --- |
| [rust-tonic](examples/rust-tonic) puts this crate in front of every handler of a gRPC and HTTP server | [rust-server](examples/rust-server) |
| [go-authz](examples/go-authz) does the same in Go, with an engine of its own | [go-server](examples/go-server) |
| [ts-authz](examples/ts-authz) tells a web page which calls its user can make, and keeps that current | [ts-client](examples/ts-client) |

Both servers begin with a sign-in. One function turns what the identity provider
has verified, such as a role in a branch, the plan that the branch pays for, a
second factor or the scopes of an agent, into the grants and ceilings of that
caller. Calls and permission queries both use it.

Run `gmake examples.generate` first, which generates their protobuf code.
`gmake fuzz.behavior` then tries each of them against the crate with random
policies, grants, rows, callers and requests.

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

## Export the public Rust API

For a code review or an AI prompt, export a Rust outline with documentation
beside each declaration. It follows public re-exports, includes fields,
variants and method signatures, and leaves out private fields and bodies.
Simple trait implementations appear next to the type. The outline omits
compiler-generated auto traits and blanket implementations.

```sh
gmake rust.api > authz.txt
gmake rust.api RUST_API_MODULE=server > server.txt
gmake rust.api.root RUST_API_MODULE=server::cache > cache.txt
gmake rust.api-all > project.txt
```

A module includes its public children. Here the default library is `authz`.
The project export also includes the fuzz library. Use `gmake rust.api.fuzz` to
read that library alone. The renderer in `make/rust-api` is a separate Rust
workspace with its own lockfile. It expects rustdoc JSON format 61. Select
a compatible nightly with `RUST_DOC_TOOLCHAIN`.

## Development verification

Adopters need only Rust; Lean is never a runtime dependency. The library in
`src/` is the executable specification. The repository's build and release
interface is GNU Make 4.x (`gmake` on macOS):

```sh
gmake help       # complete target catalog
gmake adopter    # build and run the outside-consumer example
gmake rust.test  # locked, offline Rust tests
gmake check      # Rust, Buf/api-linter, Playwright spec checks and proof build
gmake release    # check, closed kernel reductions, and the crate against its compiled translation
                 # and the other implementations
```

Adopters can also use Cargo directly:

```sh
cargo test --locked --offline --lib
cargo run --manifest-path tests/adopter/Cargo.toml --offline
```

The supplemental end-to-end tests in `tests/supplemental/README.md`
(`cargo test --locked --offline --test supplemental`) exercise the public API
with a consolidated corpus, property tests and deterministic mutation testing;
they are not the source of truth. Pinned toolchain setup, fresh translation,
proof and reduction instructions live in `proof/README.md`; the browser
regression checks in `index.html` run through `gmake spec-check`.

### Limits

Larger inputs are refused. A request over a limit is answered like a malformed
one, with `PERMISSION_DENIED`, so a service that takes large batches should
state the batch limit in its own API. An update mask over its limit is an
invalid mask, which gets `INVALID_ARGUMENT` once the caller is known to be
allowed to write every field.

| Input | Limit |
| --- | --- |
| Descriptor set | 16 MiB, 64 nested messages, 4,096 fields in a message, 2,048 resource types, 64 patterns for each |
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
