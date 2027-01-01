# Authorization for a Rust service

`authz-tonic` serves an API by gRPC, with [tonic], and as JSON over HTTP. The
`authz` crate decides every call before its handler runs. It works for any API
whose methods are declared with `authz.v1` options. [rust-server](../rust-server)
is a service that uses all of it.

[tonic]: https://docs.rs/tonic

A service that needs neither port can take `authz` alone, which is `no_std` and
has no dependencies. This crate adds what a server needs around it: credentials,
transactions, streams, errors that say no more than they may, and the two ports.

## What a service writes

1. **Facts.** One type for what is known once a caller is authenticated, such as
   the subject, its groups and whether it has shown a second factor. An
   `Authenticator` returns them for each kind of credentials, and a `Chain` has
   the order in which they are asked. There is nothing about permissions in them.
2. **The mapping.** One function from facts to a `Caller`, which has the grants,
   the ceiling and the end of this caller. Every call and every query for
   permission contexts runs it, so a role that the identity provider has taken
   away is gone at the next call. It has to look up nothing, and to return an
   error for anything that it does not understand and that would limit the
   caller. [rust-server's](../rust-server/src/access/mapping.rs) has five kinds of
   callers.
3. **Roles.** An `authz::policy::Policy` with what each role selects. `document`
   reads one from JSON. Assignments can be in it too, for a service that stores
   them.
4. **Its resources.** An `Application` begins a transaction and finds rows in it.
   The call is decided and has its effect in the same transaction.
5. **Handlers.** A `Route` for each method, with a function from a decoded request
   to a response. Streams to a client go in turns (`Route::follow`), and each turn
   is decided anew.

```rust
static API: LazyLock<Api> = LazyLock::new(|| {
    Api::new(DESCRIPTORS, "library.v1.LibraryService", "library.options.v1")
        .expect("the descriptors that this program was built with")
});

let service = Arc::new(Service::new(Library(store), &API, roster(), clock)?);
service.deploy(Deployment {
    policy,
    caller: Box::new(move |facts| bindings.caller(facts)),
    revision,
})?;
Server { service, native: chain.clone(), web: chain, grace, is_local: false }
    .serve(grpc_listener, http_listener, stop)
    .await?;
```

`deploy` replaces the policy and the mapping together, under one revision. Calls
that have begun keep theirs, and open streams are decided again.

`Service::new` fails if a method is declared and has no route, or has one that
does not fit its declaration. `deploy` fails if the policy needs something that no
route can do.

## Limits

Names are taken as they are written. An API with resource aliases, such as
`users/me`, has to resolve them before the call gets here.

Each call waits for its transaction on a thread of its own, so an `Application`
can use a database library that blocks.

What a client sends on a stream is held in memory until all of it is there, up to
16 MiB.
