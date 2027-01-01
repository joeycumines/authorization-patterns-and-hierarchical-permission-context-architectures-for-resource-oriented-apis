# Authorization for a Go service

`example.com/authz` is a Go implementation of the server's part of the
specification, for any API whose methods are declared with `authz.v1` options.
It calls no Rust. [go-server](../go-server) is a service that uses all of it.

| Package | What it does |
| --- | --- |
| `authz` | Reads the declarations, decides calls and makes permission contexts. |
| `authz/authn` | Asks a service's authenticators who calls. |
| `authz/gate` | Puts the decision before every handler, and lets no refusal say more than it may. |
| `authz/server` | Serves an API over gRPC and as JSON over HTTP, through one gate. |

A service that has a server already can take `gate` alone, which consists of
gRPC interceptors, or only the engine.

## What a service writes

1. **Facts.** One type for what is known once a caller is authenticated, such as
   the subject, its groups and whether it has shown a second factor. An
   `authn.Authenticator` returns them for each kind of credentials, and an
   `authn.Chain` has the order in which they are asked. There is nothing about
   permissions in them.
2. **The mapping.** One function from facts to an `authz.Caller`, which has the
   grants, the ceiling and the end of this caller. Every call and every query for
   permission contexts runs it, so a role that the identity provider has taken
   away is gone at the next call. It has to look up nothing, and to return an
   error for anything that it does not understand and that would limit the
   caller. [go-server's](../go-server/internal/access/mapping.go) has five kinds
   of callers.
3. **Roles.** An `authz.Policy` with what each role selects. Assignments can be in
   it too, for a service that stores them.
4. **Handlers.** `gate.Admitted(ctx)` has the caller and the call. Where a
   decision depends on a stored row, the handler passes its transaction to
   `Call.Settle`.

A call is decided when its request is there, by what is in force and known of the
caller then. A stream can outlive even that, so it is decided more than once:

- A handler that sends a stream calls `Admission.Wait` before each further
  message, and settles the call again.
- If the client sends the stream, the gate decides again at its end, and during
  it after another deployment or a minute. The handler calls `gate.Admitted`
  after it has received what it acts on, and not when it begins.

```go
chain := authn.Chain[Facts]{sessions, tokens}
s, err := server.New(server.Config[Facts]{
	API: api, Native: chain, Web: chain, Logger: logger,
	Register: func(to grpc.ServiceRegistrar) { pb.RegisterLibraryServiceServer(to, library) },
	Route:    routes, // the handlers that grpc-gateway has generated
})
// …
err = s.Deploy(gate.Deployment[Facts]{Engine: engine, Caller: bindings.Caller})
```

`Deploy` replaces the engine and the mapping together, under one revision. Calls
that have begun keep theirs, and open streams are decided again.

`server.New` fails if an RPC is declared and not registered, or registered and
not declared, or on one port only.

## Limits

Names are taken as they are written. An API with resource aliases, such as
`users/me`, has to resolve them before the gate.

The cost of a decision grows with what the caller holds: about 4 µs for one
branch and 0.3 ms for a hundred, each with a role and a ceiling of its own (`go
test -bench .`, Apple M-series).

The module has no generated code under version control. `gmake examples.generate`
makes it.
