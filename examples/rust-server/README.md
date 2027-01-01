# The library server in Rust

A small library service on [rust-tonic](../rust-tonic), with SQLite below it. It
serves [library.proto](../../tests/fixtures/library.proto) by gRPC and as JSON
over HTTP, as [go-server](../go-server) does.

```sh
gmake examples.generate
cd examples/rust-server
cargo run -- --demo ../../tests/fixtures/library.mapping.json
```

```sh
emma=localhost:8080/v1/branches/north/shelves/fiction/books/emma
curl -X DELETE -H 'Authorization: Bearer session-ada-by-password' $emma  # 403
curl -X DELETE -H 'Authorization: Bearer session-ada' $emma              # {}
```

Both tokens are ada's, who manages the branch. The first is from a sign-in
without a second factor, and nothing can be deleted after one.

## From a token to a decision

| Step | Where | For ada |
| --- | --- | --- |
| Who is it? | [src/credentials.rs](src/credentials.rs) | The identity provider knows the token: ada, manager of `north`, which has the plan `full`, with a second factor. |
| What does that come to? | [src/access](src/access) | `librarian` at `branches/north`, and a forbid to delete from its shelf `rare`. |
| May this call go ahead? | [rust-tonic](../rust-tonic) | `books.delete` on `…/fiction/books/emma`: yes. |
| What does it do? | [src/library.rs](src/library.rs) | The book is deleted in the transaction that it was found in for the decision. |

`Bindings::caller` is the second step. It takes verified facts and the library's
own bindings of teams to roles, and it reads nothing else. go-server's README says
what decides there and which credentials there are, and both servers are tested
with the same facts and callers, from
[library.mapping.json](../../tests/fixtures/library.mapping.json).

The bindings are stored with a revision, which stays the same when the server
starts again with the same program and bindings. `SIGHUP` has the files of
bindings and machines read again. Every open stream is then decided again. A
machine is known by the digest of its key:

```sh
printf %s "$key" | shasum -a 256
```

One server writes to its database. Servers that share one would also have to tell
each other of new bindings, which this example does not do.

`examples/library-peer.rs` runs the same handlers for the differential tests of
this repository (`gmake fuzz.behavior.server.rust`).
