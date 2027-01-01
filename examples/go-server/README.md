# The library server in Go

A small library service on [go-authz](../go-authz), with SQLite below it. It
serves [library.proto](../../tests/fixtures/library.proto) by gRPC and as JSON
over HTTP.

```sh
gmake examples.generate
cd examples/go-server
go run ./cmd/library-server -demo ../../tests/fixtures/library.mapping.json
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
| Who is it? | [internal/credentials](internal/credentials) | The identity provider knows the token: ada, manager of `north`, which has the plan `full`, with a second factor. |
| What does that come to? | [internal/access](internal/access) | `librarian` at `branches/north`, and a forbid to delete from its shelf `rare`. |
| May this call go ahead? | [go-authz](../go-authz) | `books.delete` on `…/fiction/books/emma`: yes. |
| Does a row change that? | [internal/library](internal/library) | The handler settles the call and has its effect in one transaction. |

`access.Bindings.Caller` is the second step. It takes verified facts and the
library's own bindings of teams to roles, and it reads nothing else. What decides
there:

- The tables `memberships`, `plans` and `scopes` are part of the program. They
  turn the identity provider's words into grants and ceilings.
- The bindings are stored and can change at any time. `SIGHUP` has the server
  read them again, and the keys of machines too. Every open stream is then
  decided again.
- A role that is not known grants nothing, and the operator can read that in the
  log. A plan that is not known fails the call, because the plan could have
  limited the caller.
- An agent that acts for somebody has no more than that person, and no more than
  the scopes that they agreed to.

[library.mapping.json](../../tests/fixtures/library.mapping.json) has the
expected caller for each kind of facts, and the tests compare the mapping with
it.

## Who can call

| Credentials | Port | Checked by |
| --- | --- | --- |
| `session-…`, also as the cookie `__Host-session` | both | the identity provider, at each call |
| a signed JWT for an agent | both | its signature, issuer, audience and end; one with a limit that the library cannot keep, such as `cnf`, is refused |
| `former-…`, from the catalogue before this one | both | that catalogue, at each call |
| `machine-…`, the key of a device | gRPC only | its digest |
| none, with `-local` | both, from this computer only | the address, the `Host` header, and that no page of another site has sent it |

Machines are in the file of `-machines`, by the digest of each key:

```sh
printf %s "$key" | shasum -a 256
```

After a restore from a backup, run `DELETE FROM identity` before the server
starts. Clients can have seen revisions that the backup does not have, and the
new identity tells those from the next ones.

`credentials.Directory` stands in for the identity provider. A real service
implements `credentials.Issuer` instead, for example by token introspection.

`cmd/library-peer` runs the same handlers for the differential tests of this
repository (`gmake fuzz.behavior.server.go`).
