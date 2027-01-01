# Permissions in a web application

`authz-client` tells an application what its user may do on an API whose methods
are declared with `authz.v1` options: which buttons a page shows, which entries
a menu has, which tools an agent is offered. The answers are advice, because the
server decides every call again.

It runs in browsers and in Node 24 or later, and depends on
`@bufbuild/protobuf` only. [ts-client](../ts-client) is an application that uses
it.

```ts
import { fetchManifest, httpTransport, jsonRequest, PermissionStore } from "authz-client";

const manifest = "/v1/manifest.json";
const permissions = new PermissionStore({
  api: await fetchManifest(manifest),
  transport: httpTransport(location.origin),
  reload: (signal) => fetchManifest(manifest, () => ({ signal })),
});
await permissions.refresh();

const offer = permissions.advice.offer(
  "library.v1.LibraryService/DeleteBook",
  jsonRequest({ name: "branches/north/shelves/fiction/books/emma" }),
);
```

## What an application does

1. **It gets what the API declares.** `fetchManifest` loads that from the service.
   An application with generated code has it already:
   `interpretDescriptors(Schema.of(file_library), "library.v1.LibraryService")`.
2. **It keeps a `PermissionStore`** for as long as the user is signed in. The store
   asks again before an answer expires. If there is no new one in time, it offers
   nothing that has expired, and goes on asking.
3. **It asks about the request that it would send**, and shows what the answer
   allows:

   | Answer | What to show |
   | --- | --- |
   | `unavailable` | Nothing. No request to this method can succeed for this credential. |
   | `ALLOW` | The button. |
   | `DENY_POLICY`, `DENY_CEILING` | No button, or a disabled one. |
   | `CONDITIONAL` | It depends on the resource, such as on its owner. Look at the resource, or show the button and let the server decide. |
   | `UNLOADED` | No button. Nothing proves that the user may do this. |
   | `DEFER` | The button. Only the server can tell. |

4. **It reports what the store cannot see.** `denied()` after the server refused a
   call for want of a permission, and `signIn()` when another user signs in. Both
   drop what was known. `isLoading` is then true until there is an answer, or the
   first attempt at one has failed.

`permissions.subscribe` and `permissions.advice` have the form that
`useSyncExternalStore` takes in React, and that stores have elsewhere:

```ts
const advice = useSyncExternalStore(permissions.subscribe, () => permissions.advice);
```

For a menu, `advice.discover()` has the methods that could succeed somewhere, and
`advice.usableAt(name)` those that work on all of a resource.

## When one answer is not enough

An API that only grants can say everything in one answer. If something below a
branch is forbidden and the service does not tell what, the answer about
everything leaves the whole branch out. Then make the store with `mode: "multi"`,
and `watch` the resource that the page is about:

```ts
const leave = permissions.watch(Name.parse("branches/north/shelves/fiction")!);
```

`permissions.isWaitingFor(name)` is true until the first answer about that name.

`multi` needs a server whose snapshot tokens never come back, such as a revision
that only counts up. A digest of the grants does not do.

## Without a store

`adviseOnce` takes one reply, for a server that answers one request and keeps
nothing. `Client` is what the store is made of: it sends nothing and starts no
timer, for a host that does both itself.

The package has no generated code under version control. `gmake ts.build` makes it
and compiles the package to `dist`.
