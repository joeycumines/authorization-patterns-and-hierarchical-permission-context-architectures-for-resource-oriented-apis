# The page of a shelf

An application on [authz-client](../ts-authz). Its page has five buttons for a
book, and shows those that its user may press.

```sh
gmake ts.build ts.generate
cd examples/ts-client
node src/main.ts
```

That shows the page to five people, from recorded replies. With
[go-server](../go-server) running, it shows what happens to the page of one person
whose sign-in changes:

```sh
node src/main.ts http://localhost:8080
```

```
ada manages a branch that pays for the basic plan
  [Add a book] [Edit] [Change the owner] [Delete]
her branch now pays for the full plan, and she signs in again
  …
  [Add a book] [Edit] [Change the owner] [Lend] [Delete]
in another tab she signs in without her second factor, and here she deletes the book
  HTTP 403
  …
  [Add a book] [Edit] [Lend]
```

Nothing in the page knows of plans or second factors. The server turns them into
permissions, and [shelf.ts](src/shelf.ts) asks for each button whether its call
could succeed.

[peer.ts](src/peer.ts) runs the client for the differential tests of this
repository (`gmake fuzz.behavior.client.ts`).
