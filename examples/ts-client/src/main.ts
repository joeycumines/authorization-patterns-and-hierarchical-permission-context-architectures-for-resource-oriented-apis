// Shows the page of a shelf to people who may do different things on it.
//
//   node src/main.ts                       to five people, from recorded replies
//   node src/main.ts http://localhost:8080 to one person whose sign-in changes,
//                                          with a library server from examples/

import { readFile } from "node:fs/promises";
import { fromJson, type JsonObject } from "@bufbuild/protobuf";
import {
  fetchManifest,
  httpTransport,
  interpretDescriptors,
  Name,
  PermissionStore,
  QueryPermissionContextsResponseSchema,
  Schema,
} from "authz-client";
import { file_library, LibraryService } from "./gen/library_pb.ts";
import { buttons, draw } from "./shelf.ts";

const fiction = "branches/north/shelves/fiction";
const shelf = Name.parse(fiction)!;

/** Without a server. The descriptors come with the code that Buf generated. */
async function recorded(): Promise<void> {
  const api = interpretDescriptors(Schema.of(file_library), LibraryService.typeName, {
    optionPackage: "library.options.v1",
  });
  const file = new URL("../../../tests/fixtures/library.scenario.json", import.meta.url);
  const { views } = JSON.parse(await readFile(file, "utf8")) as {
    views: { subject: string; about: string; reply: JsonObject }[];
  };
  for (const { subject, about, reply } of views) {
    const message = fromJson(QueryPermissionContextsResponseSchema, {
      service: api.service,
      descriptorEtag: '"1"',
      subjectContextId: subject,
      snapshotToken: "1",
      expireTime: new Date(Date.now() + 60_000).toISOString(),
      ...reply,
    });
    const store = new PermissionStore({ api, transport: async () => message, mode: "multi" });
    await store.refresh();
    console.log(`${subject}, with ${about}\n  ${draw(buttons(store.advice, fiction, `${fiction}/books/dune`))}`);
    store.close();
  }
}

/** With a server, as in a browser. */
async function live(base: string): Promise<void> {
  // In a browser, a cookie says who it is, and another tab can change it.
  let session = "session-ada-on-basic";
  const init = () => ({ headers: { authorization: `Bearer ${session}` } });
  const manifest = new URL("/v1/manifest.json", base);

  const store = new PermissionStore({
    api: await fetchManifest(manifest),
    transport: httpTransport(base, init),
    mode: "multi",
    reload: (signal) => fetchManifest(manifest, () => ({ signal })),
  });
  const book = `${fiction}/books/emma`;
  let page = "";
  const leave = store.subscribe(() => {
    const next = store.isLoading ? "…" : draw(buttons(store.advice, fiction, book));
    if (next !== page) console.log(`  ${next}`);
    page = next;
  });

  console.log("ada manages a branch that pays for the basic plan");
  // Something else on the branch is not to be deleted, and the service does not
  // tell. So its answer about everything leaves deletion out, and only the one
  // about this shelf has it.
  store.watch(shelf);
  await store.refresh();

  console.log("her branch now pays for the full plan, and she signs in again");
  session = "session-ada";
  await store.signIn();

  console.log("in another tab she signs in without her second factor, and here she deletes the book");
  session = "session-ada-by-password";
  const response = await fetch(new URL(`/v1/${book}`, base), { ...init(), method: "DELETE" });
  console.log(`  HTTP ${response.status}`);
  if (response.status === 403) await store.denied();
  leave();
  store.close();
}

const base = process.argv[2];
await (base === undefined ? recorded() : live(base));
