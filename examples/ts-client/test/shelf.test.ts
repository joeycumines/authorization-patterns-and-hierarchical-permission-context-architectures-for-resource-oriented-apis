import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { suite, test } from "node:test";
import { fromJson, type JsonObject } from "@bufbuild/protobuf";
import { interpretDescriptors, PermissionStore, QueryPermissionContextsResponseSchema, Schema } from "authz-client";
import { file_library, LibraryService } from "../src/gen/library_pb.ts";
import { buttons, draw } from "../src/shelf.ts";

const api = interpretDescriptors(Schema.of(file_library), LibraryService.typeName, {
  optionPackage: "library.options.v1",
});
const file = new URL("../../../tests/fixtures/library.scenario.json", import.meta.url);
const { views } = JSON.parse(readFileSync(file, "utf8")) as {
  views: { subject: string; reply: JsonObject }[];
};

/** The page of a shelf for somebody whom the service answered. */
async function page(view: (typeof views)[number], shelf: string): Promise<string> {
  const message = fromJson(QueryPermissionContextsResponseSchema, {
    service: api.service,
    descriptorEtag: '"1"',
    subjectContextId: view.subject,
    snapshotToken: "1",
    expireTime: "2100-01-01T00:00:00Z",
    ...view.reply,
  });
  const store = new PermissionStore({ api, transport: async () => message, mode: "multi" });
  await store.refresh();
  const { advice } = store;
  store.close();
  return draw(buttons(advice, shelf, `${shelf}/books/1`));
}

const all = "[Add a book] [Edit] [Change the owner] [Lend] [Delete]";

suite("the page of a shelf", () => {
  const expected: readonly (readonly [about: string, view: number, shelf: string, drawn: string])[] = [
    ["a manager", 1, "branches/north/shelves/fiction", all],
    ["a manager, on the shelf that nothing is deleted from", 1, "branches/north/shelves/rare", all.replace(" [Delete]", "")],
    ["a manager, on a shelf of another branch", 1, "branches/south/shelves/fiction", "no buttons"],
    ["an editor of the shelf", 3, "branches/north/shelves/fiction", "[Add a book] [Edit]"],
    ["an editor of another shelf", 3, "branches/north/shelves/rare", "no buttons"],
    ["somebody who may change what is theirs", 4, "branches/south/shelves/fiction", "[Add a book?] [Edit?]"],
    ["a stranger", 5, "branches/north/shelves/fiction", "no buttons"],
  ];
  for (const [about, view, shelf, drawn] of expected) {
    test(`for ${about}`, async () => assert.equal(await page(views[view]!, shelf), drawn));
  }
});
