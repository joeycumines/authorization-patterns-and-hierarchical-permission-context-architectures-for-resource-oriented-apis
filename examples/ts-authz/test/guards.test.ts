import assert from "node:assert/strict";
import { test } from "node:test";
import { selectGuards } from "../src/guards.ts";
import type { Writer } from "../src/interpretation.ts";
import { Client } from "../src/index.ts";
import { about, api, name, service } from "./library.ts";

const NOW = 1_800_000_000_000_000_000n;
const NORTH = "branches/north";
const DUNE = "branches/north/shelves/fiction/books/dune";
const OWNER = "books.setOwner";
const LENDING = "books.setLending";

/** The guarded fields that a mask, as JSON has it, makes an update write. */
function guards(updateMask: string | undefined, held: readonly string[]): string {
  const client = new Client(api, "multi");
  const sent = about(NORTH, held.toSorted());
  const receipt = client.finish(client.dispatch([name(NORTH)]), { kind: "reply", reply: sent }, NOW);
  assert.equal(receipt.kind, "accepted");
  const book = { name: DUNE, title: "Dune", ...(updateMask === undefined ? { owner: "users/ada" } : {}) };
  const body = JSON.stringify({ book, updateMask });
  const offer = client.at(NOW).offer(`${service}/UpdateBook`, { encoding: "json", body });
  return offer.kind === "request" ? offer.verdict : offer.kind;
}

const method = (name: string) => api.methods.get(`${service}/${name}`)!;

/** The keys that a write without a resource needs for its masks. */
function select(writer: Writer | undefined, ...masks: string[][]): [string[], boolean] {
  const selection = selectGuards(writer!, { body: undefined, masks, upsert: false });
  return [selection.guards.map(({ key }) => key).sort(), selection.invalid];
}

test("an update needs the keys of the guarded fields that its mask names", () => {
  const update = "books.update";
  assert.equal(guards("title", [update]), "ALLOW");
  assert.equal(guards("title,owner", [update]), "UNLOADED");
  assert.equal(guards("title,owner", [update, OWNER]), "ALLOW");
  assert.equal(guards(undefined, [update]), "UNLOADED");
  assert.equal(guards(undefined, [update, OWNER]), "ALLOW");
  assert.equal(guards("*", [update, OWNER]), "UNLOADED");
  assert.equal(guards("*", [update, OWNER, LENDING]), "ALLOW");
});

test("the server says what is wrong with a malformed mask", () => {
  for (const mask of ["title,", "title,labels..k", "no_such"]) {
    assert.equal(guards(mask, ["books.update", OWNER, LENDING]), "DEFER", mask);
  }
});

test("a malformed mask counts as one that names every field", () => {
  const { writer } = method("UpdateBook");
  assert.deepEqual(select(writer, ["title"]), [[], false]);
  assert.deepEqual(select(writer, ["title", "owner"]), [[OWNER], false]);
  assert.deepEqual(select(writer, ["title", ""]), [[LENDING, OWNER], true]);
});

test("a creation writes what its resource has, whatever a mask says", () => {
  const { writer } = method("CreateBook");
  assert.deepEqual(select(writer), [[], false]);
  assert.deepEqual(select(writer, ["owner"], ["*"]), [[], false]);
  for (const mask of [[""], ["owner", ""], ["labels."]]) {
    assert.deepEqual(select(writer, mask), [[LENDING, OWNER], true]);
  }
});
