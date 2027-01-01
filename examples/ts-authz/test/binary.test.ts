import assert from "node:assert/strict";
import { test } from "node:test";
import { createFileRegistry, fromBinary } from "@bufbuild/protobuf";
import { FileDescriptorSetSchema } from "@bufbuild/protobuf/wkt";
import { readBinary } from "../src/binary.ts";
import { fixture } from "./library.ts";

const registry = createFileRegistry(fromBinary(FileDescriptorSetSchema, fixture("library.pb")));
const book = registry.getMessage("library.v1.Book")!;

/** A book whose one label has these bytes. */
const labelled = (...entry: number[]) => Uint8Array.of(0x32, entry.length, ...entry);

test("the entries of a map are read", () => {
  const key = [0x0a, 1, 0x6b];
  const value = [0x12, 1, 0x76];
  for (const entry of [[], key, [...key, ...value], [...value, ...key], [...key, 0x18, 7], [0x08, 7, ...value]]) {
    assert.equal(readBinary(book, labelled(...entry)).fields.get("labels")?.populated, true);
  }
});

test("a message with an entry that no server can read is malformed", () => {
  const pastTheEnd = [0x0a, 0xc2, 0x6b, 0x12, 0];
  const pastTheEntry = Uint8Array.of(0x32, 2, 0x0a, 1, 0x1a, 0);
  const noText = [0x0a, 1, 0xff];
  const endOfNoGroup = [0x0c];
  for (const bytes of [labelled(...pastTheEnd), pastTheEntry, labelled(...noText), labelled(...endOfNoGroup)]) {
    assert.throws(() => readBinary(book, bytes));
  }
});
