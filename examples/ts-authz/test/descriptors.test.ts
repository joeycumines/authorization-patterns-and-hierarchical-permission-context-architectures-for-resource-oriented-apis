import assert from "node:assert/strict";
import { test } from "node:test";
import { create, fromBinary, toBinary } from "@bufbuild/protobuf";
import { BinaryWriter, WireType } from "@bufbuild/protobuf/wire";
import {
  type FileDescriptorSet,
  FileDescriptorSetSchema,
  type MethodDescriptorProto,
  MethodOptionsSchema,
} from "@bufbuild/protobuf/wkt";
import { type MethodAuthz, MethodAuthzSchema } from "../src/gen/authz/v1/annotations_pb.ts";
import { Client, DescriptorError, interpretDescriptors, Schema } from "../src/index.ts";
import { about, fixture, optionPackage, service } from "./library.ts";

const METHOD_OPTION = 50301;

/** The library's descriptors after a change to one RPC. */
function changed(rpc: string, change: (method: MethodDescriptorProto) => void) {
  const set: FileDescriptorSet = fromBinary(FileDescriptorSetSchema, fixture("library.pb"));
  const [method] = set.file
    .flatMap((file) => file.service)
    .flatMap((declared) => declared.method)
    .filter(({ name }) => name === rpc);
  change(method!);
  return interpretDescriptors(new Schema(set.file), service, { optionPackage, etag: '"1"' });
}

function declare(method: MethodDescriptorProto, authz: MethodAuthz | Uint8Array): void {
  const bytes = authz instanceof Uint8Array ? authz : toBinary(MethodAuthzSchema, authz);
  const options = create(MethodOptionsSchema);
  options.$unknown = [
    { no: METHOD_OPTION, wireType: WireType.LengthDelimited, data: new BinaryWriter().bytes(bytes).finish() },
  ];
  method.options = options;
}

test("a method with a declaration that cannot be read is left to the server", () => {
  const unreadable: Readonly<Record<string, (method: MethodDescriptorProto) => void>> = {
    "no declaration": (method) => void (method.options = create(MethodOptionsSchema)),
    // A requirement that a later version of the options adds.
    "an unknown member": (method) => {
      const known = toBinary(MethodAuthzSchema, create(MethodAuthzSchema, { form: { case: "standard", value: {} } }));
      declare(method, new Uint8Array([...known, 0x4a, 0x00]));
    },
    "an unknown access class": (method) => {
      const requirements = [{ accessClass: 99 as never, operation: "get" }];
      declare(method, create(MethodAuthzSchema, { requirements }));
    },
    "no requirement": (method) => declare(method, create(MethodAuthzSchema)),
    "a target that does not exist": (method) => {
      const target = { case: "targetField", value: "book.shelf" } as const;
      declare(method, create(MethodAuthzSchema, { requirements: [{ accessClass: 1, operation: "get", target }] }));
    },
    "a standard form for another request": (method) => void (method.inputType = ".library.v1.WatchBookRequest"),
  };
  for (const [why, change] of Object.entries(unreadable)) {
    const api = changed("GetBook", change);
    const client = new Client(api);
    client.finish(client.dispatch(), { kind: "reply", reply: about("", ["books.get", "books.list"]) }, 0n);
    const offer = (rpc: string, body: object, readOnly = false) =>
      client.at(0n).offer(`${service}/${rpc}`, { encoding: "json", body: JSON.stringify(body) }, {
        ceiling: readOnly ? { entries: [{ resourceType: "*", accessClass: "READ" }] } : undefined,
      });
    const book = { name: "branches/north/shelves/fiction/books/dune" };
    assert.deepEqual(offer("GetBook", book), { kind: "request", verdict: "DEFER" }, why);
    // Nothing says that it only reads.
    assert.deepEqual(offer("GetBook", book, true), { kind: "unavailable", reason: "EFFECT" }, why);
    const shelf = { parent: "branches/north/shelves/fiction" };
    assert.deepEqual(offer("ListBooks", shelf), { kind: "request", verdict: "ALLOW" }, why);
  }
});

test("an API without these options cannot be interpreted", () => {
  const schema = Schema.decode(fixture("library.pb"));
  assert.throws(() => interpretDescriptors(schema, service, { optionPackage: "other.v1" }), DescriptorError);
  assert.throws(() => interpretDescriptors(schema, "library.v1.Other", { optionPackage }), DescriptorError);
});
