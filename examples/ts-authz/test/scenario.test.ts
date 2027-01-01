import assert from "node:assert/strict";
import { suite, test } from "node:test";
import { createFileRegistry, fromBinary, fromJson } from "@bufbuild/protobuf";
import { FileDescriptorSetSchema } from "@bufbuild/protobuf/wkt";
import {
  type Advice,
  adviseOnce,
  Client,
  type EncodedRequest,
  type Interpretation,
  interpretManifest,
  jsonRequest,
  messageRequest,
  type Offer,
  Profile,
  Schema,
} from "../src/index.ts";
import { deriveManifest } from "../src/descriptors.ts";
import { parseManifest } from "../src/manifest.ts";
import { api, fixture, name, optionPackage, reply, scenario, schema, service } from "./library.ts";

const NOW = 1_800_000_000_000_000_000n;
const fullName = (rpc: string) => (rpc.includes("/") ? rpc : `${service}/${rpc}`);
const registry = createFileRegistry(fromBinary(FileDescriptorSetSchema, fixture("library.pb")));

/** An offer as the scenario writes it. */
function written(offer: Offer): { is: string; items?: readonly string[] } {
  if (offer.kind === "unavailable") return { is: offer.reason };
  if (offer.kind === "request") return { is: offer.verdict };
  return { is: offer.operation, items: offer.items };
}

const served = fixture("library.manifest.json").toString();

/** What a client can know of the API, and how it then sends a request. */
const sources: Readonly<Record<string, [Interpretation, encodings: readonly EncodedRequest["encoding"][]]>> = {
  descriptors: [api, ["json", "protobuf"]],
  manifest: [interpretManifest(served), ["json"]],
};

test("descriptors and the service's manifest say the same", () => {
  const manifest = parseManifest(served);
  const { descriptorEtag: etag } = manifest;
  assert.deepEqual(deriveManifest(schema, service, { optionPackage, etag }), manifest);
  const generated = Schema.of(registry.getFile("library.proto")!);
  assert.deepEqual(deriveManifest(generated, service, { optionPackage, etag }), manifest);
});

function encode(rpc: string, encoding: EncodedRequest["encoding"], json: object): EncodedRequest | undefined {
  if (encoding === "json") return jsonRequest(json);
  const type = registry.getMessage(api.methods.get(rpc)?.input ?? "");
  if (type === undefined) return undefined;
  try {
    return messageRequest(type, fromJson(type, json as never));
  } catch {
    // Generated code cannot send a request that is not valid.
    return undefined;
  }
}

for (const view of scenario.views) {
  suite(`${view.subject}: ${view.about}`, () => {
    const wire = reply(view.reply, { subject: view.subject });
    const delivery = { kind: "reply", reply: wire } as const;
    const isBaseline = wire.profile === Profile.GRANT_SHAPED;
    for (const [source, [known, encodings]] of Object.entries(sources)) {
      const kinds: Record<string, Advice> = {};
      const multi = new Client(known, "multi");
      multi.finish(multi.dispatch([name("")], wire.profile), delivery, NOW);
      kinds["multi"] = multi.at(NOW);
      if (!isBaseline) {
        const refused = { name: "RejectedReply", reason: "WRONG_PROFILE" };
        assert.throws(() => adviseOnce(known, wire, NOW), refused);
      } else {
        const single = new Client(known);
        single.finish(single.dispatch(), delivery, NOW);
        kinds["single"] = single.at(NOW);
        kinds["stateless"] = adviseOnce(known, wire, NOW);
      }
      for (const [kind, advice] of Object.entries(kinds)) {
        test(`${kind} client with ${source}`, () => {
          for (const { rpc, ceiling, request, is, items } of view.offers) {
            const limit = ceiling === undefined ? undefined : { entries: scenario.ceilings[ceiling]! };
            for (const encoding of encodings) {
              const encoded = encode(fullName(rpc), encoding, request);
              if (encoded === undefined) continue;
              const offer = advice.offer(fullName(rpc), encoded, { ceiling: limit });
              const wanted = { is, ...(items && { items }) };
              assert.deepEqual(written(offer), wanted, `${rpc} ${JSON.stringify(request)} as ${encoding}`);
            }
          }
          for (const [target, keys] of Object.entries(view.allowedKeys)) {
            assert.deepEqual(advice.allowedKeys(name(target)), keys, `keys at "${target}"`);
          }
          const found = advice.discover().map(({ rpc }) => rpc);
          assert.deepEqual(found, view.discover.map(fullName));
        });
      }
    }
  });
}
