// Runs the client for a program that checks it from the outside. It reads one
// JSON request on each line and answers with one line. It gets what a client
// gets: an API, replies as they arrive, and the time.

import { stdin, stdout } from "node:process";
import { createInterface } from "node:readline";
import { createFileRegistry, type FileRegistry, fromBinary, fromJsonString, toBinary } from "@bufbuild/protobuf";
import { base64Decode, base64Encode } from "@bufbuild/protobuf/wire";
import { FileDescriptorSetSchema } from "@bufbuild/protobuf/wkt";
import {
  type Advice,
  adviseOnce,
  type Ceiling,
  Client,
  type Delivery,
  type EncodedRequest,
  type Hint,
  type Interpretation,
  interpretDescriptors,
  interpretManifest,
  type Mode,
  Name,
  Profile,
  QueryPermissionContextsRequestSchema,
  QueryPermissionContextsResponseSchema,
  type Region,
  RejectedReply,
  Schema,
  type Ticket,
} from "authz-client";

/** The version of the exchange. */
const VERSION = 2;

type Fields = Readonly<Record<string, any>>;

const time = (text: string): bigint => BigInt(text);
const profile = (text: string): Profile =>
  text === "PROFILE_GRANT_SHAPED" ? Profile.GRANT_SHAPED : Profile.SCOPED_CLAIMS;

function nameOf(path: string): Name {
  const name = path === "" ? Name.root : Name.parse(path);
  if (name === undefined) throw new RangeError(`${path} is not a name`);
  return name;
}

function ceilingOf(entries: Ceiling["entries"] | null | undefined): Ceiling | undefined {
  return entries == null ? undefined : { entries };
}

function hintOf({ supplied, target, inPlace }: Fields): Hint {
  const name = nameOf(supplied);
  if (target !== undefined) return { kind: "resolved", supplied: name, target: nameOf(target) };
  return { kind: inPlace === true ? "inPlace" : "unknown", supplied: name };
}

function deliveryOf({ protobuf, json, malformed }: Fields): Delivery {
  try {
    if (protobuf !== undefined) {
      return { kind: "reply", reply: fromBinary(QueryPermissionContextsResponseSchema, base64Decode(protobuf)) };
    }
    if (json !== undefined) {
      const options = { ignoreUnknownFields: true };
      return { kind: "reply", reply: fromJsonString(QueryPermissionContextsResponseSchema, json, options) };
    }
  } catch {
    return { kind: "malformed" };
  }
  return { kind: malformed === undefined ? "failed" : "malformed" };
}

/** One user's application, with one API. */
class Session {
  #client: Client;
  #tickets: Ticket[] = [];
  #types: FileRegistry | undefined;

  constructor(open: Fields) {
    this.#client = new Client(this.#load(open), open["mode"] as Mode);
  }

  #load({ descriptors, manifest, etag }: Fields): Interpretation {
    if (manifest !== undefined) return interpretManifest(manifest);
    const set = base64Decode(descriptors);
    this.#types = createFileRegistry(fromBinary(FileDescriptorSetSchema, set));
    return interpretDescriptors(Schema.decode(set), "library.v1.LibraryService", {
      optionPackage: "library.options.v1",
      ...(etag === undefined ? {} : { etag }),
    });
  }

  #requestOf(rpc: string, { json, protobuf }: Fields): EncodedRequest {
    if (json !== undefined) return { encoding: "json", body: json };
    const [service, method] = rpc.split("/");
    const type = this.#types?.getService(service!)?.methods.find(({ name }) => name === method)?.input;
    if (type === undefined) throw new Error(`no method ${rpc}`);
    return { encoding: "protobuf", type, body: base64Decode(protobuf) };
  }

  #adviceOf({ reply, now, maximum }: Fields): Advice {
    if (reply === undefined) return this.#client.at(time(now)).withProfile(profile(maximum));
    const message = fromBinary(QueryPermissionContextsResponseSchema, base64Decode(reply));
    try {
      return adviseOnce(this.#client.api, message, time(now));
    } catch (error) {
      // A host without state has no advice then, like one that never asked.
      if (error instanceof RejectedReply) return new Client(this.#client.api).at(time(now));
      throw error;
    }
  }

  answer(kind: string, asked: Fields): Fields {
    const client = this.#client;
    const ceiling = ceilingOf(asked["ceiling"]);
    switch (kind) {
      case "refresh":
        client.refresh(this.#load(asked));
        return {};
      case "signIn":
        client.signIn();
        return {};
      case "invalidate":
        client.invalidate();
        return {};
      case "evictExpired":
        client.evictExpired(time(asked["now"]));
        return {};
      case "retainSlots":
        client.retainSlots(asked["count"]);
        return {};
      case "learnAlias":
        return orRefused(() => {
          client.learnAlias(nameOf(asked["supplied"]), nameOf(asked["target"]));
          return {};
        });
      case "dispatch": {
        return orRefused(() => {
          const ticket = client.dispatch(asked["anchors"].map(nameOf), profile(asked["maximum"]));
          this.#tickets.push(ticket);
          return { request: base64Encode(toBinary(QueryPermissionContextsRequestSchema, ticket.request)) };
        });
      }
      case "finish": {
        const ticket = this.#tickets[asked["ticket"]];
        if (ticket === undefined) return { receipt: "ignored" };
        const { kind: receipt, ...rest } = client.finish(ticket, deliveryOf(asked), time(asked["now"]));
        return { receipt, ...rest };
      }
      case "offer": {
        const { rpc, hints = [] } = asked;
        const options = { ceiling, hints: hints.map(hintOf) };
        const offer = this.#adviceOf(asked).offer(rpc, this.#requestOf(rpc, asked), options);
        if (offer.kind === "unavailable") return { unavailable: offer.reason };
        if (offer.kind === "request") return { offer: offer.verdict };
        return { offer: offer.operation, items: offer.items };
      }
      case "usableAt":
        return { rpcs: this.#adviceOf(asked).usableAt(nameOf(asked["scope"]), ceiling).sort() };
      case "discover": {
        const methods = this.#adviceOf(asked).discover(ceiling);
        return {
          methods: sorted(
            methods.map(({ rpc, requirements }) => ({
              requirements: sorted(
                requirements.map(({ key, regions }) => ({ key, regions: sorted(regions.map(written)) })),
              ),
              rpc,
            })),
          ),
        };
      }
      case "allowedKeys":
        return { keys: this.#adviceOf(asked).allowedKeys(nameOf(asked["target"])) ?? null };
      default:
        throw new Error(`no request ${kind}`);
    }
  }
}

const written = ({ scope, holes }: Region) => ({ holes: holes.map(({ path }) => path).sort(), scope: scope.path });

/** In the order of their JSON, so that the order of evaluation does not show. */
/** The answer, or that the client does not take what it was given. */
function orRefused(answer: () => Fields): Fields {
  try {
    return answer();
  } catch (error) {
    if (error instanceof RangeError) return { refused: true };
    throw error;
  }
}

function sorted<Item>(items: readonly Item[]): Item[] {
  return items.toSorted((one, other) => (JSON.stringify(one) < JSON.stringify(other) ? -1 : 1));
}

const hello = {
  name: "ts-client",
  version: VERSION,
  profile: "client",
  capabilities: ["single", "multi", "stateless", "field-guards", "descriptors", "manifest"],
};

let session: Session | undefined;
for await (const line of createInterface({ input: stdin })) {
  const [entry] = Object.entries(JSON.parse(line) as Record<string, Fields>);
  const [kind, asked] = entry!;
  let answer: Fields = {};
  if (kind === "hello") answer = { hello };
  else if (kind === "open") session = new Session(asked);
  else if (session !== undefined) answer = session.answer(kind, asked);
  stdout.write(`${JSON.stringify(answer)}\n`);
}
