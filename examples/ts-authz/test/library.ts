// The library API and the scenario that every program under examples/ shares.

import { readFileSync } from "node:fs";
import { fromJson, type JsonObject } from "@bufbuild/protobuf";
import {
  type QueryPermissionContextsResponse,
  QueryPermissionContextsResponseSchema,
} from "../src/gen/authz/v1/permission_context_pb.ts";
import {
  type Ceiling,
  interpretDescriptors,
  type Interpretation,
  Name,
  Schema,
} from "../src/index.ts";

export const fixture = (name: string) =>
  readFileSync(new URL(`../../../tests/fixtures/${name}`, import.meta.url));

interface Scenario {
  readonly service: string;
  readonly optionPackage: string;
  readonly ceilings: Readonly<Record<string, Ceiling["entries"]>>;
  readonly views: readonly {
    readonly about: string;
    readonly subject: string;
    readonly reply: JsonObject;
    readonly allowedKeys: Readonly<Record<string, readonly string[]>>;
    readonly discover: readonly string[];
    readonly offers: readonly {
      readonly rpc: string;
      readonly ceiling?: string;
      readonly request: JsonObject;
      readonly is: string;
      readonly items?: readonly string[];
    }[];
  }[];
}

export const scenario: Scenario = JSON.parse(fixture("library.scenario.json").toString());

export const schema = Schema.decode(fixture("library.pb"));
export const { service, optionPackage } = scenario;
export const api: Interpretation = interpretDescriptors(schema, service, { optionPackage, etag: '"1"' });

export const name = (path: string): Name => (path === "" ? Name.root : (Name.parse(path) ?? fail(path)));

function fail(path: string): never {
  throw new Error(`${path} is not a name`);
}

export interface ReplyOptions {
  readonly token?: string;
  readonly subject?: string;
  readonly expireTime?: string;
  readonly etag?: string;
}

/** A reply with the envelope that a server adds to its claims. */
export function reply(
  claims: JsonObject,
  { token = "t1", subject = "ada", expireTime = "2030-01-01T00:00:00Z", etag = '"1"' }: ReplyOptions = {},
): QueryPermissionContextsResponse {
  return fromJson(QueryPermissionContextsResponseSchema, {
    service: "library.example",
    descriptorEtag: etag,
    subjectContextId: subject,
    snapshotToken: token,
    expireTime,
    ...claims,
  });
}

/** A reply about one anchor that allows, or denies, some keys on all of it. */
export function about(
  anchor: string,
  keys: readonly string[],
  options?: ReplyOptions & { readonly kind?: "ALLOW" | "DENY" | "CONDITIONAL" },
): QueryPermissionContextsResponse {
  const target: JsonObject = anchor === "" ? { serviceRoot: {} } : { resource: anchor };
  const { kind = "ALLOW" } = options ?? {};
  return reply(
    {
      profile: kind === "ALLOW" ? "PROFILE_GRANT_SHAPED" : "PROFILE_SCOPED_CLAIMS",
      keySets: keys.length === 0 ? [] : [{ id: 1, keys: [...keys] }],
      contexts: [
        {
          anchor: target,
          requestedAnchors: [target],
          claims: keys.length === 0 ? [] : [{ scope: target, keySet: 1, kind }],
        },
      ],
    },
    options,
  );
}
