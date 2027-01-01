// What a reply to a permission query proves (§4.4). A reply with a wrong
// envelope proves nothing, and a context with an error in it is left out.

import {
  type Anchor,
  Claim_Kind,
  type Claim as ClaimMessage,
  type PermissionContext,
  Profile,
  type QueryPermissionContextsResponse,
  type Scope,
} from "./gen/authz/v1/permission_context_pb.ts";
import type { Interpretation, Permission } from "./interpretation.ts";
import { Name } from "./name.ts";
import { Region } from "./pattern.ts";

const MAX_CONTEXTS = 4096;
const MAX_KEY_SET_ID = 2 ** 31 - 1;
const MIN_SECONDS = -62_135_596_800n;
const MAX_SECONDS = 253_402_300_799n;

export type Kind = "ALLOW" | "DENY" | "CONDITIONAL";

/** A statement about one permission, for every name in a region. */
export interface Claim {
  readonly kind: Kind;
  readonly region: Region;
}

/** What a reply says about the names at and below an anchor. */
export interface Context {
  readonly anchor: Name;
  /** The claims about each permission that this client knows. */
  readonly claims: ReadonlyMap<string, readonly Claim[]>;
}

export interface Evidence {
  readonly subject: string;
  readonly token: string;
  readonly etag: string;
  /** In nanoseconds since 1970. The evidence is not valid at this time. */
  readonly expires: bigint;
  readonly profile: Profile;
  readonly contexts: readonly Context[];
  /** How many contexts were left out. */
  readonly discarded: number;
  /** Whether this is all that the caller may do, and not a part of it. */
  readonly complete: boolean;
}

export type Rejection = "MALFORMED" | "WRONG_SERVICE" | "WRONG_PROFILE" | "EXPIRED";

/** The evidence in a reply, or why the reply as a whole cannot be used. */
export function readReply(
  api: Interpretation,
  reply: QueryPermissionContextsResponse,
  maximum: Profile,
  now: bigint,
): Evidence | Rejection {
  const { profile, contexts } = reply;
  const expires = timeOf(reply.expireTime);
  if (expires === undefined) return "MALFORMED";
  if (profile !== Profile.GRANT_SHAPED && profile !== Profile.SCOPED_CLAIMS) return "WRONG_PROFILE";
  const keySets = readKeySets(reply);
  if (keySets === undefined || repeatsAnchor(contexts)) return "MALFORMED";
  if (reply.service !== api.service) return "WRONG_SERVICE";
  if (profile > maximum) return "WRONG_PROFILE";
  if (expires <= now) return "EXPIRED";
  if (
    reply.snapshotToken === "" ||
    reply.subjectContextId === "" ||
    reply.descriptorEtag === "" ||
    contexts.length > MAX_CONTEXTS
  ) {
    return "MALFORMED";
  }
  const read = contexts.flatMap((context) => readContext(api, keySets, profile, context) ?? []);
  return {
    subject: reply.subjectContextId,
    token: reply.snapshotToken,
    etag: reply.descriptorEtag,
    expires,
    profile,
    contexts: read,
    discarded: contexts.length - read.length,
    complete:
      contexts.length === 1 &&
      read[0]?.anchor.isRoot === true &&
      contexts[0]?.descendantsOmitted === false,
  };
}

/** Exact to the nanosecond, unlike a `Date`. */
export function timeOf(
  time: { readonly seconds: bigint; readonly nanos: number } | undefined,
): bigint | undefined {
  if (time === undefined || time.seconds < MIN_SECONDS || time.seconds > MAX_SECONDS) return undefined;
  if (time.nanos < 0 || time.nanos > 999_999_999) return undefined;
  return time.seconds * 1_000_000_000n + BigInt(time.nanos);
}

type KeySets = ReadonlyMap<number, readonly string[]>;

function readKeySets({ keySets }: QueryPermissionContextsResponse): KeySets | undefined {
  const sets = new Map<number, readonly string[]>();
  for (const { id, keys } of keySets) {
    // JavaScript compares texts by UTF-16 unit, which is the order required.
    const sorted = keys.every((key, at) => at === 0 || keys[at - 1]! < key);
    if (id < 1 || id > MAX_KEY_SET_ID || sets.has(id) || !sorted) return undefined;
    sets.set(id, keys);
  }
  return sets;
}

/**
 * Whether two contexts have one anchor, or answer the same requested one. A
 * context counts from where its own anchors can be read, whatever else is in it.
 */
function repeatsAnchor(contexts: readonly PermissionContext[]): boolean {
  const anchors = new Set<string>();
  const requested = new Set<string>();
  for (const context of contexts) {
    const anchor = readAnchor(context.anchor);
    if (anchor === undefined) continue;
    if (anchors.has(anchor.path)) return true;
    anchors.add(anchor.path);
    const answers = context.requestedAnchors.map(readAnchor);
    if (answers.includes(undefined)) continue;
    const paths = new Set(answers.map((name) => name!.path));
    if (!paths.isDisjointFrom(requested)) return true;
    for (const path of paths) requested.add(path);
  }
  return false;
}

/** One error leaves out the context as a whole, since it shows a broken server. */
function readContext(
  api: Interpretation,
  keySets: KeySets,
  profile: Profile,
  message: PermissionContext,
): Context | undefined {
  const anchor = readAnchor(message.anchor);
  if (anchor === undefined || !isAnchor(api, anchor)) return undefined;
  for (const requested of message.requestedAnchors) {
    const name = readAnchor(requested);
    if (name === undefined || !isAnchor(api, name)) return undefined;
  }
  const claims = new Map<string, Claim[]>();
  for (const claim of message.claims) {
    const read = readClaim(profile, anchor, claim);
    const keys = keySets.get(claim.keySet);
    if (read === undefined || keys === undefined) return undefined;
    // A key that the client does not know could be of a newer server (§3.7).
    const known = keys.flatMap((key) => api.permissions.get(key) ?? []);
    if (known.length > 0 && !read.scopes.every((scope) => isScope(api, scope))) return undefined;
    for (const permission of known) {
      const others = claims.get(permission.key) ?? [];
      if (!isPossible(permission, read.claim, others)) return undefined;
      claims.set(permission.key, [...others, read.claim]);
    }
  }
  return { anchor, claims };
}

/** A scope or a hole, with what it says that its name is. */
interface ReadScope {
  readonly arm: "serviceRoot" | "resource" | "collection";
  readonly name: Name;
}

function readClaim(
  profile: Profile,
  anchor: Name,
  message: ClaimMessage,
): { claim: Claim; scopes: ReadScope[] } | undefined {
  const kind = kindOf(message.kind);
  const scope = readScope(message.scope);
  const holes = message.holes.map(readScope);
  if (kind === undefined || scope === undefined || !anchor.covers(scope.name)) return undefined;
  if (profile === Profile.GRANT_SHAPED && (kind !== "ALLOW" || holes.length > 0)) return undefined;
  const inside = holes.filter(
    (hole) => hole !== undefined && scope.name.covers(hole.name) && !hole.name.equals(scope.name),
  );
  if (inside.length < holes.length) return undefined;
  const region = new Region(scope.name, inside.map((hole) => hole!.name));
  return { claim: { kind, region }, scopes: [scope, ...inside.map((hole) => hole!)] };
}

/** Whether a claim fits a permission's names and what its context already says. */
function isPossible({ patterns }: Permission, claim: Claim, others: readonly Claim[]): boolean {
  const { scope, holes } = claim.region;
  return (
    [scope, ...holes].every((name) => patterns.some((pattern) => pattern.compatible(name))) &&
    !others.some(
      (other) =>
        other.kind !== claim.kind && other.region.intersection(claim.region)?.hasAny(patterns),
    )
  );
}

function kindOf(kind: Claim_Kind): Kind | undefined {
  switch (kind) {
    case Claim_Kind.ALLOW:
      return "ALLOW";
    case Claim_Kind.DENY:
      return "DENY";
    case Claim_Kind.CONDITIONAL:
      return "CONDITIONAL";
    default:
      return undefined;
  }
}

function readScope(message: Scope | Anchor | undefined): ReadScope | undefined {
  const target = message?.target;
  if (target?.case === undefined) return undefined;
  const name = target.case === "serviceRoot" ? Name.root : Name.parse(target.value);
  return name && { arm: target.case, name };
}

function readAnchor(message: Anchor | undefined): Name | undefined {
  return readScope(message)?.name;
}

function isAnchor(api: Interpretation, name: Name): boolean {
  return name.isRoot || api.isResource(name);
}

function isScope(api: Interpretation, { arm, name }: ReadScope): boolean {
  if (arm === "serviceRoot") return true;
  return arm === "resource" ? api.isResource(name) : api.isCollection(name);
}
