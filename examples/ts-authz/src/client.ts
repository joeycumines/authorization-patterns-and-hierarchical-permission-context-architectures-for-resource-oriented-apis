// The permissions that a client has loaded for one API and one user (§4.4).

import { create } from "@bufbuild/protobuf";
import { Advice, type Frame } from "./advice.ts";
import type { Hint } from "./bind.ts";
import { type Context, type Evidence, readReply, type Rejection } from "./evidence.ts";
import {
  Profile,
  type QueryPermissionContextsRequest,
  QueryPermissionContextsRequestSchema,
  type QueryPermissionContextsResponse,
} from "./gen/authz/v1/permission_context_pb.ts";
import type { Interpretation } from "./interpretation.ts";
import { Name } from "./name.ts";

const MAX_ANCHORS = 1024;

/**
 * A `single` client keeps one reply about everything, and fetches one at a
 * time. That is enough for an API that only grants. A `multi` client keeps
 * what overlapping queries about different resources return.
 */
export type Mode = "single" | "multi";

/** One query on its way. Each ticket ends with one `finish`. */
export class Ticket {
  readonly request: QueryPermissionContextsRequest;
  readonly #controller = new AbortController();

  constructor(request: QueryPermissionContextsRequest) {
    this.request = request;
  }

  /** Aborts when the reply can no longer be of use. */
  get signal(): AbortSignal {
    return this.#controller.signal;
  }

  abandon(): void {
    this.#controller.abort();
  }
}

/** How a query ended. */
export type Delivery =
  | { readonly kind: "reply"; readonly reply: QueryPermissionContextsResponse }
  /** A successful reply that cannot be decoded. */
  | { readonly kind: "malformed" }
  /** No reply, or an error that says nothing about permissions. */
  | { readonly kind: "failed" };

/** Why a reply is of no use. */
export type Refusal = Rejection | "STALE_FLOOR" | "INCOMPLETE";

/** What came of a delivery. */
export type Receipt =
  | {
      readonly kind: "accepted";
      /** The API changed. Load its interpretation again, and then `refresh`. */
      readonly outdated: boolean;
      /** How many contexts had errors in them. */
      readonly discarded: number;
    }
  /** The query was abandoned, so nothing changed. */
  | { readonly kind: "ignored" }
  /** Without a reply, the evidence stays until it expires. */
  | { readonly kind: "unchanged" }
  /** The reply is of no use. A `single` client then has no evidence left. */
  | { readonly kind: "rejected"; readonly reason: Refusal };

/**
 * Sends a query. It rejects with a `MalformedReply` if the reply cannot be read,
 * and with an `HttpError` of 401 or 403 if the server no longer knows the user.
 */
export type Transport = (
  request: QueryPermissionContextsRequest,
  signal: AbortSignal,
) => Promise<QueryPermissionContextsResponse>;

/** A successful reply that cannot be decoded. */
export class MalformedReply extends Error {
  override name = "MalformedReply";
}

/** A reply that proves nothing, such as one that is no longer valid. */
export class RejectedReply extends Error {
  override name = "RejectedReply";
  readonly reason: Refusal;

  constructor(reason: Refusal) {
    super(`permission query: ${reason}`);
    this.reason = reason;
  }
}

export class Client {
  readonly mode: Mode;
  #api: Interpretation;
  /** The tag of the descriptors that `#api` is made from. */
  #etag: string;
  #fetches = new Set<Ticket>();
  #history: readonly Frame[] = [];
  #nextSlot = 0;
  #subject: string | undefined;
  /** The last accepted token. It outlives the evidence, but not the user. */
  #floor = "";
  #aliases = new Map<string, Hint & { readonly kind: "resolved" }>();

  constructor(api: Interpretation, mode: Mode = "single") {
    this.#api = api;
    this.#etag = api.etag;
    this.mode = mode;
  }

  get api(): Interpretation {
    return this.#api;
  }

  /** Whom the server answered, once it did. */
  get subject(): string | undefined {
    return this.#subject;
  }

  /** When the first of the evidence that is still valid ends. */
  expires(now: bigint): bigint | undefined {
    const ends = this.#history.map(({ expires }) => expires).filter((expires) => expires > now);
    return ends.length === 0 ? undefined : ends.reduce((one, other) => (one < other ? one : other));
  }

  /** Start a query. A `single` client gives up the one before it. */
  dispatch(anchors: readonly Name[] = [Name.root], maximum: Profile = Profile.GRANT_SHAPED): Ticket {
    const isRoot = anchors.length === 1 && anchors[0]!.isRoot && maximum === Profile.GRANT_SHAPED;
    if (this.mode === "single" && !isRoot) throw new RangeError("a single client loads the root");
    if (anchors.length < 1 || anchors.length > MAX_ANCHORS) throw new RangeError("1 to 1024 anchors");
    if (new Set(anchors.map(({ path }) => path)).size < anchors.length) {
      throw new RangeError("an anchor is given twice");
    }
    const other = anchors.find((anchor) => !anchor.isRoot && !this.#api.isResource(anchor));
    if (other !== undefined) throw new RangeError(`${other} is not a resource of this API`);
    if (this.mode === "single") this.#abandon();
    const ticket = new Ticket(
      create(QueryPermissionContextsRequestSchema, {
        service: this.#api.service,
        anchors: anchors.map((anchor) =>
          anchor.isRoot
            ? { target: { case: "serviceRoot" as const, value: {} } }
            : { target: { case: "resource" as const, value: anchor.path } },
        ),
        maxProfile: maximum,
        minSnapshotToken: this.#floor,
      }),
    );
    this.#fetches.add(ticket);
    return ticket;
  }

  finish(ticket: Ticket, delivery: Delivery, now: bigint): Receipt {
    if (!this.#fetches.delete(ticket)) return { kind: "ignored" };
    if (delivery.kind === "failed") return { kind: "unchanged" };
    const { maxProfile, minSnapshotToken } = ticket.request;
    const evidence =
      delivery.kind === "malformed"
        ? "MALFORMED"
        : readReply(this.#api, delivery.reply, maxProfile, now);
    if (typeof evidence === "string") return this.#reject(evidence);
    const switched = this.#subject !== undefined && this.#subject !== evidence.subject;
    if (this.mode === "single") {
      if (!evidence.complete) return this.#reject("INCOMPLETE");
      this.#history = [];
      if (switched) this.#aliases.clear();
    } else {
      // Another reply arrived since the query was sent, so this one is older,
      // unless it is of the same snapshot.
      const isLate = this.#floor !== "" && this.#floor !== minSnapshotToken;
      if (isLate && (switched || this.#floor !== evidence.token)) return this.#reject("STALE_FLOOR");
      // What is on its way could switch the user back.
      if (switched) {
        this.invalidate();
        this.#aliases.clear();
      }
    }
    return this.#install(evidence);
  }

  /** Query, wait for the reply and keep it. */
  async load(
    send: Transport,
    anchors?: readonly Name[],
    maximum?: Profile,
    clock: () => bigint = systemTime,
  ): Promise<Receipt> {
    const ticket = this.dispatch(anchors, maximum);
    let delivery: Delivery;
    try {
      delivery = { kind: "reply", reply: await send(ticket.request, ticket.signal) };
    } catch (error) {
      delivery = { kind: error instanceof MalformedReply ? "malformed" : "failed" };
    }
    return this.finish(ticket, delivery, clock());
  }

  /**
   * What to offer at a time. Without one it is the time at each question, so the
   * advice offers nothing more once the evidence has expired (§3.8).
   */
  at(now?: bigint): Advice {
    const clock = now === undefined ? systemTime : () => now;
    return new Advice(this.#api, this.#history, clock, [...this.#aliases.values()]);
  }

  /**
   * Call this when the server denies something. It drops all evidence and all
   * queries on their way, which could be from before the permission was lost.
   */
  invalidate(): void {
    this.#abandon();
    this.#history = [];
  }

  /** Another user signed in, or the same one again. */
  signIn(): void {
    this.invalidate();
    this.#subject = undefined;
    this.#floor = "";
    this.#aliases.clear();
  }

  /** The API changed. Its permissions have to be loaded again. */
  refresh(api: Interpretation): void {
    if (api.service !== this.#api.service) throw new RangeError(`${api.service} is another API`);
    this.invalidate();
    this.#api = api;
    this.#etag = api.etag;
    for (const [supplied, { target }] of this.#aliases) {
      if (!api.isResource(target)) this.#aliases.delete(supplied);
    }
  }

  /**
   * Remember what an alias such as `users/me` stands for, until somebody else is
   * signed in. An alias whose target can change, such as `revisions/latest`, is a
   * hint for one offer instead (§3.4).
   */
  learnAlias(supplied: Name, target: Name): void {
    if (supplied.isRoot) throw new RangeError("the root is no alias");
    if (!this.#api.isResource(target)) throw new RangeError(`${target} is not a resource of this API`);
    this.#aliases.set(supplied.path, { kind: "resolved", supplied, target });
  }

  /**
   * Drop the oldest snapshots, up to the first with a reply that is still
   * valid. An expired one between valid ones stays, because dropping it would
   * bring back what the ones before it say.
   */
  evictExpired(now: bigint): void {
    const live = this.#history.find(({ expires }) => expires > now);
    this.#history = this.#history.filter(({ slot }) => live !== undefined && slot >= live.slot);
  }

  /** Keep only the newest snapshots. */
  retainSlots(count: number): void {
    const slots = [...new Set(this.#history.map(({ slot }) => slot))];
    const dropped = new Set(slots.slice(0, Math.max(0, slots.length - count)));
    this.#history = this.#history.filter(({ slot }) => !dropped.has(slot));
  }

  #abandon(): void {
    for (const ticket of this.#fetches) ticket.abandon();
    this.#fetches.clear();
  }

  #reject(reason: Refusal): Receipt {
    if (this.mode === "single") this.#history = [];
    return { kind: "rejected", reason };
  }

  #install(evidence: Evidence): Receipt {
    const { token, etag, contexts, discarded } = evidence;
    const slot = this.#slotOf(token);
    this.#subject = evidence.subject;
    this.#floor = token;
    if (contexts.length > 0) {
      const { expires, profile } = evidence;
      const older = this.#history.map((frame) => withoutReplaced(frame, slot, contexts));
      this.#history = [
        ...older.filter((frame) => frame.contexts.length > 0),
        { slot, token, expires, profile, contexts },
      ];
    }
    if (this.#etag === "") this.#etag = etag;
    return { kind: "accepted", outdated: this.#etag !== etag, discarded };
  }

  /**
   * A reply belongs to the last snapshot only if it directly continues it. A
   * token that returns after another one starts a new snapshot.
   */
  #slotOf(token: string): number {
    const last = this.#history.at(-1);
    const continues = this.#floor === token && last?.token === token && last.slot === this.#nextSlot - 1;
    return continues ? last.slot : this.#nextSlot++;
  }
}

/** What is left of an older reply once a newer one is about some of its names. */
function withoutReplaced(frame: Frame, slot: number, newer: readonly Context[]): Frame {
  const contexts = frame.contexts.filter(
    ({ anchor }) =>
      !newer.some((context) =>
        frame.slot === slot ? context.anchor.equals(anchor) : context.anchor.covers(anchor),
      ),
  );
  return { ...frame, contexts };
}

/**
 * Advice from one reply about the root, for a host that keeps no state. It
 * throws a `RejectedReply` if the reply is not a complete one that only grants.
 * The API changed if `reply.descriptorEtag` is not the tag of `api`.
 */
export function adviseOnce(
  api: Interpretation,
  reply: QueryPermissionContextsResponse,
  now: bigint = systemTime(),
): Advice {
  const client = new Client(api);
  const receipt = client.finish(client.dispatch(), { kind: "reply", reply }, now);
  if (receipt.kind === "rejected") throw new RejectedReply(receipt.reason);
  return client.at(now);
}

/** The time in nanoseconds since 1970. */
export function systemTime(): bigint {
  return BigInt(Date.now()) * 1_000_000n;
}
