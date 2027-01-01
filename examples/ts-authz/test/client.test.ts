import assert from "node:assert/strict";
import { suite, test } from "node:test";
import {
  type Advice,
  Client,
  type Delivery,
  interpretDescriptors,
  interpretManifest,
  MalformedReply,
  Name,
  Profile,
  type Receipt,
  jsonRequest as json,
  type Ticket,
} from "../src/index.ts";
import type { QueryPermissionContextsResponse } from "../src/gen/authz/v1/permission_context_pb.ts";
import { about, api, fixture, name, optionPackage, reply, schema, service } from "./library.ts";

const NOW = 1_800_000_000_000_000_000n;
const NORTH = "branches/north";
const SOUTH = "branches/south";
const DUNE = "branches/north/shelves/fiction/books/dune";
const EMMA = "branches/south/shelves/fiction/books/emma";
const GET = `${service}/GetBook`;

const got = (sent: QueryPermissionContextsResponse): Delivery => ({ kind: "reply", reply: sent });
const accepted: Receipt = { kind: "accepted", outdated: false, discarded: 0 };

/** The verdict for getting a book. */
function read(advice: Advice, book = DUNE): string {
  const offer = advice.offer(GET, json({ name: book }));
  return offer.kind === "request" ? offer.verdict : offer.kind;
}

/** Query some anchors and answer at once. */
function load(client: Client, ...replies: readonly QueryPermissionContextsResponse[]): void {
  for (const sent of replies) {
    const anchors = sent.contexts.map(({ anchor }) =>
      anchor?.target.case === "resource" ? name(anchor.target.value) : Name.root,
    );
    const ticket = client.dispatch(anchors, sent.profile);
    assert.deepEqual(client.finish(ticket, got(sent), NOW), accepted);
  }
}

const reads = ["books.get"];
const root = { serviceRoot: {} };
/** All that a user may do who reads the north only. */
const north = {
  profile: "PROFILE_GRANT_SHAPED",
  keySets: [{ id: 1, keys: reads }],
  contexts: [
    { anchor: root, requestedAnchors: [root], claims: [{ scope: { resource: NORTH }, keySet: 1, kind: "ALLOW" }] },
  ],
};

suite("a single client", () => {
  const loaded = () => {
    const client = new Client(api);
    load(client, about("", reads));
    assert.equal(read(client.at(NOW)), "ALLOW");
    return client;
  };

  test("ignores whatever becomes of a query that a newer one replaced", () => {
    for (const late of [got(about("", [])), { kind: "failed" }, { kind: "malformed" }] as const) {
      const client = new Client(api);
      const first = client.dispatch();
      const second = client.dispatch();
      assert.equal(first.signal.aborted, true);
      assert.equal(second.signal.aborted, false);
      assert.deepEqual(client.finish(second, got(about("", reads)), NOW), accepted);
      assert.deepEqual(client.finish(first, late, NOW), { kind: "ignored" });
      assert.equal(read(client.at(NOW)), "ALLOW");
    }
  });

  test("keeps its evidence if no reply comes", () => {
    const client = loaded();
    const ticket = client.dispatch();
    assert.deepEqual(client.finish(ticket, { kind: "failed" }, NOW), { kind: "unchanged" });
    assert.equal(read(client.at(NOW)), "ALLOW");
    assert.deepEqual(client.finish(ticket, got(about("", [])), NOW), { kind: "ignored" });
  });

  test("drops its evidence after a reply that it cannot use", () => {
    const wrong = {
      MALFORMED: { kind: "malformed" },
      EXPIRED: got(about("", reads, { expireTime: "2027-01-15T08:00:00Z" })),
      WRONG_SERVICE: got({ ...about("", reads), service: "museum.example" }),
      WRONG_PROFILE: got(about("", reads, { kind: "CONDITIONAL" })),
      INCOMPLETE: got(about(NORTH, reads)),
    } as const;
    for (const [reason, delivery] of Object.entries(wrong)) {
      const client = loaded();
      assert.deepEqual(client.finish(client.dispatch(), delivery, NOW), { kind: "rejected", reason });
      assert.equal(read(client.at(NOW)), "UNLOADED", reason);
      // A later reply still cannot be older than what was seen before.
      assert.equal(client.dispatch().request.minSnapshotToken, "t1");
    }
  });

  test("forgets one user when another signs in during a query", () => {
    const client = loaded();
    client.learnAlias(name("branches/main"), name(NORTH));
    assert.equal(read(client.at(NOW), DUNE.replace("north", "main")), "ALLOW");
    const ticket = client.dispatch();
    client.signIn();
    assert.equal(ticket.signal.aborted, true);
    assert.deepEqual(client.finish(ticket, got(about("", reads)), NOW), { kind: "ignored" });
    assert.equal(read(client.at(NOW)), "UNLOADED");
    assert.equal(client.subject, undefined);
    assert.equal(client.dispatch().request.minSnapshotToken, "");
    load(client, about("", reads, { subject: "ben" }));
    assert.equal(client.subject, "ben");
    assert.equal(read(client.at(NOW), DUNE.replace("north", "main")), "ALLOW");
    load(client, about("", [], { subject: "ben" }));
    assert.equal(read(client.at(NOW), DUNE.replace("north", "main")), "UNLOADED");
  });

  test("learns only what an alias of this API can stand for", () => {
    const client = loaded();
    const main = DUNE.replace("north", "main");
    assert.throws(() => client.learnAlias(Name.root, name(NORTH)), RangeError);
    assert.throws(() => client.learnAlias(name("users/me"), name("users/ada")), RangeError);
    assert.throws(() => client.learnAlias(name("branches/main"), Name.root), RangeError);
    assert.equal(read(client.at(NOW)), "ALLOW");
    client.learnAlias(name("branches/main"), name(NORTH));
    // A hint for one request is newer than what was learned before.
    load(client, reply(north));
    const supplied = name("branches/main");
    const offer = (target: string) =>
      client.at(NOW).offer(GET, json({ name: main }), {
        hints: [{ kind: "resolved", supplied, target: name(target) }],
      });
    assert.deepEqual(offer(NORTH), { kind: "request", verdict: "ALLOW" });
    assert.deepEqual(offer(SOUTH), { kind: "request", verdict: "UNLOADED" });
    // One that leads nowhere says nothing of this request.
    assert.deepEqual(offer("users/ada"), { kind: "request", verdict: "DEFER" });
  });

  test("forgets what an alias stood for once the server answers somebody else", () => {
    for (const mode of ["single", "multi"] as const) {
      const client = new Client(api, mode);
      const learned = () => read(client.at(NOW), DUNE.replace("north", "main")) === "ALLOW";
      load(client, reply(north));
      assert.ok(!learned(), mode);
      client.learnAlias(name("branches/main"), name(NORTH));
      load(client, reply(north, { token: "t2" }));
      assert.ok(learned(), mode);
      load(client, reply(north, { token: "t3", subject: "ben" }));
      assert.equal(client.subject, "ben");
      assert.equal(read(client.at(NOW)), "ALLOW");
      assert.ok(!learned(), mode);
    }
  });

  test("forgets an alias of something that a release took away", () => {
    const client = loaded();
    const served = fixture("library.manifest.json").toString();
    client.learnAlias(name("branches/main"), name(NORTH));
    client.learnAlias(name(`${NORTH}/racks/mine`), name(`${NORTH}/shelves/fiction`));
    const renamed = interpretManifest(served.replaceAll("/shelves/", "/racks/"));
    client.refresh(renamed);
    load(client, about("", reads, { etag: renamed.etag }));
    assert.equal(read(client.at(NOW), "branches/main/racks/fiction/books/dune"), "ALLOW");
    assert.equal(read(client.at(NOW), `${NORTH}/racks/mine/books/dune`), "ALLOW");
  });

  test("loads again after the API changed", () => {
    const client = loaded();
    const before = client.dispatch();
    const changed = client.finish(before, got(about("", reads, { etag: '"2"' })), NOW);
    assert.deepEqual(changed, { kind: "accepted", outdated: true, discarded: 0 });
    const during = client.dispatch();
    client.refresh(interpretDescriptors(schema, service, { optionPackage, etag: '"2"' }));
    assert.deepEqual(client.finish(during, got(about("", reads)), NOW), { kind: "ignored" });
    assert.equal(read(client.at(NOW)), "UNLOADED");
    const after = client.finish(client.dispatch(), got(about("", reads, { etag: '"2"' })), NOW);
    assert.deepEqual(after, accepted);
  });

  test("learns the tag of descriptors that came without one", () => {
    const client = new Client(interpretDescriptors(schema, service, { optionPackage }));
    load(client, about("", reads, { etag: '"7"' }));
    const next = client.finish(client.dispatch(), got(about("", reads, { etag: '"8"' })), NOW);
    assert.equal(next.kind === "accepted" && next.outdated, true);
  });

  test("asks for the root alone", () => {
    const client = new Client(api);
    assert.throws(() => client.dispatch([name(NORTH)]), RangeError);
    assert.throws(() => client.dispatch([Name.root], Profile.SCOPED_CLAIMS), RangeError);
  });
});

suite("a multi client", () => {
  const multi = () => new Client(api, "multi");

  test("keeps the reply to each query, in any order", () => {
    const client = multi();
    const north = client.dispatch([name(NORTH)]);
    const south = client.dispatch([name(SOUTH)]);
    assert.deepEqual(client.finish(south, got(about(SOUTH, reads)), NOW), accepted);
    assert.deepEqual(client.finish(north, got(about(NORTH, reads)), NOW), accepted);
    assert.deepEqual([read(client.at(NOW)), read(client.at(NOW), EMMA)], ["ALLOW", "ALLOW"]);
  });

  test("refuses a reply that an accepted one overtook", () => {
    const client = multi();
    const late = client.dispatch([name(NORTH)]);
    load(client, about(NORTH, [], { token: "t2" }));
    const receipt = client.finish(late, got(about(NORTH, reads, { token: "t1" })), NOW);
    assert.deepEqual(receipt, { kind: "rejected", reason: "STALE_FLOOR" });
    assert.equal(read(client.at(NOW)), "UNLOADED");
  });

  test("allows a call with two targets only by one snapshot", () => {
    const move = json({ name: DUNE, destinationParent: "branches/south/shelves/fiction" });
    const verdict = (...tokens: readonly [string, string, ...string[]]) => {
      const client = multi();
      const keys = ["books.create", "books.move"];
      tokens.forEach((token, at) => {
        load(client, token === "" ? reply({ profile: "PROFILE_GRANT_SHAPED" }, { token: "t2" }) : about(at === 0 ? NORTH : SOUTH, keys, { token }));
      });
      return client.at(NOW).offer(`${service}/MoveBook`, move);
    };
    const request = (is: string) => ({ kind: "request", verdict: is });
    assert.deepEqual(verdict("t1", "t1"), request("ALLOW"));
    assert.deepEqual(verdict("t1", "t2"), request("UNLOADED"));
  });

  test("starts a new snapshot when a token returns after another", () => {
    const keys = ["books.create", "books.move"];
    const move = json({ name: DUNE, destinationParent: "branches/south/shelves/fiction" });
    const between = [
      about("branches/east", [], { token: "t2" }),
      // A reply without contexts still says that the policy moved on.
      reply({ profile: "PROFILE_GRANT_SHAPED" }, { token: "t2" }),
    ];
    for (const other of between) {
      const client = multi();
      load(client, about(NORTH, keys));
      assert.deepEqual(client.finish(client.dispatch(), got(other), NOW), accepted);
      load(client, about(SOUTH, keys));
      const offer = client.at(NOW).offer(`${service}/MoveBook`, move);
      assert.deepEqual(offer, { kind: "request", verdict: "UNLOADED" });
    }
  });

  test("lets the newest reply about a name decide, even once it expired", () => {
    const client = multi();
    load(client, about("", reads), about(NORTH, reads, { token: "t2", expireTime: "2027-01-15T08:00:01Z" }));
    const later = NOW + 1_000_000_000n;
    assert.equal(read(client.at(NOW)), "ALLOW");
    assert.equal(read(client.at(later)), "UNLOADED");
    assert.equal(read(client.at(later), EMMA), "ALLOW");
    client.evictExpired(later);
    assert.equal(read(client.at(later)), "UNLOADED", "the older reply must not count again");
    client.retainSlots(1);
    assert.equal(read(client.at(later), EMMA), "UNLOADED");
    assert.equal(read(client.at(NOW)), "ALLOW");
  });

  test("replaces an older reply about names above or at an anchor", () => {
    const client = multi();
    load(client, about(NORTH, reads), about("", [], { token: "t2" }));
    assert.equal(read(client.at(NOW)), "UNLOADED");
  });

  test("starts anew if a reply is for another user", () => {
    const client = multi();
    load(client, about(NORTH, reads));
    const waiting = client.dispatch([name(SOUTH)]);
    load(client, about(SOUTH, reads, { subject: "ben" }));
    assert.equal(waiting.signal.aborted, true);
    assert.equal(client.subject, "ben");
    assert.deepEqual([read(client.at(NOW)), read(client.at(NOW), EMMA)], ["UNLOADED", "ALLOW"]);
  });

  test("keeps its evidence after a reply that it cannot use", () => {
    const client = multi();
    load(client, about(NORTH, reads));
    const receipt = client.finish(client.dispatch([name(NORTH)]), { kind: "malformed" }, NOW);
    assert.deepEqual(receipt, { kind: "rejected", reason: "MALFORMED" });
    assert.equal(read(client.at(NOW)), "ALLOW");
  });

  test("lists the methods that work throughout a resource", () => {
    const client = multi();
    load(client, about(NORTH, ["books.get", "books.list", "books.update"]));
    const usable = ["GetBook", "ListBooks", "UpdateBook", "BatchGetBooks", "BatchUpdateBooks", "WatchBook"];
    const names = usable.map((rpc) => `${service}/${rpc}`);
    assert.deepEqual(client.at(NOW).usableAt(name("branches/north/shelves/fiction")), names);
    const ceiling = { entries: [{ resourceType: "*", accessClass: "READ" }] } as const;
    const readable = names.filter((rpc) => !rpc.includes("Update"));
    assert.deepEqual(client.at(NOW).usableAt(name("branches/north/shelves/fiction"), ceiling), readable);
    assert.deepEqual(client.at(NOW).usableAt(name("branches/south/shelves/fiction")), []);
  });

  test("can leave out the proofs of a higher profile", () => {
    const client = multi();
    load(client, about(NORTH, reads, { kind: "DENY" }));
    assert.equal(read(client.at(NOW)), "DENY_POLICY");
    assert.equal(read(client.at(NOW).withProfile(Profile.GRANT_SHAPED)), "UNLOADED");
  });

  test("checks what it asks for", () => {
    const client = multi();
    assert.throws(() => client.dispatch([]), RangeError);
    assert.throws(() => client.dispatch([name(NORTH), name(NORTH)]), RangeError);
    assert.throws(() => client.dispatch([name("museums/1")]), RangeError);
  });
});

suite("evidence", () => {
  test("expires to the nanosecond", () => {
    const client = new Client(api);
    const expireTime = "2027-01-15T08:00:00.000000001Z";
    const receipt = client.finish(client.dispatch(), got(about("", reads, { expireTime })), NOW);
    assert.deepEqual(receipt, accepted);
    assert.equal(read(client.at(NOW)), "ALLOW");
    assert.equal(read(client.at(NOW + 1n)), "UNLOADED");
    const late = client.finish(client.dispatch(), got(about("", reads, { expireTime })), NOW + 1n);
    assert.deepEqual(late, { kind: "rejected", reason: "EXPIRED" });
  });

  test("leaves out a context with an error in it", () => {
    const client = new Client(api, "multi");
    const sent = reply({
      profile: "PROFILE_GRANT_SHAPED",
      keySets: [{ id: 1, keys: reads }],
      contexts: [NORTH, SOUTH].map((resource, at) => ({
        anchor: { resource },
        requestedAnchors: [{ resource }],
        // The second claim is about a name outside of its anchor.
        claims: [{ scope: { resource: at === 0 ? NORTH : "branches/east" }, keySet: 1, kind: "ALLOW" }],
      })),
    });
    const receipt = client.finish(client.dispatch([name(NORTH), name(SOUTH)]), got(sent), NOW);
    assert.deepEqual(receipt, { kind: "accepted", outdated: false, discarded: 1 });
    assert.deepEqual([read(client.at(NOW)), read(client.at(NOW), EMMA)], ["ALLOW", "UNLOADED"]);
  });

  test("takes a hint for one offer and an alias until the next sign-in", () => {
    const client = new Client(api, "multi");
    load(client, about(NORTH, reads));
    const latest = json({ name: DUNE.replace("dune", "latest") });
    const supplied = name(DUNE.replace("dune", "latest"));
    const offer = (hints: NonNullable<Parameters<Advice["offer"]>[2]>["hints"] = []) =>
      client.at(NOW).offer(GET, latest, { hints });
    const verdict = (is: string) => ({ kind: "request", verdict: is });
    assert.deepEqual(offer([{ kind: "resolved", supplied, target: name(EMMA) }]), verdict("UNLOADED"));
    assert.deepEqual(offer([{ kind: "inPlace", supplied }]), verdict("ALLOW"));
    assert.deepEqual(offer([{ kind: "unknown", supplied }]), verdict("UNLOADED"));
    assert.deepEqual(offer(), verdict("ALLOW"));
  });
});

suite("load", () => {
  const send = about("", reads);
  const clock = () => NOW;

  test("tells a reply that cannot be read from one that never came", async () => {
    const client = new Client(api);
    assert.deepEqual(await client.load(async () => send, undefined, undefined, clock), accepted);
    const fails = await client.load(() => Promise.reject(new Error("503")), undefined, undefined, clock);
    assert.deepEqual(fails, { kind: "unchanged" });
    assert.equal(read(client.at(NOW)), "ALLOW");
    const garbled = () => Promise.reject(new MalformedReply("not JSON"));
    const malformed = await client.load(garbled, undefined, undefined, clock);
    assert.deepEqual(malformed, { kind: "rejected", reason: "MALFORMED" });
    assert.equal(read(client.at(NOW)), "UNLOADED");
  });

  test("aborts the request of a query that is replaced", async () => {
    const client = new Client(api);
    const seen: AbortSignal[] = [];
    const slow = (_: Ticket["request"], signal: AbortSignal) =>
      new Promise<QueryPermissionContextsResponse>((_resolve, reject) => {
        seen.push(signal);
        signal.addEventListener("abort", () => reject(signal.reason));
      });
    const first = client.load(slow, undefined, undefined, clock);
    assert.deepEqual(await client.load(async () => send, undefined, undefined, clock), accepted);
    assert.deepEqual(await first, { kind: "ignored" });
    assert.equal(seen[0]?.aborted, true);
    assert.equal(read(client.at(NOW)), "ALLOW");
  });
});
