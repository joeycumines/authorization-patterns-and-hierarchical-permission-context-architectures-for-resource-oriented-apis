import assert from "node:assert/strict";
import { suite, test, type TestContext } from "node:test";
import {
  HttpError,
  type Interpretation,
  interpretDescriptors,
  interpretManifest,
  jsonRequest,
  PermissionStore,
  Profile,
  RejectedReply,
  type StoreOptions,
  type Transport,
} from "../src/index.ts";
import { about, api, fixture, name, optionPackage, reply, type ReplyOptions, schema, service } from "./library.ts";

const MINUTE = 60_000;
const SHELF = "branches/north/shelves/fiction";
type Asked = Parameters<Transport>[0];
type Answer = (asked: Asked, signal: AbortSignal) => ReturnType<Transport>;

/** Lets everything happen that does not wait for a timer. */
const settle = () => new Promise<void>((resolve) => setImmediate(resolve));

/** An interface with one button, for getting a book of the shelf. */
function open(t: TestContext, options: Partial<StoreOptions> = {}) {
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: Date.parse("2027-01-01T00:00:00Z") });
  const asked: Asked[] = [];
  const errors: unknown[] = [];
  const shown: string[] = [];
  const transport: Transport = (request, signal) => {
    asked.push(request);
    return app.answer(request, signal);
  };
  const app = {
    asked,
    errors,
    /** What the button showed, one after the other. */
    shown,
    /** What the server says to the next query, and to those after it. */
    answer: (async () => allowed()) as Answer,
    store: new PermissionStore({ api, transport, report: (error) => errors.push(error), ...options }),
    async pass(milliseconds: number) {
      t.mock.timers.tick(milliseconds);
      await settle();
    },
  };
  const render = () => {
    if (app.store.isLoading) return;
    const offer = app.store.advice.offer(`${service}/GetBook`, jsonRequest({ name: `${SHELF}/books/dune` }));
    const verdict = offer.kind === "request" ? offer.verdict : offer.kind;
    if (shown.at(-1) !== verdict) shown.push(verdict);
  };
  render();
  app.store.subscribe(render);
  t.after(() => app.store.close());
  return app;
}

/** A reply that holds for a minute. */
function allowed(options: ReplyOptions & { readonly anchor?: string; readonly keys?: readonly string[] } = {}) {
  const { anchor = "", keys = ["books.get"], ...rest } = options;
  return about(anchor, keys, { expireTime: new Date(Date.now() + MINUTE).toISOString(), ...rest });
}

const fails: Answer = async () => {
  throw new HttpError("permission query", 503);
};

suite("a permission store", () => {
  test("shows what the user may do, and asks again before that ends", async (t) => {
    const app = open(t);
    await app.pass(10 * MINUTE);
    assert.equal(app.asked.length, 0);
    await app.store.refresh();
    const { advice } = app.store;
    await app.pass(30_000);
    assert.equal(app.store.advice, advice, "nothing changed");
    await app.pass(20_000);
    assert.equal(app.asked.length, 2);
    await app.pass(50_000);
    assert.deepEqual([app.asked.length, app.shown], [3, ["UNLOADED", "ALLOW"]]);
  });

  test("keeps what it knows without a server, but not for longer than it holds", async (t) => {
    const app = open(t);
    await app.store.refresh();
    app.answer = fails;
    await app.pass(50_000);
    assert.deepEqual(app.shown, ["UNLOADED", "ALLOW"]);
    await app.pass(10_000);
    assert.deepEqual(app.shown, ["UNLOADED", "ALLOW", "UNLOADED"]);
    const before = app.asked.length;
    for (let second = 0; second < 600; second++) await app.pass(1_000);
    assert.ok(app.asked.length - before <= 15, `asked ${app.asked.length - before} times in ten minutes`);
    assert.ok(app.errors.length > 0 && app.errors.every((error) => error instanceof HttpError));
    app.answer = async () => allowed();
    await app.pass(MINUTE);
    assert.equal(app.shown.at(-1), "ALLOW");
  });

  test("offers nothing after a refusal until it asked again", async (t) => {
    const app = open(t);
    await app.store.refresh();
    const late = Promise.withResolvers<Awaited<ReturnType<Transport>>>();
    app.answer = () => late.promise;
    void app.store.refresh();
    app.answer = async () => allowed({ token: "t2" });
    // Two calls were refused, while a query from before was on its way.
    const { advice } = app.store;
    const asked = [app.store.denied(), app.store.denied()];
    assert.ok(app.store.isLoading);
    assert.notEqual(app.store.advice, advice);
    assert.deepEqual(app.store.advice.discover(), []);
    await Promise.all(asked);
    assert.ok(!app.store.isLoading);
    app.answer = async () => allowed({ token: "t3", keys: ["shelves.get"] });
    await app.store.denied();
    late.resolve(allowed());
    await settle();
    assert.deepEqual(app.shown, ["UNLOADED", "ALLOW", "UNLOADED"]);
    assert.deepEqual([app.asked.length, app.errors.length], [4, 0]);
    assert.equal(app.asked[2]?.minSnapshotToken, "t1");
  });

  test("shows nothing of one user to the next", async (t) => {
    const app = open(t);
    await app.store.refresh();
    app.answer = async () => allowed({ subject: "ben", token: "t2", keys: [] });
    await app.store.signIn();
    assert.deepEqual(app.shown, ["UNLOADED", "ALLOW", "UNLOADED"]);
    assert.equal(app.asked[1]?.minSnapshotToken, "");
  });

  test("loads an API again that changed, and shows the old one until then", async (t) => {
    const next: Interpretation = interpretDescriptors(schema, service, { optionPackage, etag: '"2"' });
    let loads = 0;
    let serves = next;
    const app = open(t, { reload: async () => (loads++, serves) });
    await app.store.refresh();
    app.answer = async () => allowed({ etag: '"2"' });
    await app.store.refresh();
    assert.deepEqual([loads, app.asked.length, app.store.api], [1, 3, next]);
    // A release rolls out, and another server still has the version before it.
    app.answer = async () => allowed({ etag: '"1"' });
    await app.store.refresh();
    assert.deepEqual([loads, app.asked.length, app.store.api], [2, 4, next]);
    // Now each of them says that the other version is the one to load.
    serves = api;
    app.answer = async () => allowed({ etag: app.store.api === api ? '"2"' : '"1"' });
    await app.store.refresh();
    assert.deepEqual([loads, app.asked.length, app.store.api], [3, 6, api]);
    assert.deepEqual([app.shown, app.errors], [["UNLOADED", "ALLOW"], []]);
  });

  test("asks about a resource for as long as it is shown", async (t) => {
    const app = open(t, { mode: "multi" });
    app.answer = async (asked) => {
      const isShown = asked.anchors.some(({ target }) => target.case === "resource" && target.value === SHELF);
      return allowed(isShown ? { anchor: SHELF, token: "t2" } : { keys: [] });
    };
    await app.store.refresh();
    const stops = [app.store.watch(name(SHELF)), app.store.watch(name(SHELF))];
    await settle();
    assert.deepEqual(app.shown, ["UNLOADED", "ALLOW"]);
    assert.equal(app.asked.at(-1)?.maxProfile, Profile.SCOPED_CLAIMS);
    stops[0]!();
    stops[0]!();
    await app.store.refresh();
    assert.equal(app.asked.at(-1)?.anchors.length, 2);
    stops[1]!();
    await app.store.refresh();
    assert.equal(app.asked.at(-1)?.anchors.length, 1);
    assert.throws(() => app.store.watch(name("movies/dune")), RangeError);
    assert.throws(() => new PermissionStore({ api, transport: fails }).watch(name(SHELF)), RangeError);
  });

  test("no longer asks about a resource that a release took away", async (t) => {
    const served = fixture("library.manifest.json").toString();
    const renamed = interpretManifest(served.replaceAll("/shelves/", "/racks/"));
    const app = open(t, { mode: "multi", reload: async () => renamed });
    app.store.watch(name(SHELF));
    await settle();
    assert.equal(app.asked.at(-1)?.anchors.length, 2);
    app.answer = async () => allowed({ etag: renamed.etag });
    await app.store.refresh();
    assert.deepEqual([app.asked.at(-1)?.anchors.length, app.errors], [1, []]);
  });

  test("asks again later if a reply said nothing", async (t) => {
    const app = open(t, { mode: "multi" });
    app.answer = async () => ({ ...allowed(), contexts: [] });
    await app.store.refresh();
    app.answer = async () => allowed();
    await app.pass(MINUTE);
    assert.deepEqual([app.asked.length, app.shown], [2, ["UNLOADED", "ALLOW"]]);
  });

  test("shows an answer though another question came up", async (t) => {
    const app = open(t, { mode: "multi" });
    const later = Promise.withResolvers<Awaited<ReturnType<Transport>>>();
    const first = app.store.refresh();
    app.answer = () => later.promise;
    app.store.watch(name(SHELF));
    await settle();
    assert.deepEqual([app.asked.length, app.shown], [2, ["UNLOADED", "ALLOW"]]);
    later.resolve(allowed());
    await first;
  });

  test("is no longer loading once it gave up for now", async (t) => {
    const app = open(t);
    app.answer = fails;
    const asked = app.store.refresh();
    assert.ok(app.store.isLoading);
    let isLoading = true;
    app.store.subscribe(() => (isLoading = app.store.isLoading));
    await asked;
    assert.ok(!isLoading);
  });

  test("does not wait for an answer that never comes", async (t) => {
    const app = open(t);
    const signals: AbortSignal[] = [];
    app.answer = (_, signal) => (signals.push(signal), new Promise(() => {}));
    void app.store.refresh();
    await app.pass(29_000);
    void app.store.refresh();
    assert.deepEqual([app.asked.length, app.store.isLoading, app.errors.length], [1, true, 0]);
    app.answer = async () => allowed();
    await app.pass(1_000);
    assert.deepEqual([signals[0]?.aborted, app.errors.length], [true, 1]);
    assert.deepEqual([app.asked.length, app.shown], [2, ["UNLOADED", "ALLOW"]]);
  });

  test("goes on while an API is loaded, however long that takes", async (t) => {
    const signals: AbortSignal[] = [];
    const app = open(t, { reload: (signal) => (signals.push(signal), new Promise(() => {})) });
    app.answer = async () => allowed({ etag: '"2"' });
    void app.store.refresh();
    await settle();
    assert.deepEqual([signals.length, app.shown, app.store.isLoading], [1, ["UNLOADED", "ALLOW"], false]);
    app.answer = async () => allowed({ subject: "ben", token: "t2", keys: [], etag: '"2"' });
    void app.store.signIn();
    await settle();
    assert.deepEqual([signals.length, app.asked.length, app.shown.at(-1)], [1, 2, "UNLOADED"]);
    await app.pass(30_000);
    assert.deepEqual([signals[0]?.aborted, app.errors.length], [true, 1]);
    app.answer = async () => allowed({ token: "t3", etag: '"2"' });
    void app.store.refresh();
    await settle();
    assert.deepEqual([signals.length, app.asked.length], [2, 3]);
    app.store.close();
    await settle();
    assert.deepEqual([signals[1]?.aborted, app.errors.length], [true, 1]);
  });

  test("loads descriptors again that have no tag", async (t) => {
    const load = () => interpretDescriptors(schema, service, { optionPackage });
    const next = load();
    let loads = 0;
    const app = open(t, { api: load(), reload: async () => (loads++, next) });
    await app.store.refresh();
    assert.equal(loads, 0);
    app.answer = async () => allowed({ etag: '"2"' });
    await app.store.refresh();
    assert.deepEqual([loads, app.store.api], [1, next]);
    await app.store.refresh();
    assert.deepEqual([loads, app.shown], [1, ["UNLOADED", "ALLOW"]]);
  });

  test("keeps what it knows if it cannot ask about the API that it loaded again", async (t) => {
    const next = interpretDescriptors(schema, service, { optionPackage, etag: '"2"' });
    const app = open(t, { reload: async () => ((app.answer = fails), next) });
    app.answer = async () => allowed({ etag: '"2"' });
    await app.store.refresh();
    assert.deepEqual([app.store.api, app.asked.length, app.errors.length], [next, 2, 1]);
    assert.deepEqual([app.shown, app.store.isLoading], [["UNLOADED", "ALLOW"], false]);
    await app.pass(MINUTE);
    assert.deepEqual(app.shown, ["UNLOADED", "ALLOW", "UNLOADED"]);
  });

  test("a refusal counts for what it knew before a release too", async (t) => {
    const next = interpretDescriptors(schema, service, { optionPackage, etag: '"2"' });
    const app = open(t, { reload: async () => ((app.answer = fails), next) });
    app.answer = async () => allowed({ etag: '"2"' });
    await app.store.refresh();
    await app.store.denied();
    assert.deepEqual(app.shown, ["UNLOADED", "ALLOW", "UNLOADED"]);
  });

  test("keeps nothing from before a release once a reply says otherwise", async (t) => {
    const next = interpretDescriptors(schema, service, { optionPackage, etag: '"2"' });
    const expireTime = "2027-01-01T00:01:00Z";
    const nothing = (profile: string, subject: string) => async () =>
      reply({ profile, contexts: [] }, { etag: '"2"', token: "t2", expireTime, subject });
    for (const [mode, what, answer] of [
      ["single", "nothing complete", nothing("PROFILE_GRANT_SHAPED", "ada")],
      ["single", "something expired", async () => allowed({ etag: '"2"', expireTime: "2026-12-31T00:00:00Z" })],
      ["single", "no reply at all", async () => undefined as unknown as Awaited<ReturnType<Transport>>],
      ["multi", "nothing of somebody else", nothing("PROFILE_SCOPED_CLAIMS", "ben")],
    ] as const) {
      await t.test(`${mode}: ${what}`, async (t) => {
        const app = open(t, { mode, reload: async () => ((app.answer = answer), next) });
        app.answer = async () => allowed({ etag: '"2"' });
        await app.store.refresh();
        assert.equal(app.store.api, next);
        assert.deepEqual(app.shown.slice(-2), ["ALLOW", "UNLOADED"]);
      });
    }
  });

  test("offers nothing after a fault of its own parts, and asks again", async (t) => {
    const app = open(t);
    await app.store.refresh();
    assert.equal(app.shown.at(-1), "ALLOW");
    app.answer = async () => ({ expireTime: 1 }) as unknown as Awaited<ReturnType<Transport>>;
    await app.store.refresh();
    assert.equal(app.errors.length, 1);
    assert.deepEqual(app.store.advice.discover(), []);
    assert.notEqual(app.shown.at(-1), "ALLOW");
    app.answer = async () => allowed();
    await app.pass(MINUTE);
    assert.equal(app.shown.at(-1), "ALLOW");
    assert.equal(app.errors.length, 1);
  });

  test("offers nothing that has ended, though no timer ran", async (t) => {
    const app = open(t);
    await app.store.refresh();
    const { advice } = app.store;
    assert.ok(advice.discover().length > 0);
    // A computer that sleeps runs no timers, and its clock goes on.
    const wakes = Date.now() + 2 * MINUTE;
    t.mock.method(Date, "now", () => wakes);
    assert.deepEqual([app.store.advice, advice.discover()], [advice, []]);
  });

  test("offers nothing to somebody whom the server no longer knows", async (t) => {
    const app = open(t);
    for (const [status, isKnown] of [[503, true], [403, false], [401, false]] as const) {
      app.answer = async () => allowed();
      await app.store.refresh();
      app.answer = async () => {
        throw new HttpError("permission query", status);
      };
      await app.store.refresh();
      assert.equal(app.store.advice.discover().length > 0, isKnown, `${status}`);
      assert.ok(!app.store.isLoading);
    }
  });

  test("says for which names it still waits", async (t) => {
    const app = open(t, { mode: "multi" });
    app.answer = async () => allowed({ keys: [] });
    await app.store.refresh();
    const shelf = name(SHELF);
    assert.ok(!app.store.isWaitingFor(shelf));
    app.store.watch(shelf);
    assert.deepEqual([app.store.isWaitingFor(shelf), app.store.isLoading], [true, false]);
    await settle();
    assert.ok(!app.store.isWaitingFor(shelf));
    void app.store.refresh();
    assert.ok(!app.store.isWaitingFor(shelf), "it knows something, and asks again");
    await settle();
    app.answer = fails;
    void app.store.denied();
    assert.ok(app.store.isWaitingFor(shelf));
    await settle();
    assert.ok(!app.store.isWaitingFor(shelf), "it gave up for now");
  });

  test("goes on though nobody can report what failed", async (t) => {
    const report = () => {
      throw new Error("no report");
    };
    const log = t.mock.method(console, "error", () => {});
    const app = open(t, { report });
    app.answer = fails;
    await app.store.refresh();
    app.answer = async () => allowed();
    await app.pass(MINUTE);
    assert.deepEqual([log.mock.callCount(), app.shown], [1, ["UNLOADED", "ALLOW"]]);
  });

  test("goes on after a listener that fails, and stops once it is closed", async (t) => {
    const app = open(t);
    const broken = new Error("broken");
    const stop = app.store.subscribe(() => {
      throw broken;
    });
    await app.store.refresh();
    assert.deepEqual(app.errors, [broken]);
    stop();
    app.store.close();
    await app.store.refresh();
    await app.pass(10 * MINUTE);
    assert.deepEqual([app.asked.length, app.shown], [1, ["UNLOADED", "ALLOW", "UNLOADED"]]);
    assert.ok(!app.store.isLoading);
  });

  test("does not keep a program running once it is closed", async () => {
    const timers = () => process.getActiveResourcesInfo().filter((resource) => resource === "Timeout").length;
    const before = timers();
    const store = new PermissionStore({ api, transport: async () => allowed() });
    await store.refresh();
    assert.equal(timers(), before + 1);
    store.close();
    assert.equal(timers(), before);
  });

  test("reports a reply that it cannot use", async (t) => {
    const app = open(t);
    app.answer = async () => allowed({ expireTime: "2020-01-01T00:00:00Z" });
    await app.store.refresh();
    assert.deepEqual(app.errors, [new RejectedReply("EXPIRED")]);
    assert.deepEqual(app.shown, ["UNLOADED"]);
  });
});
