// Keeps the permissions of a user current for as long as an interface is open
// (§3.8). It asks again before an answer expires, after a refusal and after the
// API changed, and it tells the interface when something else is to be shown.

import type { Advice } from "./advice.ts";
import {
  Client,
  type Delivery,
  MalformedReply,
  type Mode,
  RejectedReply,
  systemTime,
  type Transport,
} from "./client.ts";
import { Profile } from "./gen/authz/v1/permission_context_pb.ts";
import type { Interpretation } from "./interpretation.ts";
import { Name } from "./name.ts";
import { HttpError } from "./transport.ts";

const FIRST_RETRY = 1_000;
const LAST_RETRY = 60_000;
/** How long an answer can take. */
const LONGEST_WAIT = 30_000;
/** The longest delay that a timer can have. */
const LONGEST_DELAY = 2 ** 31 - 1;
const MAX_WATCHED = 1023;

export interface StoreOptions {
  /** What the API declares. */
  readonly api: Interpretation;
  readonly transport: Transport;
  /**
   * `single`, the default, asks about everything at once. `multi` can also
   * `watch` names, for an API that denies some things inside of others. It
   * needs a server whose snapshot tokens never come back.
   */
  readonly mode?: Mode;
  /**
   * Gets the API again once a reply shows that it changed, as in
   * `(signal) => fetchManifest(url, () => ({ signal }))`.
   */
  readonly reload?: (signal: AbortSignal) => Promise<Interpretation>;
  /** Hears why a query, a reload or a listener failed. It logs by default. */
  readonly report?: (error: unknown) => void;
}

interface Watched {
  readonly name: Name;
  /** How many parts of the interface show it. */
  count: number;
  /** Whether what is known now has an answer about it. */
  isAnswered: boolean;
}

export class PermissionStore {
  readonly #client: Client;
  readonly #transport: Transport;
  readonly #reload: StoreOptions["reload"];
  readonly #report: (error: unknown) => void;
  readonly #listeners = new Set<() => void>();
  readonly #watched = new Map<string, Watched>();
  readonly #closing = new AbortController();
  #advice: Advice;
  /** The API that the advice is about. */
  #advised: Interpretation;
  /** The queries that go on now, one after the other. */
  #work: Promise<void> | undefined;
  #isWanted = false;
  /** The API on its way. Queries go on meanwhile. */
  #reloading: Promise<void> | undefined;
  /** Whether the next query is the first one for an API that was loaded again. */
  #isNewApi = false;
  #failures = 0;
  #timer: ReturnType<typeof setTimeout> | undefined;
  /** When to ask again, and when some of the evidence ends, in milliseconds. */
  #next = Infinity;
  #ends = Infinity;

  /** This does not ask for anything yet. Call `refresh` to begin. */
  constructor({ api, transport, mode, reload, report = console.error }: StoreOptions) {
    this.#client = new Client(api, mode);
    this.#transport = transport;
    this.#reload = reload;
    this.#report = report;
    this.#advice = this.#client.at();
    this.#advised = api;
  }

  /** What to offer now. It is the same object until something changes. */
  get advice(): Advice {
    return this.#advice;
  }

  /**
   * Whether nothing is known and an answer is on its way, as at first and after a
   * refusal or a sign-in. The advice then says nothing, which is not a refusal.
   */
  get isLoading(): boolean {
    return this.#work !== undefined && this.#ends === Infinity;
  }

  /**
   * Whether the answer about a watched name is still on its way. Until then the
   * advice may say nothing about it, which is not a refusal either.
   */
  isWaitingFor(name: Name): boolean {
    return this.#work !== undefined && this.#watched.get(name.path)?.isAnswered === false;
  }

  get api(): Interpretation {
    return this.#client.api;
  }

  /** Be told when there is another `advice`. Returns how to stop that. */
  readonly subscribe = (listener: () => void): (() => void) => {
    this.#listeners.add(listener);
    return () => this.#listeners.delete(listener);
  };

  /**
   * Ask now, and from then on whenever it is time to. Resolves when no query is
   * left, whether or not there was a reply.
   */
  async refresh(): Promise<void> {
    this.#ask();
    while (this.#work ?? this.#reloading) await (this.#work ?? this.#reloading);
  }

  /**
   * Call this when the server refuses a call for want of a permission. What was
   * loaded is then out of date, so nothing of it is offered any more. A refusal
   * by the credential's ceiling is no reason to call it.
   */
  denied(): Promise<void> {
    this.#forget();
    return this.#restart();
  }

  /** Call this when another user signed in, or the same one again. */
  signIn(): Promise<void> {
    this.#client.signIn();
    this.#forget();
    return this.#restart();
  }

  /**
   * Ask about a resource too, for as long as the interface shows it. That says
   * more where the answer about everything is silent. Returns how to stop.
   */
  watch(name: Name): () => void {
    if (this.#client.mode === "single") throw new RangeError("a single store asks about everything only");
    if (!this.api.isResource(name)) throw new RangeError(`${name} is not a resource of this API`);
    const watched = this.#watched.get(name.path) ?? { name, count: 0, isAnswered: false };
    if (watched.count === 0) {
      if (this.#watched.size === MAX_WATCHED) throw new RangeError(`more than ${MAX_WATCHED} names`);
      this.#watched.set(name.path, watched);
      this.#ask();
    }
    watched.count += 1;
    let isOver = false;
    return () => {
      if (isOver) return;
      isOver = true;
      watched.count -= 1;
      if (watched.count === 0) this.#watched.delete(name.path);
    };
  }

  /**
   * Remember what an alias such as `users/me` stands for, until somebody else is
   * signed in. Its target has to be a resource of this API.
   */
  learnAlias(supplied: Name, target: Name): void {
    this.#client.learnAlias(supplied, target);
    this.#publish();
  }

  /** Stop. Nothing is asked after this, and nothing is offered. */
  close(): void {
    this.#closing.abort();
    this.#forget();
    this.#publish();
    this.#listeners.clear();
  }

  get #isClosed(): boolean {
    return this.#closing.signal.aborted;
  }

  #ask(): void {
    if (this.#isClosed) return;
    this.#isWanted = true;
    this.#work ??= this.#run();
  }

  /** Nothing that was known counts any more, nor an answer that is on its way. */
  #forget(): void {
    this.#client.invalidate();
    this.#unanswer();
    this.#ends = Infinity;
  }

  #unanswer(): void {
    for (const watched of this.#watched.values()) watched.isAnswered = false;
  }

  #restart(): Promise<void> {
    const work = this.refresh();
    this.#publish();
    return work;
  }

  async #run(): Promise<void> {
    try {
      while (this.#isWanted && !this.#isClosed) {
        this.#isWanted = false;
        // While a release rolls out, the servers differ. Following each of them
        // would never end, so the first answer for a new API changes it no more.
        const isSettled = this.#isNewApi;
        this.#isNewApi = false;
        const isOutdated = await this.#query();
        if (isOutdated && !isSettled && this.#reload) this.#reloading ??= this.#update(this.#reload);
        if (this.#isWanted) this.#publish();
      }
    } catch (error) {
      // Something has broken its type. Later it may not, and until then nobody
      // knows what still holds.
      this.#forget();
      this.#tell(error);
      this.#failures += 1;
      this.#next = Date.now() + this.#pause();
    }
    this.#work = undefined;
    this.#publish();
  }

  /** Returns whether the reply is from another version of the API. */
  async #query(): Promise<boolean> {
    const isMulti = this.#client.mode === "multi";
    // The resources of an API that was loaded again can differ.
    const watched = [...this.#watched.values()].filter(({ name }) => this.api.isResource(name));
    const anchors = [Name.root, ...watched.map(({ name }) => name)];
    const ticket = this.#client.dispatch(anchors, isMulti ? Profile.SCOPED_CLAIMS : Profile.GRANT_SHAPED);
    let delivery: Delivery;
    try {
      const reply = await within((signal) => this.#transport(ticket.request, signal), ticket.signal);
      if (!reply) throw new MalformedReply("the transport gave no reply");
      delivery = { kind: "reply", reply };
    } catch (error) {
      // Whatever gave it up asks again.
      if (ticket.signal.aborted) return false;
      this.#tell(error);
      delivery = { kind: error instanceof MalformedReply ? "malformed" : "failed" };
      if (error instanceof HttpError && (error.status === 401 || error.status === 403)) this.#forget();
    }
    const receipt = this.#client.finish(ticket, delivery, systemTime());
    if (receipt.kind === "rejected" && delivery.kind === "reply") {
      this.#tell(new RejectedReply(receipt.reason));
    }
    const isAccepted = receipt.kind === "accepted";
    if (isAccepted) for (const one of watched) one.isAnswered = true;
    // This says more about the caller than what was known for an API before this
    // one, also if it is that nothing is known (§4.4).
    if (isAccepted || (receipt.kind === "rejected" && !isMulti)) this.#ends = Infinity;
    this.#failures = isAccepted ? 0 : this.#failures + 1;
    this.#client.evictExpired(systemTime());
    this.#next = Date.now() + this.#pause();
    return isAccepted && receipt.outdated;
  }

  /** How long to wait until the next query. Not every client asks at once. */
  #pause(): number {
    const spread = 0.8 + 0.2 * Math.random();
    if (this.#failures > 0) {
      return spread * Math.min(LAST_RETRY, FIRST_RETRY * 2 ** (this.#failures - 1));
    }
    const ends = this.#expiry();
    return ends === Infinity ? LAST_RETRY : Math.max(FIRST_RETRY, 0.75 * spread * (ends - Date.now()));
  }

  #expiry(): number {
    const expires = this.#client.expires(systemTime());
    return expires === undefined ? Infinity : Number((expires + 999_999n) / 1_000_000n);
  }

  async #update(reload: NonNullable<StoreOptions["reload"]>): Promise<void> {
    try {
      const api = await within(reload, this.#closing.signal);
      // Descriptors that have no tag cannot be told apart, and a reply has said
      // that there are others.
      if (api.etag !== "" && api.etag === this.api.etag) return;
      this.#client.refresh(api);
      this.#unanswer();
      this.#isNewApi = true;
      this.#ask();
    } catch (error) {
      if (!this.#isClosed) this.#tell(error);
    } finally {
      this.#reloading = undefined;
    }
  }

  #publish(): void {
    const ends = this.#expiry();
    // Once the API was loaded again, nothing is known for the new one. What is
    // known for the old one counts until there is more, or it ends.
    const counts = this.#ends !== Infinity && Date.now() < this.#ends;
    if (this.#advised === this.api || ends !== Infinity || !counts) {
      this.#advice = this.#client.at();
      this.#advised = this.api;
      this.#ends = ends;
    }
    this.#schedule();
    for (const listener of [...this.#listeners]) {
      try {
        listener();
      } catch (error) {
        this.#tell(error);
      }
    }
  }

  #schedule(): void {
    clearTimeout(this.#timer);
    const at = Math.min(this.#next, this.#ends);
    if (this.#isClosed || at === Infinity) return;
    const delay = Math.min(LONGEST_DELAY, Math.max(0, at - Date.now()));
    this.#timer = setTimeout(() => this.#wake(), delay);
  }

  #wake(): void {
    const now = Date.now();
    if (now >= this.#next) {
      this.#next = Infinity;
      this.#ask();
    }
    if (now >= this.#ends) this.#publish();
    else this.#schedule();
  }

  /** Nothing stops because the application cannot report why something else did. */
  #tell(error: unknown): void {
    try {
      this.#report(error);
    } catch (failure) {
      console.error(failure);
    }
  }
}

/**
 * Waits for an answer until the signal aborts or too much time has passed, also
 * if whoever gets the answer takes no notice of its signal.
 */
async function within<T>(start: (signal: AbortSignal) => Promise<T>, until: AbortSignal): Promise<T> {
  const controller = new AbortController();
  const give = () => controller.abort(new Error(`no answer in ${LONGEST_WAIT / 1_000} seconds`));
  const timer = setTimeout(give, LONGEST_WAIT);
  const signal = AbortSignal.any([until, controller.signal]);
  try {
    return await new Promise<T>((resolve, reject) => {
      signal.throwIfAborted();
      signal.addEventListener("abort", () => reject(signal.reason), { once: true });
      start(signal).then(resolve, reject);
    });
  } finally {
    clearTimeout(timer);
  }
}
