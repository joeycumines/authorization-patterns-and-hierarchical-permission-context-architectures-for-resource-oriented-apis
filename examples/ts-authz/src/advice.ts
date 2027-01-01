// What to offer a user, from what the client knows now (§4.4). Advice is for
// the interface alone. The server decides again on every call.

import { type Check, type Hint, type Plan, plan } from "./bind.ts";
import { type Ceiling, permits, type Unavailable, unavailable } from "./ceiling.ts";
import type { Claim, Context, Kind } from "./evidence.ts";
import { Profile } from "./gen/authz/v1/permission_context_pb.ts";
import type { Interpretation, Method, Permission, Requirement } from "./interpretation.ts";
import { MalformedRequest } from "./message.ts";
import { Name } from "./name.ts";
import { Pattern, Region } from "./pattern.ts";
import type { EncodedRequest } from "./request.ts";

export type Verdict =
  /** The caller may do this, as one snapshot proves. */
  | "ALLOW"
  /** The caller may not. */
  | "DENY_POLICY"
  /** The caller's credential does not reach this far. A refresh cannot help. */
  | "DENY_CEILING"
  /** It depends on something about the resource, such as its owner. */
  | "CONDITIONAL"
  /** Nothing proves it. Ask for narrower names, or just try. */
  | "UNLOADED"
  /** Only the server can say. */
  | "DEFER";

export type Offer =
  /** Do not show the method. */
  | { readonly kind: "unavailable"; readonly reason: Unavailable }
  | { readonly kind: "request"; readonly verdict: Verdict }
  /** A batch in which some items can succeed and others fail. */
  | {
      readonly kind: "partial";
      /** What the batch itself needs. */
      readonly operation: Verdict;
      readonly items: readonly Verdict[];
    };

/** A method that can succeed on something, and where its permissions are held. */
export interface UsableMethod {
  readonly rpc: string;
  readonly requirements: readonly {
    readonly key: string;
    readonly regions: readonly Region[];
  }[];
}

/** The contexts of one reply. */
export interface Frame {
  /** Which snapshot the reply is of. A later snapshot has a higher number. */
  readonly slot: number;
  readonly token: string;
  readonly expires: bigint;
  readonly profile: Profile;
  /**
   * What no later reply has replaced. A snapshot has at most one context for
   * each anchor.
   */
  readonly contexts: readonly Context[];
}

export interface OfferOptions {
  readonly ceiling?: Ceiling | undefined;
  /** What is known of the names in this request, before the learned aliases. */
  readonly hints?: readonly Hint[];
}

/** The contexts of one snapshot that a question is about. */
interface Held {
  readonly slot: number;
  readonly contexts: readonly { readonly context: Context; readonly live: boolean }[];
}

/** An answer, and the snapshot that it comes from. */
interface Finding {
  readonly verdict: Verdict;
  readonly slot?: number;
}

const unloaded: Finding = { verdict: "UNLOADED" };

/** What some replies prove. Later ones do not change it. */
export class Advice {
  readonly #api: Interpretation;
  /** From the oldest reply to the newest. */
  readonly #history: readonly Frame[];
  readonly #aliases: readonly Hint[];
  readonly #clock: () => bigint;
  readonly #maximum: Profile;

  constructor(
    api: Interpretation,
    history: readonly Frame[],
    clock: () => bigint,
    aliases: readonly Hint[] = [],
    maximum: Profile = Profile.SCOPED_CLAIMS,
  ) {
    this.#api = api;
    this.#history = history;
    this.#clock = clock;
    this.#aliases = aliases;
    this.#maximum = maximum;
  }

  /**
   * The same evidence without the proofs of a higher profile. These still
   * replace older ones and still contradict others.
   */
  withProfile(maximum: Profile): Advice {
    return new Advice(this.#api, this.#history, this.#clock, this.#aliases, maximum);
  }

  /** Whether to offer one request. */
  offer(rpc: string, request: EncodedRequest, { ceiling, hints = [] }: OfferOptions = {}): Offer {
    const method = this.#api.methods.get(rpc);
    const reason = unavailable(method, ceiling);
    if (reason !== undefined) return { kind: "unavailable", reason };
    if (method?.disposition !== "REQUIREMENTS" || !this.#areHints(hints)) return whole("DEFER");
    // The first one for a name counts.
    const known = [...hints, ...this.#aliases];
    let needed: Plan;
    try {
      needed = plan(this.#api, method, request, known);
    } catch (error) {
      if (error instanceof MalformedRequest) return whole("DEFER");
      throw error;
    }
    return needed.partial
      ? this.#partial(method, needed, ceiling)
      : whole(this.#atomic(method, needed, ceiling));
  }

  /**
   * The methods that work on everything at and below a name, as far as their
   * unconditional requirements go.
   */
  usableAt(scope: Name, ceiling?: Ceiling): string[] {
    return this.#declared(ceiling)
      .filter((method) => {
        const slots = always(method).map(({ permission, binding }) => {
          const parents = binding.target.kind === "parentOf";
          const targets = parents ? binding.patterns.map((pattern) => pattern.parent()) : binding.patterns;
          return targets.some((pattern) => pattern.reaches(scope))
            ? this.#provenThroughout(permission, scope)
            : undefined;
        });
        return slots.length > 0 && !slots.includes(undefined) && new Set(slots).size === 1;
      })
      .map(({ rpc }) => rpc);
  }

  /**
   * The methods that could work somewhere, for a menu. One can still fail
   * everywhere if its permissions are held in different places.
   */
  discover(ceiling?: Ceiling): UsableMethod[] {
    return this.#declared(ceiling).flatMap((method) => {
      const requirements = always(method).map(({ permission }) => ({
        key: permission.key,
        regions: this.#regions(permission),
      }));
      const usable = requirements.length > 0 && requirements.every(({ regions }) => regions.length > 0);
      return usable ? [{ rpc: method.rpc, requirements }] : [];
    });
  }

  /**
   * The permissions held on everything at and below a resource or, for the
   * root, on anything. `undefined` if nothing is known, unlike an empty list.
   */
  allowedKeys(target: Name): string[] | undefined {
    if (!target.isRoot && !this.#api.isResource(target)) return undefined;
    const held = this.#newest((anchor) => target.isRoot || anchor.covers(target));
    if (held === undefined) return undefined;
    const keys = [...this.#api.permissions.values()]
      .filter((permission) =>
        target.isRoot
          ? this.#regions(permission).length > 0
          : permission.patterns.some((pattern) => pattern.reaches(target)) &&
            this.#provenThroughout(permission, target) !== undefined,
      )
      .map(({ key }) => key)
      .sort();
    return keys.length > 0 || held.contexts.some(({ live }) => live) ? keys : undefined;
  }

  #declared(ceiling: Ceiling | undefined): Method[] {
    return [...this.#api.methods.values()].filter(
      (method) =>
        method.disposition === "REQUIREMENTS" && unavailable(method, ceiling) === undefined,
    );
  }

  /** Whether each hint is about a name of its own and leads to a resource. */
  #areHints(hints: readonly Hint[]): boolean {
    return (
      new Set(hints.map(({ supplied }) => supplied.path)).size === hints.length &&
      hints.every(
        (hint) =>
          !hint.supplied.isRoot && (hint.kind !== "resolved" || this.#api.isResource(hint.target)),
      )
    );
  }

  #atomic(method: Method, { operation, items, blank, defective }: Plan, ceiling?: Ceiling): Verdict {
    const checks = [...operation, ...items.flatMap((item) => item.checks), ...(blank?.checks ?? [])];
    // The ceiling is known before any name is, so it decides first.
    if (exceeds(checks, ceiling)) return "DENY_CEILING";
    const unnamed = blank !== undefined && blank.checks.length > 0;
    if (defective || unnamed || items.some((item) => item.defective)) return "DEFER";
    const verdict = this.#decide(method, checks);
    // The server refuses a batch without items.
    return blank !== undefined && verdict === "ALLOW" ? "DEFER" : verdict;
  }

  #partial(method: Method, { operation, items, defective }: Plan, ceiling?: Ceiling): Offer {
    const outer =
      operation.length === 0
        ? "ALLOW"
        : exceeds(operation, ceiling)
          ? "DENY_CEILING"
          : this.#decide(method, operation);
    if (outer === "DEFER") return whole("DEFER");
    if (outer === "DENY_POLICY" || outer === "DENY_CEILING") {
      return { kind: "partial", operation: outer, items: items.map(() => outer) };
    }
    if (items.length === 0) return whole("DEFER");
    const verdicts = items.map((item): Verdict => {
      const checks = [...operation, ...item.checks];
      if (exceeds(checks, ceiling)) return "DENY_CEILING";
      if (defective || item.defective || item.checks.length === 0) return "DEFER";
      return this.#decide(method, checks);
    });
    return { kind: "partial", operation: outer, items: verdicts };
  }

  /** Every check has to pass, all by one snapshot. */
  #decide(method: Method, checks: readonly Check[]): Verdict {
    const findings: Finding[] = [];
    for (const check of checks) {
      const found = this.#find(method, check);
      if (found === undefined) return "DEFER";
      findings.push(...found);
    }
    const found = (verdict: Verdict) => findings.some((finding) => finding.verdict === verdict);
    if (findings.length === 0) return "DEFER";
    if (found("DENY_POLICY")) return "DENY_POLICY";
    if (found("UNLOADED")) return "UNLOADED";
    if (found("CONDITIONAL")) return "CONDITIONAL";
    return new Set(findings.map(({ slot }) => slot)).size === 1 ? "ALLOW" : "UNLOADED";
  }

  /** `undefined` if only the server can answer. */
  #find(method: Method, { permission, onResource, where, hasWildcard }: Check): Finding[] | undefined {
    // A filtered search returns what the caller may see, so a `-` in it does
    // not need everything that it stands for. A Get of `-` finds one resource.
    const filtered = method.filtered && method.requirements[0]?.permission.key === permission.key;
    const shorthand = hasWildcard && (filtered || onResource);
    switch (where.kind) {
      case "unbound":
        return undefined;
      case "unknown":
        return [unloaded];
      case "name":
        return [this.#findName(permission, where.name)];
      case "wildcard":
        return shorthand ? undefined : [this.#findPattern(permission, where.pattern)];
      case "oneOf":
        if (shorthand) return undefined;
        // Any of the names could be meant, so only a proof for all of them counts.
        return where.patterns.map((pattern) => {
          const finding = this.#findPattern(permission, pattern);
          return finding.verdict === "ALLOW" ? finding : unloaded;
        });
    }
  }

  #findName({ key, patterns }: Permission, name: Name): Finding {
    if (!patterns.some((pattern) => pattern.matches(name))) return unloaded;
    const held = this.#newest((anchor) => anchor.covers(name));
    if (held === undefined) return unloaded;
    const says = (claims: readonly Claim[], kind: Kind) =>
      claims.some((claim) => claim.kind === kind && claim.region.covers(name));
    const { slot } = held;
    const all = claimsOf(held, key);
    // The server contradicts itself. Asking again would not help.
    if (says(all, "ALLOW") && says(all, "DENY")) return { verdict: "UNLOADED", slot };
    const live = claimsOf(held, key, true);
    if (says(live, "ALLOW")) return { verdict: "ALLOW", slot };
    if (says(live, "DENY")) return { verdict: "DENY_POLICY", slot };
    return { verdict: says(live, "CONDITIONAL") ? "CONDITIONAL" : "UNLOADED", slot };
  }

  /** What holds for every name of a pattern, or is denied for one of them. */
  #findPattern({ key, patterns }: Permission, target: Pattern): Finding {
    const names = patterns.flatMap((pattern) => pattern.restrict(target) ?? []);
    const held = this.#newest((anchor) => target.reaches(anchor));
    if (names.length === 0 || held === undefined) return unloaded;
    const { slot } = held;
    const all = claimsOf(held, key);
    const denials = all.filter(({ kind }) => kind === "DENY");
    const contradicted = all.some(
      ({ kind, region }) =>
        kind === "ALLOW" && denials.some((denial) => denial.region.intersection(region)?.hasAny(names)),
    );
    if (contradicted) return { verdict: "UNLOADED", slot };
    const live = claimsOf(held, key, true);
    const allowed = live.some(
      ({ kind, region }) =>
        kind === "ALLOW" &&
        region.scope.covers(target.fixed()) &&
        !region.holes.some((hole) => new Region(hole).hasAny(names)),
    );
    if (allowed) return { verdict: "ALLOW", slot };
    const denied = live.some(({ kind, region }) => kind === "DENY" && region.hasAny(names));
    return { verdict: denied ? "DENY_POLICY" : "UNLOADED", slot };
  }

  /** The snapshot, if any, that proves a permission for all names in a scope. */
  #provenThroughout({ key, patterns }: Permission, scope: Name): number | undefined {
    const held = this.#newest(
      (anchor) =>
        anchor.covers(scope) ||
        (scope.covers(anchor) && patterns.some((pattern) => pattern.reaches(anchor))),
    );
    if (held === undefined) return undefined;
    const within = new Region(scope);
    const denied = claimsOf(held, key).some(
      ({ kind, region }) => kind === "DENY" && region.intersection(within)?.hasAny(patterns),
    );
    const allowed = claimsOf(held, key, true).some(
      ({ kind, region }) =>
        kind === "ALLOW" &&
        region.scope.covers(scope) &&
        !region.holes.some((hole) => hole.covers(scope) || scope.covers(hole)),
    );
    return allowed && !denied ? held.slot : undefined;
  }

  /** Where a permission is held on something. */
  #regions({ key, patterns }: Permission): Region[] {
    const regions = new Map<string, Region>();
    const newer: Region[] = [];
    for (const slot of new Set(this.#history.map((frame) => frame.slot).reverse())) {
      const held = this.#held(slot, () => true);
      const denials = claimsOf(held, key).filter(({ kind }) => kind === "DENY");
      for (const { kind, region } of claimsOf(held, key, true)) {
        const hidden = [...denials.map((denial) => denial.region), ...newer].some((other) =>
          region.intersection(other)?.hasAny(patterns),
        );
        if (kind !== "ALLOW" || hidden || !region.hasAny(patterns)) continue;
        const spelling = [region.scope, ...region.holes].map(({ path }) => path).join("//");
        if (!regions.has(spelling)) regions.set(spelling, region);
      }
      // An older snapshot says nothing about a name that a newer one is about.
      newer.push(...held.contexts.map(({ context }) => new Region(context.anchor)));
    }
    return [...regions.values()];
  }

  /**
   * The newest snapshot that is about a name decides, even once it expired.
   * An older one could still allow what it took away.
   */
  #newest(isAbout: (anchor: Name) => boolean): Held | undefined {
    const frame = this.#history.findLast(({ contexts }) =>
      contexts.some(({ anchor }) => isAbout(anchor)),
    );
    return frame && this.#held(frame.slot, isAbout);
  }

  #held(slot: number, isAbout: (anchor: Name) => boolean): Held {
    const now = this.#clock();
    const contexts = this.#history
      .filter((frame) => frame.slot === slot)
      .flatMap((frame) => {
        const live = frame.expires > now && frame.profile <= this.#maximum;
        return frame.contexts
          .filter(({ anchor }) => isAbout(anchor))
          .map((context) => ({ context, live }));
      });
    return { slot, contexts };
  }
}

function whole(verdict: Verdict): Offer {
  return { kind: "request", verdict };
}

/** The requirements that apply to every request. */
function always(method: Method): Requirement[] {
  return method.requirements.filter(({ condition }) => condition === undefined);
}

function exceeds(checks: readonly Check[], ceiling: Ceiling | undefined): boolean {
  return checks.some(({ permission }) => !permits(ceiling, permission));
}

/** What a snapshot says of a permission, or only what still counts as a proof. */
function claimsOf({ contexts }: Held, key: string, onlyLive = false): Claim[] {
  return contexts.flatMap(({ context, live }) =>
    live || !onlyLive ? (context.claims.get(key) ?? []) : [],
  );
}
