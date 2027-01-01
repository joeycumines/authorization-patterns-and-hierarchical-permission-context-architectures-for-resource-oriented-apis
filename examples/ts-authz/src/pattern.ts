// Resource name patterns and the regions of names that claims describe.

import { byteLength, isSegment, MAX_BYTES, MAX_SEGMENTS, Name } from "./name.ts";

/** One segment of a pattern: a fixed text, or an ID that a variable stands for. */
export type Atom =
  | { readonly kind: "literal"; readonly text: string }
  | { readonly kind: "id"; readonly variable: string };

/** The names of one resource type, or those of them that a request can mean. */
export class Pattern {
  readonly atoms: readonly Atom[];

  constructor(atoms: readonly Atom[]) {
    this.atoms = atoms;
  }

  /** The service root, written `""`, or alternating literals and `{id}`s. */
  static parse(text: string): Pattern | undefined {
    if (text === "") return new Pattern([]);
    const atoms: Atom[] = [];
    const variables = new Set<string>();
    for (const [at, segment] of text.split("/").entries()) {
      const variable = at % 2 === 1 ? /^\{(.+)\}$/u.exec(segment)?.[1] : undefined;
      const inner = variable ?? segment;
      if (!isSegment(inner) || /[{}*]/.test(inner)) return undefined;
      if (variable === undefined) {
        if (at % 2 === 1) return undefined;
        atoms.push({ kind: "literal", text: segment });
      } else {
        if (variables.has(variable)) return undefined;
        variables.add(variable);
        atoms.push({ kind: "id", variable });
      }
    }
    const pattern = new Pattern(atoms);
    return pattern.reaches(Name.root) ? pattern : undefined;
  }

  /** Whether each segment of `name` could start a name of this pattern. */
  compatible(name: Name): boolean {
    return (
      name.segments.length <= this.atoms.length &&
      name.segments.every((segment, at) => {
        const atom = this.atoms[at];
        return atom?.kind === "id" || atom?.text === segment;
      })
    );
  }

  /** The bytes that a name at or below `scope` can spend on longer IDs. */
  spare(scope: Name): number | undefined {
    if (this.atoms.length > MAX_SEGMENTS || !this.compatible(scope)) return undefined;
    let length = byteLength(scope.path);
    for (let at = scope.segments.length; at < this.atoms.length; at++) {
      const atom = this.atoms[at]!;
      length += (at === 0 ? 0 : 1) + (atom.kind === "id" ? 1 : byteLength(atom.text));
    }
    return length <= MAX_BYTES ? MAX_BYTES - length : undefined;
  }

  /** Whether this pattern has a name at or below `scope`. */
  reaches(scope: Name): boolean {
    return this.spare(scope) !== undefined;
  }

  matches(name: Name): boolean {
    return this.atoms.length === name.segments.length && this.reaches(name);
  }

  /** Whether the literals of two patterns agree, so that both have a name. */
  overlaps(other: Pattern): boolean {
    return (
      this.atoms.length === other.atoms.length &&
      this.atoms.every((atom, at) => {
        const own = other.atoms[at]!;
        return atom.kind === "id" || own.kind === "id" || atom.text === own.text;
      })
    );
  }

  /** The names of the parents. */
  parent(): Pattern {
    return new Pattern(this.atoms.slice(0, this.atoms.length % 2 === 0 ? -2 : -1));
  }

  /** The names that this pattern and another one share. */
  restrict(other: Pattern): Pattern | undefined {
    if (this.atoms.length !== other.atoms.length) return undefined;
    const atoms: Atom[] = [];
    for (const [at, own] of this.atoms.entries()) {
      const given = other.atoms[at]!;
      if (own.kind === "id") {
        atoms.push(given.kind === "id" ? own : given);
      } else if (given.kind === "literal" && given.text === own.text) {
        atoms.push(own);
      } else {
        return undefined;
      }
    }
    return new Pattern(atoms);
  }

  /** The longest name that every name of this pattern is at or below. */
  fixed(): Name {
    const open = this.atoms.findIndex((atom) => atom.kind === "id");
    const atoms = open === -1 ? this.atoms : this.atoms.slice(0, open);
    const path = atoms.map((atom) => (atom.kind === "literal" ? atom.text : "")).join("/");
    return (path === "" ? undefined : Name.parse(path)) ?? Name.root;
  }

  toString(): string {
    return this.atoms
      .map((atom) => (atom.kind === "id" ? `{${atom.variable}}` : atom.text))
      .join("/");
  }
}

/** The IDs that holes take below a scope, by the segment they are in. */
type Taken = Map<string, Taken | "all">;

/** The names at or below a scope that are not at or below a hole. */
export class Region {
  readonly scope: Name;
  readonly holes: readonly Name[];

  constructor(scope: Name, holes: readonly Name[] = []) {
    this.scope = scope;
    this.holes = holes;
  }

  covers(name: Name): boolean {
    return this.scope.covers(name) && !this.holes.some((hole) => hole.covers(name));
  }

  /** The names that two regions share. */
  intersection(other: Region): Region | undefined {
    const inner = this.scope.covers(other.scope)
      ? other.scope
      : other.scope.covers(this.scope)
        ? this.scope
        : undefined;
    return inner && new Region(inner, [...this.holes, ...other.holes]);
  }

  /**
   * Whether the region holds a name of the pattern. Holes can take every ID
   * that still fits into a very long name.
   */
  has(pattern: Pattern): boolean {
    const spare = pattern.spare(this.scope);
    if (spare === undefined) return false;
    const depth = this.scope.segments.length;
    const isId = (at: number) => pattern.atoms[at]?.kind === "id";
    const taken: Taken = new Map();
    for (const hole of this.holes) {
      if (hole.covers(this.scope)) return false;
      if (!this.scope.covers(hole) || !pattern.compatible(hole)) continue;
      const ids = hole.segments.filter((_, at) => at >= depth && isId(at));
      if (ids.length === 0) return false;
      take(taken, ids);
    }
    const open = pattern.atoms.filter((atom, at) => at >= depth && atom.kind === "id").length;
    return cheapest(taken, open) <= spare;
  }

  hasAny(patterns: readonly Pattern[]): boolean {
    return patterns.some((pattern) => this.has(pattern));
  }
}

function take(taken: Taken, ids: readonly string[]): void {
  let level = taken;
  for (const id of ids.slice(0, -1)) {
    let next = level.get(id);
    if (next === "all") return;
    if (next === undefined) level.set(id, (next = new Map()));
    level = next;
  }
  level.set(ids.at(-1)!, "all");
}

/** The fewest bytes, beyond one for each ID, of a name that no hole takes. */
function cheapest(taken: Taken, open: number): number {
  if (open === 0) return 0;
  let best = shortestFree(taken.keys()) - 1;
  for (const [id, below] of taken) {
    if (below !== "all") best = Math.min(best, byteLength(id) - 1 + cheapest(below, open - 1));
  }
  return best;
}

/** The length in bytes of the shortest ID that is not among `ids`. */
function shortestFree(ids: Iterable<string>): number {
  const used = new Map<number, number>();
  for (const id of ids) used.set(byteLength(id), (used.get(byteLength(id)) ?? 0) + 1);
  // How many texts of 0, -1, -2 and -3 bytes there are. Without `%`, `/` and
  // `\`, 125 characters take one byte, and 1920, 61440 and 1048576 take more.
  let counts: [number, number, number, number] = [1, 0, 0, 0];
  for (let length = 1; ; length++) {
    const [one, two, three, four] = counts;
    const count = one * 125 + two * 1920 + three * 61_440 + four * 1_048_576;
    // `.` and `-` are not IDs, and neither is `..`.
    const reserved = length === 1 ? 2 : length === 2 ? 1 : 0;
    if ((used.get(length) ?? 0) < count - reserved) return length;
    counts = [count, one, two, three];
  }
}
