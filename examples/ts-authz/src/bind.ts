// Which permissions a request needs, and on which names (§4.2, §4.3).

import { readBinary } from "./binary.ts";
import { selectGuards } from "./guards.ts";
import type { Binding, Interpretation, Method, Permission, Requirement } from "./interpretation.ts";
import { readJson } from "./json.ts";
import { type Field, malformed, Message } from "./message.ts";
import { byteLength, isSegment, MAX_BYTES, MAX_SEGMENTS, Name } from "./name.ts";
import { type Atom, Pattern } from "./pattern.ts";
import type { EncodedRequest } from "./request.ts";

/**
 * What the application knows about a prefix of a name that is not canonical,
 * such as `users/me` (§3.4). It holds for one offer. A target that can move,
 * such as `revisions/latest`, must not be kept.
 */
export type Hint =
  /** The canonical name, known in this session. */
  | { readonly kind: "resolved"; readonly supplied: Name; readonly target: Name }
  /** Some other ID in the same collection. */
  | { readonly kind: "inPlace"; readonly supplied: Name }
  /** Nothing is known. It could be any resource. */
  | { readonly kind: "unknown"; readonly supplied: Name };

/** The names that a permission is needed on. */
export type Where =
  | { readonly kind: "name"; readonly name: Name }
  /** Every name of a pattern, because the request holds a `-`. */
  | { readonly kind: "wildcard"; readonly pattern: Pattern }
  /** One name of these patterns, but which one is not known here. */
  | { readonly kind: "oneOf"; readonly patterns: readonly Pattern[] }
  | { readonly kind: "unknown" }
  /** The field holds no name that the permission can apply to. */
  | { readonly kind: "unbound" };

export interface Check {
  readonly permission: Permission;
  /** Whether the target is the resource itself, and not a parent or the root. */
  readonly onResource: boolean;
  readonly where: Where;
  readonly hasWildcard: boolean;
}

export interface Item {
  readonly checks: Check[];
  /** The item names nothing, or the server would refuse it as invalid. */
  defective: boolean;
}

/** What a request needs. In a partial batch each item is decided for itself. */
export interface Plan {
  readonly operation: readonly Check[];
  readonly items: readonly Item[];
  /** What the items of an empty batch would need. */
  readonly blank: Item | undefined;
  readonly partial: boolean;
  readonly defective: boolean;
}

const unbound: Where = { kind: "unbound" };

/** Throws if the server could not read the request. */
export function plan(
  api: Interpretation,
  method: Method,
  request: EncodedRequest,
  hints: readonly Hint[],
): Plan {
  const message =
    request.encoding === "json"
      ? readJson(api, method.input, request.body)
      : request.type.typeName === method.input
        ? readBinary(request.type, request.body)
        : malformed(`${method.rpc} takes ${method.input}`);
  return new Binder(api, method, message, hints).plan();
}

/** `requests[].book.name` names `book.name` in each entry of `requests`. */
function splitItems(path: string): { items: string | undefined; field: string } {
  const at = path.indexOf("[]");
  if (at === -1) return { items: undefined, field: path };
  return { items: path.slice(0, at), field: path.slice(at + 2).replace(/^\./, "") };
}

class Binder {
  readonly #api: Interpretation;
  readonly #method: Method;
  readonly #message: Message;
  readonly #hints: readonly Hint[];
  readonly #operation: Check[] = [];
  readonly #items: Item[] = [];
  #defective = false;

  constructor(api: Interpretation, method: Method, message: Message, hints: readonly Hint[]) {
    this.#api = api;
    this.#method = method;
    this.#message = message;
    this.#hints = hints;
  }

  plan(): Plan {
    const { batch } = this.#method;
    for (const requirement of this.#method.requirements) this.#require(requirement);
    this.#guard();
    const count = batch === undefined ? 0 : this.#entries(batch.items).length;
    if (batch !== undefined) this.#item(Math.max(count, 1) - 1);
    const blank = batch !== undefined && count === 0 ? this.#items.pop() : undefined;
    const partial =
      batch?.partial === "ALWAYS" ||
      (batch?.partial === "REQUEST_SELECTED" && this.#message.flag("return_partial_success"));
    if (batch !== undefined) this.#checkItems();
    this.#checkCreation();
    return {
      operation: this.#operation,
      items: this.#items,
      blank,
      partial,
      defective: this.#defective,
    };
  }

  #item(index: number): Item {
    while (this.#items.length <= index) this.#items.push({ checks: [], defective: false });
    return this.#items[index]!;
  }

  #entries(items: string): Field["values"] {
    return this.#message.at(items)?.values ?? [];
  }

  /** How many items to bind. An empty batch binds one that is blank (§4.3). */
  #count(items: string): number {
    const count = this.#entries(items).length;
    return count === 0 && items === this.#method.batch?.items ? 1 : count;
  }

  #entry(items: string, index: number): Message | undefined {
    const entry = this.#entries(items)[index];
    return entry instanceof Message ? entry : undefined;
  }

  #require({ permission, binding, condition }: Requirement): void {
    if (!binding.perItem) {
      if (this.#applies(condition, 0)) {
        const { target } = binding;
        const text = target.kind === "serviceRoot" ? "" : this.#message.text(target.path);
        this.#operation.push(this.#check(permission, binding, text));
      }
      return;
    }
    const items = itemsOf(binding);
    const count = this.#count(items);
    if (count === 0 && this.#applies(condition, 0)) {
      this.#operation.push(check(permission, binding, "", unbound));
    }
    for (let index = 0; index < count; index++) {
      const { checks } = this.#item(index);
      if (!this.#applies(condition, index)) continue;
      for (const name of this.#names(binding, index)) {
        checks.push(this.#check(permission, binding, name));
      }
    }
  }

  #applies(condition: string | undefined, index: number): boolean {
    if (condition === undefined) return true;
    const { items, field } = splitItems(condition);
    if (items === undefined) return this.#message.flag(field);
    return (
      (this.#isHoisted(items, field) && this.#message.flag(field)) ||
      (this.#entry(items, index)?.flag(field) ?? false)
    );
  }

  /** Whether a field of the batch counts for the same field of every item. */
  #isHoisted(items: string, field: string): boolean {
    const { batch } = this.#method;
    return batch?.items === items && batch.hoisted.has(field.split(".")[0] ?? "");
  }

  /**
   * The names that an item gives for a target: its own last, and before it the
   * one of the batch if that differs. The server authorizes both (§4.2).
   */
  #names(binding: Binding, index: number): string[] {
    if (binding.target.kind === "serviceRoot") return [""];
    const { items = "", field } = splitItems(binding.target.path);
    const entry = this.#entries(items)[index];
    let own = entry instanceof Message ? entry.text(field) : typeof entry === "string" ? entry : "";
    const names: string[] = [];
    if (this.#isHoisted(items, field)) {
      const top = this.#message.text(field);
      if (top !== "" && top !== own) names.push(top);
    }
    if (own === "" && this.#inheritsParent(binding)) own = this.#message.text("parent");
    if (own !== "" || names.length === 0) names.push(own);
    return names;
  }

  /** Only an item of a BatchCreate takes the parent of its batch. */
  #inheritsParent({ target }: Binding): boolean {
    return (
      this.#method.address?.operation === "BATCH_CREATE" &&
      this.#method.batch?.parent !== undefined &&
      target.kind === "parent" &&
      target.path === "requests[].parent"
    );
  }

  /** Adds a check for every guarded field that the request writes (§4.5). */
  #guard(): void {
    const { writer, batch } = this.#method;
    if (writer === undefined) return;
    const { binding } = writer;
    const { items, field } = splitItems(writer.body);
    const count = items === undefined ? 1 : this.#count(items);
    const shared = batch?.hoisted.has("update_mask") ? this.#message.mask("update_mask") : undefined;
    const upserts = batch?.hoisted.has("allow_missing") && this.#message.flag("allow_missing");
    for (let index = 0; index < count; index++) {
      const own = items === undefined ? this.#message : this.#entry(items, index);
      const masks = [shared, own?.mask("update_mask")].filter((mask) => mask !== undefined);
      const upsert = upserts || (own?.flag("allow_missing") ?? false);
      const body = own?.at(field)?.values[0];
      const selection = selectGuards(writer, {
        body: body instanceof Message ? body : undefined,
        masks,
        upsert,
      });
      const checks = items === undefined ? this.#operation : this.#item(index).checks;
      const names =
        items === undefined && binding.target.kind !== "serviceRoot"
          ? [this.#message.text(binding.target.path)]
          : this.#names(binding, index);
      for (const permission of selection.guards) {
        for (const name of names) {
          checks.push(this.#check(permission, binding, name));
          if (upsert && writer.operation !== "CREATE" && binding.target.kind === "resource") {
            const target = { ...binding.target, kind: "parentOf" } as const;
            checks.push(this.#check(permission, { ...binding, target }, name));
          }
        }
      }
      if (!selection.invalid) continue;
      if (items === undefined) this.#defective = true;
      else this.#item(index).defective = true;
    }
  }

  /** Finds what the server refuses in the items of a batch (§4.3). */
  #checkItems(): void {
    const { address, batch, requirements } = this.#method;
    if (batch === undefined) return;
    const creates = address?.operation === "BATCH_CREATE";
    const named = address?.binding.perItem === true && requirements.length > 0;
    const parent = address === undefined ? undefined : this.#batchParent();
    const seen = new Map<string, Item>();
    for (const [index, item] of this.#items.entries()) {
      const entry = this.#entry(batch.items, index);
      if (entry !== undefined && this.#contradicts(entry, batch.hoisted)) item.defective = true;
      if (address === undefined) continue;
      const where = named ? this.#locate(address.binding, this.#names(address.binding, index).at(-1)!) : undefined;
      if (where?.kind === "unbound") item.defective = true;
      if (parent !== undefined && !isUnder(parent, where, creates)) item.defective = true;
      const id = creates && batch.itemId !== undefined ? (entry?.text(batch.itemId) ?? "") : "";
      if (creates && !this.#canCreate(address.resourceType, where, id)) item.defective = true;
      // Two creations without an ID never name the same resource.
      if (where?.kind !== "name" || (creates && id === "")) continue;
      const key = JSON.stringify([where.name.path, id]);
      const other = seen.get(key);
      if (other === undefined) {
        seen.set(key, item);
      } else {
        other.defective = true;
        item.defective = true;
      }
    }
  }

  /** The parent of a batch, if the request gives one. */
  #batchParent(): Where | undefined {
    const binding = this.#method.batch?.parent;
    if (binding === undefined || binding.target.kind === "serviceRoot") return undefined;
    const text = this.#message.text(binding.target.path);
    const onlyRoot =
      binding.patterns.length > 0 && binding.patterns.every(({ atoms }) => atoms.length === 0);
    return text === "" && !onlyRoot ? undefined : this.#locate(binding, text);
  }

  /** Whether an item sets a hoisted field to another value than its batch. */
  #contradicts(entry: Message, hoisted: ReadonlySet<string>): boolean {
    return [...hoisted].some((name) => {
      const top = this.#message.field(name);
      const own = entry.field(name);
      if (!top?.populated || !own?.populated) return false;
      if (own.values[0] instanceof Message) {
        // Masks are sets of paths. Only the server compares other messages.
        const paths = new Set(this.#message.mask(name));
        return paths.symmetricDifference(new Set(entry.mask(name))).size > 0;
      }
      return (
        top.values.length !== own.values.length ||
        top.values.some((value, at) => value !== own.values[at])
      );
    });
  }

  #checkCreation(): void {
    const { address } = this.#method;
    if (address?.operation !== "CREATE" || address.idField === undefined) return;
    const { target } = address.binding;
    const text = target.kind === "serviceRoot" ? "" : this.#message.text(target.path);
    const id = this.#message.text(address.idField);
    const where = this.#locate(address.binding, text);
    if (!this.#canCreate(address.resourceType, where, id)) this.#defective = true;
  }

  /** Whether a resource can have the ID that a request chose for it. */
  #canCreate(type: string, parent: Where | undefined, id: string): boolean {
    if (id === "") return true;
    if (!isSegment(id)) return false;
    if (parent?.kind !== "name") return true;
    const above = parent.name.segments;
    return this.#api.patternsOf(type).some((pattern) => {
      const collection = pattern.atoms[above.length];
      if (pattern.atoms.length !== above.length + 2 || collection?.kind !== "literal") return false;
      const name = Name.parse([...above, collection.text, id].join("/"));
      return name !== undefined && pattern.matches(name);
    });
  }

  #check(permission: Permission, binding: Binding, supplied: string): Check {
    return check(permission, binding, supplied, this.#locate(binding, supplied));
  }

  /** What a name in a request applies to, by the target of the binding. */
  #locate(binding: Binding, supplied: string): Where {
    if (binding.target.kind === "serviceRoot") return { kind: "name", name: Name.root };
    const where = this.#resolve(binding, supplied);
    return binding.target.kind === "parentOf" ? parentOf(where) : where;
  }

  #resolve(binding: Binding, supplied: string): Where {
    const written = supplied.split("/");
    if (written.length > MAX_SEGMENTS || byteLength(supplied) > MAX_BYTES) return unbound;
    let segments: string[] = [];
    let open = new Set<number>();
    // Resolve from the outside in. A hint can spell a prefix as the request
    // does, or as it reads once the prefixes above it are resolved.
    for (const [index, segment] of written.entries()) {
      segments.push(segment);
      const prefixes = [written.slice(0, index + 1).join("/"), segments.join("/")];
      const hint = this.#hints.find(({ supplied: { path } }) => prefixes.includes(path));
      if (hint?.kind === "unknown") return { kind: "unknown" };
      if (hint?.kind === "inPlace") open.add(segments.length - 1);
      if (hint?.kind === "resolved") {
        segments = [...hint.target.segments];
        open = new Set();
      }
    }
    if (open.size === 0) return locate(binding, segments);
    if (!segments.every((segment, at) => open.has(at) || segment === "-" || isSegment(segment))) {
      return unbound;
    }
    const patterns = binding.patterns.flatMap(
      (pattern) => restrict(pattern, segments, (variable, at) => open.has(at) || binding.wildcards.has(variable), open) ?? [],
    );
    if (patterns.length === 0) return { kind: "unknown" };
    if (binding.target.kind === "parentOf" && open.size === 1 && open.has(segments.length - 1)) {
      // The parent of every candidate is the same.
      return locate(binding, segments);
    }
    return { kind: "oneOf", patterns };
  }
}

function check(permission: Permission, binding: Binding, supplied: string, where: Where): Check {
  return {
    permission,
    onResource: binding.target.kind === "resource",
    where,
    hasWildcard: supplied.split("/").includes("-"),
  };
}

function itemsOf({ target }: Binding): string {
  return (target.kind === "serviceRoot" ? undefined : splitItems(target.path).items) ?? "requests";
}

function locate(binding: Binding, segments: readonly string[]): Where {
  const text = segments.join("/");
  if (byteLength(text) > MAX_BYTES) return unbound;
  if (text === "") {
    const root = binding.patterns.some(({ atoms }) => atoms.length === 0);
    return binding.target.kind === "parent" && root ? { kind: "name", name: Name.root } : unbound;
  }
  const name = Name.parse(text);
  if (name !== undefined) {
    return binding.patterns.some((pattern) => pattern.matches(name)) ? { kind: "name", name } : unbound;
  }
  for (const pattern of binding.patterns) {
    const range = restrict(pattern, segments, (variable) => binding.wildcards.has(variable));
    if (range !== undefined) return { kind: "wildcard", pattern: range };
  }
  return unbound;
}

/**
 * The names of a pattern with these segments, where `-` or an open segment
 * stands for any ID, if it may.
 */
function restrict(
  pattern: Pattern,
  segments: readonly string[],
  mayOpen: (variable: string, at: number) => boolean,
  open: ReadonlySet<number> = new Set(),
): Pattern | undefined {
  if (pattern.atoms.length !== segments.length) return undefined;
  const atoms: Atom[] = [];
  for (const [at, atom] of pattern.atoms.entries()) {
    const segment = segments[at]!;
    if (segment === "-" || open.has(at)) {
      if (atom.kind !== "id" || !mayOpen(atom.variable, at)) return undefined;
      atoms.push(atom);
    } else {
      if (!isSegment(segment) || (atom.kind === "literal" && atom.text !== segment)) return undefined;
      atoms.push({ kind: "literal", text: segment });
    }
  }
  return new Pattern(atoms);
}

function parentOf(where: Where): Where {
  switch (where.kind) {
    case "name":
      return { kind: "name", name: where.name.parent() };
    case "wildcard": {
      const pattern = where.pattern.parent();
      return pattern.atoms.length === 0 ? unbound : { kind: "wildcard", pattern };
    }
    case "oneOf":
      return { kind: "oneOf", patterns: where.patterns.map((pattern) => pattern.parent()) };
    default:
      return where;
  }
}

/** Whether the direct parent of an item is the one that its batch names. */
function isUnder(parent: Where, item: Where | undefined, creates: boolean): boolean {
  if (parent.kind === "unbound") return false;
  if (item?.kind !== "name") return true;
  const own = creates ? item.name : item.name.parent();
  if (parent.kind === "name") return parent.name.equals(own);
  return parent.kind === "wildcard" && parent.pattern.matches(own);
}
