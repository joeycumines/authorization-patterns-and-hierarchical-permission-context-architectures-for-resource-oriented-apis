// Which guarded fields a request writes (§4.5). It is a matter of the request
// alone, so a client and the server find the same guards.

import type { Permission, WriteField, Writer } from "./interpretation.ts";
import { Message } from "./message.ts";

const MAX_MASK_PATHS = 1024;
const MAX_POPULATED = 10_000;
const MAX_WILDCARDS = 8;

export interface Selection {
  readonly guards: readonly Permission[];
  /** A mask is malformed. It then counts as one that names every field. */
  readonly invalid: boolean;
}

/** What one item, or a request without items, says about its write. */
export interface Write {
  /** The resource in the request, if there is one. */
  readonly body: Message | undefined;
  /** The masks that apply. An item can have one beside that of its batch. */
  readonly masks: readonly (readonly string[])[];
  /** Whether the resource is created if it does not exist. */
  readonly upsert: boolean;
}

export function selectGuards(writer: Writer, write: Write): Selection {
  let written = new Written(writer.messages);
  let valid = true;
  for (const mask of write.masks) {
    if (!written.addMask(mask)) valid = false;
  }
  if (writer.operation === "CREATE") {
    // A mask neither narrows nor extends a creation, which has no earlier
    // member of a oneof to clear either.
    written = new Written(writer.messages);
    populate(written, write.body, false);
  } else {
    const masked = write.masks.length > 0;
    if (!masked && writer.operation === "REPLACE") written.addAll();
    else if (!masked || write.upsert) populate(written, write.body, true);
  }
  if (!valid) written.addAll();
  return { guards: written.guards(), invalid: !valid };
}

function populate(written: Written, body: Message | undefined, clears: boolean): void {
  const paths = body === undefined ? [] : populated(written.messages, body);
  if (paths.length > MAX_POPULATED) written.addAll();
  else for (const path of paths) written.add(path, clears);
}

/**
 * The paths that a request without a mask writes: singular messages down to
 * their fields, and collections as a whole. An empty message writes nothing,
 * unless it is the chosen member of a oneof.
 */
function populated(messages: Writer["messages"], body: Message): string[][] {
  const paths: string[][] = [];
  const queue: { message: Message; type: number; path: string[] }[] = [
    { message: body, type: 0, path: [] },
  ];
  for (const { message, type, path } of queue) {
    for (const [name, field] of message.fields) {
      const declared = messages[type]?.find((candidate) => candidate.name === name);
      if (!field.populated || declared === undefined || !declared.writable) continue;
      const here = [...path, name];
      const child = field.values[0];
      if (declared.collection || declared.child === undefined || !(child instanceof Message)) {
        paths.push(here);
      } else if ([...child.fields.values()].some((inner) => inner.populated)) {
        queue.push({ message: child, type: declared.child, path: here });
      } else if (declared.oneof !== undefined) {
        paths.push(here);
      }
    }
  }
  return paths;
}

/** Where a path stands: before a field name, or before a key or an index. */
interface Position {
  /** Messages of which the next segment names a field. */
  readonly fields: Set<number>;
  /** Messages in a collection of which the next segment names one. */
  readonly elements: Set<number>;
  /** The last segment named a singular field, in which `*` has no meaning. */
  singular: boolean;
}

const nowhere = (): Position => ({ fields: new Set(), elements: new Set(), singular: false });

/** The fields that a request writes, by the message that they are in. */
class Written {
  readonly messages: Writer["messages"];
  readonly #fields = new Set<WriteField>();
  /** Messages of which every field is written. */
  readonly #whole = new Set<number>();

  constructor(messages: Writer["messages"]) {
    this.messages = messages;
  }

  addAll(): void {
    this.#whole.add(0);
  }

  /** `false` if the mask is malformed. */
  addMask(mask: readonly string[]): boolean {
    if (mask.length > MAX_MASK_PATHS) return false;
    if (mask.includes("*")) this.addAll();
    return mask.every((text) => {
      const path = splitPath(text);
      return path !== undefined && this.add(path, true);
    });
  }

  /**
   * Adds what a path writes: the field, what is in it and what it is in. If
   * `clears`, choosing a member of a oneof also writes the other members.
   */
  add(path: readonly string[], clears: boolean): boolean {
    const positions = this.#follow(path);
    if (positions === undefined) return false;
    // Go back from the end, because a route that ends at a field which nobody
    // can write does not write the messages on its way.
    let after = positions[path.length]!;
    for (const message of [...after.fields, ...after.elements]) this.#whole.add(message);
    for (let at = path.length - 1; at >= 0; at--) {
      const here = positions[at]!;
      const before = nowhere();
      for (const message of here.elements) if (after.fields.has(message)) before.elements.add(message);
      for (const message of here.fields) {
        if (this.#writes(message, path[at]!, after, clears)) before.fields.add(message);
      }
      after = before;
    }
    return true;
  }

  /** Every guard on a written field. */
  guards(): Permission[] {
    for (const message of this.#whole) {
      for (const field of this.messages[message] ?? []) {
        if (field.child !== undefined) this.#whole.add(field.child);
      }
    }
    const guards = new Set<Permission>();
    for (const [message, fields] of this.messages.entries()) {
      for (const field of fields) {
        const written = this.#whole.has(message) || this.#fields.has(field);
        if (field.guard !== undefined && field.writable && written) guards.add(field.guard);
      }
    }
    return [...guards];
  }

  /** Where the path stands before each segment, and after the last one. */
  #follow(path: readonly string[]): Position[] | undefined {
    const start = nowhere();
    start.fields.add(0);
    const positions = [start];
    let wildcards = 0;
    for (const segment of path) {
      const here = positions.at(-1)!;
      if (segment === "*" && (here.singular || ++wildcards > MAX_WILDCARDS)) return undefined;
      const next = nowhere();
      for (const message of here.elements) next.fields.add(message);
      for (const message of here.fields) {
        for (const field of this.messages[message] ?? []) {
          if (!names(segment, field)) continue;
          if (!field.collection) next.singular = true;
          if (field.child !== undefined) {
            (field.collection ? next.elements : next.fields).add(field.child);
          }
        }
      }
      positions.push(next);
    }
    return positions;
  }

  /** Whether a segment, and the path after it, write anything in a message. */
  #writes(message: number, segment: string, after: Position, clears: boolean): boolean {
    let named = false;
    let writes = false;
    for (const field of this.messages[message] ?? []) {
      if (!names(segment, field)) continue;
      named = true;
      if (!field.writable) continue;
      if (clears && this.#clearSiblings(message, field)) writes = true;
      const { child } = field;
      if (child === undefined || (field.collection ? after.elements : after.fields).has(child)) {
        this.#fields.add(field);
        writes = true;
      }
    }
    // The guards above a name that does not exist still apply.
    return writes || !named;
  }

  #clearSiblings(message: number, chosen: WriteField): boolean {
    const siblings = (this.messages[message] ?? []).filter(
      (field) =>
        field !== chosen &&
        field.writable &&
        field.oneof !== undefined &&
        field.oneof === chosen.oneof,
    );
    for (const field of siblings) {
      this.#fields.add(field);
      if (field.child !== undefined) this.#whole.add(field.child);
    }
    return siblings.length > 0;
  }
}

function names(segment: string, field: WriteField): boolean {
  return segment === "*" || segment === field.name;
}

/** The segments of a mask path. A dot between backquotes belongs to a key. */
function splitPath(text: string): string[] | undefined {
  const segments = text.match(/(?:[^.`]|`[^`]*`)+/g) ?? [];
  if (text === "" || segments.join(".") !== text) return undefined;
  const path = segments.map((segment) => {
    const plain = segment.replaceAll("`", "");
    // A quoted `*` is a key and not a wildcard.
    return plain === "*" && segment !== "*" ? "`*`" : plain;
  });
  return path.includes("") ? undefined : path;
}
