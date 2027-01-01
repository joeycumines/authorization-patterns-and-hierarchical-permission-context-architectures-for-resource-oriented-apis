// A request as its receiver will read it. It is read from its encoding, so a
// client needs no generated types, and sees what those drop. A field guard also
// applies to a number that a closed enum does not declare, for one (§4.5).

export type Scalar = string | number | bigint | boolean;
export type Value = Scalar | Message;

export interface Field {
  readonly values: Value[];
  /** Whether the request sets the field, and not to a default without presence. */
  populated: boolean;
  readonly oneof: string | undefined;
}

export class Message {
  readonly fields = new Map<string, Field>();

  /** The field, if the request has a value for it. */
  field(name: string): Field | undefined {
    const field = this.fields.get(name);
    return field !== undefined && field.values.length > 0 ? field : undefined;
  }

  /** The field at a path through singular messages. */
  at(path: string): Field | undefined {
    const names = path.split(".");
    const last = names.pop() ?? "";
    let message: Message | undefined = this;
    for (const name of names) message = message?.message(name);
    return message?.field(last);
  }

  /** The text at a path, or `""` if there is none. */
  text(path: string): string {
    const value = single(this.at(path));
    return typeof value === "string" ? value : "";
  }

  flag(path: string): boolean {
    return single(this.at(path)) === true;
  }

  message(name: string): Message | undefined {
    const value = this.field(name)?.values[0];
    return value instanceof Message ? value : undefined;
  }

  /** The paths of a field mask, or `undefined` if the request has no mask. */
  mask(name: string): string[] | undefined {
    const mask = this.message(name);
    return mask && (mask.fields.get("paths")?.values ?? []).filter((path) => typeof path === "string");
  }

  add(name: string, value: Value, populated: boolean, oneof?: string): void {
    const field = this.fields.get(name);
    if (field === undefined) {
      this.fields.set(name, { values: [value], populated, oneof });
    } else {
      field.values.push(value);
      field.populated ||= populated;
    }
  }
}

function single(field: Field | undefined): Value | undefined {
  return field?.values.length === 1 ? field.values[0] : undefined;
}

/** A request that the server would refuse to read. */
export class MalformedRequest extends Error {
  override name = "MalformedRequest";
}

export function malformed(what: string): never {
  throw new MalformedRequest(what);
}
