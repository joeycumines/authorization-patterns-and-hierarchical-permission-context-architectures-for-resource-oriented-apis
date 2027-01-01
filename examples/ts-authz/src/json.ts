// Reads a request from its JSON form, by the types of the manifest.

import { type JsonValue, fromJson } from "@bufbuild/protobuf";
import { base64Decode } from "@bufbuild/protobuf/wire";
import { DurationSchema, TimestampSchema } from "@bufbuild/protobuf/wkt";
import type { Interpretation, MessageType } from "./interpretation.ts";
import type { ManifestField } from "./manifest.ts";
import { malformed, Message, type Scalar } from "./message.ts";

/** The message that a JSON text holds. Throws if it is not one of this type. */
export function readJson(api: Interpretation, type: string, text: string): Message {
  let json: JsonValue;
  try {
    json = JSON.parse(text) as JsonValue;
  } catch {
    return malformed("not JSON");
  }
  return new Reader(api).message(type, json);
}

const WRAPPER = /^google\.protobuf\.(Double|Float|U?Int64|U?Int32|Bool|String|Bytes)Value$/;

class Reader {
  readonly #api: Interpretation;

  constructor(api: Interpretation) {
    this.#api = api;
  }

  message(type: string, json: JsonValue): Message {
    const known = this.#wellKnown(type, json);
    if (known !== undefined) return known;
    if (!isObject(json)) return malformed(`${type} is not an object`);
    const message = new Message();
    const declared = this.#type(type);
    const oneofs = new Set<string>();
    const seen = new Set<string>();
    for (const [key, value] of Object.entries(json)) {
      const matches = declared.fields.filter(({ name, jsonName }) => name === key || jsonName === key);
      const field = matches[0];
      if (field === undefined || matches.length > 1) return malformed(`${type} has no "${key}"`);
      if (seen.has(field.name)) return malformed(`"${key}" is given twice`);
      seen.add(field.name);
      // `null` is an absent value, except where it is a value of the type.
      if (value === null && (field.repeated || !takesNull(field))) continue;
      if (field.oneof !== undefined) {
        if (oneofs.has(field.oneof)) return malformed(`two members of ${field.oneof}`);
        oneofs.add(field.oneof);
      }
      this.#field(message, field, value);
    }
    return message;
  }

  #type(name: string): MessageType {
    return this.#api.messages.get(name) ?? malformed(`unknown type ${name}`);
  }

  #field(message: Message, field: ManifestField, json: JsonValue): void {
    const entry = field.type === undefined ? undefined : this.#api.messages.get(field.type);
    if (field.repeated && entry?.mapEntry) {
      if (!isObject(json)) return malformed(`"${field.name}" is not an object`);
      // Nothing binds or guards a single entry of a map, so only check it.
      const value = entry.fields.find(({ name }) => name === "value") ?? malformed("a map");
      for (const member of Object.values(json)) {
        this.#value(value, member);
        message.add(field.name, true, true);
      }
    } else if (field.repeated) {
      if (!Array.isArray(json)) return malformed(`"${field.name}" is not a list`);
      for (const item of json) message.add(field.name, this.#value(field, item), true);
    } else {
      const value = this.#value(field, json);
      message.add(field.name, value, field.explicit || !isDefault(value), field.oneof);
    }
  }

  #value(field: ManifestField, json: JsonValue): Message | Scalar {
    if (json === null && !takesNull(field)) return malformed(`"${field.name}" holds null`);
    if (field.kind === "MESSAGE" || field.kind === "GROUP") {
      return this.message(field.type ?? "", json);
    }
    return field.kind === "ENUM" ? this.#enum(field, json) : scalar(field.kind, json);
  }

  #enum(field: ManifestField, json: JsonValue): number {
    if (json === null) return 0;
    const declared = this.#api.enums.get(field.type ?? "") ?? malformed(`unknown type ${field.type}`);
    if (typeof json === "string") {
      return declared.values.get(json) ?? malformed(`${field.type} has no ${json}`);
    }
    const number = Number(integer(json, 32, false));
    if (declared.closed && ![...declared.values.values()].includes(number)) {
      return malformed(`${field.type} has no ${number}`);
    }
    return number;
  }

  /** The types that JSON writes in a way of their own. */
  #wellKnown(type: string, json: JsonValue): Message | undefined {
    const message = new Message();
    switch (type) {
      case "google.protobuf.Timestamp":
      case "google.protobuf.Duration": {
        const schema = type.endsWith("Timestamp") ? TimestampSchema : DurationSchema;
        const { seconds, nanos } = attempt(() => fromJson(schema, json));
        message.add("seconds", seconds, seconds !== 0n);
        message.add("nanos", nanos, nanos !== 0);
        return message;
      }
      case "google.protobuf.FieldMask": {
        if (typeof json !== "string") return malformed("a mask is not text");
        for (const path of maskPaths(json)) message.add("paths", path, true);
        return message;
      }
      case "google.protobuf.Any": {
        if (!isObject(json)) return malformed("Any is not an object");
        const members = Object.keys(json).length;
        if (members === 0) return message;
        const url = json["@type"];
        const name = typeof url === "string" ? /\/([^/]+)$/.exec(url)?.[1] : undefined;
        if (typeof url !== "string" || !name || !this.#api.manifest.anyTypes?.includes(name)) {
          return malformed("Any holds an unknown type");
        }
        if (name === "google.protobuf.Empty" && members !== 1) return malformed("Empty has members");
        message.add("type_url", url, true);
        if (members > 1) message.add("value", true, true);
        return message;
      }
      case "google.protobuf.Value": {
        if (json === null) message.add("null_value", 0, true);
        else if (typeof json === "boolean") message.add("bool_value", json, true);
        else if (typeof json === "number") message.add("number_value", scalar("DOUBLE", json), true);
        else if (typeof json === "string") message.add("string_value", json, true);
        else if (Array.isArray(json)) message.add("list_value", container("values", json), true);
        else message.add("struct_value", container("fields", json), true);
        return message;
      }
      case "google.protobuf.ListValue":
        return Array.isArray(json) ? container("values", json) : malformed("not a list");
      case "google.protobuf.Struct":
        return isObject(json) ? container("fields", json) : malformed("not an object");
    }
    if (!WRAPPER.test(type)) return undefined;
    const field = this.#type(type).fields[0] ?? malformed(type);
    const value = this.#value(field, json);
    message.add(field.name, value, !isDefault(value));
    return message;
  }
}

/** Whether a dynamic value holds anything. A guard cannot name what it is. */
function container(name: string, json: object): Message {
  const message = new Message();
  message.add(name, true, Object.keys(json).length > 0);
  return message;
}

function isObject(json: JsonValue): json is { [key: string]: JsonValue } {
  return typeof json === "object" && json !== null && !Array.isArray(json);
}

function takesNull(field: ManifestField): boolean {
  return field.type === "google.protobuf.NullValue" || field.type === "google.protobuf.Value";
}

/** Negative zero is not the default of a floating-point field. */
function isDefault(value: Message | Scalar): boolean {
  return value === "" || value === false || value === 0n || Object.is(value, 0);
}

function attempt<T>(read: () => T): T {
  try {
    return read();
  } catch (error) {
    return malformed(String(error));
  }
}

function scalar(kind: string, json: JsonValue): Scalar {
  switch (kind) {
    case "BOOL":
      return typeof json === "boolean" ? json : malformed("not true or false");
    case "STRING":
      return typeof json === "string" && json.isWellFormed() ? json : malformed("not text");
    case "BYTES":
      if (typeof json !== "string") return malformed("not bytes");
      return attempt(() => base64Decode(json)).toString();
    case "DOUBLE":
    case "FLOAT":
      return float(json);
    default:
      return integer(json, kind.endsWith("32") ? 32 : 64, /^(UINT|FIXED)/.test(kind));
  }
}

const NUMBER = /^-?(0|[1-9]\d*)(\.\d+)?([eE][+-]?\d+)?$/;

function float(json: JsonValue): number {
  if (json === "NaN" || json === "Infinity" || json === "-Infinity") return Number(json);
  if (typeof json !== "number" && !(typeof json === "string" && NUMBER.test(json))) {
    return malformed("not a number");
  }
  const value = Number(json);
  return Number.isFinite(value) ? value : malformed("too large");
}

/** Integers can be numbers or decimal text, also with a zero fraction. */
function integer(json: JsonValue, width: 32 | 64, unsigned: boolean): bigint {
  const text = typeof json === "number" || typeof json === "string" ? String(json) : "";
  let value: bigint;
  if (/^-?(0|[1-9]\d*)$/.test(text)) {
    value = BigInt(text);
  } else if (NUMBER.test(text) && Number.isInteger(Number(text))) {
    value = BigInt(Number(text));
  } else {
    return malformed("not an integer");
  }
  const range = unsigned ? BigInt.asUintN(width, value) : BigInt.asIntN(width, value);
  return range === value ? value : malformed("out of range");
}

/**
 * The paths of a JSON mask in the spelling of a binary one. Beside field names
 * they can hold `*` and quoted map keys, which a service with field guards
 * reads itself (§4.5).
 */
function maskPaths(text: string): string[] {
  if (text === "") return [];
  // Split at the commas that an even number of quotes follows.
  return text.split(/,(?=[^`]*(?:`[^`]*`[^`]*)*$)/).map((path) => {
    if (!/^(?:[a-z][a-zA-Z0-9]*|\*|`[^`]*`)(?:\.(?:[a-z][a-zA-Z0-9]*|\*|`[^`]*`))*$/.test(path)) {
      return malformed(`"${path}" is not a path`);
    }
    return path.replace(/`[^`]*`|[A-Z]/g, (part) =>
      part.startsWith("`") ? part : `_${part.toLowerCase()}`,
    );
  });
}
