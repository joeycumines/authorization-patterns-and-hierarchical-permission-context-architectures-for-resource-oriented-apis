// Reads a request from its binary form, by the descriptors of its type.

import type { DescField, DescMessage } from "@bufbuild/protobuf";
import { ScalarType } from "@bufbuild/protobuf";
import { BinaryReader, WireType } from "@bufbuild/protobuf/wire";
import { FeatureSet_FieldPresence } from "@bufbuild/protobuf/wkt";
import { malformed, Message, type Scalar } from "./message.ts";

const MAX_BYTES = 4 * 1024 * 1024;

/** The message that the bytes hold. Throws if they are not one of this type. */
export function readBinary(type: DescMessage, bytes: Uint8Array): Message {
  if (bytes.length > MAX_BYTES) return malformed("too large");
  const message = new Message();
  try {
    const reader = new BinaryReader(bytes);
    merge(message, type, reader, reader.len);
  } catch (error) {
    return malformed(String(error));
  }
  return message;
}

/** Reads fields up to `end`, or up to the end of the group with this number. */
function merge(
  message: Message,
  type: DescMessage,
  reader: BinaryReader,
  end: number,
  group?: number,
): void {
  while (reader.pos < end) {
    const [number, wire] = reader.tag();
    if (wire === WireType.EndGroup) {
      if (number === group) return;
      return malformed("a group ends that did not start");
    }
    const field = type.fields.find((candidate) => candidate.number === number);
    if (field === undefined || !read(message, field, reader, wire)) reader.skip(wire, number);
  }
  if (group !== undefined || reader.pos !== end) malformed("a message ends too early");
}

/** Reads one occurrence of a field, unless its wire type is another one. */
function read(message: Message, field: DescField, reader: BinaryReader, wire: WireType): boolean {
  const repeated = field.fieldKind === "list" || field.fieldKind === "map";
  const oneof = field.oneof?.name;
  if (field.fieldKind === "map") {
    if (wire !== WireType.LengthDelimited) return false;
    checkEntry(field, reader);
    message.add(field.name, true, true);
    return true;
  }
  if (field.message !== undefined) {
    const isGroup = field.delimitedEncoding;
    if (wire !== (isGroup ? WireType.StartGroup : WireType.LengthDelimited)) return false;
    // A singular message that occurs again adds to what is there.
    let child = repeated ? undefined : message.message(field.name);
    if (child === undefined) {
      child = new Message();
      put(message, field, child, true, oneof);
    }
    if (isGroup) merge(child, field.message, reader, reader.len, field.number);
    else merge(child, field.message, reader, reader.uint32() + reader.pos);
    return true;
  }
  const kind = field.enum === undefined ? field.scalar : ScalarType.INT32;
  const expected = wireType(kind);
  if (wire === expected) {
    putScalar(message, field, scalar(field, kind, reader, wire), oneof);
    return true;
  }
  if (!repeated || wire !== WireType.LengthDelimited) return false;
  const end = reader.uint32() + reader.pos;
  while (reader.pos < end) putScalar(message, field, scalar(field, kind, reader, expected), oneof);
  if (reader.pos !== end) malformed("a list ends too early");
  return true;
}

/** Nothing binds or guards a single entry of a map, so only check that it is one. */
function checkEntry(field: DescField & { fieldKind: "map" }, reader: BinaryReader): void {
  const end = reader.uint32() + reader.pos;
  while (reader.pos < end) {
    const [number, wire] = reader.tag();
    const kind = number === 1 ? field.mapKey : field.mapKind === "scalar" ? field.scalar : ScalarType.INT32;
    const isMessage = number === 2 && field.mapKind === "message";
    const expected = isMessage ? WireType.LengthDelimited : wireType(kind);
    if (number > 2 || wire !== expected) reader.skip(wire, number);
    else if (isMessage) merge(new Message(), field.message, reader, reader.uint32() + reader.pos);
    else scalar(field, kind, reader, wire);
  }
  if (reader.pos !== end) malformed("an entry ends too early");
}

function putScalar(message: Message, field: DescField, value: Scalar, oneof?: string): void {
  if (field.enum !== undefined && !field.enum.open && !(Number(value) in field.enum.value)) {
    // Protobuf calls the field unset, but some runtimes keep the number, so
    // its guard applies (§4.5).
    const known = message.fields.get(field.name);
    if (known === undefined) {
      message.fields.set(field.name, { values: [], populated: true, oneof });
    } else {
      known.populated = true;
    }
    return;
  }
  const isDefault = value === "" || value === false || value === 0n;
  const implicit = field.presence === FeatureSet_FieldPresence.IMPLICIT;
  put(message, field, value, !(implicit && isDefault), oneof);
}

/** The last value of a singular field counts, and the last member of a oneof. */
function put(
  message: Message,
  field: DescField,
  value: Message | Scalar,
  populated: boolean,
  oneof?: string,
): void {
  if (oneof !== undefined) {
    for (const [name, other] of message.fields) {
      if (name !== field.name && other.oneof === oneof) message.fields.delete(name);
    }
  }
  if (field.fieldKind !== "list") message.fields.delete(field.name);
  message.add(field.name, value, populated || field.fieldKind === "list", oneof);
}

function wireType(kind: ScalarType): WireType {
  switch (kind) {
    case ScalarType.STRING:
    case ScalarType.BYTES:
      return WireType.LengthDelimited;
    case ScalarType.DOUBLE:
    case ScalarType.FIXED64:
    case ScalarType.SFIXED64:
      return WireType.Bit64;
    case ScalarType.FLOAT:
    case ScalarType.FIXED32:
    case ScalarType.SFIXED32:
      return WireType.Bit32;
    default:
      return WireType.Varint;
  }
}

/** Two values are equal, or the default, exactly if their bits are. */
function scalar(field: DescField, kind: ScalarType, reader: BinaryReader, wire: WireType): Scalar {
  if (kind === ScalarType.STRING) return reader.string("utf8Validation" in field && field.utf8Validation === true);
  if (kind === ScalarType.BYTES) return reader.bytes().toString();
  if (kind === ScalarType.BOOL) return reader.bool();
  if (wire === WireType.Bit32) return BigInt(reader.fixed32());
  if (wire === WireType.Bit64) return BigInt(reader.fixed64());
  const value = BigInt(reader.uint64());
  switch (kind) {
    case ScalarType.INT32:
      return BigInt.asIntN(32, value);
    case ScalarType.UINT32:
    case ScalarType.SINT32:
      return BigInt.asUintN(32, value);
    default:
      return value;
  }
}
