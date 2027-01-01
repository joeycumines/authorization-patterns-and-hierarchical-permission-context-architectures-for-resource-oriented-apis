// The types and options of a descriptor set, however the client got it.

import {
  type DescFile,
  type DescMessage,
  fromBinary,
  isFieldSet,
  type Message,
  type MessageShape,
} from "@bufbuild/protobuf";
import { protoCamelCase } from "@bufbuild/protobuf/reflect";
import { BinaryReader, WireType } from "@bufbuild/protobuf/wire";
import {
  type DescriptorProto,
  Edition,
  type EnumDescriptorProto,
  FeatureSet_EnumType,
  FeatureSet_FieldPresence,
  type FeatureSet,
  type FieldDescriptorProto,
  FieldDescriptorProto_Label,
  FieldDescriptorProtoSchema,
  FieldDescriptorProto_Type,
  type FileDescriptorProto,
  FileDescriptorSetSchema,
  type MethodDescriptorProto,
} from "@bufbuild/protobuf/wkt";

/** A declaration that this client cannot read. The server may know more. */
export class DescriptorError extends Error {
  override name = "DescriptorError";
}

export interface FieldType {
  readonly name: string;
  readonly jsonName: string;
  readonly kind: keyof typeof FieldDescriptorProto_Type;
  /** The full name of the message or enum. */
  readonly type?: string;
  readonly repeated: boolean;
  /** Whether a field that is not set differs from one with the default value. */
  readonly explicit: boolean;
  readonly oneof?: string;
  readonly proto: FieldDescriptorProto;
}

export interface MessageInfo {
  readonly name: string;
  readonly package: string;
  readonly mapEntry: boolean;
  readonly fields: readonly FieldType[];
  readonly proto: DescriptorProto;
}

export interface EnumInfo {
  readonly name: string;
  readonly closed: boolean;
  readonly values: readonly { readonly name: string; readonly number: number }[];
}

export interface ServiceInfo {
  readonly name: string;
  readonly package: string;
  readonly methods: readonly MethodDescriptorProto[];
  readonly options: Message | undefined;
}

/** What a file or a message says about the fields and enums in it. */
interface Features {
  readonly explicit: boolean;
  readonly closed: boolean;
}

export class Schema {
  readonly files: readonly FileDescriptorProto[];
  /** In the order of the files, and in each file from the outside in. */
  readonly messages = new Map<string, MessageInfo>();
  readonly enums = new Map<string, EnumInfo>();
  readonly services = new Map<string, ServiceInfo>();

  constructor(files: readonly FileDescriptorProto[]) {
    this.files = files;
    for (const file of files) {
      // It describes descriptors. A request cannot use its types.
      if (file.name !== "google/protobuf/descriptor.proto") this.#read(file);
    }
  }

  /** From the bytes of a `FileDescriptorSet` with imports, as from reflection. */
  static decode(bytes: Uint8Array): Schema {
    return new Schema(fromBinary(FileDescriptorSetSchema, bytes).file);
  }

  /** From generated code. */
  static of(file: DescFile): Schema {
    const files = new Map<string, FileDescriptorProto>();
    const visit = (next: DescFile) => {
      if (files.has(next.name)) return;
      next.dependencies.forEach(visit);
      files.set(next.name, next.proto);
    };
    visit(file);
    return new Schema([...files.values()]);
  }

  message(name: string): MessageInfo {
    const found = this.messages.get(name);
    if (found === undefined) throw new DescriptorError(`${name} is not in the descriptors`);
    return found;
  }

  /** The number of an extension, such as `method` in a package of options. */
  extension(optionPackage: string, name: string): number | undefined {
    return this.files
      .filter((file) => file.package === optionPackage)
      .flatMap((file) => file.extension)
      .find((extension) => extension.name === name)?.number;
  }

  #read(file: FileDescriptorProto): void {
    const proto2 = file.syntax === "" || file.syntax === "proto2";
    const features = override({ explicit: file.syntax !== "proto3", closed: proto2 }, file.options);
    if (file.syntax === "editions" && file.edition < Edition.EDITION_2023) {
      throw new DescriptorError(`${file.name} has an unknown edition`);
    }
    for (const declared of file.enumType) this.#readEnum(file.package, declared, features);
    const queue = file.messageType.map((proto) => ({ parent: file.package, proto, features }));
    for (const next of queue) {
      const name = qualified(next.parent, next.proto.name);
      const inner = override(next.features, next.proto.options);
      this.messages.set(name, {
        name,
        package: file.package,
        mapEntry: next.proto.options?.mapEntry ?? false,
        fields: next.proto.field.map((field) => readField(next.proto, field, inner)),
        proto: next.proto,
      });
      for (const declared of next.proto.enumType) this.#readEnum(name, declared, features);
      for (const proto of next.proto.nestedType) queue.push({ parent: name, proto, features: inner });
    }
    for (const service of file.service) {
      const name = qualified(file.package, service.name);
      const { method: methods, options } = service;
      this.services.set(name, { name, package: file.package, methods, options });
    }
  }

  #readEnum(parent: string, proto: EnumDescriptorProto, features: Features): void {
    const name = qualified(parent, proto.name);
    const { closed } = override(features, proto.options);
    const values = proto.value.map((value) => ({ name: value.name, number: value.number }));
    this.enums.set(name, { name, closed, values });
  }
}

function readField(message: DescriptorProto, proto: FieldDescriptorProto, inherited: Features): FieldType {
  const repeated = proto.label === FieldDescriptorProto_Label.REPEATED;
  const isMessage = proto.type === FieldDescriptorProto_Type.MESSAGE;
  const { explicit } = override(inherited, proto.options);
  const member = isFieldSet(proto, FieldDescriptorProtoSchema.field.oneofIndex);
  const oneof = member && !proto.proto3Optional ? message.oneofDecl[proto.oneofIndex]?.name : undefined;
  return {
    name: proto.name,
    // Only a compiler is sure to write the JSON name.
    jsonName: proto.jsonName || protoCamelCase(proto.name),
    kind: FieldDescriptorProto_Type[proto.type] as FieldType["kind"],
    ...(proto.typeName === "" ? {} : { type: proto.typeName.replace(/^\./, "") }),
    repeated,
    explicit: !repeated && (isMessage || member || explicit),
    ...(oneof === undefined ? {} : { oneof }),
    proto,
  };
}

function override(
  inherited: Features,
  options: { readonly features?: FeatureSet | undefined } | undefined,
): Features {
  const { fieldPresence: presence, enumType } = options?.features ?? {};
  return {
    explicit: presence ? presence !== FeatureSet_FieldPresence.IMPLICIT : inherited.explicit,
    closed: enumType ? enumType === FeatureSet_EnumType.CLOSED : inherited.closed,
  };
}

/** An option of this set's own package. Its number is not known to any code. */
export function customOption<Desc extends DescMessage>(
  options: Message | undefined,
  number: number | undefined,
  schema: Desc,
): MessageShape<Desc> | undefined {
  const bytes = optionBytes(options, number);
  return bytes && fromBinary(schema, bytes);
}

function optionBytes(options: Message | undefined, number: number | undefined): Uint8Array | undefined {
  const found = options?.$unknown?.filter(({ no }) => no === number) ?? [];
  if (found.length > 1) throw new DescriptorError(`option ${number} is given twice`);
  return found[0] && new BinaryReader(found[0].data).bytes();
}

/** One text in an option that is a message. */
export function textOption(options: Message | undefined, number: number | undefined, field: number): string {
  const reader = new BinaryReader(optionBytes(options, number) ?? new Uint8Array());
  let text = "";
  while (reader.pos < reader.len) {
    const [no, type] = reader.tag();
    if (no === field && type === WireType.LengthDelimited) text = reader.string();
    else reader.skip(type, no);
  }
  return text;
}

export function qualified(parent: string, name: string): string {
  return parent === "" ? name : `${parent}.${name}`;
}
