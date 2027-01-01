// Derives what an API declares from its descriptors (§4.2), for a client that
// has no manifest, such as an agent that uses server reflection.
//
// The service checked its declarations when it started. So this only reads
// them, and does not say what is wrong with one that is not valid. An RPC that
// it cannot read counts as undeclared, and the client leaves it to the server.

import { getExtension, hasExtension, type Message } from "@bufbuild/protobuf";
import {
  type FieldDescriptorProto,
  type MethodDescriptorProto,
  MethodOptions_IdempotencyLevel,
} from "@bufbuild/protobuf/wkt";
import {
  type ImportedMethod,
  type MethodAuthz,
  MethodAuthz_PartialSuccess,
  MethodAuthzSchema,
  type Requirement as RequirementOption,
  Requirement_AccessClass,
  type ServiceAuthz,
  ServiceAuthzSchema,
} from "./gen/authz/v1/annotations_pb.ts";
import { FieldAuthz_AccessClass, FieldAuthzSchema } from "./gen/authz/v1/field_guards_pb.ts";
import { field_behavior, FieldBehavior } from "./gen/google/api/field_behavior_pb.ts";
import {
  resource as resourceOption,
  resource_definition,
  resource_reference,
  type ResourceDescriptor,
} from "./gen/google/api/resource_pb.ts";
import { Interpretation } from "./interpretation.ts";
import type { AccessClass, Manifest, ManifestBinding, ManifestMethod, Target } from "./manifest.ts";
import { Pattern } from "./pattern.ts";
import {
  customOption,
  DescriptorError,
  type FieldType,
  type MessageInfo,
  qualified,
  type Schema,
  type ServiceInfo,
  textOption,
} from "./schema.ts";

const EMPTY = "google.protobuf.Empty";
const OPERATION = "google.longrunning.Operation";
/** The field of `google.longrunning.OperationInfo`. */
const METADATA_TYPE = 2;

export interface DescriptorOptions {
  /** The package with the API's own copy of the options in `authz.v1`. */
  readonly optionPackage?: string;
  /** The tag that came with the descriptors. Without one, the first reply sets it. */
  readonly etag?: string;
}

/** Interpret the API that a protobuf service belongs to. */
export function interpretDescriptors(
  schema: Schema,
  service: string,
  options?: DescriptorOptions,
): Interpretation {
  return new Interpretation(deriveManifest(schema, service, options));
}

export function deriveManifest(
  schema: Schema,
  service: string,
  { optionPackage = "authz.v1", etag = "" }: DescriptorOptions = {},
): Manifest {
  return new Deriver(schema, optionPackage).derive(service, etag);
}

type Operation = NonNullable<ManifestMethod["address"]>["operation"];

interface Resource {
  readonly type: string;
  /** The message of the resource, if it is in the descriptors. */
  readonly message: string | undefined;
  readonly nameField: string;
  readonly plural: string;
  readonly patterns: readonly Pattern[];
}

interface Permission {
  readonly key: string;
  readonly resourceType: string;
  readonly operation: string;
  readonly accessClass: AccessClass;
  readonly explicitGrantOnly: boolean;
}

interface Binding {
  readonly target: Target;
  readonly patterns: readonly Pattern[];
  readonly perItem: boolean;
  readonly wildcards: readonly string[];
}

interface Requirement {
  readonly permission: Permission;
  readonly binding: Binding;
  readonly condition?: string;
}

/** The standard method that an RPC is, and the resource that it acts on. */
interface Shape {
  readonly operation: Operation;
  readonly resource: Resource;
  readonly binding: Binding;
}

interface WriteField {
  readonly name: string;
  readonly child?: number;
  readonly collection: boolean;
  readonly writable: boolean;
  readonly oneof?: string;
  readonly guard?: Permission;
}

interface Writer {
  readonly operation: "CREATE" | "UPDATE" | "REPLACE";
  readonly body: string;
  readonly allowMissing: boolean;
  readonly binding: Binding;
  readonly messages: readonly (readonly WriteField[])[];
}

interface Method {
  readonly rpc: string;
  readonly proto: MethodDescriptorProto;
  readonly disposition: ManifestMethod["disposition"];
  readonly effect: ManifestMethod["effect"];
  readonly handlerPolicy?: string;
  readonly requirements: readonly Requirement[];
  readonly itemFilter?: string;
  readonly shape?: Shape | undefined;
  readonly batch?: Omit<NonNullable<ManifestMethod["batch"]>, "parent"> & { parent?: Binding };
  readonly writer?: Writer | undefined;
}

class Deriver {
  readonly #schema: Schema;
  readonly #methodOption: number;
  readonly #serviceOption: number;
  readonly #fieldOption: number | undefined;
  #api: string | undefined;
  /** The resources of the packages that serve the API. */
  #roster: readonly Resource[] = [];
  /** Every resource that a declaration can refer to. */
  readonly #byType = new Map<string, Resource>();
  readonly #byMessage = new Map<string, Resource>();

  constructor(schema: Schema, optionPackage: string) {
    const method = schema.extension(optionPackage, "method");
    const service = schema.extension(optionPackage, "service");
    if (method === undefined || service === undefined) {
      throw new DescriptorError(`${optionPackage} has no authorization options`);
    }
    this.#schema = schema;
    this.#methodOption = method;
    this.#serviceOption = service;
    this.#fieldOption = schema.extension(optionPackage, "field");
  }

  derive(name: string, etag: string): Manifest {
    const selected = this.#schema.services.get(name);
    if (selected === undefined) throw new DescriptorError(`${name} is not in the descriptors`);
    this.#api = this.#apiOf(selected);
    const siblings = [...this.#schema.services.values()].filter(
      (other) =>
        other !== selected &&
        this.#api !== undefined &&
        this.#serviceAuthz(other) !== undefined &&
        this.#apiOf(other) === this.#api,
    );
    const members = [selected, ...siblings];
    this.#roster = [...new Set(members.map((member) => member.package))].flatMap((owner) =>
      this.#resourcesOf(owner),
    );
    this.#collectResources();
    const imports = new Map<string, ImportedMethod>();
    for (const member of members) {
      for (const entry of this.#serviceAuthz(member)?.importedMethods ?? []) {
        if (!imports.has(entry.method)) imports.set(entry.method, entry);
      }
    }
    const methods = [
      ...members.flatMap((member) => member.methods.map((proto) => this.#local(member, proto))),
      ...[...imports.values()].map((entry) => this.#imported(entry)),
    ];
    return {
      schemaVersion: 1,
      descriptorEtag: etag,
      service: name,
      ...(this.#api === undefined ? {} : { apiService: this.#api }),
      enabledExtensions: methods.some(({ writer }) => guardsOf(writer).length > 0) ? ["FIELD_GUARDS"] : [],
      resources: this.#referenced(methods).map(({ type, plural, patterns }) => ({
        type,
        plural,
        patterns: patterns.map(String),
      })),
      keys: collectKeys(methods),
      methods: methods.map(writeMethod),
      ...this.#types(methods),
    };
  }

  #serviceAuthz({ options }: ServiceInfo): ServiceAuthz | undefined {
    const authz = customOption(options, this.#serviceOption, ServiceAuthzSchema);
    return authz && closed(authz, ...authz.importedMethods);
  }

  /** The logical service, stated or by the types of its resources. */
  #apiOf(service: ServiceInfo): string | undefined {
    const stated = this.#serviceAuthz(service)?.apiService;
    if (stated) return stated;
    const names = new Set(this.#resourcesOf(service.package).map(({ type }) => type.split("/")[0]!));
    return names.size === 1 ? [...names][0] : undefined;
  }

  #resourcesOf(owner: string): Resource[] {
    return [...this.#schema.messages.values()]
      .filter((message) => message.package === owner)
      .flatMap((message) => resourceOf(message) ?? []);
  }

  /** What an API's own packages say of a type counts, and else the first definition. */
  #collectResources(): void {
    const defined = this.#schema.files.flatMap(({ options }) =>
      options && hasExtension(options, resource_definition)
        ? getExtension(options, resource_definition).flatMap((option) => readResource(option) ?? [])
        : [],
    );
    const messages = [...this.#schema.messages.values()].flatMap((message) => resourceOf(message) ?? []);
    for (const resource of [...this.#roster, ...messages, ...defined]) {
      const known = this.#byType.get(resource.type) ?? resource;
      // A definition can leave out the plural, which another one then gives.
      const { plural } = known.plural === "" ? resource : known;
      this.#byType.set(resource.type, { ...known, plural });
      if (resource.message !== undefined && !this.#byMessage.has(resource.message)) {
        this.#byMessage.set(resource.message, resource);
      }
    }
  }

  #resource(type: string): Resource {
    const found = this.#byType.get(type);
    if (found === undefined) throw new DescriptorError(`${type} is not a resource`);
    return found;
  }

  #local(service: ServiceInfo, proto: MethodDescriptorProto): Method {
    const rpc = `${service.name}/${proto.name}`;
    return orUndeclared(rpc, proto, () => {
      const authz = customOption(proto.options, this.#methodOption, MethodAuthzSchema);
      if (authz === undefined) throw new DescriptorError(`${rpc} is not declared`);
      return this.#declared(rpc, service, proto, authz, isSafe(proto), this.#resourcesOf(service.package));
    });
  }

  /** An RPC of another API's service, which this one implements. */
  #imported({ method: rpc, authz, noSideEffects, unimplemented }: ImportedMethod): Method {
    const [name = "", member = ""] = rpc.split("/");
    const service = this.#schema.services.get(name);
    const proto = service?.methods.find((candidate) => candidate.name === member);
    if (service === undefined || proto === undefined) throw new DescriptorError(`${rpc} does not exist`);
    if (unimplemented) return { rpc, proto, disposition: "UNIMPLEMENTED", effect: "UNKNOWN", requirements: [] };
    return orUndeclared(rpc, proto, () => {
      if (authz === undefined) throw new DescriptorError(`${rpc} is not declared`);
      // A resource of the imported package counts too if its fields are guarded.
      const guarded = this.#resourcesOf(service.package).filter(
        (resource) =>
          !this.#roster.some(({ message }) => message === resource.message) &&
          isWrite(operationOf(member, resource)) &&
          this.#writeFields(resource).flat().some(({ guard }) => guard !== undefined),
      );
      const resources = [...this.#roster, ...guarded];
      return this.#declared(rpc, service, proto, authz, noSideEffects || isSafe(proto), resources);
    });
  }

  #declared(
    rpc: string,
    service: ServiceInfo,
    proto: MethodDescriptorProto,
    authz: MethodAuthz,
    safe: boolean,
    resources: readonly Resource[],
  ): Method {
    closed(authz, ...authz.requirements);
    const { form } = authz;
    if (form.case === "handlerPolicy") {
      const effect = safe ? "READ_ONLY" : "UNKNOWN";
      return { rpc, proto, disposition: "HANDLER_POLICY", effect, handlerPolicy: form.value, requirements: [] };
    }
    const input = this.#schema.message(typeName(proto.inputType));
    const shape = this.#shape(service, proto, input, resources);
    if (form.case === "standard") {
      if (shape === undefined) throw new DescriptorError(`${rpc} is not a standard method`);
      const { wildcardVariables: wildcards } = closed(form.value);
      const binding = shape.binding.perItem ? shape.binding : { ...shape.binding, wildcards };
      const permission = standardPermission(shape);
      const requirements = [{ permission, binding }, ...this.#upsert(input, shape)];
      const effect = permission.accessClass === "READ" ? "READ_ONLY" : permission.accessClass === "DELETE" ? "DESTRUCTIVE" : "MUTATING";
      const method: Method = {
        rpc,
        proto,
        disposition: "REQUIREMENTS",
        effect,
        requirements,
        shape: { ...shape, binding },
        writer: this.#writer(input, { ...shape, binding }),
      };
      return { ...method, ...this.#batch(service, method, input, authz, wildcards) };
    }
    if (authz.requirements.length === 0) throw new DescriptorError(`${rpc} has no requirements`);
    const requirements = authz.requirements.map((option) => this.#requirement(input, option));
    const located = shape && {
      ...shape,
      binding: { ...shape.binding, wildcards: wildcardsOf(requirements, shape.binding.target) },
    };
    const writer = located && this.#writer(input, located);
    const [first] = requirements;
    const method: Method = {
      rpc,
      proto,
      disposition: "REQUIREMENTS",
      effect: effectOf([...requirements.map(({ permission }) => permission), ...guardsOf(writer)], safe),
      requirements,
      ...(authz.itemFilter === "" ? {} : { itemFilter: `${this.#pluralOf(first!.permission.resourceType)}.${authz.itemFilter}` }),
      shape: located,
      writer,
    };
    const parent = wildcardsOf(requirements, { kind: "parent", path: "parent" });
    return { ...method, ...this.#batch(service, method, input, authz, parent) };
  }

  #requirement(input: MessageInfo, option: RequirementOption): Requirement {
    const { target } = option;
    const accessClass = nameOf(Requirement_AccessClass, option.accessClass);
    if (accessClass === undefined || accessClass === "ACCESS_CLASS_UNSPECIFIED") {
      throw new DescriptorError(`${option.operation} has an unknown access class`);
    }
    const condition = option.condition === "" ? {} : { condition: option.condition };
    const permission = (resourceType: string): Permission => ({
      key: `${this.#pluralOf(resourceType)}.${option.operation}`,
      resourceType,
      operation: option.operation,
      accessClass,
      explicitGrantOnly: option.explicitGrantOnly,
    });
    if (target.case === "serviceRoot") {
      closed(target.value);
      const binding = { target: { kind: "serviceRoot" }, patterns: [new Pattern([])], perItem: false, wildcards: [] } as const;
      return { permission: permission(option.resourceType || `${this.#api}/service`), binding, ...condition };
    }
    const path = target.value ?? this.#defaultTarget(input);
    const { field, message } = this.#follow(input, path);
    const reference = referenceOf(field);
    const owner = this.#byMessage.get(message.name);
    const ownType = owner?.nameField === field.name ? owner.type : undefined;
    const type = option.resourceType || (reference?.type ?? ownType);
    if (!type) throw new DescriptorError(`${path} names no resource`);
    const { patterns } = this.#resource(type);
    const isParent = !option.parentTarget && reference?.isParent === true;
    return {
      permission: permission(type),
      binding: {
        target: { kind: option.parentTarget ? "parentOf" : isParent ? "parent" : "resource", path },
        patterns: isParent ? parentsOf(patterns) : patterns,
        perItem: path.includes("[]"),
        wildcards: option.wildcardVariables,
      },
      ...condition,
    };
  }

  #pluralOf(type: string): string {
    return type === `${this.#api}/service` ? "service" : this.#resource(type).plural;
  }

  /** The field that a requirement is about if it does not say. */
  #defaultTarget(input: MessageInfo): string {
    if (fieldOf(input, "name")) return "name";
    if (fieldOf(input, "parent")) return "parent";
    for (const { kind, repeated, type, name } of input.fields) {
      const resource = kind === "MESSAGE" && !repeated ? this.#byMessage.get(type!) : undefined;
      if (resource !== undefined) return `${name}.${resource.nameField}`;
    }
    throw new DescriptorError(`${input.name} names no resource`);
  }

  /** The field at a path, and the message that declares it. */
  #follow(input: MessageInfo, path: string): { field: FieldType; message: MessageInfo } {
    const segments = path.split(".").map((segment) => segment.replace(/\[\]$/, ""));
    let message = input;
    for (const [at, segment] of segments.entries()) {
      const field = fieldOf(message, segment);
      if (field === undefined) break;
      if (at === segments.length - 1) return { field, message };
      if (field.kind !== "MESSAGE") break;
      message = this.#schema.message(field.type!);
    }
    throw new DescriptorError(`${input.name} has no ${path}`);
  }

  /** Rules 1 to 4: a standard method has the name, the request and the response of one. */
  #shape(
    service: ServiceInfo,
    proto: MethodDescriptorProto,
    input: MessageInfo,
    resources: readonly Resource[],
  ): Shape | undefined {
    if (input.name !== qualified(service.package, `${proto.name}Request`)) return undefined;
    if (proto.clientStreaming || proto.serverStreaming) return undefined;
    for (const resource of resources) {
      const operation = operationOf(proto.name, resource);
      if (operation === undefined || !this.#returns(service, proto, operation, resource)) continue;
      const binding = this.#locate(input, resource, operation);
      if (binding !== undefined) return { operation, resource, binding };
    }
    return undefined;
  }

  #returns(service: ServiceInfo, proto: MethodDescriptorProto, operation: Operation, { message }: Resource): boolean {
    const output = this.#schema.message(typeName(proto.outputType));
    const isResource = output.name === message;
    const isLong = output.name === OPERATION;
    const isEmpty = output.name === EMPTY;
    const lists =
      output.name === qualified(service.package, `${proto.name}Response`) &&
      output.fields.some(({ kind, repeated, type }) => kind === "MESSAGE" && repeated && type === message);
    switch (operation) {
      case "GET":
        return isResource;
      case "LIST":
      case "BATCH_GET":
        return lists;
      case "CREATE":
      case "UPDATE":
        return isResource || isLong;
      case "DELETE":
        return isResource || isEmpty || isLong;
      case "BATCH_CREATE":
      case "BATCH_UPDATE":
        return isLong || lists;
      case "BATCH_DELETE":
        return isEmpty || isLong || lists;
    }
  }

  /** Where a standard request names what it acts on, if it does. */
  #locate(input: MessageInfo, resource: Resource, operation: Operation): Binding | undefined {
    const { type, patterns } = resource;
    const bind = (target: Target, names: readonly Pattern[], perItem: boolean): Binding => ({
      target,
      patterns: names,
      perItem,
      wildcards: [],
    });
    const parents = parentsOf(patterns);
    const onlyRoot = parents.every(({ atoms }) => atoms.length === 0);
    switch (operation) {
      case "GET":
      case "DELETE":
        return refersTo(textOf(input, "name"), type, false)
          ? bind({ kind: "resource", path: "name" }, patterns, false)
          : undefined;
      case "LIST":
      case "CREATE":
        if (fieldOf(input, "parent") === undefined) {
          return onlyRoot ? bind({ kind: "serviceRoot" }, parents, false) : undefined;
        }
        return refersTo(textOf(input, "parent"), type, true)
          ? bind({ kind: "parent", path: "parent" }, parents, false)
          : undefined;
      case "UPDATE": {
        const path = this.#bodyName(input, resource);
        return path === undefined ? undefined : bind({ kind: "resource", path }, patterns, false);
      }
      case "BATCH_GET":
      case "BATCH_DELETE": {
        const names = fieldOf(input, "names");
        if ((names === undefined) === (fieldOf(input, "requests") === undefined)) return undefined;
        if (names !== undefined) {
          return names.kind === "STRING" && names.repeated && refersTo(names, type, false)
            ? bind({ kind: "resource", path: "names[]" }, patterns, true)
            : undefined;
        }
        const child = this.#childOf(input);
        return child && refersTo(textOf(child, "name"), type, false)
          ? bind({ kind: "resource", path: "requests[].name" }, patterns, true)
          : undefined;
      }
      case "BATCH_CREATE": {
        const child = this.#childOf(input);
        if (child === undefined || bodyOf(child, resource) === undefined) return undefined;
        const declares = fieldOf(child, "parent") !== undefined;
        if (declares && !refersTo(textOf(child, "parent"), type, true)) return undefined;
        const target: Target =
          declares || !onlyRoot ? { kind: "parent", path: "requests[].parent" } : { kind: "serviceRoot" };
        return bind(target, parents, true);
      }
      case "BATCH_UPDATE": {
        const child = hasMask(input) ? this.#childOf(input) : undefined;
        const path = child && this.#bodyName(child, resource);
        return path === undefined
          ? undefined
          : bind({ kind: "resource", path: `requests[].${path}` }, patterns, true);
      }
    }
  }

  /** The request of each item of a batch. */
  #childOf(input: MessageInfo): MessageInfo | undefined {
    const field = fieldOf(input, "requests");
    return field?.kind === "MESSAGE" && field.repeated ? this.#schema.message(field.type!) : undefined;
  }

  /** The path to the name of the resource in an Update. */
  #bodyName(request: MessageInfo, resource: Resource): string | undefined {
    const body = hasMask(request) ? bodyOf(request, resource) : undefined;
    const named = resource.message && textOf(this.#schema.message(resource.message), resource.nameField);
    return body && named ? `${body.name}.${resource.nameField}` : undefined;
  }

  /** An Update that can create the resource also needs the permission to. */
  #upsert(input: MessageInfo, shape: Shape): Requirement[] {
    const { operation, resource, binding } = shape;
    if (operation !== "UPDATE" && operation !== "BATCH_UPDATE") return [];
    const request = binding.perItem ? this.#childOf(input)! : input;
    if (!hasFlag(request, "allow_missing") || binding.target.kind !== "resource") return [];
    return [
      {
        permission: standardPermission({ ...shape, operation: "CREATE" }),
        binding: {
          target: { kind: "parentOf", path: binding.target.path },
          patterns: resource.patterns,
          perItem: binding.perItem,
          wildcards: [],
        },
        condition: binding.perItem ? "requests[].allow_missing" : "allow_missing",
      },
    ];
  }

  #writer(input: MessageInfo, { operation, resource, binding }: Shape): Writer | undefined {
    if (!isWrite(operation)) return undefined;
    const request = binding.perItem ? this.#childOf(input)! : input;
    const body = bodyOf(request, resource);
    if (body === undefined) throw new DescriptorError(`${request.name} has no ${resource.type}`);
    const creates = operation === "CREATE" || operation === "BATCH_CREATE";
    return {
      operation: creates ? "CREATE" : fieldOf(request, "update_mask") ? "UPDATE" : "REPLACE",
      body: binding.perItem ? `requests[].${body.name}` : body.name,
      allowMissing: !creates && hasFlag(request, "allow_missing"),
      binding,
      messages: this.#writeFields(resource),
    };
  }

  /** The fields of a resource and of every message in it, with their guards. */
  #writeFields(resource: Resource): WriteField[][] {
    const names = new Set(resource.message === undefined ? [] : [resource.message]);
    const messages: WriteField[][] = [];
    for (const name of names) {
      const message = this.#schema.message(name);
      messages.push(
        message.fields.map((field) => {
          const { options } = field.proto;
          const behavior = options ? getExtension(options, field_behavior) : [];
          const writable =
            !behavior.includes(FieldBehavior.OUTPUT_ONLY) &&
            !behavior.includes(FieldBehavior.IDENTIFIER) &&
            !(name === resource.message && field.name === resource.nameField);
          const child = writable ? this.#childType(field) : undefined;
          if (child !== undefined) names.add(child);
          const guard = this.#guard(options, resource);
          return {
            name: field.name,
            ...(child === undefined ? {} : { child: [...names].indexOf(child) }),
            collection: field.repeated,
            writable,
            ...(field.oneof === undefined ? {} : { oneof: field.oneof }),
            ...(guard === undefined ? {} : { guard }),
          };
        }),
      );
    }
    return messages;
  }

  /** The message that a field holds. A map holds that of its values. */
  #childType({ kind, type }: FieldType): string | undefined {
    if (kind !== "MESSAGE") return undefined;
    const message = this.#schema.message(type!);
    if (!message.mapEntry) return type;
    const value = message.fields.find(({ proto }) => proto.number === 2);
    return value?.kind === "MESSAGE" ? value.type : undefined;
  }

  #guard(options: Message | undefined, { type, plural }: Resource): Permission | undefined {
    const authz = this.#fieldOption && customOption(options, this.#fieldOption, FieldAuthzSchema);
    if (!authz) return undefined;
    const { accessClass, operation, explicitGrantOnly } = closed(authz);
    const name = nameOf(FieldAuthz_AccessClass, accessClass);
    if (name === undefined || name === "ACCESS_CLASS_UNSPECIFIED") {
      throw new DescriptorError(`${operation} has an unknown access class`);
    }
    return { key: `${plural}.${operation}`, resourceType: type, operation, accessClass: name, explicitGrantOnly };
  }

  /** What the items of a method have in common, if it has one list of them. */
  #batch(
    service: ServiceInfo,
    { proto, requirements, shape }: Method,
    input: MessageInfo,
    authz: MethodAuthz,
    wildcards: readonly string[],
  ): Pick<Method, "batch"> {
    const perItem = [...requirements.map(({ binding }) => binding), ...(shape ? [shape.binding] : [])].filter(
      (binding) => binding.perItem,
    );
    let containers = [...new Set(perItem.map(({ target }) => containerOf(target)))];
    if (containers.length === 0 && hasFlag(input, "return_partial_success")) {
      containers = input.fields.filter(({ kind, repeated }) => kind === "MESSAGE" && repeated).map(({ name }) => name);
    }
    const [items] = containers;
    if (items === undefined || containers.length !== 1) return {};
    const list = fieldOf(input, items);
    const child = list?.kind === "MESSAGE" && list.repeated ? this.#schema.message(list.type!) : undefined;
    const hoistedFields = input.fields
      .map(({ name }) => name)
      .filter((name) => name !== "parent" && name !== items && child && fieldOf(child, name));
    const idField = shape?.operation === "BATCH_CREATE" ? idFieldOf(shape.resource) : undefined;
    const itemId = idField && child && textOf(child, idField) ? idField : undefined;
    const parent = this.#batchParent(input, requirements, shape);
    return {
      batch: {
        items,
        ...(parent === undefined
          ? {}
          : {
              parent: {
                target: { kind: "parent", path: "parent" },
                patterns: parentsOf(parent.patterns),
                perItem: false,
                wildcards,
              },
            }),
        hoistedFields,
        partialSuccess: this.#partial(service, proto, input, shape, authz),
        ...(itemId === undefined ? {} : { itemId }),
      },
    };
  }

  /** The type of the items, if the batch can name their parent. */
  #batchParent(
    input: MessageInfo,
    requirements: readonly Requirement[],
    shape: Shape | undefined,
  ): Resource | undefined {
    const field = textOf(input, "parent");
    if (field === undefined) return undefined;
    if (shape !== undefined) return shape.resource;
    const reference = referenceOf(field);
    const same = requirements.every(
      ({ binding, permission }) => !binding.perItem || permission.resourceType === reference?.type,
    );
    return reference?.isParent && same ? this.#resource(reference.type) : undefined;
  }

  #partial(
    service: ServiceInfo,
    proto: MethodDescriptorProto,
    input: MessageInfo,
    shape: Shape | undefined,
    { partialSuccess }: MethodAuthz,
  ): "NEVER" | "ALWAYS" | "REQUEST_SELECTED" {
    const isLong = typeName(proto.outputType) === OPERATION;
    if (!isLong || shape?.operation === "BATCH_GET" || proto.serverStreaming) return "NEVER";
    const stated = nameOf(MethodAuthz_PartialSuccess, partialSuccess);
    if (stated === undefined) throw new DescriptorError(`${proto.name} has an unknown partial success`);
    if (stated !== "PARTIAL_SUCCESS_UNSPECIFIED") return stated;
    if (hasFlag(input, "return_partial_success")) return "REQUEST_SELECTED";
    const number = this.#schema.extension("google.longrunning", "operation_info");
    const info = textOption(proto.options, number, METADATA_TYPE);
    // A name without a package is one of the service's own (AIP-151).
    const metadata =
      this.#schema.messages.get(qualified(service.package, info)) ?? this.#schema.messages.get(info);
    return metadata && fieldOf(metadata, "failed_requests") ? "ALWAYS" : "NEVER";
  }

  /** The API's own resources, and then those that its methods refer to. */
  #referenced(methods: readonly Method[]): Resource[] {
    const types = new Set(this.#roster.map(({ type }) => type));
    for (const { requirements, shape } of methods) {
      for (const { permission } of requirements) types.add(permission.resourceType);
      if (shape !== undefined) types.add(shape.resource.type);
    }
    types.delete(`${this.#api}/service`);
    return [...types].map((type) => this.#resource(type));
  }

  /** Every type that a request can hold. */
  #types(methods: readonly Method[]): Pick<Manifest, "messages" | "enums" | "anyTypes"> {
    const reached = new Set(methods.map(({ proto }) => typeName(proto.inputType)));
    const messages: Manifest["messages"][number][] = [];
    const enums: Manifest["enums"][number][] = [];
    for (const name of reached) {
      const message = this.#schema.messages.get(name);
      const declared = this.#schema.enums.get(name);
      if (declared !== undefined) enums.push(declared);
      if (message === undefined) continue;
      const fields = message.fields.map(({ proto: _, ...field }) => field);
      messages.push({ name, mapEntry: message.mapEntry, fields });
      for (const { type } of fields) if (type !== undefined) reached.add(type);
    }
    const anyTypes = reached.has("google.protobuf.Any") ? { anyTypes: [...this.#schema.messages.keys()].sort() } : {};
    return { messages, enums, ...anyTypes };
  }
}

/**
 * A newer version of an option could say more in a field that is not known
 * here, such as another requirement. So it cannot be read at all.
 */
function closed<T extends Message>(option: T, ...inner: readonly Message[]): T {
  if ([option, ...inner].some(({ $unknown }) => $unknown !== undefined && $unknown.length > 0)) {
    throw new DescriptorError(`${option.$typeName} has a field that is not known`);
  }
  return option;
}

function orUndeclared(rpc: string, proto: MethodDescriptorProto, read: () => Method): Method {
  try {
    return read();
  } catch (error) {
    if (!(error instanceof DescriptorError)) throw error;
    return { rpc, proto, disposition: "UNDECLARED", effect: "UNKNOWN", requirements: [] };
  }
}

function resourceOf({ name, proto }: MessageInfo): Resource | undefined {
  const { options } = proto;
  if (options === undefined || !hasExtension(options, resourceOption)) return undefined;
  return readResource(getExtension(options, resourceOption), name);
}

/** `undefined` for a resource that no API can declare a permission on. */
function readResource(option: ResourceDescriptor, message?: string): Resource | undefined {
  const { type, plural, nameField } = option;
  const patterns = option.pattern.map((text) => Pattern.parse(text));
  if (!/^[a-z0-9.-]+\/[A-Z][a-zA-Z0-9]*$/.test(type) || patterns.length === 0) return undefined;
  const parsed = patterns.filter((pattern) => pattern !== undefined);
  if (parsed.length < patterns.length) return undefined;
  return { type, message, plural, nameField: nameField || "name", patterns: parsed };
}

function nounOf({ type }: Resource): string {
  return type.split("/")[1]!;
}

/** `Book` has the field `book_id`. */
function idFieldOf(resource: Resource): string {
  return `${nounOf(resource).replace(/(?!^)[A-Z]/g, "_$&").toLowerCase()}_id`;
}

function operationOf(rpc: string, resource: Resource): Operation | undefined {
  const one = nounOf(resource);
  const { plural } = resource;
  const many = plural.charAt(0).toUpperCase() + plural.slice(1);
  const names: readonly (readonly [string, string, Operation])[] = [
    ["Get", one, "GET"],
    ["List", many, "LIST"],
    ["Create", one, "CREATE"],
    ["Update", one, "UPDATE"],
    ["Delete", one, "DELETE"],
    ["BatchGet", many, "BATCH_GET"],
    ["BatchCreate", many, "BATCH_CREATE"],
    ["BatchUpdate", many, "BATCH_UPDATE"],
    ["BatchDelete", many, "BATCH_DELETE"],
  ];
  return names.find(([verb, noun]) => noun !== "" && rpc === verb + noun)?.[2];
}

function isWrite(operation: Operation | undefined): boolean {
  return operation !== undefined && /CREATE|UPDATE/.test(operation);
}

function standardPermission({ operation, resource }: Shape): Permission {
  const accessClass = (["CREATE", "UPDATE", "DELETE"] as const).find((name) => operation.endsWith(name)) ?? "READ";
  const verb = operation.replace("BATCH_", "").toLowerCase();
  return {
    key: `${resource.plural}.${verb}`,
    resourceType: resource.type,
    operation: verb,
    accessClass,
    explicitGrantOnly: false,
  };
}

function isSafe({ options }: MethodDescriptorProto): boolean {
  return options?.idempotencyLevel === MethodOptions_IdempotencyLevel.NO_SIDE_EFFECTS;
}

/** What a method with these permissions may do. */
function effectOf(permissions: readonly Permission[], safe: boolean): ManifestMethod["effect"] {
  const classes = new Set(permissions.map(({ accessClass }) => accessClass));
  const changes = (["CREATE", "UPDATE", "DELETE", "EXECUTE"] as const).some((name) => classes.has(name));
  if ((safe && !changes) || (classes.size === 1 && classes.has("READ"))) return "READ_ONLY";
  return classes.has("DELETE") ? "DESTRUCTIVE" : "MUTATING";
}

function guardsOf(writer: Writer | undefined): Permission[] {
  return (writer?.messages ?? []).flat().flatMap(({ guard }) => guard ?? []);
}

/** Every permission that a method can need, with the names that it is needed on. */
function collectKeys(methods: readonly Method[]): Manifest["keys"] {
  const keys = new Map<string, { permission: Permission; patterns: Pattern[] }>();
  const add = (permission: Permission, patterns: readonly Pattern[]) => {
    const entry = keys.get(permission.key) ?? { permission, patterns: [] };
    keys.set(permission.key, { permission: entry.permission, patterns: merge([...entry.patterns, ...patterns]) });
  };
  for (const { requirements, writer } of methods) {
    for (const { permission, binding } of requirements) {
      const { target, patterns } = binding;
      add(permission, target.kind === "parentOf" ? parentsOf(patterns) : patterns);
    }
    for (const guard of guardsOf(writer)) {
      add(guard, writer!.binding.patterns);
      // An upsert that creates the resource is checked on the parent.
      if (writer!.allowMissing) add(guard, parentsOf(writer!.binding.patterns));
    }
  }
  return [...keys.values()].map(({ permission, patterns }) => ({ ...permission, patterns: patterns.map(String) }));
}

/** The patterns without those that name what an earlier one names. */
function merge(patterns: readonly Pattern[]): Pattern[] {
  return patterns.filter((pattern, at) => !patterns.slice(0, at).some((earlier) => earlier.overlaps(pattern)));
}

function parentsOf(patterns: readonly Pattern[]): Pattern[] {
  return merge(patterns.map((pattern) => pattern.parent()));
}

function fieldOf(message: MessageInfo, name: string): FieldType | undefined {
  return message.fields.find((field) => field.name === name);
}

function textOf(message: MessageInfo, name: string): FieldType | undefined {
  const field = fieldOf(message, name);
  return field?.kind === "STRING" && !field.repeated ? field : undefined;
}

function hasFlag(message: MessageInfo, name: string): boolean {
  const field = fieldOf(message, name);
  return field?.kind === "BOOL" && !field.repeated;
}

/** Whether a request has a mask that can be read, or none at all. */
function hasMask(request: MessageInfo): boolean {
  const mask = fieldOf(request, "update_mask");
  return mask === undefined || (mask.type === "google.protobuf.FieldMask" && !mask.repeated);
}

function bodyOf(request: MessageInfo, { message }: Resource): FieldType | undefined {
  return request.fields.find(({ kind, repeated, type }) => kind === "MESSAGE" && !repeated && type === message);
}

function referenceOf({ proto }: FieldType): { type: string; isParent: boolean } | undefined {
  const options: FieldDescriptorProto["options"] = proto.options;
  if (options === undefined || !hasExtension(options, resource_reference)) return undefined;
  const { type, childType } = getExtension(options, resource_reference);
  return type === "" ? { type: childType, isParent: true } : { type, isParent: false };
}

function refersTo(field: FieldType | undefined, type: string, asParent: boolean): boolean {
  const reference = field && referenceOf(field);
  return reference?.type === type && reference.isParent === asParent;
}

/** The repeated field of a target such as `requests[].name`. */
function containerOf(target: Target): string {
  return target.kind === "serviceRoot" ? "requests" : target.path.slice(0, target.path.indexOf("[]"));
}

function wildcardsOf(requirements: readonly Requirement[], target: Target): string[] {
  const same = requirements.filter(
    ({ binding }) => !binding.perItem && JSON.stringify(binding.target) === JSON.stringify(target),
  );
  return [...new Set(same.flatMap(({ binding }) => binding.wildcards))];
}

function typeName(reference: string): string {
  return reference.replace(/^\./, "");
}

function nameOf<const E extends Readonly<Record<string, number>>>(names: E, value: number): (keyof E & string) | undefined {
  return Object.keys(names).find((name) => names[name] === value);
}

function writeBinding({ target, patterns, perItem, wildcards }: Binding): ManifestBinding {
  return { target, patterns: patterns.map(String), perItem, wildcardVariables: wildcards };
}

function writeMethod({ rpc, proto, shape, batch, writer, requirements, ...method }: Method): ManifestMethod {
  return {
    rpc,
    input: typeName(proto.inputType),
    ...method,
    serverStreaming: proto.serverStreaming,
    requirements: requirements.map(({ permission, binding, condition }) => ({
      key: permission.key,
      binding: writeBinding(binding),
      ...(condition === undefined ? {} : { condition }),
    })),
    ...(shape === undefined
      ? {}
      : {
          address: {
            operation: shape.operation,
            resourceType: shape.resource.type,
            binding: writeBinding(shape.binding),
            ...(shape.operation === "CREATE" ? { idField: idFieldOf(shape.resource) } : {}),
          },
        }),
    ...(batch === undefined
      ? {}
      : { batch: { ...batch, ...(batch.parent === undefined ? {} : { parent: writeBinding(batch.parent) }) } as NonNullable<ManifestMethod["batch"]> }),
    ...(writer === undefined
      ? {}
      : {
          writer: {
            ...writer,
            binding: writeBinding(writer.binding),
            messages: writer.messages.map((fields) =>
              fields.map(({ guard, ...field }) => (guard === undefined ? field : { ...field, guard: guard.key })),
            ),
          },
        }),
  };
}
