// Read a FileDescriptorSet into the form that the reference model interprets.
// The model takes resources, methods and request fields as plain objects. This
// file only transcribes descriptors: every rule about them is the model's.

const EXTENSIONS = { method: 51001, service: 51002, field: 51003 };
const RESOURCE = 1053, RESOURCE_DEFINITION = 1053, RESOURCE_REFERENCE = 1055, OPERATION_INFO = 1049, FIELD_BEHAVIOR = 1052;
const OUTPUT_ONLY = 3, IDENTIFIER = 8;
const utf8 = new TextDecoder('utf-8', { fatal: true });

/** The input says something that the model has no place for, or is not a
 *  message at all, about which the model has no rule. */
export class Uncovered extends Error {}

export function decoded(bytes) {
  try { return utf8.decode(bytes); } catch { throw new Uncovered('text that is not UTF-8'); }
}

/** The fields of a message, as [number, value, wire type] in wire order. */
export function fields(bytes) {
  const out = [];
  let at = 0;
  const varint = () => {
    let value = 0n;
    for (let shift = 0n; shift < 70n; shift += 7n) {
      if (at >= bytes.length) throw new Uncovered('truncated');
      const byte = bytes[at++];
      value |= BigInt(byte & 127) << shift;
      if (byte < 128) return value;
    }
    throw new Uncovered('a long varint');
  };
  const take = (length) => {
    if (at + length > bytes.length) throw new Uncovered('truncated');
    return bytes.subarray(at, at += length);
  };
  while (at < bytes.length) {
    const tag = varint(), number = Number(tag >> 3n), wire = Number(tag & 7n);
    if (!number || tag > 0xffffffffn) throw new Uncovered('a malformed message');
    switch (wire) {
      case 0: out.push([number, varint(), wire]); break;
      case 1: out.push([number, take(8), wire]); break;
      case 2: out.push([number, take(Number(varint())), wire]); break;
      case 5: out.push([number, take(4), wire]); break;
      default: throw new Uncovered('a wire type');
    }
  }
  return out;
}

export const VARINT = 0;
const LENGTH = 2;

function varints(bytes) {
  const out = [];
  let value = 0, scale = 1;
  for (const byte of bytes) {
    value += (byte & 127) * scale;
    if (byte & 128) scale *= 128;
    else { out.push(value); value = 0; scale = 1; }
  }
  return out;
}

/** One message, with the last value of a singular field and every value of a
 *  repeated one. A field with another wire type than its own is an unknown one. */
class Record {
  constructor(bytes) { this.fields = fields(bytes); }
  all(number, own = LENGTH) { return this.fields.filter(([n, , wire]) => n === number && wire === own).map(([, v]) => v); }
  has(number) { return this.all(number).length > 0; }
  string(number) { const all = this.all(number); return all.length ? decoded(all.at(-1)) : ''; }
  strings(number) { return this.all(number).map((v) => decoded(v)); }
  /** A repeated enum, packed or not. */
  numbers(number) {
    return this.fields.filter(([n]) => n === number)
      .flatMap(([, v, wire]) => (wire === LENGTH ? varints(v) : wire === VARINT ? [Number(v)] : []));
  }
  number(number) { return Number(this.all(number, VARINT).at(-1) ?? 0); }
  flag(number) { return this.number(number) !== 0; }
  records(number) { return this.all(number).map((v) => new Record(v)); }
  /** A singular message, whose parts on the wire merge. */
  message(number) {
    const all = this.all(number);
    return all.length ? new Record(Buffer.concat(all)) : null;
  }
}

const CLASSES = [undefined, 'READ', 'CREATE', 'UPDATE', 'DELETE', 'ADMIN', 'EXECUTE'];
const PARTIAL = [undefined, 'NEVER', 'ALWAYS', 'REQUEST_SELECTED'];
const GUARD_CLASSES = [undefined, 'UPDATE', 'ADMIN'];

const orUnset = (value) => value || undefined;

function requirement(record) {
  return {
    accessClass: CLASSES[record.number(1)],
    operation: record.string(2),
    ...(record.has(3) ? { targetField: record.string(3) } : {}),
    ...(record.has(4) ? { serviceRoot: true } : {}),
    resourceType: orUnset(record.string(5)),
    condition: orUnset(record.string(6)),
    explicitGrantOnly: record.flag(7),
    wildcardVariables: record.strings(8),
    parentTarget: record.flag(9),
  };
}

function authorization(record) {
  if (!record) return undefined;
  const partial = record.number(5);
  return {
    ...(record.has(1) ? { standard: { wildcardVariables: record.message(1).strings(1) } } : {}),
    ...(record.has(2) ? { handlerPolicy: record.string(2) } : {}),
    ...(record.has(3) ? { requirements: record.records(3).map(requirement) } : {}),
    itemFilter: orUnset(record.string(4)),
    ...(partial ? { partialSuccess: PARTIAL[partial] ?? partial } : {}),
  };
}

export const bare = (name) => name.replace(/^\./, '');
const STRING = 9, BOOL = 8, MESSAGE = 11, REPEATED = 3, NO_SIDE_EFFECTS = 1, IDEMPOTENCY = 34;
/** Deep enough for every target path. A recursive message stops here. */
const DEPTH = 6;
const MAP_ENTRY = 7, OPERATIONS = 'google.longrunning.Operations';
/** What a List or a batch can return without listing the resources. */
const UNLISTED = ['google.longrunning.Operation', 'google.protobuf.Empty'];

export class Descriptors {
  constructor(bytes) {
    this.files = new Record(bytes).records(1).map((file) => ({ record: file, package: file.string(2) }));
    this.messages = new Map();
    this.services = new Map();
    for (const file of this.files) {
      const inside = file.package ? file.package + '.' : '';
      const add = (record, scope) => {
        const name = scope + record.string(1);
        this.messages.set(name, { name, file, record, options: record.message(7) });
        for (const nested of record.records(3)) add(nested, name + '.');
      };
      for (const message of file.record.records(4)) add(message, inside);
      for (const service of file.record.records(6)) {
        const name = inside + service.string(1);
        this.services.set(name, { name, file, record: service, authz: service.message(3)?.message(EXTENSIONS.service) });
      }
    }
  }

  /** The request message of an RPC, by its `package.Service/Method` name. */
  input(path) {
    const [service, name] = path.split('/');
    const rpc = this.services.get(service)?.record.records(2).find((r) => r.string(1) === name);
    return rpc && bare(rpc.string(2));
  }

  resourceOf(name) { return this.messages.get(name)?.options?.message(RESOURCE) ?? null; }

  resourceEntry(record, external) {
    return { type: record.string(1), patterns: record.strings(2), plural: orUnset(record.string(5)), ...(external ? { external } : {}) };
  }

  /** What §4.5 needs to know of each field below a message, by path. */
  writeFields(name, prefix = '', within = [], out = {}) {
    const message = this.messages.get(name);
    if (!message) return out;
    const oneofs = message.record.records(8).map((oneof) => oneof.string(1));
    for (const field of message.record.records(2)) {
      const path = prefix + field.string(1), options = field.message(8);
      const behavior = options?.numbers(FIELD_BEHAVIOR) ?? [], guard = options?.message(EXTENSIONS.field);
      const repeatedOrMap = field.number(4) === REPEATED;
      let type = field.number(5) === MESSAGE ? bare(field.string(6)) : null;
      const recursive = within.includes(name) || this.reaches(name, name);
      out[path] = {
        decl: name + '.' + field.string(1),
        ...(guard ? { guard: { accessClass: GUARD_CLASSES[guard.number(1)], operation: guard.string(2), explicitGrantOnly: guard.flag(3) }, recursive } : {}),
        outputOnly: behavior.includes(OUTPUT_ONLY), identifier: behavior.includes(IDENTIFIER),
        message: !!type, repeatedOrMap, proto3Optional: field.flag(17),
        ...(field.all(9, VARINT).length ? { oneof: oneofs[field.number(9)] } : {}),
      };
      if (type && this.messages.get(type)?.options?.flag(MAP_ENTRY)) {
        const value = this.messages.get(type).record.records(2).find((f) => f.number(3) === 2);
        type = value?.number(5) === MESSAGE ? bare(value.string(6)) : null;
      }
      if (type && type !== name && !within.includes(type)) {
        this.writeFields(type, path + (repeatedOrMap ? '.*.' : '.'), [...within, name], out);
      }
    }
    return out;
  }

  /** Whether a message can hold, at some depth, a message of the other type. */
  reaches(from, to, seen = new Set()) {
    if (seen.has(from)) return false;
    seen.add(from);
    return (this.messages.get(from)?.record.records(2) ?? []).filter((f) => f.number(5) === MESSAGE).map((f) => bare(f.string(6)))
      .some((type) => type === to || this.reaches(type, to, seen));
  }

  /** The request fields as the model describes them. */
  shape(name, depth = DEPTH) {
    const message = this.messages.get(name), out = {};
    if (!message || depth === 0) return out;
    const resource = this.resourceOf(name);
    for (const field of message.record.records(2)) {
      const at = field.string(1), shape = this.fieldShape(field, depth);
      if (resource && at === (resource.string(4) || 'name') && field.number(5) === STRING && !Object.keys(shape).length) shape.type = resource.string(1);
      // The model takes a message without fields for a mask, so say what is not one.
      out[at] = at === 'update_mask' && shape?.type !== 'FieldMask' && !shape?.resource ? true : shape;
    }
    return out;
  }

  fieldShape(field, depth) {
    switch (field.number(5)) {
      case BOOL: return field.number(4) === REPEATED ? {} : true;
      case STRING: {
        const reference = field.message(8)?.message(RESOURCE_REFERENCE);
        if (!reference) return {};
        const child = reference.string(2);
        return child ? { childType: child } : reference.string(1) ? { type: reference.string(1) } : {};
      }
      case MESSAGE: {
        const type = bare(field.string(6)), resource = this.resourceOf(type);
        if (type === 'google.protobuf.FieldMask') return field.number(4) === REPEATED ? {} : { type: 'FieldMask' };
        if (!resource) return this.shape(type, depth - 1);
        // The model takes a resource field for a singular one, so describe the items of a list by their fields.
        return field.number(4) === REPEATED ? this.shape(type, depth - 1) : { resource: resource.string(1) };
      }
      default: return undefined;
    }
  }

  method(service, record) {
    const options = record.message(4), output = bare(record.string(3)), input = bare(record.string(2));
    const authz = authorization(options?.message(EXTENSIONS.method));
    if (authz && /^(List|Batch)/.test(record.string(1)) && !this.listed(output) && !UNLISTED.includes(output)) throw new Uncovered('a response without the resources');
    const items = this.messages.get(input)?.record.records(2).find((f) => f.string(1) === 'requests');
    if (items && this.resourceOf(bare(items.string(6)))) throw new Uncovered('a batch of resources, not of requests');
    const targets = ['name', 'parent', ...(record.string(1).startsWith('Batch') ? ['names[]', 'requests[].name', 'requests[].parent'] : []),
      ...(authz?.requirements ?? []).map((r) => r.targetField).filter(Boolean)];
    if (!targets.every((path) => this.expands(input, path))) throw new Uncovered('a target that repeats, or does not, against its path');
    const info = options?.message(OPERATION_INFO)?.string(2), pkg = service.file.package;
    const metadata = info ? this.messages.get((pkg ? pkg + '.' : '') + info) ?? this.messages.get(info) : undefined;
    return {
      request: this.shape(input), takes: input, returns: output, resourceType: this.listed(output),
      noSideEffects: options?.number(IDEMPOTENCY) === NO_SIDE_EFFECTS,
      failedRequests: !!metadata?.record.records(2).some((f) => f.string(1) === 'failed_requests'),
      clientStreaming: record.flag(5), serverStreaming: record.flag(6),
      authz,
    };
  }

  /** Whether a path marks the fields that repeat, which the model is not told. */
  expands(type, path) {
    for (const part of path.split('.')) {
      const field = this.messages.get(type)?.record.records(2).find((f) => f.string(1) === part.replace('[]', ''));
      if (!field) return true;
      if ((field.number(4) === REPEATED) !== part.endsWith('[]')) return false;
      type = bare(field.string(6));
    }
    return true;
  }

  /** What a response lists: the resource of its one repeated resource field. */
  listed(output) {
    const types = (this.messages.get(output)?.record.records(2) ?? [])
      .filter((f) => f.number(4) === REPEATED && f.number(5) === MESSAGE)
      .map((f) => this.resourceOf(bare(f.string(6)))?.string(1)).filter(Boolean);
    return types.length === 1 ? types[0] : undefined;
  }

  /** The API names that a service's own package allows: declared, or shared by its resources. */
  apiName(service) {
    const declared = service.authz?.string(1);
    if (declared) return declared;
    const own = new Set([...this.messages.values()].filter((m) => m.file.package === service.file.package)
      .map((m) => m.options?.message(RESOURCE)?.string(1).split('/')[0]).filter(Boolean));
    return own.size === 1 ? [...own][0] : null;
  }

  serviceShape(service) {
    const methods = service.record.records(2).map((rpc) => ({ name: service.name + '/' + rpc.string(1), ...this.method(service, rpc) }));
    const imported = (service.authz?.records(3) ?? []).map((entry) => {
      const [owner, name] = entry.string(1).split('/');
      const source = this.services.get(owner);
      const rpc = source?.record.records(2).find((r) => r.string(1) === name);
      const own = rpc ? this.method({ ...source, file: service.file }, rpc) : {};
      return { ...own, method: entry.string(1), authz: authorization(entry.message(2)),
        noSideEffects: entry.flag(3) || !!own.noSideEffects, unimplemented: entry.flag(4) };
    });
    return { apiService: service.authz?.string(1) ?? '', required: !!service.authz?.flag(2), methods, imported };
  }

  /** The services with declarations that are not part of this one's API. */
  others(symbol) {
    const name = this.apiName(this.services.get(symbol));
    return [...this.services.values()].filter((s) => s.name !== symbol && s.authz && !(name && this.apiName(s) === name)).map((s) => s.name);
  }

  /** The model's input for the API that `symbol` belongs to, or null if there is no such service. */
  api(symbol) {
    const service = this.services.get(symbol);
    if (!service) return null;
    const name = this.apiName(service);
    const members = name ? [...this.services.values()].filter((s) => s === service || (s.authz && this.apiName(s) === name)) : [service];
    const packages = new Set(members.map((s) => s.file.package));
    const resources = {}, known = new Map();
    // A package can define the types of another for its own use. The API's own
    // definition is the one that counts, and no rule chooses between others.
    const define = (key, entry) => {
      const said = JSON.stringify([entry.patterns, entry.plural]), earlier = known.get(entry.type);
      if (entry.external && earlier) {
        if (earlier.external && earlier.said !== said) throw new Uncovered('two definitions of an imported type');
        return;
      }
      known.set(entry.type, { external: entry.external, said });
      resources[key] = entry;
    };
    const local = (message) => packages.has(message.file.package);
    for (const message of [...this.messages.values()].sort((a, b) => local(b) - local(a))) {
      const record = message.options?.message(RESOURCE);
      if (!record) continue;
      const named = message.record.records(2).find((f) => f.string(1) === 'name');
      if (!['', 'name'].includes(record.string(3)) || named?.number(5) !== STRING || named.number(4) === REPEATED) throw new Uncovered('a resource without a `name`');
      define(message.name, { ...this.resourceEntry(record, !local(message)), fields: this.writeFields(message.name) });
    }
    for (const file of this.files) {
      for (const record of file.record.message(8)?.records(RESOURCE_DEFINITION) ?? []) define(record.string(1), this.resourceEntry(record, true));
    }
    const [own, ...siblings] = [service, ...members.filter((s) => s !== service)].map((s) => this.serviceShape(s));
    const importedServices = [...this.services.values()].filter((s) => !members.includes(s))
      .map((s) => [s.name, s.record.records(2).map((rpc) => rpc.string(1))]);
    // The model knows this service even where the set does not define it.
    if (!this.services.has(OPERATIONS) && [own, ...siblings].some((s) => s.imported.some((entry) => entry.method.startsWith(OPERATIONS)))) importedServices.push([OPERATIONS, []]);
    return { ...own, apiService: own.apiService || siblings.map((s) => s.apiService).find(Boolean) || '', resources, services: siblings, importedServices };
  }
}
