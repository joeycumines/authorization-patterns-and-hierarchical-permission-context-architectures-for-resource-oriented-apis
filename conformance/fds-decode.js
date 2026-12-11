#!/usr/bin/env node
'use strict';

/*
 * Independent FileDescriptorSet ingestion for conformance checks.
 *
 * This decoder reads raw descriptor bytes and constructs the interpretation
 * input field by field. It shares no code with MODEL.interpret (index.html);
 * the two are cross-checked on the same bytes. It is deliberately small: it
 * covers the standard AIP resource annotations and the authz custom options
 * used by the fixtures, and fails loudly on anything it does not understand.
 */

const fs = require('node:fs');

// ---- protobuf wire reader ---------------------------------------------------
function varint(buf, i) {
  let value = 0, shift = 0;
  for (;;) {
    if (i >= buf.length) throw new Error('truncated varint');
    const byte = buf[i++];
    value += (byte & 0x7f) * 2 ** shift;
    if (!(byte & 0x80)) return [value, i];
    shift += 7;
    if (shift > 63) throw new Error('varint too long');
  }
}

function* fields(buf) {
  let i = 0;
  while (i < buf.length) {
    const [tag, afterTag] = varint(buf, i);
    const field = Math.floor(tag / 8), wire = tag % 8;
    i = afterTag;
    if (wire === 0) {
      const [value, next] = varint(buf, i);
      i = next;
      yield [field, wire, value];
    } else if (wire === 2) {
      const [length, next] = varint(buf, i);
      if (next + length > buf.length) throw new Error('truncated length-delimited field');
      yield [field, wire, buf.subarray(next, next + length)];
      i = next + length;
    } else if (wire === 5) {
      if (i + 4 > buf.length) throw new Error('truncated fixed32 field');
      yield [field, wire, buf.readUInt32LE(i)];
      i += 4;
    } else if (wire === 1) {
      if (i + 8 > buf.length) throw new Error('truncated fixed64 field');
      yield [field, wire, buf.subarray(i, i + 8)];
      i += 8;
    } else {
      throw new Error(`unsupported wire type ${wire}`);
    }
  }
}

// Protobuf string fields carry UTF-8 only; a lossy replacement would hide
// corrupted bytes, so invalid sequences are refused.
const utf8 = new TextDecoder('utf-8', { fatal: true, ignoreBOM: true });
const text = (buf) => {
  try { return utf8.decode(buf); } catch { throw new Error('invalid UTF-8 in a string field'); }
};
const repeated = (bag, field) => bag.get(field) || [];
// A singular custom option that appears twice is ambiguous: protobuf merges duplicate
// message fields, but the interpretation has no schema to merge by, so it fails closed.
const single = (bag, field) => {
  const values = bag.get(field) || [];
  if (values.length > 1) throw new Error(`duplicate singular option ${field}`);
  return values[0];
};

// One options message can appear more than once; protobuf merges duplicate message
// fields, so the occurrences append into one bag and a duplicated singular option
// is then refused by single().
function mergeBag(bag, buf) {
  for (const [field, wire, value] of fields(buf)) {
    if (!bag.has(field)) bag.set(field, []);
    bag.get(field).push(value);
  }
  return bag;
}

function bagOf(buf) {
  return mergeBag(new Map(), buf);
}

// ---- google.api.resource / resource_reference ------------------------------
function resourceDescriptor(buf) {
  const r = { type: '', patterns: [], plural: '', singular: '', nameField: '' };
  for (const [field, wire, value] of fields(buf)) {
    if (wire !== 2) continue;
    if (field === 1) r.type = text(value);
    else if (field === 2) r.patterns.push(text(value));
    else if (field === 3) r.nameField = text(value);
    else if (field === 5) r.plural = text(value);
    else if (field === 6) r.singular = text(value);
  }
  return r;
}

function resourceReference(buf) {
  const r = { type: '', childType: '' };
  for (const [field, wire, value] of fields(buf)) {
    if (wire !== 2) continue;
    if (field === 1) r.type = text(value);
    else if (field === 2) r.childType = text(value);
  }
  return r;
}

// ---- authz custom options ---------------------------------------------------
const ACCESS = ['UNSPECIFIED', 'READ', 'CREATE', 'UPDATE', 'DELETE', 'ADMIN', 'EXECUTE'];

function requirement(buf) {
  const r = { accessClass: 'UNSPECIFIED', operation: '', targetField: null, serviceRoot: false,
    resourceType: null, condition: null, explicitGrantOnly: false, wildcardVariables: [], parentTarget: false };
  for (const [field, wire, value] of fields(buf)) {
    if (field === 1 && wire === 0) r.accessClass = ACCESS[value];
    else if (field === 2 && wire === 2) r.operation = text(value);
    else if (field === 3 && wire === 2) r.targetField = text(value);
    else if (field === 4 && wire === 2) r.serviceRoot = true;
    else if (field === 5 && wire === 2) r.resourceType = text(value);
    else if (field === 6 && wire === 2) r.condition = text(value);
    else if (field === 7 && wire === 0) r.explicitGrantOnly = value !== 0;
    else if (field === 8 && wire === 2) r.wildcardVariables.push(text(value));
    else if (field === 9 && wire === 0) r.parentTarget = value !== 0;
  }
  return r;
}

function methodAuthz(buf) {
  const m = { standard: null, handlerPolicy: null, requirements: [], itemFilter: null, partialSuccess: null };
  for (const [field, wire, value] of fields(buf)) {
    if (field === 1 && wire === 2) {
      m.standard = { wildcardVariables: [] };
      for (const [f, w, v] of fields(value)) if (f === 1 && w === 2) m.standard.wildcardVariables.push(text(v));
    } else if (field === 2 && wire === 2) m.handlerPolicy = text(value);
    else if (field === 3 && wire === 2) m.requirements.push(requirement(value));
    else if (field === 4 && wire === 2) m.itemFilter = text(value);
    else if (field === 5 && wire === 0) m.partialSuccess = value;
  }
  return m;
}

function importedMethod(buf) {
  const i = { method: '', authz: null, noSideEffects: false, unimplemented: false };
  for (const [field, wire, value] of fields(buf)) {
    if (field === 1 && wire === 2) i.method = text(value);
    else if (field === 2 && wire === 2) i.authz = methodAuthz(value);
    else if (field === 3 && wire === 0) i.noSideEffects = value !== 0;
    else if (field === 4 && wire === 0) i.unimplemented = value !== 0;
  }
  return i;
}

function serviceAuthz(buf) {
  const s = { apiService: '', required: false, importedMethods: [] };
  for (const [field, wire, value] of fields(buf)) {
    if (field === 1 && wire === 2) s.apiService = text(value);
    else if (field === 2 && wire === 0) s.required = value !== 0;
    else if (field === 3 && wire === 2) s.importedMethods.push(importedMethod(value));
  }
  return s;
}

// ---- descriptor protos ------------------------------------------------------
const TYPE_NAMES = { 1: 'double', 2: 'float', 3: 'int64', 4: 'uint64', 5: 'int32', 6: 'fixed64', 7: 'fixed32',
  8: 'bool', 9: 'string', 10: 'group', 11: 'message', 12: 'bytes', 13: 'uint32', 14: 'enum', 15: 'sfixed32',
  16: 'sfixed64', 17: 'sint32', 18: 'sint64' };

function fieldProto(buf) {
  const f = { name: '', number: 0, label: 1, type: 0, typeName: '', options: new Map(),
    defaultValue: null, oneofIndex: null, proto3Optional: false };
  for (const [field, wire, value] of fields(buf)) {
    if (field === 1 && wire === 2) f.name = text(value);
    else if (field === 3 && wire === 0) f.number = value;
    else if (field === 4 && wire === 0) f.label = value;
    else if (field === 5 && wire === 0) f.type = value;
    else if (field === 6 && wire === 2) f.typeName = text(value);
    else if (field === 7 && wire === 2) f.defaultValue = text(value);
    else if (field === 8 && wire === 2) f.options = mergeBag(f.options, value);
    else if (field === 9 && wire === 0) f.oneofIndex = value;
    else if (field === 17 && wire === 0) f.proto3Optional = value !== 0;
  }
  return f;
}

function messageProto(buf, depth = 0) {
  if (depth >= TEXT_LIMITS.maxNestingDepth) throw new Error('message nesting exceeds descriptor.maxNestingDepth');
  const m = { name: '', fields: [], messages: [], enums: [], options: new Map() };
  for (const [field, wire, value] of fields(buf)) {
    if (field === 1 && wire === 2) m.name = text(value);
    else if (field === 2 && wire === 2) {
      if (m.fields.length >= TEXT_LIMITS.maxFieldsPerMessage) throw new Error('fields exceed descriptor.maxFieldsPerMessage');
      m.fields.push(fieldProto(value));
    }
    else if (field === 3 && wire === 2) m.messages.push(messageProto(value, depth + 1));
    else if (field === 4 && wire === 2) m.enums.push(enumProto(value));
    else if (field === 7 && wire === 2) m.options = mergeBag(m.options, value);
  }
  return m;
}

function enumProto(buf) {
  const e = { name: '', options: new Map() };
  for (const [field, wire, value] of fields(buf)) {
    if (field === 1 && wire === 2) e.name = text(value);
    else if (field === 3 && wire === 2) e.options = mergeBag(e.options, value);
  }
  return e;
}

function methodProto(buf) {
  const m = { name: '', inputType: '', outputType: '', clientStreaming: false, serverStreaming: false, options: new Map() };
  for (const [field, wire, value] of fields(buf)) {
    if (field === 1 && wire === 2) m.name = text(value);
    else if (field === 2 && wire === 2) m.inputType = text(value);
    else if (field === 3 && wire === 2) m.outputType = text(value);
    else if (field === 5 && wire === 0) m.clientStreaming = value !== 0;
    else if (field === 6 && wire === 0) m.serverStreaming = value !== 0;
    else if (field === 4 && wire === 2) m.options = mergeBag(m.options, value);
  }
  return m;
}

function serviceProto(buf) {
  const s = { name: '', methods: [], options: new Map() };
  for (const [field, wire, value] of fields(buf)) {
    if (field === 1 && wire === 2) s.name = text(value);
    else if (field === 2 && wire === 2) s.methods.push(methodProto(value));
    else if (field === 3 && wire === 2) s.options = mergeBag(s.options, value);
  }
  return s;
}

function fileProto(buf) {
  const f = { name: '', package: '', dependencies: [], messages: [], enums: [], services: [], options: new Map(),
    syntax: null, edition: null };
  for (const [field, wire, value] of fields(buf)) {
    if (field === 1 && wire === 2) f.name = text(value);
    else if (field === 2 && wire === 2) f.package = text(value);
    else if (field === 3 && wire === 2) f.dependencies.push(text(value));
    else if (field === 4 && wire === 2) f.messages.push(messageProto(value));
    else if (field === 5 && wire === 2) f.enums.push(enumProto(value));
    else if (field === 6 && wire === 2) f.services.push(serviceProto(value));
    else if (field === 8 && wire === 2) f.options = mergeBag(f.options, value);
    else if (field === 12 && wire === 2) f.syntax = text(value);
    else if (field === 14 && wire === 0) f.edition = value;
  }
  return f;
}

const TEXT_LIMITS = Object.freeze({ fdsMaxBytes: 16777216, maxNestingDepth: 64, maxFieldsPerMessage: 4096 });

function descriptorSet(buf) {
  if (buf.length > TEXT_LIMITS.fdsMaxBytes) throw new Error('descriptor set exceeds fds.maxBytes');
  const files = [];
  for (const [field, wire, value] of fields(buf)) if (field === 1 && wire === 2) files.push(fileProto(value));
  return files;
}

// ---- protobuf revision and Edition FeatureSet resolution -------------------
// FileDescriptorProto.syntax = 12 and .edition = 14. FeatureSet fields:
// field_presence = 1, enum_type = 2, repeated_field_encoding = 3,
// utf8_validation = 4, message_encoding = 5, json_format = 6. FeatureSet options:
// FileOptions.features = 50, MessageOptions.features = 12, FieldOptions.features = 21,
// EnumOptions.features = 7 (descriptor.proto, latest revision).
const EDITION_PROTO2 = 998, EDITION_PROTO3 = 999, EDITION_2023 = 1000;
const FEATURE_NAMES = ['fieldPresence', 'enumType', 'repeatedFieldEncoding', 'utf8Validation', 'messageEncoding', 'jsonFormat'];
const FEATURE_VALUES = {
  fieldPresence: ['UNKNOWN', 'EXPLICIT', 'IMPLICIT', 'LEGACY_REQUIRED'],
  enumType: ['UNKNOWN', 'OPEN', 'CLOSED'],
  repeatedFieldEncoding: ['UNKNOWN', 'PACKED', 'EXPANDED'],
  utf8Validation: ['UNKNOWN', 'UNKNOWN', 'VERIFY', 'NONE'],
  messageEncoding: ['UNKNOWN', 'LENGTH_PREFIXED', 'DELIMITED'],
  jsonFormat: ['UNKNOWN', 'ALLOW', 'LEGACY_BEST_EFFORT']
};

/* descriptor.proto: an unset syntax and edition means proto2, the legacy default.
   Inconsistent declarations are refused rather than normalized: an edition needs
   editions syntax, proto3 never carries one, and the legacy editions are proto2. */
function revisionOf(file) {
  const hasEdition = file.edition != null && file.edition !== 0;
  if (hasEdition) {
    if (file.syntax === 'proto2') return { syntax: 'proto2', edition: file.edition };
    if (file.syntax !== 'editions') return { syntax: 'invalid', edition: file.edition };
    if (file.edition === EDITION_PROTO2) return { syntax: 'proto2', edition: file.edition };
    if (file.edition === EDITION_PROTO3) return { syntax: 'invalid', edition: file.edition };
    return { syntax: 'editions', edition: file.edition };
  }
  if (file.syntax === 'proto3') return { syntax: 'proto3' };
  if (file.syntax === 'editions') return { syntax: 'invalid' };
  return { syntax: 'proto2' };
}

function defaultFeatures(revision) {
  const base = { fieldPresence: 1, enumType: 1, repeatedFieldEncoding: 1, utf8Validation: 2, messageEncoding: 1, jsonFormat: 1 };
  return revision.syntax === 'proto3' ? { ...base, fieldPresence: 2 } : base;
}

function featuresFrom(options, number) {
  const raw = single(options, number), out = {};
  if (!raw) return out;
  for (const [field, wire, value] of fields(raw)) {
    if (wire !== 0 || value === 0) continue;
    const name = FEATURE_NAMES[field - 1];
    if (name) out[name] = value;
  }
  return out;
}

const mergeFeatures = (base, over) => ({ ...base, ...over });

/* Presence applies to singular fields: a real oneof member, a proto3_optional
   field, and any message field always track presence; repeated fields never do. */
function fieldPresence(field, features) {
  if (field.proto3Optional || (field.oneofIndex !== null && !field.proto3Optional)) return 1;
  if (field.type === 11 || field.type === 10) return 1;
  if (field.label === 3) return 2;
  return features.fieldPresence;
}

function resolveMessage(message, inherited) {
  const features = mergeFeatures(inherited, featuresFrom(message.options, 12));
  return {
    name: message.name, features,
    enums: message.enums.map((e) => ({ name: e.name, features: mergeFeatures(features, featuresFrom(e.options, 7)) })),
    fields: message.fields.map((field) => {
      const resolved = mergeFeatures(features, featuresFrom(field.options, 21));
      return { name: field.name, number: field.number, features: resolved,
        presence: fieldPresence(field, resolved), syntheticOneof: !!field.proto3Optional,
        realOneof: field.oneofIndex !== null && !field.proto3Optional,
        legacyRequired: resolved.fieldPresence === 3,
        defaultValue: field.defaultValue, group: field.type === 10, required: field.label === 2 };
    }),
    messages: message.messages.map((nested) => resolveMessage(nested, features))
  };
}

/* The full hierarchical resolution: FileDescriptorProto -> DescriptorProto -> FieldDescriptorProto. */
function resolvedFeatures(files) {
  return files.map((file) => {
    const revision = revisionOf(file);
    const fileFeatures = mergeFeatures(defaultFeatures(revision), featuresFrom(file.options, 50));
    return { name: file.name, syntax: revision.syntax, edition: revision.edition ?? null, features: fileFeatures,
      enums: file.enums.map((e) => ({ name: e.name, features: mergeFeatures(fileFeatures, featuresFrom(e.options, 7)) })),
      messages: file.messages.map((message) => resolveMessage(message, fileFeatures)) };
  });
}

/* Files that declare the API under interpretation: a service carrying the authz
   option or a message carrying a resource annotation. Imported well-known proto2
   files (descriptor.proto itself) are not part of the API's own declarations. */
function revisionFiles(files, numbers = {}) {
  const resource = numbers.resource ?? 1053, service = numbers.service ?? 51002;
  return files.filter((f) => f.services.some((s) => (s.options.get(service) || []).length) ||
    f.messages.some((m) => (m.options.get(resource) || []).length));
}

function messageEvidence(message, prefix, out) {
  for (const field of message.fields) {
    const path = `${prefix}.${field.name}`;
    if (field.label === 2) out.push(`required field ${path}`);
    if (field.defaultValue != null) out.push(`default value on field ${path}`);
    if (field.type === 10) out.push(`group field ${path}`);
  }
  for (const nested of message.messages) messageEvidence(nested, prefix + '.' + nested.name, out);
}

/* The revision of the API's own files, normalized for the interpretation. */
function descriptorRevision(files, numbers = {}) {
  const own = revisionFiles(files, numbers);
  const revisions = own.map((f) => ({ name: f.name, ...revisionOf(f) }));
  const proto2 = revisions.filter((r) => r.syntax === 'proto2');
  const editions = revisions.filter((r) => r.syntax === 'editions');
  const syntax = proto2.length ? 'proto2' : revisions.some((r) => r.syntax === 'invalid') ? 'invalid'
    : editions.length ? 'editions' : 'proto3';
  const edition = editions.length ? Math.min(...editions.map((r) => r.edition)) : null;
  const proto2Features = [];
  for (const file of own) messageEvidence({ fields: [], messages: file.messages }, file.name || '', proto2Features);
  for (const resolved of resolvedFeatures(own)) {
    const walk = (m) => { for (const f of m.fields) if (f.legacyRequired) proto2Features.push(`required presence on field ${resolved.name}.${m.name}.${f.name}`); m.messages.forEach(walk); };
    resolved.messages.forEach(walk);
  }
  return { syntax, edition, proto2Features };
}

// ---- interpretation construction -------------------------------------------
const shortName = (protoName) => protoName.split('.').pop();
const trimDot = (name) => (name.startsWith('.') ? name.slice(1) : name);
const qualified = (file, service) => (file.package ? file.package + '.' : '') + service.name;

function interpretation(files, numbers = {}) {
  const N = { resource: 1053, reference: 1055, method: 51001, service: 51002, ...numbers };
  const revision = descriptorRevision(files, N);
  const resources = Object.create(null);
  const methods = [];
  const imported = [];
  const importedServices = [];
  let apiService = '';
  let required = false;
  const anyAnnotated = files.flatMap((f) => f.services).some((s) => (s.options.get(N.service) || []).length > 0);
  for (const file of files) {
    for (const message of file.messages) {
      const resourceOption = single(message.options, N.resource);
      if (resourceOption) {
        const r = resourceDescriptor(resourceOption);
        resources[message.name] = { type: r.type, plural: r.plural, patterns: r.patterns };
      }
    }
    for (const service of file.services) {
      const authzOption = single(service.options, N.service);
      const primary = anyAnnotated ? authzOption !== undefined : true;
      if (!primary) {
        importedServices.push([qualified(file, service), service.methods.map((m) => m.name)]);
        continue;
      }
      const a = authzOption ? serviceAuthz(authzOption) : { apiService: '', required: false, importedMethods: [] };
      if (a.apiService) apiService = a.apiService;
      required ||= a.required;
      for (const im of a.importedMethods) {
        imported.push({ method: im.method, ...(im.unimplemented ? { unimplemented: true } : {}),
          ...(im.authz ? { authz: authzToJson(im.authz) } : {}),
          ...(im.noSideEffects ? { noSideEffects: true } : {}) });
      }
      for (const method of service.methods) {
        const option = single(method.options, N.method);
        const idempotency = single(method.options, 34);
        const shape = { name: method.name, request: requestShape(files, method.inputType, N),
          returns: trimDot(method.outputType), ...(required ? { required: true } : {}),
          ...(method.clientStreaming ? { clientStreaming: true } : {}),
          ...(method.serverStreaming ? { serverStreaming: true } : {}),
          ...(idempotency === 1 ? { noSideEffects: true } : {}) };
        methods.push(option ? { ...shape, authz: authzToJson(methodAuthz(option)) } : shape);
      }
    }
  }
  return { ...(apiService ? { apiService } : {}), required, ...(revision.syntax !== 'proto3' ? { syntax: revision.syntax } : {}),
    ...(revision.edition != null ? { edition: revision.edition } : {}),
    ...(revision.proto2Features.length ? { proto2Features: revision.proto2Features } : {}),
    resources, methods,
    ...(imported.length ? { imported } : {}), ...(importedServices.length ? { importedServices } : {}) };
}

function authzToJson(a) {
  const out = {};
  if (a.standard) out.standard = a.standard.wildcardVariables.length ? { wildcardVariables: a.standard.wildcardVariables } : {};
  if (a.handlerPolicy) out.handlerPolicy = a.handlerPolicy;
  if (a.requirements.length) out.requirements = a.requirements.map((r) => ({
    accessClass: r.accessClass, operation: r.operation, ...(r.targetField ? { targetField: r.targetField } : {}),
    ...(r.serviceRoot ? { serviceRoot: true } : {}), ...(r.resourceType ? { resourceType: r.resourceType } : {}),
    ...(r.condition ? { condition: r.condition } : {}), ...(r.explicitGrantOnly ? { explicitGrantOnly: true } : {}),
    ...(r.wildcardVariables.length ? { wildcardVariables: r.wildcardVariables } : {}),
    ...(r.parentTarget ? { parentTarget: true } : {}) }));
  if (!out.standard && !out.handlerPolicy && !out.requirements) out.requirements = [];
  if (a.itemFilter) out.itemFilter = a.itemFilter;
  if (a.partialSuccess) out.partialSuccess = a.partialSuccess;
  return out;
}

// Request fields of a message: a field naming a resource message becomes
// {resource: Short}, a resource_reference becomes {type} or {childType}, other
// fields become their scalar/message kind.
function requestShape(files, typeName, numbers = {}) {
  const referenceNumber = numbers.reference ?? 1055;
  const message = files.flatMap((f) => f.messages).find((m) => m.name === shortName(trimDot(typeName)));
  if (!message) return {};
  const out = Object.create(null);
  for (const field of message.fields) {
    const reference = single(field.options, referenceNumber);
    if (reference) {
      const r = resourceReference(reference);
      out[field.name] = r.childType ? { childType: r.childType } : { type: r.type };
    } else if (field.type === 11) {
      const target = files.flatMap((f) => f.messages).find((m) => m.name === shortName(trimDot(field.typeName)));
      const resourceOption = target && single(target.options, numbers.resource ?? 1053) !== undefined;
      out[field.name] = resourceOption ? { resource: shortName(field.typeName) }
        : requestShape(files, field.typeName, numbers);
    } else if (field.type === 9) out[field.name] = 'string';
    else if (field.type === 8) out[field.name] = true;
  }
  return out;
}

const TYPE_NAMES_TYPE_MESSAGE = 11;

function main(args) {
  const file = args[0];
  if (!file) throw new Error('usage: node conformance/fds-decode.js <descriptor_set.bin> [--summary]');
  const files = descriptorSet(fs.readFileSync(file));
  if (args.includes('--lean')) {
    const loadModel = require('../hack/load-model.js');
    const { MODEL } = loadModel();
    console.log(JSON.stringify(leanDescriptor(files, MODEL.interpret(interpretation(files))), null, 2));
    return;
  }
  if (args.includes('--summary')) {
    for (const f of files) {
      console.log(`${f.name} (package ${f.package || '-'})`);
      for (const m of f.messages) console.log(`  message ${m.name}${m.options.has(1053) ? ' [resource]' : ''}`);
      for (const s of f.services) console.log(`  service ${s.name}: ${s.methods.map((m) => m.name).join(', ') || '(no methods)'}`);
    }
    return;
  }
  console.log(JSON.stringify(interpretation(files), null, 2));
}


// ---- Lean Descriptor JSON ---------------------------------------------------
// The oracle op `descriptor` validates the Lean `Descriptor` structure, whose
// JSON spelling is the codec's boundary representation: atoms tagged by
// constructor, enums in lower camel case, and the source-evidence fields.
const atomJson = (part) => (part.startsWith('{') && part.endsWith('}')
  ? { var: { name: part.slice(1, -1) } } : { lit: { value: part } });
const patternJson = (named) => (named === '' ? [] : named.split('/').map(atomJson));
const patternsJson = (named) => named.map(patternJson);
const lowerEnum = (name) => name.toLowerCase().replace(/_([a-z])/g, (_, c) => c.toUpperCase());

function infoJson(r) {
  return { resourceType: r.type, operation: r.op,
    accessClass: lowerEnum(r.cls), explicitGrantOnly: !!r.explicitOnly };
}

function requirementJson(r) {
  return { key: r.key, info: infoJson(r), patterns: patternsJson(r.named),
    kind: r.kind, field: r.field, parentOf: !!r.parentOf, perItem: !!r.perItem,
    condition: r.condition, hoisted: r.hoisted, wildcardVariables: r.wildcardVariables || [] };
}

function annotationJson(r) {
  return { targetField: r.field, resourceType: r.type,
    serviceRoot: r.kind === 'root' && r.field == null, parentTarget: !!r.parentOf,
    operation: r.op, accessClass: lowerEnum(r.cls),
    explicitGrantOnly: !!r.explicitOnly, condition: r.condition ?? null,
    wildcardVariables: r.wildcardVariables || [] };
}

function targetJson(t) {
  return t == null ? null : { resourceType: t.type, kind: t.kind, field: t.field, patterns: patternsJson(t.named) };
}

function requestFieldsFor(files, methodName, numbers = {}) {
  const referenceNumber = numbers.reference ?? 1055;
  for (const file of files) for (const service of file.services) for (const method of service.methods) {
    if (method.name !== methodName && qualified(file, service) + '/' + method.name !== methodName) continue;
    const message = file.messages.find((m) => m.name === shortName(trimDot(method.inputType)));
    if (!message) return null;
    const out = [];
    for (const field of message.fields) {
      const reference = single(field.options, referenceNumber);
      if (reference) {
        const r = resourceReference(reference);
        out.push([field.name, r.childType ? 'childType:' + r.childType : 'type:' + r.type]);
      } else if (field.type === 11) out.push([field.name, 'resource:' + trimDot(field.typeName)]);
      else if (field.type === 9) out.push([field.name, 'string']);
      else if (field.type === 8) out.push([field.name, 'bool']);
    }
    return out;
  }
  return null;
}

function partialSourceJson(m, annotation) {
  const standard = m.standardReturn !== null;
  const explicit = !standard;
  return { standard, failedRequests: false, clientStreaming: !!m.clientStreaming, serverStreaming: !!m.serverStreaming,
    explicitRequirements: explicit, imported: false, response: null,
    requirementSources: explicit && annotation ? [annotation] : null };
}

function sourceMethodJson(m) {
  if (m.disposition === 'UNIMPLEMENTED') return { serviceIndex: 0, required: false, imported: true,
    hasAuthorization: false, unimplemented: true, standard: false, requirements: null,
    handlerPolicy: null, response: null, importSignature: null };
  if (m.disposition === 'HANDLER_POLICY') return { serviceIndex: 0, required: false, imported: true,
    hasAuthorization: true, unimplemented: false, standard: false, requirements: null,
    handlerPolicy: m.handlerPolicy, response: null, importSignature: null };
  const standard = m.standardReturn !== null;
  return { serviceIndex: 0, required: true, imported: false, hasAuthorization: true, unimplemented: false,
    standard, requirements: standard ? null : [annotationJson(m.requirements[0])],
    handlerPolicy: null, response: null, importSignature: null };
}

function importedPartial(handlerPolicy) {
  return { standard: false, failedRequests: false, clientStreaming: false, serverStreaming: false,
    explicitRequirements: false, imported: true, handlerPolicy };
}

function handlerMethodJson(files, name, m) {
  return { name, disposition: 'handlerPolicy', effect: lowerEnum(m.effect || 'UNKNOWN'),
    requirements: [], partialSuccess: 'never', partialSource: importedPartial(m.handlerPolicy),
    writes: null, itemFilter: null, handlerPolicy: m.handlerPolicy, guardFields: [], fieldGuards: [],
    batchLevel: [], requestFields: requestFieldsFor(files, name), batchParentType: null,
    standardBatchWildcards: null, fullReplacement: false, noSideEffects: m.effect === 'READ_ONLY',
    standardReturn: null, resourceTarget: null, requestShapeKnown: true,
    batchItemBinding: null, writerBinding: null, upsertBinding: null };
}

function unimplementedMethodJson(files, name) {
  return { name, disposition: 'unimplemented', effect: 'unknown', requirements: [],
    partialSuccess: 'never', partialSource: importedPartial(null),
    writes: null, itemFilter: null, handlerPolicy: null, guardFields: [], fieldGuards: [],
    batchLevel: [], requestFields: requestFieldsFor(files, name), batchParentType: null,
    standardBatchWildcards: null, fullReplacement: false, noSideEffects: false,
    standardReturn: null, resourceTarget: null, requestShapeKnown: true,
    batchItemBinding: null, writerBinding: null, upsertBinding: null };
}

function methodJson(files, name, m, numbers = {}) {
  if (m.disposition === 'HANDLER_POLICY') return handlerMethodJson(files, name, m);
  if (m.disposition === 'UNIMPLEMENTED') return unimplementedMethodJson(files, name);
  const annotation = m.standardReturn === null && m.requirements.length ? annotationJson(m.requirements[0]) : null;
  return { name, disposition: 'requirements', effect: lowerEnum(m.effect || 'READ_ONLY'),
    requirements: m.requirements.map(requirementJson),
    partialSuccess: lowerEnum(m.partial || 'NEVER'),
    partialSource: partialSourceJson(m, annotation),
    writes: m.writes ?? null, itemFilter: m.itemFilter ?? null, handlerPolicy: m.handlerPolicy ?? null,
    guardFields: [], fieldGuards: [], batchLevel: m.batchLevel || [],
    requestFields: requestFieldsFor(files, name, numbers),
    batchParentType: null, standardBatchWildcards: m.standardBatchWildcards ?? null,
    fullReplacement: !!m.fullReplacement, noSideEffects: false, standardReturn: null,
    resourceTarget: targetJson(m.resourceTarget), requestShapeKnown: true,
    batchItemBinding: null, writerBinding: null, upsertBinding: null };
}

function undeclaredMethodJson(files, name, required) {
  return { name, disposition: 'undeclared', effect: 'unknown', requirements: [],
    partialSuccess: 'never',
    partialSource: { standard: false, failedRequests: false, clientStreaming: false,
      serverStreaming: false, explicitRequirements: false, imported: false },
    writes: null, itemFilter: null, handlerPolicy: null, guardFields: [], fieldGuards: [],
    batchLevel: [], requestFields: requestFieldsFor(files, name), batchParentType: null,
    standardBatchWildcards: null, fullReplacement: false, noSideEffects: false,
    standardReturn: null, resourceTarget: null, requestShapeKnown: false,
    batchItemBinding: null, writerBinding: null, upsertBinding: null };
}

function undeclaredSourceJson(required) {
  return { serviceIndex: 0, required, imported: false, hasAuthorization: false, unimplemented: false,
    standard: false, requirements: null, handlerPolicy: null, response: null, importSignature: null };
}

function leanDescriptor(files, I, numbers = {}) {
  const resourceNumber = numbers.resource ?? 1053;
  const resourceDecls = files.flatMap((f) => f.messages)
    .filter((m) => (m.options.get(resourceNumber) || []).length)
    .map((m) => {
      const r = resourceDescriptor(single(m.options, resourceNumber));
      return { resourceType: r.type, plural: r.plural || null, protoMessage: m.name, patterns: patternsJson(r.patterns) };
    });
  const serviceNumber = numbers.service ?? 51002;
  const names = Object.keys(I.methods);
  const allNames = files.flatMap((f) => f.services)
    .filter((s) => (s.options.get(serviceNumber) || []).length)
    .flatMap((s) => s.methods.map((m) => m.name));
  const importedNames = files.flatMap((f) => f.services)
    .flatMap((s) => { const raw = single(s.options, serviceNumber); return raw ? serviceAuthz(raw).importedMethods.map((im) => im.method) : []; });
  const undeclared = allNames.filter((n) => !I.methods[n])
    .concat(importedNames.filter((n) => !I.methods[n]));
  return { service: I.apiService || '', resources: resourceDecls,
    methods: names.map((n) => methodJson(files, n, I.methods[n], numbers))
      .concat(undeclared.map((n) => undeclaredMethodJson(files, n, I.required))),
    referencedTypes: [], signatureImports: [],
    guardSources: [], fieldGuardsEnabled: false, rejectUnhandledFieldGuards: false,
    declaredMethods: names.map((n) => [n, [sourceMethodJson(I.methods[n])]])
      .concat(undeclared.map((n) => [n, [undeclaredSourceJson(I.required)]])),
    requiredApi: true, resourceSources: resourceDecls.map((r) => [r.resourceType, false]),
    ...(() => { const revision = descriptorRevision(files, numbers);
      return { protobufSyntax: revision.syntax,
        ...(revision.edition != null ? { protobufEdition: revision.edition } : {}),
        proto2Features: revision.proto2Features }; })() };
}

const descriptorSetBase64 = (text) => descriptorSet(Buffer.from(text, 'base64'));

module.exports = { descriptorSet, descriptorSetBase64, interpretation, leanDescriptor, fields, varint,
  revisionOf, resolvedFeatures, descriptorRevision, FEATURE_VALUES, TEXT_LIMITS };

if (require.main === module) {
  try { main(process.argv.slice(2)); } catch (error) { console.error(error.message); process.exitCode = 1; }
}
