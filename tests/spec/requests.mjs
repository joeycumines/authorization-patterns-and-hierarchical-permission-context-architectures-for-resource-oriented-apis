// Read a request into the form that the reference model binds: one entry for
// each path that a permission can name, and what each write of a guarded
// resource sets. Every rule about those is the model's.

import { Uncovered, bare, decoded, fields as records } from './descriptors.mjs';

const REPEATED = 3, EXPLICIT = 1, IMPLICIT = 2, PROTO3 = 999, DOUBLE = 1, FLOAT = 2, FIXED64 = 6, FIXED32 = 7, BOOL = 8, STRING = 9, GROUP = 10, MESSAGE = 11, BYTES = 12, ENUM = 14, SFIXED32 = 15, SFIXED64 = 16;
const FIXED = new Map([[DOUBLE, 8], [FIXED64, 8], [SFIXED64, 8], [FLOAT, 4], [FIXED32, 4], [SFIXED32, 4]]);

const fieldsOf = (descriptors, type) => descriptors.messages.get(type)?.record.records(2) ?? [];
const oneofOf = (field) => (field.fields.some(([n]) => n === 9) && !field.flag(17) ? field.number(9) : null);

/** Whether a field tells its default from no value at all. An edition says so by its features, which a file sets for its fields. */
function explicit(descriptors, type, field) {
  if (field.number(5) === MESSAGE || field.flag(17) || oneofOf(field) !== null) return true;
  const file = descriptors.messages.get(type).file.record, syntax = file.string(12);
  const presence = (options, features) => options?.message(features)?.number(1);
  if (syntax === 'editions') return (presence(field.message(8), 21) || presence(file.message(8), 50) || (file.number(14) === PROTO3 ? IMPLICIT : EXPLICIT)) !== IMPLICIT;
  return syntax !== 'proto3';
}

/** Set a field, which clears the other members of its oneof. */
function put(tree, field, all, value) {
  const oneof = oneofOf(field);
  if (oneof !== null) for (const other of all) if (other !== field && oneofOf(other) === oneof) tree.delete(other.string(1));
  tree.set(field.string(1), value);
}

function scalar(kind, value) {
  if (kind === STRING) return decoded(value);
  if (kind === BYTES) return value;
  if (kind === BOOL) return value !== 0n;
  if (FIXED.has(kind)) { const bits = value.reduceRight((n, byte) => n << 8n | BigInt(byte), 0n); return bits; }
  return value;
}

/** A protobuf message as a Map from field names, merged into `tree`. */
export function binary(descriptors, type, bytes, tree = new Map()) {
  const all = fieldsOf(descriptors, type);
  for (const [number, value, wire] of records(bytes)) {
    const field = all.find((f) => f.number(3) === number);
    if (!field) continue;
    const kind = field.number(5), name = field.string(1), many = field.number(4) === REPEATED;
    const own = [STRING, BYTES, MESSAGE].includes(kind) ? 2 : { 8: 1, 4: 5 }[FIXED.get(kind)] ?? 0;
    if (kind === GROUP || wire !== own) throw new Uncovered(many && wire === 2 ? 'a packed field' : 'a wire type');
    const old = tree.get(name);
    if (kind === MESSAGE) {
      const inner = binary(descriptors, bare(field.string(6)), value, !many && old ? old : new Map());
      put(tree, field, all, many ? [...(old ?? []), inner] : inner);
    } else {
      const one = scalar(kind, value);
      put(tree, field, all, many ? [...(old ?? []), one] : one);
    }
  }
  return tree;
}

const camel = (name) => name.replace(/_+([a-zA-Z0-9]?)/g, (_, next) => next.toUpperCase());

/** The members of a JSON text, to tell a repeated one from a single one. */
function members(source) {
  let count = 0;
  for (const [token] of source.matchAll(/"(?:[^"\\]|\\.)*"\s*:?/gs)) if (token.endsWith(':')) count++;
  return count;
}

function parsed(source) {
  let kept = 0;
  let value;
  try { value = JSON.parse(source, function (key, inner) { if (!Array.isArray(this) && key !== '') kept++; return inner; }); } catch { throw new Uncovered('not JSON'); }
  if (kept !== members(source)) throw new Uncovered('a repeated member');
  return value;
}

/** A ProtoJSON message as the same Map. Only the plain forms are read. */
function json(descriptors, type, value) {
  if (type === 'google.protobuf.FieldMask') {
    if (typeof value !== 'string' || !/^([a-z][A-Za-z0-9]*(\.[a-z][A-Za-z0-9]*)*(,(?!$)|$))*$/.test(value)) throw new Uncovered('a mask');
    const snake = value.replace(/[A-Z]/g, (letter) => '_' + letter.toLowerCase());
    return new Map([['paths', snake ? snake.split(',') : []]]);
  }
  if (type.startsWith('google.protobuf.') || value === null || typeof value !== 'object' || Array.isArray(value)) throw new Uncovered('a JSON form');
  const tree = new Map(), all = fieldsOf(descriptors, type);
  for (const [key, inner] of Object.entries(value)) {
    const field = all.find((f) => f.string(1) === key || (f.has(10) ? f.string(10) : camel(f.string(1))) === key);
    if (!field) throw new Uncovered('an unknown member');
    const name = field.string(1), kind = field.number(5), many = field.number(4) === REPEATED;
    if (tree.has(name)) throw new Uncovered('a repeated field');
    if (inner === null) {
      // Null is a value of these two types. Elsewhere it leaves the field unset.
      const of = bare(field.string(6));
      if (many || !['google.protobuf.Value', 'google.protobuf.NullValue'].includes(of)) continue;
      if (kind !== ENUM || oneofOf(field) !== null) throw new Uncovered('a JSON null');
      tree.set(name, 0n);
      continue;
    }
    const one = (item) => {
      if (kind === MESSAGE) return json(descriptors, bare(field.string(6)), item);
      if (typeof item !== (kind === STRING ? 'string' : kind === BOOL ? 'boolean' : 'none') || (kind === STRING && !item.isWellFormed())) throw new Uncovered('a JSON value');
      return item;
    };
    if (many && !Array.isArray(inner)) throw new Uncovered('a map');
    const oneof = oneofOf(field);
    if (oneof !== null && all.some((f) => oneofOf(f) === oneof && tree.has(f.string(1)))) throw new Uncovered('two members of a oneof');
    tree.set(name, many ? inner.map(one) : one(inner));
  }
  return tree;
}

export function decode(descriptors, type, encoding, body) {
  if (!descriptors.messages.has(type)) throw new Uncovered('an unknown request');
  return encoding === 'Protobuf' ? binary(descriptors, type, body) : json(descriptors, type, parsed(decoded(body)));
}

const isDefault = (value) => value === false || value === 0n || value === '' || value?.length === 0;

/** The paths of a message that hold a value, each message before its fields. */
function populated(descriptors, type, tree, prefix = '', out = []) {
  for (const field of fieldsOf(descriptors, type)) {
    const name = field.string(1), value = tree.get(name);
    if (value === undefined || (Array.isArray(value) ? !value.length : !explicit(descriptors, type, field) && isDefault(value))) continue;
    out.push(prefix + name);
    if (value instanceof Map) populated(descriptors, bare(field.string(6)), value, prefix + name + '.', out);
  }
  return out;
}

const at = (tree, path) => path.split('.').reduce((value, part) => (value instanceof Map ? value.get(part) : undefined), tree);

const snake = (type) => type.split('/').pop().replace(/(?!^)([A-Z])/g, '_$1').toLowerCase();

/** Whether each mask is `*` or names fields that do not repeat, which the model does not say. */
export function plainMasks(descriptors, method, tree) {
  const plain = (path) => {
    let type = method.resourceMessage;
    return path.split('.').every((part) => {
      const field = fieldsOf(descriptors, type).find((f) => f.string(1) === part);
      type = field && bare(field.string(6));
      return field && field.number(4) !== REPEATED;
    });
  };
  const masks = [tree, ...(tree.get('requests') ?? [])].map((request) => (request instanceof Map ? request.get('update_mask')?.get('paths') : null)).filter(Boolean);
  return masks.every((paths) => (paths.length === 1 && paths[0] === '*') || paths.every(plain));
}

/** The model's request for one method. */
export function bindable(descriptors, type, method, tree) {
  const out = {}, paths = new Set(['parent', 'requests[].parent']), flags = new Set();
  const bindings = [...method.requirements, method.batchItemBinding, method.writerBinding, method.upsertBinding].filter(Boolean);
  for (const { field, condition } of bindings) { if (field) paths.add(field); if (condition) flags.add(condition); }
  const read = (path, form) => {
    const [container, inner] = path.split('[]');
    if (inner === undefined) { const value = at(tree, path); if (value !== undefined) out[path] = form(value); return; }
    const items = at(tree, container);
    if (items === undefined) return;
    out[path] = items.map((item) => { const value = inner ? at(item, inner.slice(1)) : item; return value === undefined ? null : form(value); });
    // The same field of the batch itself counts for every item.
    if (inner && !Object.hasOwn(out, inner.slice(1))) { const shared = at(tree, inner.slice(1)); if (shared !== undefined) out[inner.slice(1)] = form(shared); }
  };
  for (const path of paths) read(path, (name) => (name === '' ? '' : typeof name === 'string' ? name.split('/') : name));
  for (const path of flags) read(path, (flag) => flag);
  for (const flag of ['return_partial_success', 'allow_missing']) if (tree.has(flag)) out[flag] = tree.get(flag);
  // AIP-133 names the ID that a caller chooses after the resource.
  const chosen = (request, of) => request.get(fieldsOf(descriptors, of).map((f) => f.string(1)).find((name) => name === snake(method.requirements[0].type) + '_id')) ?? '';
  if (method.requirements.some((r) => r.cls === 'CREATE')) {
    out.id = chosen(tree, type);
    const child = fieldsOf(descriptors, type).find((f) => f.string(1) === 'requests' && f.number(5) === MESSAGE);
    if (child) out['requests[].id'] = (tree.get('requests') ?? []).map((item) => chosen(item, bare(child.string(6))));
  }
  const mask = (message) => { const value = message.get('update_mask'); return value instanceof Map ? value.get('paths') ?? [] : undefined; };
  if (tree.has('update_mask')) out.update_mask = mask(tree);
  // What a write sets, apart from the names that say where.
  const writer = method.writerBinding;
  if (writer) {
    const message = method.resourceMessage;
    const body = (request, of) => {
      const field = fieldsOf(descriptors, of).find((f) => bare(f.string(6)) === message && f.number(4) !== REPEATED);
      const value = field && request.get(field.string(1));
      const set = value ? populated(descriptors, message, value) : [];
      return method.writes === 'create' ? set : { ...(mask(request) === undefined ? {} : { mask: mask(request) }), populated: set };
    };
    const name = method.writes === 'create' ? 'populated' : 'update';
    if (writer.perItem) {
      const child = fieldsOf(descriptors, type).find((f) => f.string(1) === 'requests');
      out['requests[].' + name] = (tree.get('requests') ?? []).map((item) => body(item, bare(child.string(6))));
      if (method.writes === 'update') out['requests[].update_mask'] = (tree.get('requests') ?? []).map((item) => mask(item) ?? null);
    } else out[name] = body(tree, type);
  }
  return out;
}
