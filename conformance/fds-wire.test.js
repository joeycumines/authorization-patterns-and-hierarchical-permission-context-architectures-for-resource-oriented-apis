#!/usr/bin/env node
'use strict';

/*
 * Binary protobuf wire-layer vectors for the independent FileDescriptorSet
 * ingestion path (index.html 4.2): non-canonical varints are accepted, unknown
 * fields are ignored, duplicate scalar fields keep the last value, duplicate
 * singular custom options fail closed, truncation and invalid UTF-8 are
 * refused, and group wire types are rejected.
 */

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const { descriptorSet, interpretation, descriptorRevision } = require('./fds-decode.js');

const raw = fs.readFileSync(path.join(__dirname, 'fixtures', 'widgets.fds.bin'));
const reference = descriptorSet(raw);
assert.ok(reference.length > 1, 'the fixture carries imported files');

const varint = (n) => {
  const out = [];
  do { let b = n & 0x7f; n = Math.floor(n / 128); if (n) b |= 0x80; out.push(b); } while (n);
  return out;
};
const readVarint = (buf, start) => {
  let i = start, value = 0, shift = 0, b;
  do { b = buf[i++]; value += (b & 0x7f) * 2 ** shift; shift += 7; } while (b & 0x80);
  return { value, next: i };
};
const field = (number, payload) => Buffer.concat([Buffer.from(varint(number * 8 + 2)), Buffer.from(varint(payload.length)), payload]);
const string = (number, value) => field(number, Buffer.from(value, 'utf8'));

// --- non-canonical varints are accepted -------------------------------------
const firstLength = readVarint(raw, 1);
const canonical = raw.subarray(1, firstLength.next);
const overlong = Buffer.from([...canonical.subarray(0, -1), canonical[canonical.length - 1] | 0x80, 0x00]);
const nonCanonical = Buffer.concat([raw.subarray(0, 1), overlong, raw.subarray(firstLength.next)]);
assert.deepEqual(descriptorSet(nonCanonical), reference, 'an overlong length varint must decode identically');

// --- unknown fields are ignored --------------------------------------------
const unknown = Buffer.concat([raw, Buffer.from([0xa0, 0x06, 0x2a])]); // field 100, varint 42
assert.deepEqual(descriptorSet(unknown), reference, 'an unknown field must not change the files');

// --- duplicate scalar fields keep the last value ---------------------------
const duplicated = field(1, Buffer.concat([string(1, 'dup.proto'), string(2, 'first.pkg'), string(2, 'last.pkg'), string(12, 'proto3')]));
assert.equal(descriptorSet(duplicated)[0].package, 'last.pkg', 'a duplicated scalar keeps its last value');

// --- duplicate singular custom options fail closed -------------------------
const serviceAuthz = (required) => field(2, Buffer.from([required ? 1 : 0]));
const service = Buffer.concat([string(1, 'S'),
  field(3, Buffer.concat([field(51002, serviceAuthz(true)), field(51002, serviceAuthz(false))]))]);
const duplicateOption = field(1, Buffer.concat([string(1, 'dup.proto'), string(12, 'proto3'), field(6, service)]));
assert.throws(() => interpretation(descriptorSet(duplicateOption)), /duplicate singular option 51002/,
  'two occurrences of one singular custom option are ambiguous and refused');

// --- truncation: every cut strictly inside a top-level field throws -------
const boundaries = new Set([0, raw.length]);
{
  let i = 0;
  while (i < raw.length) {
    readVarint(raw, i); // tag
    const { value: length, next } = readVarint(raw, i + 1);
    i = next + length;
    boundaries.add(i);
  }
}
let cuts = 0;
for (let cut = 1; cut < raw.length; cut++) {
  if (boundaries.has(cut)) continue;
  cuts++;
  assert.throws(() => descriptorSet(raw.subarray(0, cut)), undefined, `a cut at byte ${cut} must not decode`);
}

// --- invalid UTF-8 in a string field is refused -----------------------------
// The first FileDescriptorProto starts right after the top-level tag and length;
// its first field is the file name (field 1, length-delimited).
const fileStart = readVarint(raw, 1).next;
const nameLength = readVarint(raw, fileStart + 1);
const corrupted = Buffer.from(raw);
corrupted[fileStart + 2] = 0xff;
assert.throws(() => descriptorSet(corrupted), /invalid UTF-8/, 'a corrupted string byte must be refused');

// --- group wire types are rejected ----------------------------------------
const group = Buffer.concat([raw, Buffer.from([0x53])]); // field 10, wire type 3 (start group)
assert.throws(() => descriptorSet(group), /unsupported wire type 3/, 'groups have no representation');

// --- parser-layer caps: just below, exactly at, and just above --------------
const { TEXT_LIMITS } = require('./fds-decode.js');
const limitsTable = require('./limits-table.json');
const capOf = (name) => limitsTable.limits.find((l) => l.name === name).maximum;
assert.equal(TEXT_LIMITS.fdsMaxBytes, capOf('fds.maxBytes'), 'the decoder cap matches the normative table');
assert.equal(TEXT_LIMITS.maxNestingDepth, capOf('descriptor.maxNestingDepth'));
assert.equal(TEXT_LIMITS.maxFieldsPerMessage, capOf('descriptor.maxFieldsPerMessage'));
assert.doesNotThrow(() => descriptorSet(Buffer.alloc(TEXT_LIMITS.fdsMaxBytes)), 'exactly at fds.maxBytes is accepted');
assert.throws(() => descriptorSet(Buffer.alloc(TEXT_LIMITS.fdsMaxBytes + 1)), /fds\.maxBytes/, 'above fds.maxBytes is refused');
const chain = (levels) => {
  let payload = string(1, 'Leaf');
  for (let i = 1; i < levels; i++) payload = field(3, payload); // nested_type
  return field(1, Buffer.concat([string(1, 'n.proto'), string(12, 'proto3'), field(4, payload)]));
};
assert.doesNotThrow(() => descriptorSet(chain(TEXT_LIMITS.maxNestingDepth)), 'exactly at the nesting cap is accepted');
assert.throws(() => descriptorSet(chain(TEXT_LIMITS.maxNestingDepth + 1)), /descriptor\.maxNestingDepth/, 'above the nesting cap is refused');
const messageWith = (count) => {
  const fields = Buffer.concat(Array.from({ length: count }, (_, i) => field(2, string(1, 'f' + i))));
  return field(1, Buffer.concat([string(1, 'n.proto'), string(12, 'proto3'), field(4, fields)]));
};
assert.doesNotThrow(() => descriptorSet(messageWith(TEXT_LIMITS.maxFieldsPerMessage)), 'exactly at the field cap is accepted');
assert.throws(() => descriptorSet(messageWith(TEXT_LIMITS.maxFieldsPerMessage + 1)), /descriptor\.maxFieldsPerMessage/, 'above the field cap is refused');

// --- prototype-collision map keys are ordinary entries ---------------------
// A message name is arbitrary wire text, so a crafted descriptor can carry
// __proto__, constructor, toString, or an integer-like name. The interpretation
// map must keep each as an own entry and never touch Object.prototype.
const resourceOption = Buffer.concat([string(1, 'widgets.example/Widget'), string(2, 'widgets/{widget}'), string(5, 'widgets')]);
const namedMessage = (name) => field(4, Buffer.concat([string(1, name), field(7, field(1053, resourceOption))]));
const collisionSet = field(1, Buffer.concat([string(1, 'collide.proto'), string(12, 'proto3'),
  ...['__proto__', 'constructor', 'toString', 'hasOwnProperty', '0', '42', '4294967296'].map(namedMessage)]));
const interpreted = interpretation(descriptorSet(collisionSet));
assert.equal(Object.getPrototypeOf(interpreted.resources), null, 'the resource map has no prototype to poison');
for (const name of ['__proto__', 'constructor', 'toString', 'hasOwnProperty', '0', '42', '4294967296']) {
  assert.ok(Object.hasOwn(interpreted.resources, name), `the resource ${name} is an own entry`);
  assert.equal(interpreted.resources[name].type, 'widgets.example/Widget');
}
assert.equal({}.polluted, undefined, 'Object.prototype was never touched');
assert.equal(Object.keys(interpreted.resources).length, 7);

// --- a duplicated custom option across two options messages is refused -----
{
  const service = Buffer.concat([string(1, 'S'),
    field(3, field(51002, serviceAuthz(true))), field(3, field(51002, serviceAuthz(false)))]);
  const split = field(1, Buffer.concat([string(1, 'dup.proto'), string(12, 'proto3'), field(6, service)]));
  assert.throws(() => interpretation(descriptorSet(split)), /duplicate singular option 51002/,
    'two occurrences of one singular custom option are refused even across merged options messages');
}

// --- revision declarations are consistent or refused -----------------------
const revisionResourceOption = Buffer.concat([string(1, 'widgets.example/Widget'), string(2, 'widgets/{widget}'), string(5, 'widgets')]);
const revisionFile = ({ syntax, edition }) => {
  const message = Buffer.concat([string(1, 'Widget'), field(7, field(1053, revisionResourceOption))]);
  return field(1, Buffer.concat([
    string(1, 'rev.proto'),
    ...(syntax ? [string(12, syntax)] : []),
    ...(edition ? [Buffer.from([0x70, ...varint(edition)])] : []),
    field(4, message)]));
};
assert.equal(descriptorRevision(descriptorSet(revisionFile({ syntax: 'proto2', edition: 1000 }))).syntax, 'proto2',
  'an explicit proto2 syntax is never overridden by an edition');
assert.equal(descriptorRevision(descriptorSet(revisionFile({ syntax: 'editions', edition: 999 }))).syntax, 'invalid',
  'the proto3 legacy edition is not a file edition');
assert.equal(descriptorRevision(descriptorSet(revisionFile({ edition: 1000 }))).syntax, 'invalid',
  'an edition requires editions syntax');
assert.equal(descriptorRevision(descriptorSet(revisionFile({ syntax: 'editions', edition: 2023 }))).syntax, 'editions');

// --- a leading BOM is data, not encoding noise ------------------------------
{
  const bomName = Buffer.concat([Buffer.from([0xef, 0xbb, 0xbf]), Buffer.from('dup.proto')]);
  const withBom = field(1, Buffer.concat([Buffer.from([0x0a, ...varint(bomName.length)]), bomName]));
  assert.equal(descriptorSet(withBom)[0].name, '\uFEFFdup.proto', 'a leading BOM must be preserved');
}

// --- LEGACY_REQUIRED is evidence even on a message-typed field -------------
{
  const featureSet = Buffer.from([0x08, 0x03]); // field_presence = LEGACY_REQUIRED
  const legacyField = Buffer.concat([string(1, 'msg'), Buffer.from([0x28, 0x0b]), // type = message
    field(8, field(21, featureSet))]);
  const message = Buffer.concat([string(1, 'Widget'), field(2, legacyField), field(7, field(1053, revisionResourceOption))]);
  const file = field(1, Buffer.concat([string(1, 'legacy.proto'), string(12, 'editions'),
    Buffer.from([0x70, ...varint(2023)]), field(4, message)]));
  const evidence = descriptorRevision(descriptorSet(file)).proto2Features;
  assert.ok(evidence.some((e) => e.includes('required presence') && e.includes('legacy.proto.Widget.msg')),
    'message-typed LEGACY_REQUIRED is reported: ' + JSON.stringify(evidence));
}

console.log(`wire layer: non-canonical varint accepted, unknown field ignored, duplicate scalar last-wins, ` +
  `duplicate option refused, ${cuts} truncation cuts refused, invalid UTF-8 refused, group rejected, ` +
  `parser caps enforced at their boundaries, prototype-collision keys kept as entries, ` +
  `revision declarations consistent, BOM preserved, LEGACY_REQUIRED reported`);
