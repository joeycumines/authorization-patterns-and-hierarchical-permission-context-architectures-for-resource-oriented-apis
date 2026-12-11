#!/usr/bin/env node
'use strict';

/*
 * AIP-161 FieldMask codec vectors (index.html 4.2, 4.5).
 *
 * The binary transport is `google.protobuf.FieldMask { repeated string paths = 1; }`,
 * which round-trips every path this specification allows: backtick-quoted map
 * keys, mid-path `*` collection wildcards, spaces, and commas.
 *
 * The standard ProtoJSON form is one comma-joined string. Its parsers validate
 * each split path against a snake_case/camelCase grammar, so they reject
 * backticks and `*`, reject spaces, and silently split a path that contains a
 * comma. Both behaviors were confirmed against google.golang.org/protobuf's
 * protojson (v1.36.12) while ruling this boundary; the assertions below pin the
 * consequence, not that runtime.
 */

const assert = require('node:assert/strict');

// --- binary FieldMask codec --------------------------------------------------
function varint(n) {
  const out = [];
  do { let b = n & 0x7f; n = Math.floor(n / 128); if (n) b |= 0x80; out.push(b); } while (n);
  return out;
}

function encode(paths) {
  const chunks = [];
  for (const p of paths) {
    const bytes = Buffer.from(p, 'utf8');
    chunks.push(Buffer.from([0x0a, ...varint(bytes.length)]), bytes);
  }
  return Buffer.concat(chunks);
}

function decode(buf) {
  const out = [];
  let i = 0;
  const readVarint = () => { let v = 0, shift = 0, b; do { b = buf[i++]; v += (b & 0x7f) * 2 ** shift; shift += 7; } while (b & 0x80); return v; };
  while (i < buf.length) {
    const tag = readVarint();
    assert.equal(tag, 0x0a, 'FieldMask carries only repeated string paths at field 1');
    const length = readVarint();
    out.push(buf.subarray(i, i + length).toString('utf8'));
    i += length;
  }
  return out;
}

// --- standard ProtoJSON FieldMask form ---------------------------------------
// One comma-joined string, validated per path by the protobuf JSON parsers.
const standardPath = (p) => /^[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z][A-Za-z0-9_]*)*$/.test(p);
function toProtoJson(paths) {
  return JSON.stringify(paths.join(','));
}
function fromProtoJson(json) {
  const value = JSON.parse(json);
  assert.equal(typeof value, 'string', 'a FieldMask is a single JSON string');
  if (value === '') return [];
  const paths = value.split(',');
  for (const p of paths) assert.ok(standardPath(p), `standard ProtoJSON rejects path ${JSON.stringify(p)}`);
  return paths;
}

// Every path class the specification's extended masks use.
const extendedOnly = ['items.`a.b`.owner', 'items.*.owner', 'a b', 'a,b'];
const extended = ['owner', ...extendedOnly, 'plan.personal'];
const ordinary = ['owner', 'plan.personal', 'items.owner'];

for (const paths of [extended, ordinary, []]) {
  assert.deepEqual(decode(encode(paths)), paths, 'the binary transport must round-trip exactly');
}

// Standard ProtoJSON cannot carry the extended paths: it rejects (backticks,
// stars, spaces) or mangles (a comma splits one path into two).
for (const p of extendedOnly) {
  let roundTrip = null;
  try { roundTrip = fromProtoJson(toProtoJson([p])); } catch { roundTrip = 'rejected'; }
  assert.notDeepEqual(roundTrip, [p], `standard ProtoJSON must not round-trip ${JSON.stringify(p)}`);
}
for (const p of ordinary) assert.deepEqual(fromProtoJson(toProtoJson([p])), [p]);
assert.deepEqual(fromProtoJson(toProtoJson([])), []);

console.log(`FieldMask codec: binary repeated paths round-trip ${extended.length} extended paths; standard ProtoJSON rejects or mangles each.`);
