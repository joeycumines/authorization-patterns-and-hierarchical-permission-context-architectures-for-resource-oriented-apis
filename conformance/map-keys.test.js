#!/usr/bin/env node
'use strict';

/*
 * Multi-process map-key determinism (index.html map keys and iteration).
 *
 * Object and hash-map keys can be prototype-collision names (__proto__,
 * constructor, toString, hasOwnProperty) or integer-like strings (0, 42,
 * 4294967296), and hash-map iteration order can depend on a per-process seed
 * rather than the input. A loop inside one process proves nothing about the
 * next process, so this test:
 *
 * - re-runs the same map-keyed interpretation in separate Node processes and
 *   requires byte-identical canonical output;
 * - re-runs the Lean oracle in separate processes and requires byte-identical
 *   output for descriptor and method-offer requests whose JSON carries those
 *   keys;
 * - permutes the input insertion order inside one process and requires the
 *   canonical result to be invariant while the raw key order follows the
 *   documented ECMAScript rule (array-index keys ascending, then the rest in
 *   insertion order).
 */

const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const fs = require('node:fs');
const path = require('node:path');
const loadModel = require('../hack/load-model.js');
const { descriptorSet, interpretation, leanDescriptor } = require('./fds-decode.js');
const c = require('../hack/formal/codec.js');

const api = loadModel();
const { MODEL } = api;
const root = path.resolve(__dirname);
const oracle = path.join(root, '..', 'formal', '.lake', 'build', 'bin', 'authz-oracle');

// --- a descriptor whose message names collide with Object.prototype -------
// Every colliding message declares a distinct resource type, so the model
// accepts the descriptor and keeps all nine map entries.
const COLLISION_NAMES = ['__proto__', 'constructor', 'toString', 'hasOwnProperty', '0', '00', '42', '4294967295', '4294967296'];
const ORDERINGS = {
  forward: COLLISION_NAMES,
  reverse: [...COLLISION_NAMES].reverse(),
  shuffled: ['0', '__proto__', '4294967296', 'toString', '42', 'constructor', '4294967295', 'hasOwnProperty', '00'],
};
const varint = (n) => {
  const out = [];
  do { let b = n & 0x7f; n = Math.floor(n / 128); if (n) b |= 0x80; out.push(b); } while (n);
  return out;
};
const field = (number, payload) => Buffer.concat([Buffer.from(varint(number * 8 + 2)), Buffer.from(varint(payload.length)), payload]);
const string = (number, value) => field(number, Buffer.from(value, 'utf8'));
const collisionFds = (names) => field(1, Buffer.concat([string(1, 'collide.proto'), string(12, 'proto3'),
  ...names.map((name) => {
    const i = COLLISION_NAMES.indexOf(name);
    const resource = Buffer.concat([string(1, `widgets.example/R${i}`), string(2, `things${i}/{thing}`), string(5, `things${i}`)]);
    return field(4, Buffer.concat([string(1, name), field(7, field(1053, resource))]));
  })]));

// An array-index key is "0" or a canonical decimal below 2^32 - 1.
const arrayIndex = (key) => /^(0|[1-9][0-9]*)$/.test(key) && Number(key) < 2 ** 32 - 1;

function canonicalWitness() {
  const byOrder = {};
  for (const [order, names] of Object.entries(ORDERINGS)) {
    const decoded = interpretation(descriptorSet(collisionFds(names)));
    assert.equal(Object.getPrototypeOf(decoded.resources), null, `${order}: the resource map has no prototype to poison`);
    for (const name of COLLISION_NAMES) {
      assert.ok(Object.hasOwn(decoded.resources, name), `${order}: the resource ${name} is an own entry`);
    }
    assert.equal({}.polluted, undefined, `${order}: Object.prototype was never touched`);
    const expectedRaw = [...COLLISION_NAMES.filter(arrayIndex).sort((a, b) => Number(a) - Number(b)),
      ...names.filter((name) => !arrayIndex(name))];
    assert.deepEqual(Object.keys(decoded.resources), expectedRaw,
      `${order}: raw key order follows the ECMAScript array-index rule`);
    const I = MODEL.interpret(decoded);
    assert.equal(I.errors.length, 0, `${order}: the model accepts the collision descriptor: ${JSON.stringify(I.errors)}`);
    byOrder[order] = {
      entries: Object.keys(decoded.resources).sort().map((name) => [name, decoded.resources[name].type]),
      resources: I.resources.map((r) => r.type).sort(),
    };
  }
  const canonical = (w) => JSON.stringify(w);
  const base = canonical(byOrder.forward);
  assert.equal(canonical(byOrder.reverse), base, 'reversing the insertion order changes the canonical interpretation');
  assert.equal(canonical(byOrder.shuffled), base, 'shuffling the insertion order changes the canonical interpretation');
  return base;
}

// --- collision-named request members are inert in both models -------------
// JSON.parse (like a wire JSON parser) makes __proto__ an own data property;
// an object literal would set the prototype instead.
const withCollisionMembers = (json) => JSON.parse(json.slice(0, -1) +
  ',"__proto__":{"polluted":true},"constructor":2,"toString":3,"hasOwnProperty":4,"0":5,"42":6,"4294967296":7}');

function leanRequests() {
  const files = descriptorSet(fs.readFileSync(path.join(root, 'fixtures', 'widgets.fds.bin')));
  const decoded = interpretation(files);
  const I = MODEL.interpret(decoded);
  assert.equal(I.errors.length, 0, JSON.stringify(I.errors));
  const d = leanDescriptor(files, I);
  const { A, OPS } = api.simulatorFixtures();
  const rules = MODEL.rulesFromGrants([{ scope: A, selectors: api.ROLES.viewer }], I.keys);
  const profile = 'SCOPED_CLAIMS';
  const snap = { seq: 1, profile, contexts: [MODEL.projectContext(rules, I.keys, [], { profile })] };
  const domains = Object.fromEntries(Object.values(I.keys).map((k) => [k.key, k.patterns]));
  // Prefer an offer the snapshot actually decides (not a bare defer), so the
  // collision members are checked on a claim-evaluating path.
  const ops = Object.values(OPS);
  const picked = ops.find(({ method, request }) => MODEL.offer(I, [snap], domains, method, request).toLowerCase() !== 'defer') || ops[0];
  const { method, request } = picked;
  const state = c.frameState(I.apiService, snap);
  const baseline = { op: 'methodOffer', descriptor: d, method, request, now: 1, state };
  const collisions = { ...baseline, request: withCollisionMembers(JSON.stringify(request)) };
  const offer = MODEL.offer(I, [snap], domains, method, request);
  return { requests: [{ op: 'descriptor', descriptor: d }, baseline, collisions], offer };
}

function oracleRuns(label) {
  if (!fs.existsSync(oracle)) return null;
  const { requests, offer } = leanRequests();
  const once = (request) => {
    const run = spawnSync(oracle, [], { input: JSON.stringify(request) + '\n', encoding: 'utf8' });
    assert.equal(run.status, 0, `${label}: ${run.stderr}`);
    return run.stdout;
  };
  const descriptor = [once(requests[0]), once(requests[0]), once(requests[0])];
  assert.equal(new Set(descriptor).size, 1, `${label}: separate oracle processes disagree on the descriptor verdict`);
  assert.equal(JSON.parse(descriptor[0]).ok, true, `${label}: the Lean descriptor accepts the collision names`);
  const [baseline, collisions] = [once(requests[1]), once(requests[2])];
  assert.equal(once(requests[1]), baseline, `${label}: separate oracle processes disagree on the baseline offer`);
  assert.equal(once(requests[2]), collisions, `${label}: separate oracle processes disagree on the collision offer`);
  assert.equal(collisions, baseline, `${label}: collision-named request members changed the Lean verdict`);
  assert.ok(!Object.hasOwn(JSON.parse(baseline), 'error'), `${label}: baseline offer failed: ${baseline}`);
  assert.equal(JSON.parse(baseline).ok, offer.toLowerCase(), `${label}: the Lean offer ${baseline} differs from the JS offer ${offer}`);
  return descriptor[0];
}

if (process.argv[2] === '--child') {
  process.stdout.write(canonicalWitness());
} else {
  const witness = canonicalWitness();
  for (let i = 0; i < 3; i++) {
    const run = spawnSync(process.execPath, [__filename, '--child'], { encoding: 'utf8' });
    assert.equal(run.status, 0, run.stderr);
    assert.equal(run.stdout, witness, 'separate Node processes disagree on map-key handling');
  }
  const lean = oracleRuns('map-keys');
  console.log(`map-keys: 3 Node processes and ${lean === null ? 'no built oracle (JS-only check)' : '3 oracle processes agree; insertion order is canonicalized'}`);
}
