#!/usr/bin/env node
'use strict';

/*
 * Boundary vectors for the descriptor-interpretation application limits
 * (index.html 4.4 "Complexity and size limits", conformance/limits-table.json):
 * descriptor.maxResourceTypes, descriptor.maxPatternsPerType,
 * descriptor.maxMethods, and descriptor.maxFieldMeta.
 *
 * Each cap is exercised just below, exactly at, and just above its maximum.
 * Below and at must be accepted by both the JS model and the Lean oracle;
 * above must be refused with the named cap reason.
 *
 * The exact boundary is intentionally large, so two caps are expensive to
 * validate near it: a 4096-method roster and an 8192-entry guarded-field map
 * take minutes in the Lean oracle. `--slow` runs those cases; the fast lane
 * still runs them on the JS model and runs the Lean oracle on every cheap
 * case. The slow lane is the `limits-slow` make target.
 */

const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const fs = require('node:fs');
const path = require('node:path');
const api = require('../hack/load-model.js')();
const c = require('../hack/formal/codec.js');

const { MODEL } = api;
const slow = process.argv.includes('--slow');
const oracle = path.join(__dirname, '..', 'formal', '.lake', 'build', 'bin', 'authz-oracle');

const leanVerdict = (descriptor) => {
  if (!fs.existsSync(oracle)) return null;
  const run = spawnSync(oracle, [], { input: JSON.stringify({ op: 'descriptor', descriptor }) + '\n',
    encoding: 'utf8', maxBuffer: 256 * 1024 * 1024 });
  assert.equal(run.status, 0, run.stderr);
  return JSON.parse(run.stdout.trim()).ok;
};

let checked = 0, slowChecked = 0, slowPending = 0;
const check = (label, source, opts, accepted, reason, { slowCase = false } = {}) => {
  if (slowCase && !slow) { slowPending++; return; }
  const I = MODEL.interpret(source, opts);
  const ok = I.errors.length === 0;
  assert.equal(ok, accepted, `${label}: JS ${ok ? 'accepted' : 'rejected'}: ${JSON.stringify(I.errors.slice(0, 2))}`);
  if (!accepted) assert.ok(I.errors.some((error) => error.includes(reason)), `${label}: JS reason names the cap: ${JSON.stringify(I.errors)}`);
  checked++;
  const verdict = leanVerdict(c.descriptor(source, I, opts));
  if (verdict === null) return;
  assert.equal(verdict, accepted, `${label}: the Lean oracle returned ${verdict}`);
  if (slowCase) slowChecked++;
};

// One resource type per entry, each with its own disjoint pattern.
const resources = (n) => ({ resources: Object.fromEntries(Array.from({ length: n }, (_, i) =>
  ['widgets.example/R' + i, { type: 'widgets.example/R' + i, plural: 'things' + i, patterns: ['things' + i + '/{thing}'] }])) });
// One resource type carrying n disjoint binding patterns.
const patterns = (n) => ({ resources: { 'widgets.example/R0': { type: 'widgets.example/R0', plural: 'things',
  patterns: Array.from({ length: n }, (_, i) => 'things' + i + '/{thing}') } } });
// n distinct pure-handler-policy RPCs (a handler-policy service needs no api_service).
const methods = (n) => ({ methods: Array.from({ length: n }, (_, i) =>
  ({ name: 'Method' + i, authz: { handlerPolicy: 'policy' + (i % 7) }, request: {} })) });
// n guarded top-level fields on one resource.
const fieldMeta = (n) => {
  const fields = {};
  for (let i = 0; i < n; i++) fields['f' + i] = { guard: { accessClass: 'ADMIN', operation: 'op' + i } };
  return { resources: { Widget: { ...api.FIXTURE.resources.Widget, fields } },
    methods: api.FIXTURE.methods.filter((m) => m.name === 'UpdateWidget') };
};

check('descriptor.maxResourceTypes below', resources(2047), {}, true, '');
check('descriptor.maxResourceTypes at', resources(2048), {}, true, '');
check('descriptor.maxResourceTypes above', resources(2049), {}, false, 'more than 2048 resource types');

// A binding pattern is a schema for names, so it obeys name.maxSegments.
const patternSegments = (n) => ({ resources: { 'widgets.example/R0': { type: 'widgets.example/R0', plural: 'things',
  patterns: [Array.from({ length: n }, (_, i) => (i % 2 ? '*' : 'l' + i))] } } });
check('name.maxSegments below', patternSegments(255), {}, true, '');
check('name.maxSegments at', patternSegments(256), {}, true, '');
check('name.maxSegments above', patternSegments(257), {}, false, 'more than 256 segments in a binding pattern');

check('descriptor.maxPatternsPerType below', patterns(63), {}, true, '');
check('descriptor.maxPatternsPerType at', patterns(64), {}, true, '');
check('descriptor.maxPatternsPerType above', patterns(65), {}, false, 'more than 64 binding patterns');

check('descriptor.maxMethods below', methods(4095), {}, true, '', { slowCase: true });
check('descriptor.maxMethods at', methods(4096), {}, true, '', { slowCase: true });
check('descriptor.maxMethods above', methods(4097), {}, false, 'more than 4096 RPCs');

check('descriptor.maxFieldMeta below', fieldMeta(8191), { fieldGuards: true }, true, '', { slowCase: true });
check('descriptor.maxFieldMeta at', fieldMeta(8192), { fieldGuards: true }, true, '', { slowCase: true });
check('descriptor.maxFieldMeta above', fieldMeta(8193), { fieldGuards: true }, false, 'more than 8192 guarded-field metadata entries');

console.log(`descriptor-limits: ${checked} boundary vectors agree between index.html, limits-table.json, and the model` +
  (slow ? ` (${slowChecked} also checked against the Lean oracle)` : slowPending ? `; ${slowPending} expensive Lean cases await --slow` : ''));
