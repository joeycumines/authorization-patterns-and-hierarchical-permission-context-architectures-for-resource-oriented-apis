#!/usr/bin/env node
'use strict';

/*
 * Freezes the oracle line-JSON protocol v1 against the artifact:
 *  - the op registry in conformance/oracle-v1.schema.json equals the ops the
 *    compiled Oracle.handle dispatches (extracted from Oracle.lean, plus the
 *    effectiveMask op that shares the bindings arm);
 *  - the live oracle answers exactly one record per request line, every record
 *    is an ok-or-error envelope, and a malformed or unknown record does not
 *    lose a later valid record (per-record error isolation).
 */

const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const fs = require('node:fs');
const path = require('node:path');

const root = path.resolve(__dirname);
const oracle = path.join(root, '..', 'formal', '.lake', 'build', 'bin', 'authz-oracle');
const registry = JSON.parse(fs.readFileSync(path.join(root, 'oracle-v1.schema.json'), 'utf8'));

assert.equal(registry.version, 'v1');
assert.equal(JSON.stringify(registry.verdicts),
  JSON.stringify(['pass', 'fail', 'skip', 'not-applicable', 'inconclusive', 'error']));
assert.equal(registry.verdictSemantics.inconclusive.includes('never a pass'), true);
assert.equal(registry.limits.onExceed, 'inconclusive');
assert.ok(registry.delegation.never.includes('descriptor-interpretation'),
  'descriptor interpretation is never delegable');
assert.equal(registry.delegation.evaluatorOnly.includes('descriptor-interpretation'), false);
assert.ok(registry.delegation.phases.includes('descriptor-interpretation'));
const source = fs.readFileSync(path.join(root, '..', 'formal', 'Authz', 'Oracle.lean'), 'utf8');
const arms = [...source.matchAll(/^ {2}\| "([a-zA-Z]+)"/gm)].map((m) => m[1]);
assert.ok(arms.length > 0, 'no dispatch arms found in Oracle.lean');
const dispatched = [...new Set([...arms, 'effectiveMask'])].sort();
assert.equal(JSON.stringify([...registry.ops].sort()), JSON.stringify(dispatched),
  'the op registry must equal the ops Oracle.handle dispatches (effectiveMask shares the bindings arm)');
console.log(`oracle-v1 registry matches ${dispatched.length} dispatched ops`);

if (!fs.existsSync(oracle)) {
  console.log('authz-oracle is not built; skipping the live protocol check.');
  process.exit(0);
}

const requests = [
  JSON.stringify({ op: 'segment', value: 'abc' }),
  'this is not json',
  JSON.stringify({ op: 'noSuchOperation' }),
  JSON.stringify({ op: 'read', exists: true, target: 'allow', parentList: false }),
  JSON.stringify({ op: 'create', authorized: false, taken: false, getExisting: false, listParent: false })
];
const run = spawnSync(oracle, [], { input: requests.join('\n') + '\n', encoding: 'utf8' });
assert.equal(run.status, 0, run.stderr);
const lines = run.stdout.trim().split('\n');
assert.equal(lines.length, requests.length, 'exactly one response record per request line');
const records = lines.map((line) => JSON.parse(line));
for (const record of records) {
  const armsPresent = ['ok', 'error'].filter((arm) => Object.hasOwn(record, arm));
  assert.equal(armsPresent.length, 1, `every record is exactly one envelope arm: ${JSON.stringify(record)}`);
}
assert.equal(records[0].ok, true, 'segment abc is a valid segment');
assert.equal(typeof records[1].error, 'string', 'a malformed line yields an isolated error');
assert.equal(typeof records[2].error, 'string', 'an unknown op yields an isolated error');
assert.equal(records[3].ok, 'OK', 'a later valid record is still answered after failures');
assert.equal(records[4].ok, 'PERMISSION_DENIED', 'create without authorization is denied');
console.log('oracle-v1 live check passed: one record per line, ok-or-error envelopes, per-record error isolation.');
