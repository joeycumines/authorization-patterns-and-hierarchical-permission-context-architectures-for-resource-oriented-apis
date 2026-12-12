#!/usr/bin/env node
'use strict';

/*
 * Verifies the corpus manifest before running anything, then replays every
 * case against the compiled oracle and checks its expectation:
 *   {ok: value}   the record's ok arm equals value
 *   {error: true} the record's error arm is present (message not pinned)
 */

const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const { spawnSync } = require('node:child_process');
const fs = require('node:fs');
const path = require('node:path');

const root = path.resolve(__dirname);
const corpus = path.join(root, 'corpus');
const oracle = path.join(root, '..', 'formal', '.lake', 'build', 'bin', 'authz-oracle');
const index = JSON.parse(fs.readFileSync(path.join(corpus, 'index.json'), 'utf8'));

// Anti-poisoning: verify the manifest before executing any case.
for (const [name, digest] of Object.entries(index.manifest.files)) {
  const bytes = fs.readFileSync(path.join(corpus, name));
  assert.equal(crypto.createHash('sha256').update(bytes).digest('hex'), digest, `corpus manifest mismatch for ${name}`);
}

const byShard = index.shards.map((s) => ({ shard: s, cases: fs.readFileSync(path.join(corpus, s.path), 'utf8')
  .split('\n').filter(Boolean).map((line) => JSON.parse(line)) }));
const cases = byShard.filter((entry) => entry.shard.oracleReplay !== false).flatMap((entry) => entry.cases);
const adapterOnly = byShard.filter((entry) => entry.shard.oracleReplay === false).flatMap((entry) => entry.cases);

if (!fs.existsSync(oracle)) {
  console.log('authz-oracle is not built; manifest verified, replay skipped.');
  process.exit(0);
}

const line = (input) => (Object.hasOwn(input, 'raw') ? input.raw : JSON.stringify(input));
// A shard the oracle cannot replay is not skipped silently: the oracle must
// reject each of its inputs as an unknown operation. If it ever learns the
// operation, this fails and the shard has to be replayed for real.
if (adapterOnly.length) {
  const runExtra = spawnSync(oracle, [], { input: adapterOnly.map((c) => line(c.inputs)).join('\n') + '\n', encoding: 'utf8' });
  assert.equal(runExtra.status, 0, runExtra.stderr);
  const extra = runExtra.stdout.trim().split('\n').map((l) => JSON.parse(l));
  adapterOnly.forEach((c, i) => assert.ok(extra[i] && typeof extra[i].error === 'string' &&
    extra[i].error.includes('unknown oracle operation'),
    `${c.id}: an adapter-only case must be an unknown oracle operation, got ${JSON.stringify(extra[i])}`));
  console.log(`adapter-only shard: ${adapterOnly.length} case(s), each rejected by the oracle as an unknown operation.`);
}
const plan = [];
const inputs = [];
for (const c of cases) {
  if (c.acceptance === 'relational') {
    plan.push({ c, relational: true, at: inputs.length });
    inputs.push(line(c.inputs.left), line(c.inputs.right));
  } else {
    plan.push({ c, at: inputs.length });
    inputs.push(line(c.inputs));
  }
}
const run = spawnSync(oracle, [], { input: inputs.join('\n') + '\n', encoding: 'utf8' });
assert.equal(run.status, 0, run.stderr);
const records = run.stdout.trim().split('\n').map((line) => JSON.parse(line));
assert.equal(records.length, inputs.length, 'one oracle record per corpus request');

for (const { c, relational, at } of plan) {
  const record = records[at], expected = c.expectations;
  if (relational) {
    const left = JSON.stringify(records[at]), right = JSON.stringify(records[at + 1]);
    if (expected.equal) assert.equal(left, right, `${c.id}: twin responses must be identical`);
    if (expected.different) assert.notEqual(left, right, `${c.id}: responses must differ`);
    continue;
  }
  if (Object.hasOwn(expected, 'refused')) {
    // The two boundaries spell a refusal differently: an error record or ok:false.
    assert.ok(Object.hasOwn(record, 'error') || record.ok === false,
      `${c.id}: expected a refusal, got ${JSON.stringify(record)}`);
  } else if (Object.hasOwn(expected, 'error')) {
    assert.ok(Object.hasOwn(record, 'error'), `${c.id}: expected an isolated error, got ${JSON.stringify(record)}`);
  } else {
    assert.equal(JSON.stringify(record.ok), JSON.stringify(expected.ok), `${c.id}: ok mismatch`);
  }
}
console.log(`corpus replay passed: ${cases.length} case(s) over ${index.shards.length} shard(s), manifest verified.`);
