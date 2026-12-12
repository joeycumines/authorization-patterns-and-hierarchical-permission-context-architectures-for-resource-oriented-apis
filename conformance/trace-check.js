#!/usr/bin/env node
'use strict';

/*
 * Validates a stateful trace's structural invariants and replays it through the
 * compiled oracle `trace` op. Virtual time only: every receive carries `now`,
 * and no wall-clock value can enter a verdict (index.html 4.4, 3.8).
 */

const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const fs = require('node:fs');
const path = require('node:path');

const root = path.resolve(__dirname);
const oracle = path.join(root, '..', 'formal', '.lake', 'build', 'bin', 'authz-oracle');
const KINDS = ['dispatch', 'receive', 'denied', 'signIn'];
const redaction = require('./traces/redaction-gate.js');

function structural(trace) {
  const problems = [];
  if (typeof trace.service !== 'string' || !trace.service) problems.push('service must be a non-empty string');
  if (typeof trace.session !== 'string' || !trace.session) problems.push('session must be a non-empty string');
  if (!Array.isArray(trace.keys)) problems.push('keys must be an array');
  if (!Array.isArray(trace.events)) problems.push('events must be an array');
  (trace.events || []).forEach((e, i) => {
    if (!KINDS.includes(e.kind)) problems.push(`event ${i}: unknown kind ${e.kind}`);
    if (e.kind === 'receive') {
      if (e.ticket === undefined) problems.push(`event ${i}: receive needs a ticket`);
      if (e.reply === undefined) problems.push(`event ${i}: receive needs a reply`);
      if (!Number.isInteger(e.now)) problems.push(`event ${i}: receive needs a virtual now`);
    }
    if (e.kind === 'signIn' && typeof e.session !== 'string') problems.push(`event ${i}: signIn needs a session`);
  });
  for (const key of Object.keys(trace)) if (/wall|clock|dateNow/i.test(key)) problems.push(`wall-clock field ${key} is not allowed`);
  return problems;
}

const cases = [
  { file: 'root-receive.json', actions: ['reset'], results: ['unloaded'] },
  // The second reply answers a generation the client already superseded.
  { file: 'stale-generation.json', actions: ['reset', 'discard'], results: ['unloaded'] },
  // A reply carrying a retired token after a newer one must not roll back (TH-09).
  { file: 'aba-rollback.json', actions: ['reset', 'advance', 'discard'], results: ['unloaded'] },
  // A long-lived ALLOW must not come back after a short re-grant expires (3.8).
  { file: 'expiry-resurrection.json', actions: ['reset', 'advance', 'advance'], results: ['unloaded'] },
  { file: 'subject-change.json', actions: ['reset', 'discard', 'reset'], results: ['unloaded'] },
  { file: 'duplicate-delivery.json', actions: ['reset', 'merge'], results: ['unloaded'] },
  // A changed descriptor_etag does not stop evaluation: the client advances and
  // flags a descriptor refresh (§3.7, §4.2).
  { file: 'descriptor-etag.json', actions: ['reset', 'advance'], results: ['unloaded'] }
];

for (const expected of cases) {
  const trace = JSON.parse(fs.readFileSync(path.join(root, 'examples', 'traces', expected.file), 'utf8'));
  assert.deepEqual(structural(trace), [], `${expected.file}: the trace must satisfy its structural invariants`);
  assert.deepEqual(redaction.problems(trace), [], `${expected.file}: the trace must pass the redaction gate`);
  assert.notDeepEqual(structural({ ...trace, events: [{ kind: 'receive' }] }), [],
    'the invariant check must catch a receive without virtual time');
  if (!fs.existsSync(oracle)) {
    console.log(`${expected.file}: structure ok; authz-oracle not built, replay skipped.`);
    continue;
  }
  const run = spawnSync(oracle, [], { input: JSON.stringify({ op: 'trace', ...trace }) + '\n', encoding: 'utf8' });
  assert.equal(run.status, 0, run.stderr);
  const record = JSON.parse(run.stdout.trim());
  assert.ok(record.ok, `${expected.file}: ${JSON.stringify(record)}`);
  assert.deepEqual(record.ok.actions, expected.actions, `${expected.file}: action sequence`);
  assert.deepEqual(record.ok.results, expected.results, `${expected.file}: query results`);
  console.log(`${expected.file}: actions ${JSON.stringify(record.ok.actions)}, results ${JSON.stringify(record.ok.results)}`);
}

// --- Offline validation against the JS client machine (4.4) -----------------
// The same synthetic trace is folded through the JS receipt state machine. Its
// action sequence must match the oracle's, and a hand-corrupted transition must
// be rejected at exactly the step it corrupts.
const loadModel = require('../hack/load-model.js');
const { MODEL } = loadModel();
function offlineActions(trace) {
  let state = { service: trace.service, session: trace.session };
  const actions = [];
  for (const e of trace.events) {
    if (e.kind !== 'receive') { actions.push(e.kind.toLowerCase()); continue; }
    const ticket = e.ticket || {};
    const out = MODEL.acceptNextSnapshot(state, e.reply, ticket.minToken || '', {
      sentService: trace.service, sessionId: ticket.session,
      sentMaxProfile: ticket.maxProfile || 'SCOPED_CLAIMS',
      sentResetGeneration: ticket.generation, now: e.now });
    actions.push(out.accepted ? out.action.toLowerCase() : 'discard');
    state = out.state;
  }
  return actions;
}
function firstViolation(trace, expected) {
  const got = offlineActions(trace);
  const step = expected.findIndex((action, i) => got[i] !== action);
  if (step === -1 && got.length === expected.length) return null;
  return { step: step === -1 ? Math.min(got.length, expected.length) : step, got };
}
for (const expected of cases) {
  const trace = JSON.parse(fs.readFileSync(path.join(root, 'examples', 'traces', expected.file), 'utf8'));
  assert.equal(firstViolation(trace, expected.actions), null,
    `${expected.file}: the JS client machine disagrees with the recorded actions`);
  // Corrupt the first accepted transition by expiring its reply: the fold must
  // reject at that exact step, not silently accept a later one.
  const step = expected.actions.findIndex((a) => a !== 'discard');
  const corrupted = JSON.parse(JSON.stringify(trace));
  corrupted.events[step].reply.expireTime = '1970-01-01T00:00:00.001Z';
  const violation = firstViolation(corrupted, expected.actions);
  assert.ok(violation && violation.step === step,
    `${expected.file}: the corrupted trace must be rejected at step ${step}, got ${JSON.stringify(violation)}`);
  console.log(`${expected.file}: offline JS machine agrees, and the corrupted step ${step} is rejected`);
}

// The redaction gate must reject every planted leak class, so a regression to
// always-accept cannot pass silently.
const calibration = redaction.calibration();
for (const [label, trace, mustReject] of calibration) {
  assert.equal(redaction.problems(trace).length > 0, mustReject, `redaction calibration disagrees for ${label}`);
}
console.log(`redaction gate calibrated on ${calibration.length} examples`);
