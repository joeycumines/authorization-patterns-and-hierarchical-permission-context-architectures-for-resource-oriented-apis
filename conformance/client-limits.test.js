#!/usr/bin/env node
'use strict';

/*
 * Boundary vectors for the client-retention application limits
 * (index.html 4.4, conformance/limits-table.json):
 * client.maxRetainedSnapshots and client.maxHistoryFrames.
 *
 * A Multi-Snapshot Client keeps the newest frames only. This test drives the
 * shared `trace` oracle op with replies that fill the retained history, then
 * asks a query whose only proof sits in the oldest frame:
 *
 * - at the cap the oldest proof survives and the query answers ALLOW;
 * - one frame/token beyond it the oldest frame is dropped and the query is
 *   UNLOADED, in both the JS model and the Lean oracle.
 */

const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const fs = require('node:fs');
const path = require('node:path');
const api = require('../hack/load-model.js')();
const c = require('../hack/formal/codec.js');

const { MODEL: m } = api;
const oracle = path.join(__dirname, '..', 'formal', '.lake', 'build', 'bin', 'authz-oracle');
const service = 'teams.example';
const key = 'teams.get';
const patterns = [['companies', '*', 'teams', '*']];
const domains = { [key]: patterns };
const anchor = ['companies', 'A', 'teams', 'T0'];

const reply = (token, proving) => ({ service, subjectContextId: 'alice', snapshotToken: token,
  descriptorEtag: 'etag', expireTime: 9000, profile: 'SCOPED_CLAIMS',
  contexts: proving ? [{ anchor, claims: [{ keySet: 1, kind: 'ALLOW', path: anchor }] }] : [],
  keySets: proving ? [{ id: 1, keys: [key] }] : [] });

/* Events: the first reply proves the key, later ones carry nothing. A token
   change advances; a repeated token merges. */
const events = (n, distinctTokens) => Array.from({ length: n }, (_, i) => ({
  ticket: { session: 's1', generation: 0,
    minToken: i ? (distinctTokens ? 't' + (i - 1) : 't0') : null,
    service, maxProfile: 'scopedClaims' },
  reply: reply(distinctTokens ? 't' + i : 't0', i === 0),
  now: 1
}));
const queries = [{ key, q: anchor, now: 1 }];

const jsTrace = (evs) => {
  let state = null;
  const actions = [];
  for (const e of evs) {
    const sent = m.snapshotRequestTag(state, 's1', { service, maxProfile: 'SCOPED_CLAIMS' });
    const got = m.acceptNextSnapshot(state, e.reply, e.ticket.minToken ?? '', { ...sent, now: e.now, domains });
    actions.push(got.accepted ? got.action.toLowerCase() : 'discard');
    state = got.state;
  }
  const results = queries.map(({ q, now }) => c.lower(m.evaluate(state.snapshots, domains, key, q, { now }).result));
  return { actions, results, scopes: [], listings: [] };
};

const firstDifference = (a, b) => {
  for (let i = 0; i < Math.max(a.length, b.length); i++) if (JSON.stringify(a[i]) !== JSON.stringify(b[i])) return `index ${i}: ${JSON.stringify(a[i])} vs ${JSON.stringify(b[i])}`;
  return 'none';
};

const check = (label, evs, expected) => {
  const js = jsTrace(evs);
  assert.deepEqual(js.results, [expected], `${label}: JS query is ${js.results} (diff ${firstDifference(js.results, [expected])})`);
  if (!fs.existsSync(oracle)) return;
  const request = { op: 'trace', service, session: 's1', keys: [[key, c.domain(patterns)]],
    resources: c.domain(patterns), queries, events: evs };
  const run = spawnSync(oracle, [], { input: JSON.stringify(request) + '\n', encoding: 'utf8', maxBuffer: 256 * 1024 * 1024 });
  assert.equal(run.status, 0, run.stderr);
  const out = JSON.parse(run.stdout.trim());
  assert.ok(!Object.hasOwn(out, 'error'), `${label}: ${out.error}`);
  assert.deepEqual(out.ok.results, [expected], `${label}: Lean query is ${out.ok.results}`);
  assert.equal(out.ok.actions.length, evs.length, `${label}: one action per event`);
  assert.deepEqual(out.ok.actions, js.actions, `${label}: actions differ at ${firstDifference(out.ok.actions, js.actions)}`);
};

// Frames: 4096 replies under one token retain the proving frame; 4097 drops it.
check('maxHistoryFrames at', events(4096, false), 'allow');
check('maxHistoryFrames above', events(4097, false), 'unloaded');
// Snapshots: 256 distinct tokens retain the oldest; 257 drop it.
check('maxRetainedSnapshots at', events(256, true), 'allow');
check('maxRetainedSnapshots above', events(257, true), 'unloaded');

console.log('client-limits: retention boundary vectors agree between index.html and the Lean oracle');
