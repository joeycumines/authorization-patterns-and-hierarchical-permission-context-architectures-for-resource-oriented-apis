#!/usr/bin/env node
'use strict';

/*
 * Boundary vectors for the grouped-response application limits
 * (index.html 4.4, conformance/limits-table.json):
 * response.maxContexts, response.maxKeySets, keySet.maxKeys, and
 * context.maxClaims.
 *
 * A Multi-Snapshot Client reply is decoded by the same `receive?` surface in
 * both models, exposed by the `trace` oracle op. Each cap is exercised just
 * below, exactly at, and just above its maximum: below and at are accepted as
 * a snapshot, above is discarded. The JS MODEL's decision and the Lean
 * oracle's whole trace output must agree.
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
const anchor = (i) => ['companies', 'A', 'teams', 'T' + i];

const replyOf = ({ contexts, keySets }) => ({ service, subjectContextId: 'alice', snapshotToken: 'tok',
  descriptorEtag: 'etag', expireTime: 9000, profile: 'SCOPED_CLAIMS', contexts, keySets });
const contextOf = (i, claims = []) => ({ anchor: anchor(i), claims });
const claimOf = (keySet, i) => ({ keySet, kind: 'ALLOW', path: anchor(Math.max(i, 0)) });
const keysOf = (n, prefix) => Array.from({ length: n }, (_, i) => prefix + String(i).padStart(5, '0'));

const leanTrace = (reply) => {
  if (!fs.existsSync(oracle)) return null;
  const request = { op: 'trace', service, session: 's1', keys: [[key, c.domain(patterns)]], resources: c.domain(patterns),
    queries: [],
    events: [{ ticket: { session: 's1', generation: 0, minToken: null, service, maxProfile: 'scopedClaims' },
      reply, now: 1 }] };
  const run = spawnSync(oracle, [], { input: JSON.stringify(request) + '\n', encoding: 'utf8', maxBuffer: 256 * 1024 * 1024 });
  assert.equal(run.status, 0, run.stderr);
  const out = JSON.parse(run.stdout.trim());
  assert.ok(!Object.hasOwn(out, 'error'), out.error);
  return out.ok;
};

let checked = 0;
const check = (label, reply, accepted) => {
  const sent = m.snapshotRequestTag(null, 's1', { service, maxProfile: 'SCOPED_CLAIMS' });
  const received = m.acceptNextSnapshot(null, reply, '', { ...sent, now: 1, domains });
  assert.equal(received.accepted, accepted, `${label}: JS ${received.accepted ? 'accepted' : `refused (${received.reason})`}`);
  assert.equal(received.action ?? 'DISCARD', accepted ? 'RESET' : 'DISCARD', `${label}: JS action`);
  const lean = leanTrace(reply);
  if (lean === null) return;
  assert.deepEqual(lean, { actions: [accepted ? 'reset' : 'discard'], results: [], scopes: [], listings: [] },
    `${label}: Lean trace`);
  checked++;
};

// Every context carries a distinct anchor; every key set holds sorted unique keys.
const contexts = (n, claimsOf = () => []) => Array.from({ length: n }, (_, i) => contextOf(i, claimsOf(i)));
const keySets = (n) => Array.from({ length: n }, (_, i) => ({ id: i + 1, keys: ['k' + i] }));

const SIZES = {
  contexts: { cap: 4096, make: (n) => replyOf({ contexts: contexts(n), keySets: [] }) },
  keySets: { cap: 4096, make: (n) => replyOf({ contexts: [contextOf(0, [claimOf(1, 0)])], keySets: keySets(n) }) },
  keys: { cap: 4096, make: (n) => replyOf({ contexts: [contextOf(0, [claimOf(1, 0)])],
    keySets: [{ id: 1, keys: keysOf(n, 'k') }] }) },
  claims: { cap: 8192, make: (n) => {
    const half = 4096, sets = [{ id: 1, keys: keysOf(half, 'a') }, { id: 2, keys: keysOf(half, 'b') }];
    const claims = [claimOf(1, 0), claimOf(2, 0)];
    if (n > 2 * half) sets.push({ id: 3, keys: keysOf(n - 2 * half, 'c') }), claims.push(claimOf(3, 0));
    return replyOf({ contexts: [contextOf(0, claims)], keySets: sets });
  } },
};

for (const [name, { cap, make }] of Object.entries(SIZES)) {
  check(`${name} just below`, make(cap - 1), true);
  check(`${name} exactly at`, make(cap), true);
  check(`${name} just above`, make(cap + 1), false);
}

console.log(`response-limits: ${checked} boundary vectors agree between index.html and the Lean oracle`);
