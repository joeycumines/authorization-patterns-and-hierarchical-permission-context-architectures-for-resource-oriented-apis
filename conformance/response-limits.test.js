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

const leanTrace = (reply, queries = []) => {
  if (!fs.existsSync(oracle)) return null;
  const request = { op: 'trace', service, session: 's1', keys: [[key, c.domain(patterns)]], resources: c.domain(patterns),
    queries,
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
    // Fill key sets to their own cap so the expanded claim count is exactly n.
    const sets = [], claims = [];
    let left = n;
    for (let id = 1; left > 0; id++) {
      const take = Math.min(left, 4096);
      sets.push({ id, keys: keysOf(take, String.fromCharCode(96 + id)) });
      claims.push(claimOf(id, 0));
      left -= take;
    }
    return replyOf({ contexts: [contextOf(0, claims)], keySets: sets });
  } },
};

for (const [name, { cap, make }] of Object.entries(SIZES)) {
  check(`${name} just below`, make(cap - 1), true);
  check(`${name} exactly at`, make(cap), true);
  check(`${name} just above`, make(cap + 1), false);
}

// --- name.maxBytes at the wire ingress -------------------------------------
// A wildcard pattern matches a very long segment, so the anchor is a valid
// resource name: only the name byte cap can discard it. A proving claim plus a
// query makes an accepted context observable as an allow and a discarded one as
// unloaded.
const fixedBytes = 'companies/A/teams/'.length;
const longAnchor = (bytes) => ['companies', 'A', 'teams', 'x'.repeat(bytes - fixedBytes)];
const nameReply = (bytes) => replyOf({
  contexts: [{ anchor: longAnchor(bytes), claims: [{ keySet: 1, kind: 'ALLOW', path: longAnchor(bytes) }] }],
  keySets: [{ id: 1, keys: [key] }] });
for (const [bytes, accepted] of [[65535, true], [65536, true], [65537, false]]) {
  const nameQueries = [{ key, q: longAnchor(bytes), now: 1 }];
  const sent = m.snapshotRequestTag(null, 's1', { service, maxProfile: 'SCOPED_CLAIMS' });
  const received = m.acceptNextSnapshot(null, nameReply(bytes), '', { ...sent, now: 1, domains });
  assert.equal(received.accepted, true, `name bytes ${bytes}: the envelope still accepts`);
  const kept = received.state.snapshots[0].contexts.length;
  assert.equal(kept, accepted ? 1 : 0, `name bytes ${bytes}: the context is ${accepted ? 'kept' : 'discarded'}`);
  const results = nameQueries.map(({ q, now }) => c.lower(m.evaluate(received.state.snapshots, domains, key, q, { now }).result));
  assert.deepEqual(results, [accepted ? 'allow' : 'unloaded'], `name bytes ${bytes}: the query observes the context`);
  const lean = leanTrace(nameReply(bytes), nameQueries);
  if (lean !== null) {
    assert.deepEqual(lean, { actions: ['reset'], results, scopes: [], listings: [] }, `name bytes ${bytes}: Lean trace`);
    checked++;
  }
}

console.log(`response-limits: ${checked} boundary vectors agree between index.html and the Lean oracle`);
