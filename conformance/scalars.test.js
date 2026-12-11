#!/usr/bin/env node
'use strict';

/*
 * Cross-model vectors for the string and FieldMask boundaries (index.html 3.4,
 * 4.2, 4.5; AIP-161). The JS reference model and the Lean oracle are given the
 * same raw inputs, and every answer must agree. Requires the built oracle at
 * formal/.lake/build/bin/authz-oracle.
 */

const assert = require('node:assert/strict');
const { spawnSync } = require('node:child_process');
const fs = require('node:fs');
const path = require('node:path');
const loadModel = require('../hack/load-model.js');
const codec = require('../hack/formal/codec.js');

const root = path.resolve(__dirname);
const oracle = path.join(root, '..', 'formal', '.lake', 'build', 'bin', 'authz-oracle');
if (!fs.existsSync(oracle)) {
  console.log('authz-oracle is not built; skipping the cross-model scalar vectors.');
  process.exit(0);
}
const { MODEL } = loadModel();

function ask(payload) {
  const run = spawnSync(oracle, [], { input: JSON.stringify(payload) + '\n', encoding: 'utf8' });
  assert.equal(run.status, 0, run.stderr);
  return JSON.parse(run.stdout.trim());
}

// --- segment grammar: JS segmentOk vs Lean segmentOk ------------------------
const vectors = require('./vectors.js');
const { segments } = vectors;
for (const [value, expected] of segments) {
  assert.equal(MODEL.segmentOk(value), ask({ op: 'segment', value }).ok,
    `segmentOk disagrees between models for ${JSON.stringify(value)}`);
  assert.equal(MODEL.segmentOk(value), expected,
    `the model disagrees with the specification for ${JSON.stringify(value)}`);
}
console.log(`segment grammar agrees on ${segments.length} raw vectors`);
// A string that is not valid Unicode text is on no rejection list either, so both
// models accept it as written. Kept out of the corpus shard (which stays valid
// Unicode); the specification records the same rule (§3.4).
for (const value of ['\uD800', 'a\uDC00b']) {
  assert.equal(MODEL.segmentOk(value), ask({ op: 'segment', value }).ok,
    `segmentOk disagrees for an unpaired surrogate ${JSON.stringify(value)}`);
  assert.equal(MODEL.segmentOk(value), true, `the blacklist rule rejects ${JSON.stringify(value)}`);
}
console.log('unpaired-surrogate segments agree (the rejection list is complete)');
// AIP-127 transcoding: path segments are validated after the final percent-decoding
// step, so an encoded separator or dot segment can never become a different name.
for (const encoded of ['A%2Fteams', 'A%5Cteams', '%2E%2E', '%2E', '%252F']) {
  const decoded = decodeURIComponent(encoded);
  assert.equal(MODEL.segmentOk(decoded), false, `a decoded segment ${JSON.stringify(decoded)} must be rejected`);
}
assert.equal(MODEL.segmentOk(decodeURIComponent('A%2Eteams')), true,
  'an encoded dot inside one segment stays one accepted segment');
console.log('AIP-127 transcoding vectors agree (decode once, then apply the segment rule)');

// --- ProtoJSON receipt traps (§4.1, §4.4) -----------------------------------
// One raw ProtoJSON reply is given to the JS decoder and to the Lean receipt
// (trace op). Agreement is on the observable outcome: the reply is accepted
// (action reset) or refused/emptied of its offending context. Expected verdicts
// come from the written wire-compatibility rules, not from either model.
const PJ_DOMAIN = [['widgets', '*']];

const pjReceipt = (reply) => {
  const decoded = MODEL.decodeProtoJsonResponse(reply, { 'widgets.get': PJ_DOMAIN });
  // The ProtoJSON decoder runs first; the receipt then judges its normalized envelope.
  const accepted = !decoded.error && MODEL.acceptSnapshot(decoded,
    { expectedService: 'widgets.example', maxProfile: 'SCOPED_CLAIMS', now: 0 });
  const lean = ask({ op: 'trace', service: 'widgets.example', session: 's',
    keys: [['widgets.get', codec.domain(PJ_DOMAIN)]],
    events: [{ kind: 'receive', ticket: { session: 's', generation: 0, maxProfile: 'PROFILE_SCOPED_CLAIMS' },
      reply, now: 0, protoJson: true }], queries: [] });
  return { js: { error: !!decoded.error, accepted }, lean: lean.ok ? lean.ok.actions[0] : 'error:' + lean.error };
};

for (const [label, reply, accepted, error] of vectors.protoJsonTraps) {
  const got = pjReceipt(reply);
  assert.equal(got.lean, accepted ? 'reset' : 'discard', `the Lean receipt disagrees on ${label}: ${JSON.stringify(got.lean)}`);
  assert.equal(got.js.accepted, accepted, `the JS receipt disagrees on ${label}`);
  assert.equal(got.js.error, error, `the JS decoder error flag disagrees on ${label}`);
}
console.log(`ProtoJSON receipt traps agree on ${vectors.protoJsonTraps.length} raw replies`);

// --- FieldMask handling: JS effectiveMask vs Lean effectiveMask ------------
const fields = [
  { path: 'owner' },
  { path: 'plan.personal', oneof: 'kind' },
  { path: 'plan.business', oneof: 'kind' },
  { path: 'create_time', outputOnly: true },
  { path: 'items', repeatedOrMap: true },
  { path: 'items.*.owner' },
  { path: 'note', message: true, proto3Optional: true }
];
const requests = [
  { mask: ['owner'], populated: ['owner'] },
  { mask: ['plan.personal'] },
  { populated: ['plan.business'] },
  {},
  { mask: ['*'] },
  { mask: [] },
  { mask: ['items.`a.b`.owner'] },
  { mask: ['items.foo.owner'], populated: ['items.foo.owner'], allow_missing: true },
  { mask: ['create_time'] },
  { mask: ['items'] },
  { populated: ['items.foo.owner'] },
  { mask: ['plan.personal', 'plan.business'] },
  { mask: ['owner'], populated: ['plan.business'], allow_missing: true },
  // Presence: an empty proto3-optional submessage is not a populated leaf, while a
  // selected real oneof message counts even when empty.
  { populated: ['note'] },
  { populated: ['plan.personal'] },
  // Malformed paths fail closed to every writable field.
  { mask: ['owner..x'] },
  { mask: ['owner.`unclosed'] },
  { populated: ['.owner'] }
];
// The JS model keys fields by path; the Lean oracle takes the typed list.
const fieldMap = Object.fromEntries(fields.map((f) => [f.path, f]));
for (const request of requests) {
  // The model runs in a vm realm, so compare by value, not by prototype.
  assert.equal(JSON.stringify(MODEL.effectiveMask(request, fieldMap)),
    JSON.stringify(ask({ op: 'effectiveMask', fields, request }).ok),
    `effectiveMask disagrees for ${JSON.stringify(request)}`);
}
console.log(`effectiveMask agrees on ${requests.length} mask vectors`);
// --- context validation traps: JS validateContext vs Lean contextValid ------
const keys = [['widgets.get', codec.domain([['widgets', '*']])]];
const wireResources = codec.domain([['widgets', '*']]);
const domains = { 'widgets.get': [['widgets', '*']] };
// The JS validator takes the model-internal kind spelling; the oracle takes the
// enum encoding. One semantic case, two boundary spellings.
const claim = (extra = {}) => ({ key: 'widgets.get', kind: 'ALLOW', path: [], holes: [], ...extra });
const wire = (context) => ({ ...context, claims: (context.claims || []).map((c) => ({ ...c, kind: String(c.kind).toLowerCase() })) });
// The wire contract always carries requested_anchors; the normalized Lean
// record defaults an absent field to `some []`, which the JS validator does not
// check for, so absent-field vectors are excluded here and the difference is
// recorded in the blueprint. Scope-arm agreement is excluded here: the JS
// validator checks it inside validateContext while Lean checks it in the wire
// group decoder (group/checkedGroupValues), so it belongs to receipt vectors.
const contexts = [
  { anchor: ['widgets', 'w1'], requestedAnchors: [['widgets', 'w1']], claims: [] },
  { anchor: ['widgets'], requestedAnchors: [['widgets']], claims: [] },
  { anchor: [], requestedAnchors: [[]], claims: [claim()] },
  { anchor: [], requestedAnchors: [[]], claims: [claim({ holes: [['x']] })] },
  { anchor: [], requestedAnchors: [null], claims: [] },
  { anchor: [], requestedAnchors: [[]], claims: [claim({ kind: 'FUTURE' })] },
  { anchor: [], requestedAnchors: [[]], claims: [claim({ kind: 'DENY', holes: [] }), claim()] },
  { anchor: ['widgets', 'w1'], requestedAnchors: [['widgets', 'w1']], claims: [claim({ path: ['widgets', 'w1'] })] }
];
for (const context of contexts) {
  const js = MODEL.validateContext(context, domains) === null;
  const answer = ask({ op: 'contextValid', keys, resources: wireResources, profile: 'scopedClaims', context: wire(context) });
  // A boundary decode error is a refusal, like an invalid context.
  assert.equal(js, answer.error === undefined ? answer.ok : false,
    `contextValid disagrees for ${JSON.stringify(context)}: ${JSON.stringify(answer)}`);
}
console.log(`context validation agrees on ${contexts.length} trap vectors`);

// --- entry-point fencing: normalized-record boundary differences -------------
// index.html 4.1: the public wire always carries requested_anchors on every
// context. The difference previously recorded here for an absent field did not
// reproduce: the Lean normalized record defaults it to `some []`, and `any` over
// an empty list is vacuously true, so both validators accept the absent field.
// The question stays fenced to normalized entry points because the wire always
// carries the field.
const fenceModel = MODEL.interpret({ resources: { Widget: { type: 'widgets.example/Widget', plural: 'widgets', patterns: ['widgets/{widget}'] } },
  methods: [{ name: 'GetWidget', authz: { standard: {} }, request: { name: { type: 'Widget' } } }] });
const fenceReply = MODEL.queryPermissionContexts([], fenceModel,
  { service: 'widgets.example', anchors: [{ resource: 'widgets/w1' }], maxProfile: 'PROFILE_SCOPED_CLAIMS' },
  { descriptorEtag: 'd', subjectContextId: 'u', snapshotToken: 't', expireTime: 1000000 });
assert.ok(fenceReply.contexts.length > 0 && fenceReply.contexts.every((c) => Array.isArray(c.requestedAnchors)),
  'every context the model produces records requested_anchors');
const absentField = { anchor: ['widgets', 'w1'], claims: [] };
assert.equal(MODEL.validateContext(absentField, domains), null, 'the JS validator skips an absent requested_anchors');
const leanAbsent = ask({ op: 'contextValid', keys, resources: wireResources, profile: 'scopedClaims', context: absentField });
assert.equal(leanAbsent.error === undefined ? leanAbsent.ok : false, true,
  'the Lean normalized record also accepts an absent requested_anchors');
console.log('entry-point fencing: requested_anchors agreement pinned, and the wire always carries it');

// --- Supplementary-plane ordering (§4.4): names sort by UTF-16 code units -----
// U+10000 encodes as the surrogate pair D800 DC00, so it precedes U+E000 even though
// its code point is larger. Both models must implement the specification's UTF-16 rule,
// which is also JavaScript's default string order.
{
  const { high: HI, low: LO, expected } = vectors.supplementaryPlane;
  assert.deepEqual([LO, HI].sort(), [HI, LO], 'the platform sort disagrees with the pinned UTF-16 order');
  const rule = (path, effect) => ({ path, keys: ['widgets.get'], effect, pred: null, hidden: false, mayError: false, final: true });
  const rules = [rule([], 'permit'), rule(['companies', HI, 'widgets', 'w'], 'forbid'),
    rule(['companies', LO, 'widgets', 'w'], 'forbid')];
  const I = MODEL.interpret({ resources: {
    Company: { type: 'widgets.example/Company', plural: 'companies', patterns: ['companies/{company}'] },
    Widget: { type: 'widgets.example/Widget', plural: 'widgets', patterns: ['companies/{company}/widgets/{widget}'] } },
    methods: [{ name: 'GetWidget', authz: { standard: {} }, request: { name: { type: 'Widget' } } }] });
  const snapshot = { descriptorEtag: 'd', subjectContextId: 'alice', snapshotToken: 't', expireTime: 1000000 };
  const js = MODEL.queryPermissionContexts(rules, I,
    { service: 'widgets.example', anchors: [{ service_root: {} }], maxProfile: 'PROFILE_SCOPED_CLAIMS' }, snapshot);
  const jsHoles = js.contexts[0].claims[0].holes.map((h) => h.resource);
  const lean = ask({ op: 'query', keys: [['widgets.get', codec.domain([['companies', '*', 'widgets', '*']])]],
    resources: codec.domain([['companies', '*'], ['companies', '*', 'widgets', '*']]), profile: 'scopedClaims',
    stamp: { service: 'widgets.example', subject: 'alice', etag: 'd', snapshotToken: 't', expireTime: 1000000 },
    rules, asked: [[]] });
  const leanHoles = lean.ok.contexts[0].claims[0].holes.map((h) => h.resource.path.join('/'));
  assert.equal(JSON.stringify(jsHoles), JSON.stringify(expected), 'the JS model does not sort holes by UTF-16 code units');
  assert.equal(JSON.stringify(leanHoles), JSON.stringify(expected), 'the Lean model does not sort holes by UTF-16 code units');
}
console.log('supplementary-plane hole ordering agrees (UTF-16, not code-point, order)');

// --- Timestamp boundaries: sub-millisecond truncation (§3.8, AIP-214/AIP-148) ---
// Both models keep millisecond resolution: a fraction with 4-9 digits truncates to its
// first three. The oracle's receipt runs through the trace op, so acceptance at now = ms-1
// and rejection at now = ms pins the exact parsed value, not just "some future time".
const stampReply = (expireTime) => ({ service: 'widgets.example', descriptorEtag: '"d"', subjectContextId: 'u',
  snapshotToken: 'tok', expireTime, profile: 'GRANT_SHAPED', contexts: [] });
const traceDelivery = (expireTime, now) => ({
  op: 'trace', service: 'widgets.example', session: 's', keys: [['widgets.get', codec.domain([['widgets', '*']])]],
  events: [{ kind: 'receive', ticket: { session: 's', generation: 0 }, reply: stampReply(expireTime), now }],
  queries: []
});
const oracleAction = (expireTime, now) => {
  const record = ask(traceDelivery(expireTime, now));
  if (!record.ok) throw new Error(`trace failed for ${expireTime} at ${now}: ${JSON.stringify(record)}`);
  return record.ok.actions[0];
};
const jsAccepted = (expireTime, now) => {
  const state = { service: 'widgets.example', session: 's' };
  const reply = stampReply(expireTime);
  return MODEL.acceptNextSnapshot(state, reply, '', { sentService: state.service, sessionId: 's',
    sentResetGeneration: 0, sentMaxProfile: 'GRANT_SHAPED', now }).accepted;
};
for (const value of vectors.timestamps) {
  const ms = MODEL.parseExpireTime(value);
  assert.ok(Number.isSafeInteger(ms) && ms > 0, `the model rejects ${value}`);
  // The Lean boundary reads the same string: accepted strictly before the millisecond,
  // discarded at it. The JS receipt agrees on both sides of the boundary.
  assert.equal(oracleAction(value, ms - 1), 'reset', `oracle did not accept ${value} before ${ms}`);
  assert.equal(oracleAction(value, ms), 'discard', `oracle did not discard ${value} at ${ms}`);
  assert.equal(jsAccepted(value, ms - 1), true, `JS did not accept ${value} before ${ms}`);
  assert.equal(jsAccepted(value, ms), false, `JS did not discard ${value} at ${ms}`);
}
// Malformed calendar, missing zone, and zero year are refused by both boundaries.
for (const value of vectors.malformedTimestamps) {
  assert.equal(MODEL.parseExpireTime(value), null, `JS accepted ${value}`);
  assert.equal(oracleAction(value, 0), 'discard', `oracle accepted ${value}`);
  assert.equal(jsAccepted(value, 0), false, `JS receipt accepted ${value}`);
}
console.log(`timestamp truncation pinned at the millisecond on ${vectors.timestamps.length} strings plus ${vectors.malformedTimestamps.length} refusals`);

// --- Snapshot token ordering at the int boundary (§3.8) ---
// The token counter is bounded by 2^53-1 on both sides; a larger counter is malformed.
// The JS model spells the status in the wire encoding ('OK'); the oracle op uses the enum encoding ('ok').
for (const [token, js, wire] of vectors.tokenBoundary) {
  assert.equal(MODEL.serveWithMinSnapshot({ authority: 'auth', epoch: 1, seq: vectors.maxSafeCounter }, token), js,
    `JS boundary disagrees for ${token}`);
  assert.equal(ask({ op: 'minSnapshot', server: { revision: { authority: 'auth', epoch: 1, counter: vectors.maxSafeCounter }, minKnownCounter: 0 }, floor: token }).ok,
    wire, `oracle boundary disagrees for ${token}`);
}
console.log('snapshot token counter boundary agrees at 2^53-1');
console.log('scalar boundary vectors passed.');
