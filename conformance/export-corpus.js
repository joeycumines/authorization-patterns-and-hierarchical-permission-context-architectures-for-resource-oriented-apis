#!/usr/bin/env node
'use strict';

/*
 * Exports the static zero-Lean corpus shards and their SHA-256 manifest.
 * Deterministic: same sources, same bytes. `--check` fails when the files on
 * disk differ from a fresh export, so corpus drift is a gate failure.
 */

const crypto = require('node:crypto');
const fs = require('node:fs');
const path = require('node:path');

const root = path.resolve(__dirname);
const corpus = path.join(root, 'corpus');
const { segments } = require('./vectors.js');
const vectors = require('./vectors.js');
const codec = require('../hack/formal/codec.js');

const metadata = (section, extra = {}) => ({
  section, productClasses: ['wire-codec'], profiles: ['DECLARATIONS'], threats: [], ...extra
});

// First shard: the oracle line-JSON protocol itself (conformance/oracle-protocol.test.js).
const oracleCases = [
  { id: 'oracle/segment-abc', group: 'V', acceptance: 'exact',
    inputs: { op: 'segment', value: 'abc' }, expectations: { ok: true },
    metadata: metadata('p4-methods') },
  { id: 'oracle/read-allowed', group: 'V', acceptance: 'exact',
    inputs: { op: 'read', exists: true, target: 'allow', parentList: false }, expectations: { ok: 'OK' },
    metadata: metadata('p4-methods', { threats: ['TH-03'] }) },
  { id: 'oracle/create-denied', group: 'V', acceptance: 'exact',
    inputs: { op: 'create', authorized: false, taken: false, getExisting: false, listParent: false },
    expectations: { ok: 'PERMISSION_DENIED' }, metadata: metadata('p4-methods', { threats: ['TH-03'] }) },
  { id: 'oracle/malformed-line', group: 'I', acceptance: 'exact',
    inputs: { raw: 'this is not json' }, expectations: { error: true }, metadata: metadata('p4-methods') },
  { id: 'oracle/unknown-op', group: 'I', acceptance: 'exact',
    inputs: { op: 'noSuchOperation' }, expectations: { error: true }, metadata: metadata('p4-methods') }
];

function shard(cases) {
  return [...cases].sort((a, b) => (a.id < b.id ? -1 : a.id > b.id ? 1 : 0))
    .map((c) => JSON.stringify(c)).join('\n') + '\n';
}

// Deterministic POSIX ustar archive of the corpus files (no timestamps, fixed
// mode and owner), so the archive is a derived artifact like every shard.
function ustar(entries) {
  const blocks = [];
  for (const { name, contents } of entries) {
    const header = Buffer.alloc(512);
    header.write(name, 0);
    const octal = (start, width, n) => header.write(n.toString(8).padStart(width - 1, '0'), start);
    octal(100, 8, 0o644); octal(108, 8, 0); octal(116, 8, 0);
    octal(124, 12, contents.length); octal(136, 12, 0);
    header.fill(32, 148, 156);
    header.write('0', 156);
    header.write('ustar', 257);
    header.write('00', 263);
    const checksum = header.reduce((total, byte) => total + byte, 0);
    header.write(checksum.toString(8).padStart(6, '0') + '\0 ', 148);
    blocks.push(header, contents, Buffer.alloc((512 - (contents.length % 512)) % 512));
  }
  blocks.push(Buffer.alloc(1024));
  return Buffer.concat(blocks);
}

function exportCorpus() {
  const files = {};
  const shards = [];
  files['v1/oracle-protocol.jsonl'] = shard(oracleCases);
  shards.push({ path: 'v1/oracle-protocol.jsonl', groups: ['V', 'I'], acceptance: ['exact'] });
  const segmentCases = segments.map(([value, expected], i) => ({
    id: 'segment/' + String(i).padStart(2, '0'), group: expected ? 'V' : 'I', acceptance: 'exact',
    inputs: { op: 'segment', value }, expectations: { ok: expected },
    metadata: metadata('p3-hierarchy', { productClasses: ['wire-codec', 'descriptor-interpreter'] })
  }));
  files['v1/segment-grammar.jsonl'] = shard(segmentCases);
  shards.push({ path: 'v1/segment-grammar.jsonl', groups: ['V', 'I'], acceptance: ['exact'] });
  // Cases whose verdict follows directly from the written rule (4.5, 4.1), so
  // the expectation is the specification's, not a model's output.
  const maskFields = [{ path: 'owner' }, { path: 'create_time', outputOnly: true }];
  const contextKeys = [['widgets.get', codec.domain([['widgets', '*']])]];
  const boundaryCases = [
    { id: 'mask/empty-writes-nothing', group: 'V', acceptance: 'exact',
      inputs: { op: 'effectiveMask', fields: maskFields, request: { mask: [] } }, expectations: { ok: [] },
      metadata: metadata('p4-extensions', { productClasses: ['field-guards'] }) },
    { id: 'mask/wildcard-writes-every-writable-field', group: 'V', acceptance: 'exact',
      inputs: { op: 'effectiveMask', fields: maskFields, request: { mask: ['*'] } }, expectations: { ok: ['owner'] },
      metadata: metadata('p4-extensions', { productClasses: ['field-guards'] }) },
    { id: 'context/collection-anchor-invalid', group: 'I', acceptance: 'exact',
      inputs: { op: 'contextValid', keys: contextKeys, resources: codec.domain([['widgets', '*']]),
        profile: 'scopedClaims', context: { anchor: ['widgets'], requestedAnchors: [['widgets']], claims: [] } },
      expectations: { ok: false }, metadata: metadata('p4-proto') },
    { id: 'context/hole-outside-binding-domain', group: 'I', acceptance: 'exact',
      inputs: { op: 'contextValid', keys: contextKeys, resources: codec.domain([['widgets', '*']]),
        profile: 'scopedClaims', context: { anchor: [], requestedAnchors: [[]],
          claims: [{ key: 'widgets.get', kind: 'allow', path: [], holes: [['x']] }] } },
      expectations: { ok: false }, metadata: metadata('p4-proto') },
    { id: 'context/unknown-claim-kind', group: 'I', acceptance: 'exact',
      inputs: { op: 'contextValid', keys: contextKeys, resources: codec.domain([['widgets', '*']]),
        profile: 'scopedClaims', context: { anchor: [], requestedAnchors: [[]],
          claims: [{ key: 'widgets.get', kind: 'future', path: [], holes: [] }] } },
      // The JS validator returns a reason; the Lean boundary fails to decode the enum.
      // Both are refusals, which the `refused` expectation accepts.
      expectations: { refused: true }, metadata: metadata('p4-proto') },
    { id: 'context/allow-deny-overlap', group: 'I', acceptance: 'exact',
      inputs: { op: 'contextValid', keys: contextKeys, resources: codec.domain([['widgets', '*']]),
        profile: 'scopedClaims', context: { anchor: [], requestedAnchors: [[]],
          claims: [{ key: 'widgets.get', kind: 'deny', path: [], holes: [] },
            { key: 'widgets.get', kind: 'allow', path: [], holes: [] }] } },
      expectations: { ok: false }, metadata: metadata('p4-proto') },
    // Well-formed contexts: the anchor or requested name is a resource under a
    // declared pattern, which 4.1/4.4 accepts.
    { id: 'context/root-anchor-valid', group: 'V', acceptance: 'exact',
      inputs: { op: 'contextValid', keys: contextKeys, resources: codec.domain([['widgets', '*']]),
        profile: 'scopedClaims', context: { anchor: [], requestedAnchors: [[]], claims: [] } },
      expectations: { ok: true }, metadata: metadata('p4-proto') },
    { id: 'context/resource-anchor-valid', group: 'V', acceptance: 'exact',
      inputs: { op: 'contextValid', keys: contextKeys, resources: codec.domain([['widgets', '*']]),
        profile: 'scopedClaims', context: { anchor: ['widgets', 'w1'], requestedAnchors: [['widgets', 'w1']], claims: [] } },
      expectations: { ok: true }, metadata: metadata('p4-proto') },
    { id: 'context/allow-claim-valid', group: 'V', acceptance: 'exact',
      inputs: { op: 'contextValid', keys: contextKeys, resources: codec.domain([['widgets', '*']]),
        profile: 'scopedClaims', context: { anchor: [], requestedAnchors: [[]],
          claims: [{ key: 'widgets.get', kind: 'allow', path: [], holes: [] }] } },
      expectations: { ok: true }, metadata: metadata('p4-proto') }
  ];
  files['v1/fieldmask-and-context.jsonl'] = shard(boundaryCases);
  shards.push({ path: 'v1/fieldmask-and-context.jsonl', groups: ['V', 'I'], acceptance: ['exact'] });
  // Relational group: two worlds that must be indistinguishable (TH-03/TH-04).
  const twinCases = [
    { id: 'twin/absent-vs-hidden-row', group: 'V', acceptance: 'relational',
      inputs: { left: { op: 'read', exists: false, target: 'deny', parentList: false },
        right: { op: 'read', exists: false, target: 'needsRow', parentList: false } },
      expectations: { equal: true },
      metadata: metadata('p4-methods', { threats: ['TH-03'] }) },
    { id: 'twin/floor-satisfied-vs-lagging', group: 'V', acceptance: 'relational',
      inputs: { left: { op: 'minSnapshot', server: { revision: { authority: 'auth', epoch: 1, counter: 5 }, minKnownCounter: 0 },
          floor: 'v1:auth:1:9' },
        right: { op: 'minSnapshot', server: { revision: { authority: 'auth', epoch: 1, counter: 5 }, minKnownCounter: 0 },
          floor: 'v1:auth:1:3' } },
      expectations: { different: true },
      metadata: metadata('p3-caching', { threats: ['TH-09'] }) }
  ];
  files['v1/twins.jsonl'] = shard(twinCases);
  shards.push({ path: 'v1/twins.jsonl', groups: ['V'], acceptance: ['relational'] });
  // AIP-133/193/211 statuses pinned by the written rules (4.3).
  const statusCases = [
    ['read/absent-but-allowed-is-not-found', { op: 'read', exists: false, target: 'allow', parentList: false }, 'NOT_FOUND'],
    ['read/absent-with-parent-list', { op: 'read', exists: false, target: 'needsRow', parentList: true }, 'NOT_FOUND'],
    ['read/hidden-and-absent-are-denied', { op: 'read', exists: false, target: 'needsRow', parentList: false }, 'PERMISSION_DENIED'],
    ['read/present-but-denied', { op: 'read', exists: true, target: 'deny', parentList: true }, 'PERMISSION_DENIED'],
    ['create/free-id', { op: 'create', authorized: true, taken: false, getExisting: false, listParent: false }, 'OK'],
    ['create/collision-visible-via-get', { op: 'create', authorized: true, taken: true, getExisting: true, listParent: false }, 'ALREADY_EXISTS'],
    ['create/collision-visible-via-list', { op: 'create', authorized: true, taken: true, getExisting: false, listParent: true }, 'ALREADY_EXISTS'],
    ['create/collision-hidden', { op: 'create', authorized: true, taken: true, getExisting: false, listParent: false }, 'PERMISSION_DENIED'],
    ['create-unauthorized-wins', { op: 'create', authorized: false, taken: true, getExisting: true, listParent: true }, 'PERMISSION_DENIED'],
    // Zero-match statuses (4.3 Missing Resources).
    ['zero/match-allowed-is-not-found', { op: 'zeroMatch', query: { region: 'allow' } }, 'NOT_FOUND'],
    ['zero/match-allowed-delete-allow-missing', { op: 'zeroMatch', query: { region: 'allow', deleteAllowMissing: true } }, 'OK'],
    ['zero/no-permit-is-denied', { op: 'zeroMatch', query: { region: 'deny', regionList: 'allow', regionGet: 'allow' } }, 'PERMISSION_DENIED'],
    ['zero/private-key-cannot-prove-allow', { op: 'zeroMatch', query: { region: 'allow', nonprojectingKey: true } }, 'PERMISSION_DENIED'],
    ['zero/private-key-falls-to-list', { op: 'zeroMatch', query: { region: 'deny', nonprojectingKey: true, regionList: 'allow' } }, 'NOT_FOUND'],
    ['zero/final-deny-takes-precedence', { op: 'zeroMatch', query: { region: 'allow', regionDenyFinal: true } }, 'PERMISSION_DENIED'],
    // Wildcard Get: no match, one match, and a broken uniqueness invariant.
    ['wildcard/zero-match-hidden', { op: 'wildcardGet', query: { matches: 0 } }, 'PERMISSION_DENIED'],
    ['wildcard/zero-match-listable', { op: 'wildcardGet', query: { matches: 0, regionList: 'allow' } }, 'NOT_FOUND'],
    ['wildcard/one-allow', { op: 'wildcardGet', query: { matches: 1, target: 'allow' } }, 'OK'],
    ['wildcard/one-deny', { op: 'wildcardGet', query: { matches: 1, target: 'deny' } }, 'PERMISSION_DENIED'],
    ['wildcard/duplicate-matches-fault', { op: 'wildcardGet', query: { matches: 2, target: 'allow' } }, 'PERMISSION_DENIED'],
    ['minSnapshot/lagging-replica-refuses', { op: 'minSnapshot', server: { revision: { authority: 'auth', epoch: 1, counter: 18 }, minKnownCounter: 0 }, floor: 'v1:auth:1:20' }, 'unavailable'],
    ['minSnapshot/current-replica-serves', { op: 'minSnapshot', server: { revision: { authority: 'auth', epoch: 1, counter: 21 }, minKnownCounter: 0 }, floor: 'v1:auth:1:20' }, 'ok'],
    ['minSnapshot/newer-epoch-serves', { op: 'minSnapshot', server: { revision: { authority: 'auth', epoch: 2, counter: 1 }, minKnownCounter: 0 }, floor: 'v1:auth:1:20' }, 'ok'],
    ['minSnapshot/floor-from-future-epoch-refuses', { op: 'minSnapshot', server: { revision: { authority: 'auth', epoch: 1, counter: 30 }, minKnownCounter: 0 }, floor: 'v1:auth:2:1' }, 'unavailable'],
    ['minSnapshot/other-authority-unordered', { op: 'minSnapshot', server: { revision: { authority: 'auth', epoch: 1, counter: 5 }, minKnownCounter: 0 }, floor: 'v1:other:1:9' }, 'ok'],
    ['minSnapshot/malformed-floor', { op: 'minSnapshot', server: { revision: { authority: 'auth', epoch: 1, counter: 5 }, minKnownCounter: 0 }, floor: 'not-a-token' }, 'invalidArgument']
  ].map(([id, inputs, ok]) => ({ id, group: 'V', acceptance: 'exact', inputs, expectations: { ok },
    metadata: metadata('p4-methods', { productClasses: ['server-interceptor'], threats: ['TH-03'] }) }));
  files['v1/aip-status.jsonl'] = shard(statusCases);
  shards.push({ path: 'v1/aip-status.jsonl', groups: ['V'], acceptance: ['exact'] });
  // Raw FileDescriptorSet bytes through the adapter protocol. The IUT parses
  // them itself; the Lean oracle takes a structured Descriptor, so this shard is
  // adapter-only and corpus-check refuses to replay it (requiring the oracle to
  // reject the op as unknown rather than silently skipping it).
  const fds = (name) => fs.readFileSync(path.join(root, 'fixtures', name)).toString('base64');
  const fdsCases = [
    { id: 'fds/widgets-valid-interpretation', group: 'V', acceptance: 'exact',
      inputs: { op: 'interpretFds', fdsBase64: fds('widgets.fds.bin') },
      expectations: { ok: { apiService: 'widgets.example', methods: ['GetWidget', 'InspectWidget', 'ListWidgets'],
        keys: ['widgets.get', 'widgets.inspect', 'widgets.list'] } },
      metadata: metadata('p4-interpretation', { productClasses: ['descriptor-interpreter'], profiles: ['DECLARATIONS'] }) },
    { id: 'fds/widgets-invalid-rejected', group: 'I', acceptance: 'exact',
      inputs: { op: 'interpretFds', fdsBase64: fds('widgets-invalid-noplural.fds.bin') },
      expectations: { error: true },
      metadata: metadata('p4-interpretation', { productClasses: ['descriptor-interpreter'], profiles: ['DECLARATIONS'] }) }
  ];
  files['v1/fds-interpretation.jsonl'] = shard(fdsCases);
  shards.push({ path: 'v1/fds-interpretation.jsonl', groups: ['V', 'I'], acceptance: ['exact'], oracleReplay: false });
  // Wire-scalar boundaries shared with conformance/scalars.test.js: the same
  // vectors drive the cross-model test and this corpus, so they cannot drift.
  const traceInput = (expireTime, now) => ({ op: 'trace', service: 'widgets.example', session: 's',
    keys: [['widgets.get', codec.domain([['widgets', '*']])]],
    events: [{ kind: 'receive', ticket: { session: 's', generation: 0, maxProfile: 'PROFILE_SCOPED_CLAIMS' },
      reply: { service: 'widgets.example', descriptorEtag: '"d"', subjectContextId: 'u', snapshotToken: 'tok',
        expireTime, profile: 'PROFILE_SCOPED_CLAIMS', keySets: [], contexts: [] },
      now, protoJson: true }], queries: [] });
  const actionCase = (id, group, section, expireTime, now, action) => ({
    id, group, acceptance: 'exact', inputs: traceInput(expireTime, now),
    expectations: { ok: { actions: [action], listings: [], results: [], scopes: [] } },
    metadata: metadata(section, { productClasses: ['wire-codec'], profiles: [] }) });
  const scalarCases = [];
  vectors.timestamps.forEach((value, i) => {
    const ms = Date.parse(value);
    scalarCases.push(actionCase(`time/${String(i).padStart(2, '0')}/before`, 'V', 'p3-caching', value, ms - 1, 'reset'));
    scalarCases.push(actionCase(`time/${String(i).padStart(2, '0')}/at`, 'V', 'p3-caching', value, ms, 'discard'));
  });
  vectors.malformedTimestamps.forEach((value, i) =>
    scalarCases.push(actionCase(`time/malformed/${i}`, 'I', 'p3-caching', value, 0, 'discard')));
  vectors.protoJsonTraps.forEach(([label, reply, accepted]) => {
    scalarCases.push({ id: 'protojson/' + label.replace(/[^a-z0-9]+/gi, '-').toLowerCase(),
      group: accepted ? 'V' : 'I', acceptance: 'exact',
      inputs: { op: 'trace', service: 'widgets.example', session: 's',
        keys: [['widgets.get', codec.domain([['widgets', '*']])]],
        events: [{ kind: 'receive', ticket: { session: 's', generation: 0, maxProfile: 'PROFILE_SCOPED_CLAIMS' },
          reply, now: 0, protoJson: true }], queries: [] },
      expectations: { ok: { actions: [accepted ? 'reset' : 'discard'], listings: [], results: [], scopes: [] } },
      metadata: metadata('p4-proto', { productClasses: ['wire-codec'], profiles: [] }) });
  });
  vectors.tokenBoundary.forEach(([token, , wire], i) => scalarCases.push({
    id: `token/${i}`, group: 'V', acceptance: 'exact',
    inputs: { op: 'minSnapshot', server: { revision: { authority: 'auth', epoch: 1, counter: vectors.maxSafeCounter }, minKnownCounter: 0 }, floor: token },
    expectations: { ok: wire },
    metadata: metadata('p3-caching', { productClasses: ['wire-codec'], profiles: [] }) }));
  files['v1/wire-scalars.jsonl'] = shard(scalarCases);
  shards.push({ path: 'v1/wire-scalars.jsonl', groups: ['V', 'I'], acceptance: ['exact'] });
  const manifest = {};
  for (const [name, text] of Object.entries(files)) manifest[name] = crypto.createHash('sha256').update(text).digest('hex');
  const index = { corpusVersion: '1', specVersion: 'v1.8', manifest: { algorithm: 'sha256', files: manifest }, shards };
  const indexText = JSON.stringify(index, null, 2) + '\n';
  const archive = ustar(Object.entries({ ...files, 'index.json': indexText }).sort(([a], [b]) => (a < b ? -1 : 1))
    .map(([name, contents]) => ({ name, contents: Buffer.from(contents) })));
  return { files, index: indexText, archive }; 
}

function main(args) {
  const { files, index, archive } = exportCorpus();
  const check = args[0] === '--check';
  const outputs = { ...files, 'index.json': index };
  const binary = { 'authorization-conformance-v1.tar': archive };
  let stale = 0;
  for (const [name, text] of Object.entries(outputs)) {
    const file = path.join(corpus, name);
    if (check) {
      const current = fs.existsSync(file) ? fs.readFileSync(file, 'utf8') : null;
      if (current !== text) { stale++; console.error(`stale corpus file: ${path.relative(root, file)}`); }
    } else {
      fs.mkdirSync(path.dirname(file), { recursive: true });
      fs.writeFileSync(file, text);
    }
  }
  for (const [name, bytes] of Object.entries(binary)) {
    const file = path.join(corpus, name);
    if (check) {
      const current = fs.existsSync(file) ? fs.readFileSync(file) : null;
      if (!current || !current.equals(bytes)) { stale++; console.error(`stale corpus file: ${path.relative(root, file)}`); }
    } else fs.writeFileSync(file, bytes);
  }
  if (check) {
    if (stale) throw new Error(`${stale} corpus file(s) stale; run node conformance/export-corpus.js`);
    console.log('corpus matches a fresh export.');
  } else console.log(`exported ${Object.keys(outputs).length} corpus file(s).`);
}

try { main(process.argv.slice(2)); } catch (error) { console.error(error.message); process.exitCode = 1; }
