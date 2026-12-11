'use strict';

/*
 * Raw string-boundary vectors shared by the cross-model test
 * (conformance/scalars.test.js) and the corpus exporter
 * (conformance/export-corpus.js). Expectations are the specification's, not any
 * model's output.
 */

// index.html 3.4: a segment rejects '', '.', '..', '-', and any '%', '/' or '\'
// character; everything else is accepted as written.
const segments = [
  ['', false],
  ['.', false],
  ['..', false],
  ['-', false],
  ['%', false],
  ['/', false],
  ['\\', false],
  ['a', true],
  ['A', true],
  ['a@b', true],
  ['a b', true],
  ['é', true],
  ['x%y', false],
  ['0', true],
  ['a.b', true],
  ['%2E', false],
  ['a/b', false],
  ['a\\b', false],
  ['\u0000', true],
  ['a'.repeat(300), true],
  ['ümlaut', true]
];

// index.html 3.8 / AIP-214 / AIP-148: receipts keep millisecond resolution, so a
// fraction with 4-9 digits truncates. The expected millisecond is Date.parse of
// the same string; the cross-model test confirms both models produce it.
const timestamps = [
  '2026-11-23T12:00:00Z',
  '2026-11-23T12:00:00.1Z',
  '2026-11-23T12:00:00.123Z',
  '2026-11-23T12:00:00.123456Z',
  '2026-11-23T12:00:00.123456789Z',
  '2026-11-23T12:00:00.9999Z',
  '2026-11-23T12:00:00+01:00',
  '2026-11-23T12:00:00.123456+01:00'
];
// Impossible calendar day, missing zone, year zero, and a pre-epoch instant are
// refused at both boundaries (receipt clocks are non-negative).
const malformedTimestamps = ['2026-02-30T12:00:00Z', '2026-11-23T12:00:00', '0000-01-01T00:00:00Z', '1969-12-31T23:59:59Z'];

// index.html 4.4: names sort by UTF-16 code units. U+10000 is the surrogate pair
// D800 DC00, so it precedes U+E000 even though its code point is larger.
const supplementaryPlane = {
  high: '\u{10000}',
  low: '\uE000',
  expected: ['companies/\u{10000}/widgets/w', 'companies/\uE000/widgets/w']
};

// index.html 3.8: the snapshot counter is bounded by 2^53-1; larger counters are malformed.
const maxSafeCounter = 9007199254740991;
const tokenBoundary = [
  ['v1:auth:1:' + maxSafeCounter, 'OK', 'ok'],
  ['v1:auth:1:' + (maxSafeCounter + 1), 'INVALID_ARGUMENT', 'invalidArgument']
];

// A ProtoJSON QueryPermissionContexts reply, valid unless overridden (index.html 4.1).
const protoJsonEnvelope = (extra = {}) => ({
  service: 'widgets.example', descriptorEtag: '"d"', subjectContextId: 'u', snapshotToken: 'tok',
  expireTime: '2099-01-01T00:00:00Z', profile: 'PROFILE_SCOPED_CLAIMS',
  keySets: [{ id: 1, keys: ['widgets.get'] }],
  contexts: [{ anchor: { resource: 'widgets/w1' }, claims: [{ keySet: 1, kind: 'ALLOW', scope: { resource: 'widgets/w1' } }] }],
  ...extra
});

// [label, reply, expected receipt acceptance, expected JS decode error]. The
// expected verdicts follow the written wire-compatibility rules: a duplicate
// spelling, a fraction where an int32 is required, a null repeated element, an
// unsorted key set and duplicate anchors are refused; a quoted exponent integer,
// an unknown kind (context discarded only) and unknown fields are accepted.
const protoJsonTraps = [
  ['baseline', protoJsonEnvelope(), true, false],
  ['duplicate field spelling', protoJsonEnvelope({ key_sets: [{ id: 1, keys: ['widgets.get'] }] }), false, true],
  ['quoted exponent id', protoJsonEnvelope({ keySets: [{ id: '1e2', keys: ['widgets.get'] }],
    contexts: [{ anchor: { resource: 'widgets/w1' }, claims: [{ keySet: '100', kind: 'ALLOW', scope: { resource: 'widgets/w1' } }] }] }), true, false],
  ['fractional id', protoJsonEnvelope({ keySets: [{ id: '1.00000000000000001', keys: ['widgets.get'] }] }), false, true],
  ['over-int32 id', protoJsonEnvelope({ keySets: [{ id: '214748364800e-2', keys: ['widgets.get'] }] }), false, true],
  ['null context element', protoJsonEnvelope({ contexts: [null] }), false, true],
  // null means absent; the receipt then refuses the missing required expire_time.
  ['null expire_time', protoJsonEnvelope({ expireTime: null }), false, false],
  ['unsorted key set', protoJsonEnvelope({ keySets: [{ id: 1, keys: ['widgets.get', 'widgets.get'] }] }), false, true],
  ['duplicate anchor', protoJsonEnvelope({ contexts: [protoJsonEnvelope().contexts[0], protoJsonEnvelope().contexts[0]] }), false, true],
  ['requested anchor in two contexts', protoJsonEnvelope({ contexts: [
    { anchor: { resource: 'widgets/w1' }, requestedAnchors: [{ resource: 'widgets/A' }], claims: [] },
    { anchor: { resource: 'widgets/w2' }, requestedAnchors: [{ resource: 'widgets/A' }], claims: [] }] }), false, true],
  ['unknown claim kind', protoJsonEnvelope({ contexts: [{ anchor: { resource: 'widgets/w1' },
    claims: [{ keySet: 1, kind: 'FUTURE', scope: { resource: 'widgets/w1' } }] }] }), true, false],
  ['unknown envelope field', protoJsonEnvelope({ futureField: { nested: true } }), true, false],
  // Quoted integer grammar follows the reference runtime: no surrounding whitespace,
  // no leading plus or zeros, but integral float and exponent forms are accepted.
  ['quoted id leading space', protoJsonEnvelope({ keySets: [{ id: ' 1', keys: ['widgets.get'] }] }), false, true],
  ['quoted id trailing space', protoJsonEnvelope({ keySets: [{ id: '1 ', keys: ['widgets.get'] }] }), false, true],
  ['quoted integral float id', protoJsonEnvelope({ keySets: [{ id: '1.0', keys: ['widgets.get'] }],
    contexts: [{ anchor: { resource: 'widgets/w1' }, claims: [{ keySet: 1, kind: 'ALLOW', scope: { resource: 'widgets/w1' } }] }] }), true, false],
  ['quoted leading zero id', protoJsonEnvelope({ keySets: [{ id: '01', keys: ['widgets.get'] }] }), false, true],
  ['quoted plus id', protoJsonEnvelope({ keySets: [{ id: '+1', keys: ['widgets.get'] }] }), false, true],
  ['quoted max int32 id', protoJsonEnvelope({ keySets: [{ id: '2147483647', keys: ['widgets.get'] }] }), true, false],
  ['quoted over int32 id', protoJsonEnvelope({ keySets: [{ id: '2147483648', keys: ['widgets.get'] }] }), false, true],
  ['unquoted fractional id', protoJsonEnvelope({ keySets: [{ id: 1.5, keys: ['widgets.get'] }] }), false, true],
  ['single value for repeated key sets', protoJsonEnvelope({ keySets: { id: 1, keys: ['widgets.get'] } }), false, true],
  ['null repeated key sets', protoJsonEnvelope({ keySets: null }), true, false],
  ['lowercase profile name', protoJsonEnvelope({ profile: 'profile_scoped_claims' }), false, true],
  // Cross-version evolution: a newer server may add fields and keys an older client ignores.
  ['unknown context field', protoJsonEnvelope({ contexts: [{ anchor: { resource: 'widgets/w1' }, claims: [], futureField: 1 }] }), true, false],
  ['unknown claim field', protoJsonEnvelope({ contexts: [{ anchor: { resource: 'widgets/w1' },
    claims: [{ keySet: 1, kind: 'ALLOW', scope: { resource: 'widgets/w1' }, futureField: [1, 2] }] }] }), true, false],
  ['unknown key set field', protoJsonEnvelope({ keySets: [{ id: 1, keys: ['widgets.get'], futureField: { x: 1 } }] }), true, false],
  ['unknown permission key', protoJsonEnvelope({ keySets: [{ id: 1, keys: ['future.get'] }],
    contexts: [{ anchor: { resource: 'widgets/w1' }, claims: [{ keySet: 1, kind: 'ALLOW', scope: { resource: 'widgets/w1' } }] }] }), true, false]
];

module.exports = { segments, timestamps, malformedTimestamps, supplementaryPlane, maxSafeCounter,
  tokenBoundary, protoJsonEnvelope, protoJsonTraps };
