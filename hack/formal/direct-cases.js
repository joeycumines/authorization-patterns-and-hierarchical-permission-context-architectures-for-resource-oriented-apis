// Direct additive projection (§3.5, §4.4): the additive-only guardrail with
// delegated and scoped ceilings, direct claim emission, and the Single-Snapshot
// Client, each compared with the Lean oracle.
'use strict';

const assert = require('node:assert/strict');
const codec = require('./codec');

const site = path => path.length ? { resource: { first: path[0], rest: path.slice(1) } } : 'serviceRoot';
const scopedCeiling = c => ({ site: site(c.scope), ceiling: codec.ceiling(c.ceiling) });

function directCases(api, { compare }, rng) {
  const { MODEL: m, FIXTURE, ROLES } = api;
  const I = m.interpret(FIXTURE), K = I.keys, CAT = I.domains;
  const descriptor = codec.descriptor(FIXTURE, I);
  const a = ['companies', 'A'], b = [...a, 'teams', 'B'], c = [...a, 'teams', 'C'], e = ['companies', 'E'];
  const scopes = [[], a, b, c, e, [...e, 'teams', 'X']];
  const targets = [[], a, b, c, e, [...b, 'widgets', 'w1'], [...c, 'widgets', 'w3'], [...b, 'settings'],
    [...e, 'teams', 'X'], [...e, 'teams', 'X', 'widgets', 'w2']];
  const inDomain = (key, t) => K[key].patterns.some(p => p.length === t.length && p.every((s, i) => s === '*' || s === t[i]));
  const queries = Object.keys(K).flatMap(key => targets.filter(t => inDomain(key, t)).map(t => [key, t]));
  const ceilingChoices = [null, ['READ'], ['READ', 'UPDATE'], ['READ', 'CREATE', 'UPDATE'],
    [{ type: 'widgets.example/Widget', cls: 'READ' }, { type: 'widgets.example/Team', cls: 'UPDATE' }, 'READ'], ['ADMIN']];
  const counts = { policies: 0, accepted: 0, ceilingAbove: 0, invalidCeiling: 0, holesShown: 0, nonAdditive: 0,
    claimSets: 0, nonAdditiveClaimSets: 0, traces: 0, traceEvents: 0, replaced: 0, superseded: 0, cleared: 0,
    refreshDescriptors: 0, retainedMinTokens: 0, traceAllows: 0 };
  const grant = (role, scope, extra = {}) => ({ scope, selectors: ROLES[role], effect: 'permit', ...extra });

  function policy(grants, ceilings, credential = null) {
    const result = m.directGrants(grants, K, ceilings, credential);
    const delegated = credential == null ? grants : m.underCeiling(grants, credential);
    const narrowed = result.ok ? result.grants : delegated.map(g => m.narrowGrant(g, ceilings));
    const rules = m.rulesFromGrants(narrowed, K);
    const allowed = (rs, key, t) => m.authorize(rs, key, t) === 'ALLOW';
    const decisions = queries.map(([key, t]) => allowed(rules, key, t) ? 'allow' : 'deny');
    const base = m.rulesFromGrants(delegated, K);
    const intended = queries.map(([key, t]) => allowed(base, key, t) && ceilings.filter(x => m.prefix(x.scope, t))
      .every(x => m.normalizeCeiling({ ceiling: x.ceiling }).permits(K[key].type, K[key].cls)));
    const additive = grants.every(g => (g.effect || 'permit') === 'permit' && g.condition == null && !g.mayError && !g.hidden);
    // Lean's intended policy is the unconditional grant semantics, so it is compared on additive sets only.
    const observe = additive ? x => x : x => ({ accepted: x.accepted, decisions: x.decisions });
    const expected = additive ? { accepted: result.ok, decisions, intended } : { accepted: result.ok, decisions };
    compare({ op: 'directPolicy', descriptor, grants: grants.map(codec.grant), ceilings: ceilings.map(scopedCeiling),
      credential: codec.ceiling(credential), queries }, expected, observe);
    counts.policies++;
    if (result.ok) {
      counts.accepted++;
      // Narrowing is exactly the intended policy (Authz.directGrants_exact / directGrants_exact_under_ceiling).
      assert.deepEqual(decisions, intended.map(x => x ? 'allow' : 'deny'), JSON.stringify({ grants, ceilings, credential }));
      claims(m.rulesFromGrants(result.grants, K));
    } else if (result.reason === 'CEILING_ABOVE') {
      counts.ceilingAbove++;
      // The rejected naive narrowing over-allows somewhere (Authz.naive_scoped_ceiling_unsound).
      if (decisions.some((d, i) => d === 'allow' && !intended[i])) counts.holesShown++;
    } else if (result.reason === 'INVALID_CEILING') {
      counts.invalidCeiling++;
    } else if (!additive) {
      counts.nonAdditive++;
      claims(m.rulesFromGrants(grants, K));
    }
    return result;
  }
  function claims(rules) {
    const ok = rules.every(m.additiveRule);
    for (const anchor of [[], a, b, e]) for (const k of Object.values(K)) {
      if (!k.patterns.some(p => m.reach(p, anchor))) continue;
      const got = ok ? m.directClaims(rules, k.key, anchor, k.patterns).map(codec.claim) : null;
      compare({ op: 'directClaims', rules: rules.map(codec.rule), key: k.key, path: anchor, domain: codec.domain(k.patterns) }, got);
      counts.claimSets++;
      if (!ok) counts.nonAdditiveClaimSets++;
    }
  }

  // Deterministic boundary cases: at, below, and above the ceiling scope; nested ceilings;
  // delegated credential ceiling applied before scoped ceilings; malformed ceiling sites & entries;
  // pre-existing grant ceilings.
  const readOnlyA = [{ scope: a, ceiling: ['READ'] }];
  const nested = [{ scope: a, ceiling: ['READ', 'UPDATE'] }, { scope: b, ceiling: ['READ'] }];
  const audit = { scope: [], selectors: [{ type: I.apiService + '/service', cls: 'ADMIN' }], effect: 'permit' };
  const badCeiling = [{ type: 'Widget', cls: 'READ' }];
  const fixed = [
    [[grant('admin', a)], readOnlyA, null, 'ok'], [[grant('widget-writer', b)], readOnlyA, null, 'ok'],
    [[grant('viewer', [])], readOnlyA, null, 'ok'], [[audit], readOnlyA, null, 'ok'],
    [[grant('admin', e), grant('editor', b)], readOnlyA, null, 'ok'],
    [[grant('admin', [])], readOnlyA, null, 'CEILING_ABOVE'], [[grant('editor', a)], nested, null, 'CEILING_ABOVE'],
    [[grant('editor', b)], nested, null, 'ok'],
    [[grant('admin', [])], readOnlyA, ['READ'], 'ok'],
    [[grant('admin', [])], readOnlyA, ['READ', 'UPDATE'], 'CEILING_ABOVE'],
    [[grant('admin', [], { ceiling: ['READ'] })], readOnlyA, null, 'ok'],
    [[grant('viewer', a)], [{ scope: [...a, 'teams'], ceiling: ['READ'] }], null, 'INVALID_CEILING'],
    [[grant('viewer', a)], [{ scope: a, ceiling: badCeiling }], null, 'INVALID_CEILING'],
    [[grant('viewer', a, { ceiling: badCeiling })], [], [], 'INVALID_CEILING'],
    [[grant('viewer', a)], [], badCeiling, 'INVALID_CEILING'],
    [[grant('viewer', a), { ...grant('viewer', c), effect: 'forbid' }], [], null, 'FORBID'],
    [[grant('editor', a, { condition: 'owner' })], [], null, 'CONDITIONAL'],
    [[grant('viewer', a, { hidden: true })], [], null, 'PRIVATE'],
    [[grant('viewer', a, { mayError: true })], [], null, 'MAY_ERROR']
  ];
  for (const [grants, ceilings, credential, want] of fixed)
    assert.equal(policy(grants, ceilings, credential).reason ?? 'ok', want, JSON.stringify({ grants, ceilings, credential }));
  assert.ok(counts.holesShown >= 3, 'the rejected ceiling cases demonstrate the hole');
  assert.ok(counts.invalidCeiling >= 4, 'invalid ceiling sites and entries are tested');
  assert.ok(counts.nonAdditiveClaimSets > 0, 'directClaims non-additive rejection is exercised');
  for (let n = 0; n < 384; n++) {
    const grants = Array.from({ length: 1 + rng.int(3) }, () => {
      const g = grant(rng.pick(Object.keys(ROLES)), rng.pick(scopes),
        rng.int(6) === 0 ? { ceiling: rng.pick([['READ'], ['READ', 'UPDATE']]) } : {});
      const twist = rng.int(12);
      return twist === 0 ? { ...g, effect: 'forbid' } : twist === 1 ? { ...g, condition: 'owner' } : twist === 2 ? { ...g, hidden: true } : g;
    });
    const ceilings = Array.from({ length: rng.int(3) }, () => ({ scope: rng.pick(scopes), ceiling: rng.pick(ceilingChoices) }));
    policy(grants, ceilings, rng.int(4) ? null : rng.pick([['READ'], ['READ', 'UPDATE']]));
  }

  // Single-Snapshot Client traces against direct server replies, intact or damaged.
  const keys = Object.entries(CAT).map(([k, pats]) => [k, codec.domain(pats)]);
  const resources = codec.domain(I.resourcePatterns);
  const service = I.apiService;
  const payloads = [[grant('viewer', a), grant('widget-writer', b)], [grant('viewer', a)], [grant('admin', b)], [], [grant('editor', e)]];
  const reply = (gs, expires, etag = 'v1') => m.queryPermissionContexts(m.rulesFromGrants(gs, K), I,
    { service, anchors: [{ serviceRoot: {} }] }, { subjectContextId: 'alice', descriptorEtag: etag, expireTime: new Date(expires).toISOString() }, { direct: true });
  const damage = [
    r => ({ ...r, contexts: [{ ...r.contexts[0], descendantsOmitted: true }] }),
    r => ({ ...r, contexts: [{ ...r.contexts[0], descendants_omitted: true }] }),
    r => ({ ...r, contexts: [{ ...r.contexts[0], descendantsOmitted: 'true' }] }),
    r => ({ ...r, contexts: [{ ...r.contexts[0], descendantsOmitted: false, descendants_omitted: false }] }),
    r => ({ ...r, contexts: [r.contexts[0], { ...r.contexts[0], anchor: { resource: b.join('/') }, requestedAnchors: [{ resource: b.join('/') }] }] }),
    r => ({ ...r, contexts: [r.contexts[0], { anchor: { resource: b.join('/') }, claims: [{ keySet: 999, kind: 'ALLOW', scope: { resource: b.join('/') } }] }] }),
    r => ({ ...r, contexts: [{ ...r.contexts[0], claims: [{ keySet: r.keySets[0]?.id ?? 1, kind: 'DENY', scope: { serviceRoot: {} } }] }] }),
    r => ({ ...r, contexts: [{ ...r.contexts[0], anchor: { resource: a.join('/') }, requestedAnchors: [{ resource: a.join('/') }] }] }),
    r => ({ ...r, profile: 'PROFILE_SCOPED_CLAIMS' }), r => ({ ...r, service: 'other.example' }), r => ({ ...r, service: '' }),
    r => ({ ...r, snapshotToken: '' }), r => ({ ...r, contexts: [] })
  ];
  const sample = [['widgets.get', [...b, 'widgets', 'w1']], ['widgets.update', [...b, 'widgets', 'w1']], ['teams.update', b],
    ['widgets.create', [...e, 'teams', 'X']], ['teams.get', c], ['widgets.list', [...a, 'teams', '-']]];
  for (let n = 0; n < 192; n++) {
    const initialEtag = rng.int(3) === 0 ? 'v1' : null;
    let state = m.rootSnapshotState(service, 's1', initialEtag);
    const tags = [], events = [], steps = [];
    let now = 1000;
    for (let step = 0; step < 3 + rng.int(9); step++) {
      const kind = rng.int(10);
      if (kind < 4 || !tags.length) {
        const sent = m.rootSnapshotDispatch(state);
        state = sent.state;
        tags.push(sent.tag);
        events.push({ kind: 'dispatch' });
        if (sent.tag.sentMinToken && !state.active) counts.retainedMinTokens++;
        steps.push({ generation: sent.tag.generation, minToken: sent.tag.sentMinToken || null });
      } else if (kind < 8) {
        const tag = rng.int(3) ? tags[tags.length - 1] : rng.pick(tags);
        const forged = rng.int(9) === 0 ? { ...tag, sessionId: 'other' } : tag;
        now += rng.int(400);
        const etag = rng.int(4) === 0 ? 'v2' : 'v1';
        const intact = reply(rng.pick(payloads), now + rng.pick([-1, 1, 300, 5000, 5000]), etag);
        const raw = rng.int(2) ? intact : rng.pick(damage)(intact);
        const read = m.acceptRootSnapshot(state, forged, raw, { domains: CAT, now });
        state = read.state;
        if (read.refreshDescriptors) counts.refreshDescriptors++;
        counts[read.accepted ? 'replaced' : read.reason === 'SUPERSEDED' ? 'superseded' : 'cleared']++;
        events.push({ kind: 'receive', ticket: { session: forged.sessionId, generation: forged.generation, minToken: forged.sentMinToken || null }, reply: raw, now });
        steps.push({ active: state.active?.seq ?? null, pending: state.pending, refreshDescriptors: read.refreshDescriptors });
      } else if (kind === 8) {
        state = m.evictRootSnapshot(state);
        events.push({ kind: 'denied' });
        steps.push({ active: null, pending: null });
      } else {
        state = m.rootSnapshotSignIn(state, rng.pick(['s1', 's2']));
        events.push({ kind: 'signIn', session: state.sessionId });
        steps.push({ active: null, pending: null });
      }
    }
    const at = now + rng.pick([0, 200, 1000]);
    const asked = sample.map(([key, q]) => ({ key, q, now: at }));
    const results = sample.map(([key, q]) =>
      m.evaluate(m.rootSnapshotFrames(state, { now: at }), CAT, key, q, { now: at, maxProfile: 'GRANT_SHAPED' }).result.toLowerCase());
    compare({ op: 'rootTrace', service, session: 's1', loadedEtag: initialEtag, keys, resources, events, queries: asked }, { steps, results });
    counts.traces++;
    counts.traceEvents += events.length;
    counts.traceAllows += results.filter(r => r === 'allow').length;
  }
  for (const k of ['replaced', 'superseded', 'cleared', 'refreshDescriptors', 'retainedMinTokens', 'traceAllows'])
    assert.ok(counts[k] > 0, 'trace coverage: ' + k);
  return counts;
}

module.exports = { directCases };
