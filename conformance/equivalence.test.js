#!/usr/bin/env node
'use strict';

/*
 * Adversarial tests for conformance/equivalence.js. Each case states the
 * verdict the specification requires. Mutant checkers (hole-blind, kind-blind,
 * budget-blind) must disagree with the specification on the negative cases:
 * that is the evidence the real checker has teeth.
 */

const assert = require('node:assert/strict');
const E = require('./equivalence.js');

const claim = (kind, path, holes = [], key = 'k') => ({ key, kind, path, holes });

const cases = [];
const accepts = (name, fn) => cases.push({ name, want: true, fn });
const rejects = (name, fn) => cases.push({ name, want: false, fn });

// --- acceptance: representational choice the spec permits ---------------------
accepts('a merged claim equals its split pieces', () =>
  E.claimsEquivalent([claim('ALLOW', [])],
    [claim('ALLOW', [], [['x']]), claim('ALLOW', ['x'])]));
accepts('hole order is irrelevant', () =>
  E.claimsEquivalent([claim('ALLOW', ['a'], [['a', 'x'], ['a', 'y']])],
    [claim('ALLOW', ['a'], [['a', 'y'], ['a', 'x']])]));
accepts('a redundant narrower claim adds nothing', () =>
  E.claimsEquivalent([claim('ALLOW', [])], [claim('ALLOW', []), claim('ALLOW', ['x'])]));
accepts('different keys are independent claims', () =>
  E.claimsEquivalent([claim('ALLOW', [], [], 'k'), claim('ALLOW', [], [], 'j')],
    [claim('ALLOW', [], [], 'j'), claim('ALLOW', [], [], 'k')]));
accepts('a budgeted reply may withhold claims when it says so', () =>
  E.budgetAcceptable({ claims: [claim('ALLOW', []), claim('ALLOW', ['x'])], descendantsOmitted: false },
    { claims: [claim('ALLOW', [])], descendantsOmitted: true }));
accepts('opaque fields are equal when unchanged', () =>
  E.opaqueRelation({ snapshotToken: 'T1' }, { snapshotToken: 'T1' }, 'snapshotToken', 'unchanged'));
accepts('opaque fields must change when policy changes', () =>
  E.opaqueRelation({ snapshotToken: 'T1' }, { snapshotToken: 'T2' }, 'snapshotToken', 'changed'));

// --- rejection: spec violations -----------------------------------------------
rejects('a dropped hole widens the claim', () =>
  E.claimsEquivalent([claim('ALLOW', [])], [claim('ALLOW', [], [['x']])]));
rejects('an extra region is not equivalent', () =>
  E.claimsEquivalent([claim('ALLOW', [])], [claim('ALLOW', []), claim('ALLOW', ['y'], [], 'j')]));
rejects('ALLOW is not DENY', () =>
  E.claimsEquivalent([claim('ALLOW', [])], [claim('DENY', [])]));
rejects('opaque reuse across a policy change is a violation', () =>
  E.opaqueRelation({ snapshotToken: 'T1' }, { snapshotToken: 'T1' }, 'snapshotToken', 'changed'));
rejects('withholding without descendantsOmitted is not acceptable', () =>
  E.budgetAcceptable({ claims: [claim('ALLOW', ['y'])], descendantsOmitted: false },
    { claims: [claim('ALLOW', ['x'])], descendantsOmitted: false }));

// --- mutant checkers: each must disagree on at least one negative case --------
const prefix = E.prefix;
const coveredIgnoringHoles = (claims, name) => claims.some((c) => prefix(c.path, name));
const mutants = {
  'hole-blind': {
    equivalent: (a, b) => {
      const names = [...new Set([...a, ...b].flatMap((c) => [c.path, ...c.holes, [...c.path, '§fresh']]))];
      return names.every((n) => coveredIgnoringHoles(a, n) === coveredIgnoringHoles(b, n));
    }
  },
  'kind-blind': {
    equivalent: (a, b) => E.claimsEquivalent(a.map((c) => ({ ...c, kind: 'ALLOW' })), b.map((c) => ({ ...c, kind: 'ALLOW' })))
  },
  'budget-blind': {
    budgetAcceptable: (full, budgeted) => E.claimsEquivalent(full.claims, budgeted.claims)
  }
};

let failures = 0;
for (const c of cases) {
  let got;
  try { got = c.fn(); } catch (error) { got = 'ERROR ' + error.message; }
  if (got !== c.want) { failures++; console.error(`FAIL ${c.name}: want ${c.want}, got ${got}`); }
  else console.log(`${c.want ? 'accept' : 'reject'} ${c.name}`);
}

assert.equal(mutants['hole-blind'].equivalent([claim('ALLOW', [])], [claim('ALLOW', [], [['x']])]), true,
  'the hole-blind mutant is expected to wrongly accept the dropped-hole case');
assert.equal(mutants['kind-blind'].equivalent([claim('ALLOW', [])], [claim('DENY', [])]), true,
  'the kind-blind mutant is expected to wrongly accept the ALLOW/DENY case');
assert.equal(mutants['budget-blind'].budgetAcceptable(
  { claims: [claim('ALLOW', []), claim('ALLOW', ['x'])], descendantsOmitted: false },
  { claims: [claim('ALLOW', ['y'])], descendantsOmitted: true }), false,
  'the budget-blind mutant is expected to wrongly reject a declared withholding');
console.log('mutants: hole-blind, kind-blind and budget-blind each wrongly accept a case the specification rejects');

if (failures) throw new Error(`${failures} case(s) disagreed with the specification`);
console.log('equivalence tests: all cases match the specification');
