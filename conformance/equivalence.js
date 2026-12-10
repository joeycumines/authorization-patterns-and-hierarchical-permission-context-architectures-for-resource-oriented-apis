#!/usr/bin/env node
'use strict';

/*
 * Canonical acceptance relations for permission contexts (§3.5 coarsening,
 * §3.6 regions and twins, §4.1 sparse contexts, §4.4 UNLOADED).
 *
 * Exact where the specification is exact; set-valued where it permits
 * representational choice. A region is a scope minus holes (names below a hole
 * are excluded). Claims of the same key and kind are compared by the set of
 * names they cover, never by their spelling.
 */

const prefix = (p, t) => p.length <= t.length && p.every((v, i) => v === t[i]);
const strictPrefix = (p, t) => p.length < t.length && prefix(p, t);

const normalizeHoles = (holes) => [...new Set((holes || []).map((h) => JSON.stringify(h)))]
  .map((h) => JSON.parse(h))
  .sort((a, b) => (a.join('/') < b.join('/') ? -1 : a.join('/') > b.join('/') ? 1 : 0));

const covers = (claim, name) => prefix(claim.path, name) && !(claim.holes || []).some((h) => prefix(h, name));

// Two regions (scope minus holes) share a name iff one scope contains the other
// and neither region's holes remove the deeper scope. Names are unbounded, so a
// scope that is not itself a hole always has an extension left.
function regionIntersects(a, b) {
  let outer, inner;
  if (prefix(a.path, b.path)) { outer = a; inner = b; }
  else if (prefix(b.path, a.path)) { outer = b; inner = a; }
  else return false;
  if ((outer.holes || []).some((h) => prefix(h, inner.path))) return false;
  if ((inner.holes || []).some((h) => prefix(h, inner.path) && prefix(inner.path, h))) return false;
  return true;
}

// Names(a) ⊆ Names(b): b's scope must contain a's scope, and no hole of b may
// cut into a.
function regionSubset(a, b) {
  if (!prefix(b.path, a.path)) return false;
  return !(b.holes || []).some((h) => regionIntersects(a, { path: h, holes: [] }));
}

function sameRegion(a, b) {
  return regionSubset(a, b) && regionSubset(b, a);
}

function coveredBy(claims, name) {
  return (claims || []).some((c) => prefix(c.path, name) && !(c.holes || []).some((h) => prefix(h, name)));
}

const FRESH = '\u0000fresh';

// Membership in a scope-minus-holes union changes only at the prefixes that
// appear as a scope or hole. Testing every such prefix and its extension by one
// fresh segment therefore decides equality of the covered name sets exactly.
function representatives(sides) {
  const boundaries = [];
  for (const claims of sides) for (const c of claims || []) {
    boundaries.push(c.path);
    for (const h of c.holes || []) boundaries.push(h);
  }
  const bases = new Set();
  for (const p of boundaries) for (let i = 0; i <= p.length; i++) bases.add(JSON.stringify(p.slice(0, i)));
  const names = [];
  for (const key of bases) {
    const base = JSON.parse(key);
    names.push(base, [...base, FRESH]);
  }
  return names;
}

function byGroup(claims) {
  const map = new Map();
  for (const c of claims || []) {
    const k = c.key + '\u0000' + c.kind;
    if (!map.has(k)) map.set(k, []);
    map.get(k).push(c);
  }
  return map;
}

// Names(a) subset of Names(b) within one key and kind.
function groupSubset(a, b) {
  for (const name of representatives([a, b])) if (coveredBy(a, name) && !coveredBy(b, name)) return false;
  return true;
}

function claimsSubset(a, b) {
  const gb = byGroup(b);
  for (const [k, xs] of byGroup(a)) if (!groupSubset(xs, gb.get(k) || [])) return false;
  return true;
}

// Set-valued claim acceptance: the two claim lists cover the same names per key
// and kind. A merged claim and its split pieces are equivalent; a dropped hole
// or a changed kind is not.
function claimsEquivalent(a, b) {
  return claimsSubset(a, b) && claimsSubset(b, a);
}

// Opaque fields are equality-only (§4.1): never parsed, only compared.
const OPAQUE = ['snapshotToken', 'descriptorEtag', 'subjectContextId'];

function maskOpaque(value, fields = OPAQUE) {
  const masked = {};
  for (const [k, v] of Object.entries(value || {})) masked[k] = fields.includes(k) ? '<opaque>' : v;
  return masked;
}

// Opaque-field relational assertion: equal iff the run is the same snapshot;
// required change iff the underlying policy or descriptors changed (§3.7/§3.8).
function opaqueRelation(before, after, field, expected) {
  if (expected === 'unchanged') return before[field] === after[field];
  if (expected === 'changed') return before[field] !== after[field];
  throw new Error('opaque relation must be changed or unchanged');
}

// A budget may withhold claims; withholding is never a denial (§4.1). A reply
// that omits more claims is acceptable only when it says so.
function budgetAcceptable(full, budgeted) {
  if (budgeted.descendantsOmitted !== true) return claimsEquivalent(full.claims, budgeted.claims);
  return claimsSubset(budgeted.claims, full.claims);
}

module.exports = {
  prefix, strictPrefix, normalizeHoles, covers, regionIntersects, regionSubset, sameRegion,
  claimsSubset, claimsEquivalent, maskOpaque, opaqueRelation, budgetAcceptable, OPAQUE,
};
