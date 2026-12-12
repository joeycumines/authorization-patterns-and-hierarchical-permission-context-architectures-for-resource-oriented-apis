#!/usr/bin/env node
'use strict';

/*
 * Drift and consistency gate for the normative complexity limits
 * (index.html §4.4 "Complexity and size limits" and conformance/limits-table.json).
 *
 * - the machine-readable table is structurally sound (unique names, positive
 *   safe integers, known layers);
 * - index.html's normative table states exactly the same names, values, and
 *   layers, in the same order;
 * - a PIXIT never widens a limit.
 */

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');
const table = require('./limits-table.json');

assert.equal(table.specVersion, 'v1.8');
assert.ok(typeof table.rule === 'string' && table.rule.length > 0);
assert.ok(typeof table.regexDisposition === 'string' && table.regexDisposition.length > 0);
const names = new Set();
for (const limit of table.limits) {
  assert.match(limit.name, /^[a-z][A-Za-z0-9]*(\.[A-Za-z][A-Za-z0-9]*)+$/, `limit name ${limit.name}`);
  assert.ok(!names.has(limit.name), `duplicate limit ${limit.name}`);
  names.add(limit.name);
  assert.ok(Number.isSafeInteger(limit.maximum) && limit.maximum > 0, `limit ${limit.name} maximum`);
  assert.ok(['parser', 'application'].includes(limit.layer), `limit ${limit.name} layer`);
  assert.ok(typeof limit.bounds === 'string' && limit.bounds.length > 0, `limit ${limit.name} bounds`);
}
assert.ok(names.has('fds.maxBytes') && names.has('request.maxBytes'), 'parser-layer caps are present');
assert.ok(!names.has('predicate.maxRegexLength'), 'no numeric regex cap: regexes are ruled absent, not bounded');

// The normative prose table must state exactly these limits.
const html = fs.readFileSync(path.join(__dirname, '..', 'index.html'), 'utf8');
const caption = html.indexOf('Normative complexity and size limits');
assert.ok(caption >= 0, 'index.html has no normative limits table');
const region = html.slice(caption, html.indexOf('</table>', caption));
const rows = [...region.matchAll(/<tr><td><code>([^<]+)<\/code><\/td><td>(\d+)(?: \([^)]*\))?<\/td><td>([a-z]+)<\/td>/g)];
assert.equal(rows.length, table.limits.length, 'index.html and limits-table.json disagree on the number of limits');
for (const [i, [, name, value, layer]] of rows.entries()) {
  const limit = table.limits[i];
  assert.equal(name, limit.name, `row ${i} name`);
  assert.equal(Number(value), limit.maximum, `row ${i} (${name}) value`);
  assert.equal(layer, limit.layer, `row ${i} (${name}) layer`);
}
assert.ok(html.includes('no user-supplied regular expression'), 'the regex disposition is stated in prose');

// A PIXIT narrows a run limit; it never widens the implementation cap.
const capOf = (name) => table.limits.find((l) => l.name === name).maximum;
const examples = path.join(__dirname, 'examples', 'valid');
for (const file of fs.readdirSync(examples).filter((f) => f.startsWith('pixit') && f.endsWith('.json'))) {
  const pixit = JSON.parse(fs.readFileSync(path.join(examples, file), 'utf8'));
  if (pixit.limits?.maxInputBytes !== undefined) {
    assert.ok(pixit.limits.maxInputBytes <= capOf('request.maxBytes'),
      `${file}: maxInputBytes widens request.maxBytes`);
  }
}

console.log(`limits: ${table.limits.length} caps agree between index.html and limits-table.json; PIXIT narrows only`);
