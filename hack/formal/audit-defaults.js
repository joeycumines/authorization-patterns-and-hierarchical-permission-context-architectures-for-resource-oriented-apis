#!/usr/bin/env node
'use strict';

/*
 * Fail-closed default audit (Task 2): every Option.getD and Except/Option
 * toOption in the executable Lean model must be classified as fail-closed.
 *
 * Theorem and example bodies are proof terms, not runtime fallbacks, and are
 * skipped. Each remaining occurrence is matched against
 * formal/defaults-allowlist.json; an unclassified occurrence fails.
 *
 * Usage: node hack/formal/audit-defaults.js
 */

const assert = require('node:assert/strict');
const fs = require('node:fs');
const path = require('node:path');

const formal = path.resolve(__dirname, '../../formal');
const allowlist = JSON.parse(fs.readFileSync(path.join(formal, 'defaults-allowlist.json'), 'utf8'));
const modules = allowlist.modules;
assert.ok(Array.isArray(modules) && modules.length, 'defaults-allowlist.json must name the audited modules');

// A declaration starts at column 0 with an optional modifier and keyword.
const declaration = /^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*(def|theorem|lemma|abbrev|structure|inductive|class|instance|example|axiom|opaque)\b/;
const executable = new Set(['def', 'abbrev', 'instance']);

const sites = [];
for (const name of modules) {
  const lines = fs.readFileSync(path.join(formal, 'Authz', name), 'utf8').split('\n');
  let kind = null;
  for (const [i, line] of lines.entries()) {
    const start = declaration.exec(line);
    if (start) kind = start[1];
    if (!executable.has(kind)) continue;
    for (const match of line.matchAll(/\.(getD|toOption)\b/g)) {
      sites.push({ file: 'Authz/' + name, line: i + 1, code: line.trim(), fallback: match[1] });
    }
    if (/\|\s*_\s*=>/.test(line)) sites.push({ file: 'Authz/' + name, line: i + 1, code: line.trim(), fallback: 'wildcard' });
  }
}

const matches = (site, entry) => entry.file === site.file &&
  (entry.code === undefined || site.code.includes(entry.code)) && site.fallback === entry.fallback;
const unclassified = sites.filter((site) => !allowlist.allowed.some((entry) => matches(site, entry)));
const stale = allowlist.allowed.filter((entry) => !sites.some((site) => matches(site, entry)));
assert.equal(unclassified.length, 0, 'unclassified defaults (classify as fail-closed in formal/defaults-allowlist.json):\n' +
  unclassified.map((s) => `${s.file}:${s.line}: ${s.code}`).join('\n'));
assert.equal(stale.length, 0, 'defaults-allowlist.json entries no longer match a site:\n' +
  stale.map((e) => `${e.file}: ${e.code ?? e.fallback}`).join('\n'));
console.log(`defaults audit: ${sites.length} executable getD/toOption sites, all classified fail-closed across ${modules.length} modules`);
