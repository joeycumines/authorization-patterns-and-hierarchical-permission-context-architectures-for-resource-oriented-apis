#!/usr/bin/env node
'use strict';

/*
 * Redaction gate for stateful conformance traces (index.html 3.6, 4.4).
 *
 * A trace may carry only synthetic material: a reserved service domain,
 * symbolic resource IDs (or the `-` redaction marker), and short symbolic
 * subjects and opaque tokens. Anything that could be a production identifier
 * (an email, a UUID, a JWT, a long opaque token, a real customer domain) is
 * refused before the trace can be committed or replayed. Private scopes leak
 * through exactly this channel: a scope segment that is not symbolic is an
 * unredacted name.
 *
 * Usage: node conformance/traces/redaction-gate.js <trace.json> [...]
 */

const fs = require('node:fs');

const RESERVED_TLDS = ['.example', '.internal', '.test', '.invalid', '.localhost'];
// Collection literals and symbolic IDs used by the fixtures: `widgets`, `w1`, `A`.
const SYMBOLIC_SEGMENT = /^(?:-|[A-Z][0-9]{0,3}|[a-z][a-z0-9]{0,7})$/;

function serviceOk(value) {
  return typeof value === 'string' && value.length > 0 &&
    (value === 'localhost' || RESERVED_TLDS.some((tld) => value.endsWith(tld)));
}

/* A single opaque value that could identify a real subject, session, or token. */
function opaqueProblem(value) {
  if (typeof value !== 'string') return 'not a string';
  if (value.length > 64) return 'longer than 64 characters';
  if (value.includes('@')) return 'looks like an email or principal';
  if (/^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-/i.test(value)) return 'looks like a UUID';
  if (value.startsWith('eyJ')) return 'looks like a JWT';
  if (/^[A-Za-z0-9+/_-]{20,}={0,2}$/.test(value)) return 'looks like a long encoded token';
  return null;
}

function nameProblem(name) {
  if (typeof name !== 'string') return 'a resource name must be a string';
  if (name === '') return null;
  for (const segment of name.split('/')) {
    if (!SYMBOLIC_SEGMENT.test(segment)) return `segment ${JSON.stringify(segment)} is not symbolic or redacted`;
  }
  return null;
}

function walk(value, where, problems) {
  if (Array.isArray(value)) { value.forEach((v, i) => walk(v, `${where}[${i}]`, problems)); return; }
  if (!value || typeof value !== 'object') return;
  for (const [key, child] of Object.entries(value)) {
    const at = `${where}.${key}`;
    if (['subjectContextId', 'session'].includes(key) && typeof child === 'string') {
      const problem = opaqueProblem(child);
      if (problem) problems.push(`${at}: subject ${JSON.stringify(child)} ${problem}`);
    } else if (['snapshotToken', 'descriptorEtag', 'minToken', 'token'].includes(key) && typeof child === 'string') {
      const problem = opaqueProblem(child);
      if (problem) problems.push(`${at}: token ${JSON.stringify(child)} ${problem}`);
    } else if (['resource', 'collection'].includes(key) && typeof child === 'string') {
      const problem = nameProblem(child);
      if (problem) problems.push(`${at}: ${problem}`);
    }
    walk(child, at, problems);
  }
}

function problems(trace) {
  const out = [];
  if (!trace || typeof trace !== 'object') return ['the trace is not an object'];
  if (!serviceOk(trace.service)) out.push(`service ${JSON.stringify(trace.service)} is not a reserved-domain name`);
  walk(trace.events ?? [], 'events', out);
  walk(trace.queries ?? [], 'queries', out);
  return out;
}

module.exports = { problems, serviceOk, nameProblem, opaqueProblem };

if (require.main === module) {
  let bad = 0;
  for (const file of process.argv.slice(2)) {
    const trace = JSON.parse(fs.readFileSync(file, 'utf8'));
    const found = problems(trace);
    if (found.length) { bad++; console.error(`REJECT ${file}`); for (const p of found) console.error('  ' + p); }
    else console.log(`ACCEPT ${file}`);
  }
  if (bad) process.exitCode = 1;
}
