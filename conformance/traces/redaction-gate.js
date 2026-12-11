#!/usr/bin/env node
'use strict';

/*
 * Redaction gate for stateful conformance traces (index.html 3.6, 4.4).
 *
 * A trace may carry only synthetic material. The gate walks the whole trace and
 * enforces, per field it can identify:
 *   - `service` (everywhere): a reserved example domain (or localhost);
 *   - `session` / `subjectContextId`: a short synthetic subject (no email,
 *     UUID, JWT, or long encoded token);
 *   - `snapshotToken` / `descriptorEtag` / `minToken` / `token`: a short
 *     synthetic opaque token;
 *   - `resource` / `collection`, path arrays (`path`, `q`), holes, and Atom
 *     pattern literals: symbolic segments or the `-` redaction marker;
 *   - `keys` entries: a permission key (`plural.operation`) and symbolic Atom
 *     variables.
 * A value that fails is an unredacted production identifier or private scope.
 * `calibration()` returns examples that must be rejected, so the gate cannot
 * silently regress to accepting everything.
 */

const fs = require('node:fs');

const RESERVED_TLDS = ['.example', '.internal', '.test', '.invalid', '.localhost'];
// Collection literals and symbolic IDs used by the fixtures: `widgets`, `w1`, `A`.
const SYMBOLIC_SEGMENT = /^(?:-|[A-Z][0-9]{0,3}|[a-z][a-z0-9]{0,7})$/;
const SYMBOLIC_VARIABLE = /^(?:_|[A-Za-z][A-Za-z0-9_]{0,15})$/;
const PERMISSION_KEY = /^[a-z][a-z0-9]*\.[a-z][A-Za-z0-9]*$/;
const PATH_ARRAY_FIELDS = new Set(['path', 'q']);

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

function pathProblems(path, where) {
  const out = [];
  if (!Array.isArray(path)) return [`${where}: a path must be an array`];
  for (const segment of path) {
    if (typeof segment !== 'string' || !SYMBOLIC_SEGMENT.test(segment))
      out.push(`${where}: segment ${JSON.stringify(segment)} is not symbolic or redacted`);
  }
  return out;
}

function walk(value, where, problems) {
  if (Array.isArray(value)) {
    value.forEach((v, i) => walk(v, `${where}[${i}]`, problems));
    return;
  }
  if (!value || typeof value !== 'object') return;
  const entries = Object.entries(value);
  // Atom forms: {lit:{value}} / {var:{name}}.
  if (entries.length === 1 && entries[0][0] === 'lit' && value.lit && typeof value.lit.value === 'string') {
    if (!SYMBOLIC_SEGMENT.test(value.lit.value))
      problems.push(`${where}.lit: segment ${JSON.stringify(value.lit.value)} is not symbolic or redacted`);
    return;
  }
  if (entries.length === 1 && entries[0][0] === 'var' && value.var && typeof value.var.name === 'string') {
    if (!SYMBOLIC_VARIABLE.test(value.var.name))
      problems.push(`${where}.var: variable ${JSON.stringify(value.var.name)} is not symbolic`);
    return;
  }
  for (const [key, child] of entries) {
    const at = `${where}.${key}`;
    if (key === 'service' && typeof child === 'string') {
      if (!serviceOk(child)) problems.push(`${at}: service ${JSON.stringify(child)} is not a reserved-domain name`);
    } else if (['session', 'subjectContextId'].includes(key) && typeof child === 'string') {
      const problem = opaqueProblem(child);
      if (problem) problems.push(`${at}: subject ${JSON.stringify(child)} ${problem}`);
    } else if (['snapshotToken', 'descriptorEtag', 'minToken', 'token'].includes(key) && typeof child === 'string') {
      const problem = opaqueProblem(child);
      if (problem) problems.push(`${at}: token ${JSON.stringify(child)} ${problem}`);
    } else if (['resource', 'collection'].includes(key) && typeof child === 'string') {
      const problem = nameProblem(child);
      if (problem) problems.push(`${at}: ${problem}`);
    } else if (PATH_ARRAY_FIELDS.has(key) && Array.isArray(child)) {
      problems.push(...pathProblems(child, at));
    } else if (key === 'holes' && Array.isArray(child)) {
      for (const [i, hole] of child.entries()) if (Array.isArray(hole)) problems.push(...pathProblems(hole, `${at}[${i}]`));
    } else if (key === 'keys' && Array.isArray(child)) {
      for (const [i, entry] of child.entries()) {
        if (typeof entry === 'string') {
          if (!PERMISSION_KEY.test(entry)) problems.push(`${at}[${i}]: ${JSON.stringify(entry)} is not a permission key`);
        } else if (Array.isArray(entry) && entry.length) {
          if (!PERMISSION_KEY.test(entry[0])) problems.push(`${at}[${i}][0]: ${JSON.stringify(entry[0])} is not a permission key`);
          for (const atom of entry.slice(1)) walk(atom, `${at}[${i}]`, problems);
        }
      }
    }
    walk(child, at, problems);
  }
}

function problems(trace) {
  if (!trace || typeof trace !== 'object') return ['the trace is not an object'];
  const out = [];
  walk(trace, 'trace', out);
  return out;
}

/* Examples the gate must reject; each one plants one leak class. */
function calibration() {
  const base = { service: 'widgets.example', session: 's',
    keys: [['widgets.get', [[{ lit: { value: 'widgets' } }, { var: { name: '_' } }]]]],
    events: [{ kind: 'receive', ticket: { session: 's', generation: 0, maxProfile: 'PROFILE_SCOPED_CLAIMS' },
      reply: { service: 'widgets.example', descriptorEtag: 'e', subjectContextId: 'alice', snapshotToken: 'T1',
        expireTime: '2099-01-01T00:00:00Z', profile: 'PROFILE_SCOPED_CLAIMS', keySets: [],
        contexts: [{ anchor: { resource: 'widgets/w1' },
          claims: [{ keySet: 1, kind: 'ALLOW', scope: { resource: 'widgets/w1' }, path: ['widgets'], holes: [] }] }] },
      now: 1 }],
    queries: [{ key: 'widgets.get', q: ['widgets', 'w1'], now: 1 }] };
  const withReply = (change) => ({ ...base, events: [{ ...base.events[0], reply: { ...base.events[0].reply, ...change } }] });
  return [
    ['baseline', base, false],
    ['email subject', { ...base, session: 'alice@corp.example.com' }, true],
    ['real service', { ...base, service: 'widgets.acme.com' }, true],
    ['reply service', withReply({ service: 'widgets.acme.com' }), true],
    ['uuid scope', withReply({ contexts: [{ anchor: { resource: 'widgets/re2f8a1c0-1234-5678-9abc-0123456789ab' }, claims: [] }] }), true],
    ['customer key', { ...base, keys: [['acme.customer.secret', []]] }, true],
    ['query path', { ...base, queries: [{ key: 'widgets.get', q: ['customers', 'acme-corp'], now: 1 }] }, true],
    ['claim path', withReply({ contexts: [{ anchor: { resource: 'widgets/w1' },
      claims: [{ keySet: 1, kind: 'ALLOW', scope: { resource: 'widgets/w1' }, path: ['customers', 'acme-corp'] }] }] }), true],
    ['jwt token', withReply({ snapshotToken: 'eyJhbGciOiJIUzI1NiJ9' }), true],
    ['opaque atom literal', { ...base, keys: [['widgets.get', [[{ lit: { value: 'acme-corporation-9f8e7d6c' } }]]]] }, true]
  ];
}

module.exports = { problems, calibration, serviceOk, nameProblem, opaqueProblem };

if (require.main === module) {
  let bad = 0;
  for (const [label, trace, mustReject] of calibration()) {
    const found = problems(trace);
    if (mustReject !== (found.length > 0)) { bad++; console.error(`CALIBRATION FAIL ${label}: ${JSON.stringify(found)}`); }
  }
  for (const file of process.argv.slice(2)) {
    const trace = JSON.parse(fs.readFileSync(file, 'utf8'));
    const found = problems(trace);
    if (found.length) { bad++; console.error(`REJECT ${file}`); for (const p of found) console.error('  ' + p); }
    else console.log(`ACCEPT ${file}`);
  }
  if (bad) process.exitCode = 1;
}
