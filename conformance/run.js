#!/usr/bin/env node
'use strict';

/*
 * Minimal conformance runner over the static corpus.
 *
 *   node conformance/run.js --adapter "<command>" --pics <pics.json>
 *        [--corpus <dir>] [--timeout <ms>] [--max-input <bytes>] [--json]
 *
 * It validates the PICS, verifies the corpus manifest before running anything,
 * filters cases to the claimed product classes and profiles (the ATS to SATS
 * step), drives the adapter over stdio, and judges each case with
 * conformance/judge.js. Resource limits: an input above --max-input is never
 * sent and is reported inconclusive, and a run that times out is bisected so
 * the hanging case(s) are reported inconclusive while the rest are still
 * judged. Exit status 1 means a case failed or the harness errored; a timeout
 * is inconclusive, never a pass.
 */

const assert = require('node:assert/strict');
const crypto = require('node:crypto');
const { spawnSync } = require('node:child_process');
const fs = require('node:fs');
const path = require('node:path');
const { judgeCase } = require('./judge.js');
const { shrink } = require('./shrink.js');
const { check, load } = require('./check.js');

const root = path.resolve(__dirname);
const defaultCorpus = path.join(root, 'corpus');

function options(argv) {
  const opts = { timeout: 60000, json: false, maxInput: null };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === '--adapter') opts.adapter = argv[++i];
    else if (a === '--pics') opts.pics = argv[++i];
    else if (a === '--corpus') opts.corpus = argv[++i];
    else if (a === '--timeout') opts.timeout = Number(argv[++i]);
    else if (a === '--max-input') opts.maxInput = Number(argv[++i]);
    else if (a === '--json') opts.json = true;
    else throw new Error('unknown argument ' + a);
  }
  if (!opts.adapter || !opts.pics) {
    throw new Error('usage: node conformance/run.js --adapter "<command>" --pics <file> [--corpus <dir>] [--timeout <ms>] [--max-input <bytes>] [--json]');
  }
  if (opts.maxInput !== null && !(Number.isSafeInteger(opts.maxInput) && opts.maxInput >= 0)) {
    throw new Error('--max-input must be a nonnegative integer number of bytes');
  }
  return opts;
}

function loadCorpus(dir) {
  const base = dir || defaultCorpus;
  const index = JSON.parse(fs.readFileSync(path.join(base, 'index.json'), 'utf8'));
  for (const [name, digest] of Object.entries(index.manifest.files)) {
    const bytes = fs.readFileSync(path.join(base, name));
    assert.equal(crypto.createHash('sha256').update(bytes).digest('hex'), digest, `corpus manifest mismatch for ${name}`);
  }
  const cases = index.shards.flatMap((s) => fs.readFileSync(path.join(base, s.path), 'utf8')
    .split('\n').filter(Boolean).map((line) => JSON.parse(line)));
  return { index, cases };
}

function applicable(c, pics) {
  const classes = (c.metadata && c.metadata.productClasses) || [];
  const profiles = (c.metadata && c.metadata.profiles) || [];
  if (classes.length && !classes.some((x) => pics.productClasses.includes(x))) return false;
  if (profiles.length && !profiles.every((x) => pics.profiles.includes(x))) return false;
  return true;
}

const line = (input) => (input != null && Object.hasOwn(input, 'raw') ? input.raw : (JSON.stringify(input) ?? 'null'));

function main(argv) {
  const opts = options(argv);
  const { document: pics, kind } = load(opts.pics);
  assert.equal(kind, 'pics.schema.json', 'the runner needs a PICS');
  const invalid = check(pics, kind);
  if (invalid.length) throw new Error('invalid PICS: ' + invalid.join('; '));

  const { cases } = loadCorpus(opts.corpus);
  const plan = [];
  const sendable = [];
  for (const c of cases) {
    if (!applicable(c, pics)) { plan.push({ c, verdict: 'not-applicable' }); continue; }
    const lines = c.acceptance === 'relational' ? [line(c.inputs.left), line(c.inputs.right)] : [line(c.inputs)];
    const size = Buffer.byteLength(lines.join('\n') + '\n');
    if (opts.maxInput !== null && size > opts.maxInput) {
      plan.push({ c, verdict: 'inconclusive', why: `the ${size}-byte input exceeds the ${opts.maxInput}-byte limit` });
      continue;
    }
    const entry = { c, lines };
    plan.push(entry);
    sendable.push(entry);
  }

  const [command, ...args] = opts.adapter.split(' ').filter(Boolean);
  // One adapter invocation normally. A timeout is bisected so the hanging
  // case(s) are reported inconclusive and every other case is still judged.
  const runBatch = (entries) => {
    if (!entries.length) return;
    const input = entries.flatMap((e) => e.lines).join('\n') + '\n';
    const run = spawnSync(command, args, { input, encoding: 'utf8', timeout: opts.timeout, maxBuffer: 64 * 1024 * 1024 });
    const timedOut = !!(run.error && run.error.code === 'ETIMEDOUT');
    if (timedOut) {
      if (entries.length === 1) { entries[0].verdict = 'inconclusive'; entries[0].why = 'timeout'; return; }
      const mid = Math.ceil(entries.length / 2);
      runBatch(entries.slice(0, mid));
      runBatch(entries.slice(mid));
      return;
    }
    const records = (run.stdout || '').trim()
      ? (run.stdout || '').trim().split('\n').map((l) => { try { return JSON.parse(l); } catch { return undefined; } })
      : [];
    let at = 0;
    for (const entry of entries) {
      const outcome = judgeCase(entry.c, records, at);
      entry.verdict = outcome.verdict;
      if (outcome.why) entry.why = outcome.why;
      at += entry.lines.length;
    }
  };
  runBatch(sendable);

  // Minimize failing inputs while the same failure persists (relational cases
  // shrink both worlds together).
  for (const p of plan) {
    if (p.verdict !== 'fail') continue;
    p.minimized = shrink(p.c.inputs, (inputs) => {
      const lines = p.c.acceptance === 'relational'
        ? [line(inputs.left), line(inputs.right)] : [line(inputs)];
      const r = spawnSync(command, args, { input: lines.join('\n') + '\n', encoding: 'utf8', timeout: opts.timeout });
      const recs = (r.stdout || '').trim()
        ? (r.stdout || '').trim().split('\n').map((l) => { try { return JSON.parse(l); } catch { return undefined; } }) : [];
      return judgeCase(p.c, recs, 0).verdict === 'fail';
    });
  }

  const summary = { pass: 0, fail: 0, skip: 0, 'not-applicable': 0, inconclusive: 0, error: 0 };
  const byGroup = {};
  for (const p of plan) {
    summary[p.verdict]++;
    const g = (byGroup[p.c.group] = byGroup[p.c.group] || { pass: 0, fail: 0 });
    if (p.verdict === 'pass') g.pass++;
    if (p.verdict === 'fail') g.fail++;
  }
  const rollup = (field) => {
    const out = {};
    for (const p of plan) {
      for (const value of (p.c.metadata && p.c.metadata[field]) || []) {
        out[value] = out[value] || {};
        out[value][p.verdict] = (out[value][p.verdict] || 0) + 1;
      }
    }
    return out;
  };
  const report = { adapter: opts.adapter, pics: opts.pics, summary, byGroup,
    byClass: rollup('productClasses'), byProfile: rollup('profiles'),
    delegated: pics.delegatedPhases || [],
    cases: plan.map((p) => ({ id: p.c.id, verdict: p.verdict, ...(p.why ? { why: p.why } : {}), ...(p.minimized ? { minimized: p.minimized } : {}) })) };
  if (opts.json) console.log(JSON.stringify(report, null, 2));
  else {
    for (const c of report.cases) if (c.verdict !== 'pass' && c.verdict !== 'not-applicable') console.log(`${c.verdict} ${c.id}${c.why ? ': ' + c.why : ''}`);
    if ((pics.delegatedPhases || []).length) console.log('delegated phases: ' + pics.delegatedPhases.join(', '));
    console.log(JSON.stringify(summary));
  }
  if (summary.fail || summary.error) process.exitCode = 1;
}

try { main(process.argv.slice(2)); } catch (error) { console.error(error.message); process.exitCode = 1; }
