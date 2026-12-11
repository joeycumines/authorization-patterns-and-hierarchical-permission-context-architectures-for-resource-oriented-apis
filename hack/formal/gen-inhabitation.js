#!/usr/bin/env node
'use strict';
/* Audit manifest-theorem inhabitation classification in memory (no generated file).
 *
 * The witness map comes from the artifact: a `demo*` theorem in
 * formal/Authz/Inhabitation.lean witnesses a T1-T6 theorem when it invokes it. A
 * witness declared with top-level binders is labelled general, because it is an
 * application scheme (∀-quantified) rather than a closed concrete instance.
 *
 * Every other row is classified from the premises of its extracted signature
 * (the part before the final top-level colon), never from its conclusion.
 *
 * Usage: gen-inhabitation.js [--audit] [--digests [--check]]
 * Node port of the deleted Python generator (digests byte-identical;
 * the generated INHABITATION.md checklist was deleted as pointless
 * meta-generation — classification is computed in memory and printed).
 * Classification semantics move to kernel-extracted labels under the
 * vacuity-control task.
 */
const fs = require('fs');
const crypto = require('crypto');

const FORMAL = 'formal';
const DIGESTS = 'docs/security/theorem-digests.json';

const CLASSES = ['WellFormed', 'admissible', 'ValidKeyDomains', 'CanonicalFields', 'ValidMappings', 'ProducedState',
  'DownwardMonotone', 'SelectionFloor', 'SerialsBounded', 'RootFresh', 'Nameable', 'Facts.Extends',
  'RequestAllowed', 'RequestDenied', 'RootReply.complete'];
const BLOCKED = ['ConformingReply', 'ConformingEvent', 'RevisionBarrier', 'RootRevisionBarrier', 'RootFencedTrace',
  'RootConformingReply', 'decodeSnapshotToken'];
const MERGE = ['regionAllowed', 'regionClaims', 'projectKey', 'mergeCells', 'usableRegions', 'queryPermissionContexts',
  'requestedNames', 'effectiveMask'];
const JSONSTUCK = ['readAuthorized', 'written', 'bindResourceLookup', 'completeResourceLookup', 'serverBindings',
  'requestField', 'offerRequest', 'handleResourceRequest', 'requirementsFor'];
const ROW_BLOCKED = {
  'Authz.universal_permit_singleton': 'private registration helpers (reflectedType)',
  'Authz.grant_policy_universal_singleton': 'private registration helpers (reflectedType)',
  'Authz.reachable_key_domain': 'private registration helpers (reflectedType)',
  'Authz.reachable_private_rules': 'private registration helpers (reflectedType)',
  'Authz.Descriptor.guarded_parents_declared': 'private registration helpers (reflectedType)',
  'Authz.coveredByParent_sound': 'List.mergeSort',
  'Authz.batch_parent_authorizes_without_rows': 'List.mergeSort',
  'Authz.grantShaped_publishes_after_absorption': 'List.mergeSort',
  'Authz.projection_no_mixed_overlap': 'List.mergeSort',
  'Authz.batch_ok_has_active_permission': 'Json decoding / Except equality',
  'Authz.batch_ok_hoisted_fields_match': 'Json decoding / Except equality',
  'Authz.method_partial_offer_authorizes': 'Json decoding / Except equality',
  'Authz.GroupedReply.canonical_claim_in_table': 'Json decoding / Except equality',
  'Authz.checkTarget_row_complete': 'Except has no DecidableEq'
};
const DATA_ONLY = new Set(['Authz.trace_preserves_service', 'Authz.sign_in_clears_history']);
const OPEN_BRACKETS = '([{⟨';
const CLOSE_BRACKETS = ')]}⟩';

function signatures() {
  const manifest = JSON.parse(fs.readFileSync(FORMAL + '/sync-manifest.json', 'utf8'));
  const theorems = Object.values(manifest.theorems).flat();
  const files = fs.readdirSync(FORMAL + '/Authz')
    .filter((f) => f.endsWith('.lean')).sort().map((f) => FORMAL + '/Authz/' + f);
  files.push(FORMAL + '/Main.lean', FORMAL + '/Authz.lean');
  const texts = new Map(files.map((f) => [f, fs.readFileSync(f, 'utf8')]));

  function escapeRegExp(s) { return s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&'); }
  function extract(src, name) {
    const re = new RegExp('\\btheorem\\s+(?:[A-Za-z_]\\w*\\.)*' + escapeRegExp(name) + '\\b', 'g');
    let m;
    while ((m = re.exec(src)) !== null) {
      let i = m.index + m[0].length;
      let depth = 0;
      let out = '';
      while (i < src.length) {
        const ch = src[i];
        if (OPEN_BRACKETS.includes(ch)) depth += 1;
        else if (CLOSE_BRACKETS.includes(ch)) depth -= 1;
        if (depth === 0 && src.startsWith(':=', i)) break;
        out += ch;
        i += 1;
      }
      return out.replace(/\s+/g, ' ').trim();
    }
    return null;
  }

  const out = new Map();
  for (const t of theorems) {
    const n = t.split('.').pop();
    for (const [f, src] of texts) {
      void f;
      const sig = extract(src, n);
      if (sig !== null) { out.set(t, sig); break; }
    }
  }
  return [theorems, out];
}

function witnesses() {
  const source = fs.readFileSync(FORMAL + '/Authz/Inhabitation.lean', 'utf8');
  const decls = source.split(/\n(?=(?:private\s+)?(?:theorem|def|structure)\s)/);
  const out = new Map();
  for (const decl of decls) {
    const m = decl.match(/^(?:private\s+)?(?:theorem|def|structure)\s+(\w+)/);
    if (!m || !m[1].startsWith('demo')) continue;
    const name = m[1];
    const rest = decl.slice(m[0].length);
    let depth = 0;
    let general = false;
    for (let i = 0; i < rest.length; i++) {
      const ch = rest[i];
      if (OPEN_BRACKETS.includes(ch)) {
        if (depth === 0 && (ch === '(' || ch === '{')) general = true;
        depth += 1;
      } else if (CLOSE_BRACKETS.includes(ch)) {
        depth -= 1;
      } else if (ch === ':' && depth === 0) {
        break;
      }
    }
    const idents = new Set(decl.match(/[A-Za-z_][A-Za-z0-9_?]*/g) || []);
    out.set(name, [idents, general]);
  }
  return out;
}

function splitPremises(sig) {
  let depth = 0;
  let cut = null;
  for (let i = 0; i < sig.length; i++) {
    const ch = sig[i];
    if (OPEN_BRACKETS.includes(ch)) depth += 1;
    else if (CLOSE_BRACKETS.includes(ch)) depth -= 1;
    else if (ch === ':' && depth === 0) cut = i;
  }
  return cut !== null ? [sig.slice(0, cut), sig.slice(cut + 1)] : [sig, ''];
}

function groups(text) {
  const out = [];
  let depth = 0;
  let start = null;
  for (let i = 0; i < text.length; i++) {
    const ch = text[i];
    if (OPEN_BRACKETS.includes(ch)) {
      if (depth === 0) start = i;
      depth += 1;
    } else if (CLOSE_BRACKETS.includes(ch)) {
      depth -= 1;
      if (depth === 0 && start !== null) {
        out.push(text.slice(start, i + 1));
        start = null;
      }
    }
  }
  return out;
}

function groupType(g) {
  const inner = g.slice(1, -1);
  let depth = 0;
  let cut = null;
  for (let i = 0; i < inner.length; i++) {
    const ch = inner[i];
    if (OPEN_BRACKETS.includes(ch)) depth += 1;
    else if (CLOSE_BRACKETS.includes(ch)) depth -= 1;
    else if (ch === ':' && depth === 0) { cut = i; break; }
  }
  return cut !== null ? inner.slice(cut + 1).trim() : inner.trim();
}

function isProp(t) {
  return ['=', '≠', '∈', '→', '↔', '<+:', 'Prop'].some((w) => t.includes(w)) ||
    [...CLASSES, ...BLOCKED].some((k) => t.includes(k));
}

function build() {
  const [theorems, sigs] = signatures();
  const demos = witnesses();
  const short = new Map();
  for (const t of theorems) {
    const key = t.split('.').pop();
    if (!short.has(key)) short.set(key, []);
    short.get(key).push(t);
  }
  const witness = new Map();
  for (const [name, [idents, general]] of demos) {
    for (const ident of idents) {
      const owners = short.get(ident) || [];
      if (owners.length === 1 && !witness.has(owners[0])) witness.set(owners[0], [name, general]);
    }
  }
  const out = { 'WITNESSED-CLASS': [], 'DATA-ONLY': [], 'KERNEL-STUCK': [], 'BLOCKED': [], 'OPEN': [] };
  for (const t of theorems) {
    const sig = sigs.get(t) || '';
    if (witness.has(t)) {
      const [name, general] = witness.get(t);
      out['WITNESSED-CLASS'].push('- `' + t + '` [' + (general ? 'witness ∀-general' : 'witness') + ': `' + name + '`]' );
      continue;
    }
    if (Object.prototype.hasOwnProperty.call(ROW_BLOCKED, t)) {
      out['BLOCKED'].push('- `' + t + '` [needs ' + ROW_BLOCKED[t] + '; the kernel cannot reduce it]');
      continue;
    }
    if (DATA_ONLY.has(t)) {
      out['DATA-ONLY'].push('- `' + t + '`');
      continue;
    }
    const [premises] = splitPremises(sig);
    const types = groups(premises).map(groupType);
    const propTypes = types.filter(isProp);
    if (!propTypes.length) {
      out['DATA-ONLY'].push('- `' + t + '`');
      continue;
    }
    const joined = propTypes.join(' ');
    function basis(markers) {
      for (let x of propTypes) {
        if (markers.some((k) => x.includes(k))) {
          x = x.trim().split(/\s+/).join(' ');
          const cps = [...x];
          return cps.length <= 130 ? x : cps.slice(0, 127).join('') + '...';
        }
      }
      return '';
    }
    if (BLOCKED.some((k) => joined.includes(k))) {
      out['BLOCKED'].push('- `' + t + '` [kernel-stuck: `String.splitOnAux` is @[irreducible]; premise `' + basis(BLOCKED) + '`]');
    } else if (MERGE.some((k) => joined.includes(k))) {
      out['KERNEL-STUCK'].push('- `' + t + '` [kernel-stuck: `List.mergeSort` is @[irreducible]; premise `' + basis(MERGE) + '`]');
    } else if (JSONSTUCK.some((k) => joined.includes(k))) {
      out['KERNEL-STUCK'].push('- `' + t + '` [kernel-stuck: Json decoding does not reduce; premise `' + basis(JSONSTUCK) + '`]');
    } else if (CLASSES.some((k) => joined.includes(k))) {
      out['WITNESSED-CLASS'].push('- `' + t + '` [precondition class witnessed]');
    } else {
      out['OPEN'].push('- `' + t + '`');
    }
  }
  const counts = {};
  for (const k of Object.keys(out)) counts[k] = out[k].length;
  return [counts, theorems.filter((t) => !sigs.has(t))];
}

function digests(args) {
  const [theorems, sigs] = signatures();
  const digestMap = {};
  for (const t of [...theorems].sort()) {
    digestMap[t] = crypto.createHash('sha256').update(sigs.get(t) || '', 'utf8').digest('hex');
  }
  const data = { algorithm: 'sha256', digests: digestMap };
  const text = JSON.stringify(data, null, 2) + '\n';
  if (args[0] === '--check') {
    let current;
    try {
      current = fs.readFileSync(DIGESTS, 'utf8');
    } catch {
      console.log(DIGESTS + ' is missing; run node hack/formal/gen-inhabitation.js --digests');
      return 1;
    }
    if (current !== text) {
      console.log('theorem statement digests are stale: a theorem statement or premise changed; ' +
        'review the assurance ledger, then run node hack/formal/gen-inhabitation.js --digests');
      return 1;
    }
    console.log('theorem statement digests match the sources');
    return 0;
  }
  fs.writeFileSync(DIGESTS, text);
  console.log('wrote ' + DIGESTS);
  return 0;
}

function main(args) {
  if (args[0] === '--digests') return digests(args.slice(1));
  const [counts, missing] = build();
  if (missing.length) {
    console.log('manifest theorems without extractable Lean signatures: ' + missing.join(', '));
    return 1;
  }
  console.log('all manifest theorems classified in memory (' + JSON.stringify(counts) + ')');
  return 0;
}

process.exitCode = main(process.argv.slice(2));
