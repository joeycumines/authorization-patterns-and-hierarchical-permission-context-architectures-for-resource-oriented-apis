'use strict';

const assert = require('node:assert/strict');
const fs = require('node:fs');
const os = require('node:os');
const path = require('node:path');
const crypto = require('node:crypto');
const { spawnSync } = require('node:child_process');
const { extractModel } = require('../load-model');
const mutations = require('./mutations');

const root = path.resolve(__dirname, '../..');
const formal = path.join(root, 'formal');
const filename = path.join(formal, 'sync-manifest.json');
const sha = data => crypto.createHash('sha256').update(data).digest('hex');
const read = file => fs.readFileSync(file, 'utf8');
function sourceFiles() {
  return ['Authz.lean', 'Main.lean', ...fs.readdirSync(path.join(formal, 'Authz'))
  .filter(name => name.endsWith('.lean')).sort().map(name => 'Authz/' + name)];
}
function sourceText() { return sourceFiles().map(name => [name, read(path.join(formal, name))]); }
const manifest = JSON.parse(read(filename));

function hashes(html) {
  const header = html.match(/<span><strong>Status:<\/strong> Canonical Technical Reference \((v[\d.]+)\)<\/span>/g);
  assert.equal(header?.length, 1, 'canonical version header');
  assert.ok(header[0].includes('(' + manifest.version + ')'), 'manifest version disagrees with HTML');
  return {
    documentSha256: sha(html), modelSha256: sha(extractModel(html)), versionHeaderSha256: sha(header[0]),
    leanSourcesSha256: sha(JSON.stringify(sourceText())),
    toolchainSha256: sha(read(path.join(formal, 'lean-toolchain')) + read(path.join(formal, 'lakefile.toml')))
  };
}
function fresh(expected, actual) {
  const changed = Object.keys(actual).filter(k => expected[k] !== actual[k]);
  if (changed.length) throw new Error(`STALE FORMAL MANIFEST: ${changed.join(', ')}. Review the spec and proofs, then run gmake record-formal.`);
}
// Inhabitation completeness is audited directly against the manifest and the
// Lean sources — no checked-in generated checklist (INHABITATION.md was
// deleted as pointless meta-generation; see blueprint trashInventory). The
// Node audit tool extracts every manifest theorem's signature and classifies
// it in memory; a theorem with no extractable signature fails here.
function inhabitation() {
  command('node', ['hack/formal/gen-inhabitation.js', '--audit']);
  console.log(`Manifest inhabitation audit covers all ${Object.values(manifest.theorems).flat().length} theorems.`);
}

// Meta-generation slop must not regrow: no Python anywhere under hack/, and
// no scratch tree (build/head-verify) ever tracked.
function slopGate() {
  const py = [];
  (function walk(dir) {
    for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
      const p = path.join(dir, e.name);
      if (e.isDirectory()) walk(p);
      else if (e.name.endsWith('.py')) py.push(path.relative(root, p));
    }
  })(path.join(root, 'hack'));
  assert.deepEqual(py, [], 'Python meta-generators must not return to hack/: ' + py.join(', '));
  const ls = spawnSync('git', ['ls-files', 'build/head-verify'], { cwd: root, encoding: 'utf8' });
  assert.equal(ls.status, 0, 'git ls-files failed');
  assert.equal(ls.stdout.trim(), '', 'scratch tree build/head-verify must never be tracked');
}

// The assurance ledger maps every premise group of the threat model to its
// evidence. A missing premise, an unknown theorem or case citation, or a
// transfer without a named obligation fails the gate.
function ledger() {
  const file = path.join(root, 'docs', 'security', 'assurance-ledger.json');
  assert.ok(fs.existsSync(file), 'docs/security/assurance-ledger.json is missing');
  const data = JSON.parse(read(file));
  const classes = new Set(data.classification || []);
  const theorems = new Set(Object.values(manifest.theorems).flat());
  const cases = new Set();
  const corpus = path.join(root, 'conformance', 'corpus', 'index.json');
  if (fs.existsSync(corpus)) {
    const index = JSON.parse(read(corpus));
    for (const shard of index.shards) {
      for (const line of read(path.join(root, 'conformance', 'corpus', shard.path)).split('\n')) {
        if (line.trim()) cases.add(JSON.parse(line).id);
      }
    }
  }
  for (const premise of ['P1', 'P2', 'P3', 'P4', 'P5', 'P6']) {
    assert.ok(Array.isArray(data.premises?.[premise]) && data.premises[premise].length,
      `assurance ledger misses premise ${premise}`);
    for (const row of data.premises[premise]) {
      assert.ok(classes.has(row.classification), `${premise}: unknown classification ${row.classification}`);
      for (const name of (row.evidence && row.evidence.theorems) || []) {
        assert.ok(theorems.has(name), `${premise}: cites unknown theorem ${name}`);
      }
      for (const id of (row.evidence && row.evidence.cases) || []) {
        assert.ok(cases.has(id), `${premise}: cites unknown corpus case ${id}`);
      }
      if (row.classification === 'transfer') assert.ok(row.obligation, `${premise}: transfer without an obligation`);
    }
  }
  const rows = Object.values(data.premises).flat();
  const model = read(path.join(root, 'docs', 'security', 'threat-model.md'))
    .replace(/<!-- assurance-ledger:start -->[\s\S]*?<!-- assurance-ledger:end -->/, '');
  const declared = new Set([...model.matchAll(/8\.2:[a-z-]+/g)].map((m) => m[0]));
  const cited = new Set();
  for (const row of rows) for (const token of String(row.obligation || '').split(/[\s/]+/)) if (token.startsWith('8.2:')) cited.add(token);
  for (const id of cited) assert.ok(declared.has(id), `assurance ledger cites unknown obligation ${id}`);
  for (const id of declared) assert.ok(cited.has(id), `threat-model obligation ${id} is not cited by the assurance ledger`);
  // Teeth: corrupted copies must be rejected by the same predicates.
  const copy = () => JSON.parse(JSON.stringify(data));
  const unknownTheorem = copy(); unknownTheorem.premises.P1[0].evidence.theorems = ['Authz.NotATheorem'];
  assert.ok(Object.values(unknownTheorem.premises).flat().some((r) => ((r.evidence && r.evidence.theorems) || []).some((n) => !theorems.has(n))));
  const noObligation = copy(); noObligation.premises.P2[1].obligation = undefined;
  assert.ok(Object.values(noObligation.premises).flat().some((r) => r.classification === 'transfer' && !r.obligation));
  const orphan = copy(); orphan.premises.P6[0].obligation = '8.2:not-declared';
  assert.ok(Object.values(orphan.premises).flat().flatMap((r) => String(r.obligation || '').split(/[\s/]+/)).some((id) => id.startsWith('8.2:') && !declared.has(id)));
  console.log(`Assurance ledger: ${Object.keys(data.premises).length} premise groups, ${rows.length} rows, all citations resolve.`);
}

function command(binary, args, opts = {}) {
  const result = spawnSync(binary, args, { cwd: root, encoding: 'utf8', maxBuffer: 16 * 1024 * 1024,
    stdio: opts.input == null ? 'inherit' : 'pipe', ...opts });
  if (result.error) throw result.error;
  assert.equal(result.status, 0, (result.stdout || '') + (result.stderr || '') + '\n' + binary + ' ' + args.join(' '));
  return result.stdout;
}

// Skip nested comments, strings and complete character literals. Apostrophes also occur in identifiers.
function codeOnly(text) {
  const character = /'(?:\\(?:u\{[0-9a-fA-F]+\}|u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|[^\r\n])|[^'\\\r\n])'/uy;
  let result = '', depth = 0, string = false, line = false;
  for (let i = 0; i < text.length; i++) {
    const c = text[i], pair = text.slice(i, i + 2);
    if (line) { if (c === '\n') { line = false; result += '\n'; } continue; }
    if (string) { if (c === '\\') i++; else if (c === '"') string = false; continue; }
    if (pair === '/-') { depth++; i++; result += ' '; continue; }
    if (depth) { if (pair === '-/') { depth--; i++; } else if (c === '\n') result += '\n'; continue; }
    if (pair === '--') { line = true; i++; continue; }
    if (c === '"') { string = true; result += ' '; continue; }
    if (c === "'") {
      character.lastIndex = i;
      if (character.test(text)) { i = character.lastIndex - 1; result += ' '; continue; }
    }
    result += c;
  }
  return result;
}
function audit(html) {
  assert.match(codeOnly(`def quote := '"'\nprivate theorem check' : True := by sorry`), /\bsorry\b/);
  assert.doesNotMatch(codeOnly(`/- outer /- sorry -/ inner -/ def word := "admit" -- axiom\n`), /\b(sorry|admit|axiom)\b/);
  const interpretation = html.split('id="p4-interpretation"')[1].split('id="p4-methods"')[0];
  assert.match(interpretation, /<tr>[^\n]*companies\/\{company\}\/settings[^\n]*companies\/\{parent\}\/settings\/\{setting\}[^\n]*<\/tr>/,
    'the singleton and collection collision belongs in the §4.2 rejection table');
  const rejections = interpretation.split('<caption>What the build rejects</caption>')[1].split('</table>')[0];
  assert.ok(rejections.split('</tr>').some(row => ['BatchUpdate', 'update_mask', 'allow_missing', 'child'].every(word => row.includes(word))),
    'the core build-rejection table must cover BatchUpdate fields missing from the child request');
  const ids = [...html.matchAll(/<h3 id="(p\d+-[^"]+)">/g)].map(m => m[1]).sort();
  assert.deepEqual([...Object.keys(manifest.sections), ...Object.keys(manifest.outsideSemanticCore)].sort(), ids);
  assert.deepEqual(Object.keys(manifest.theorems), ['T1','T2','T3','T4','T5','T6']);
  const proofs = new Set(Object.values(manifest.theorems).flat());
  for (const [name, source] of sourceText()) {
    const code = codeOnly(source);
    assert.doesNotMatch(code, /\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern|csimp|opaque)\b/, name);
  }
  const declarations = new Set([...Object.values(manifest.sections).flat(), ...proofs]);
  const modules = sourceFiles().map(name => name.slice(0, -'.lean'.length).replaceAll('/', '.'));
  for (const mod of modules) assert.match(mod, /^(?:Main|Authz(?:\.[A-Za-z_]\w*)*)$/);
  const commands = ['import Lean', ...modules.map(mod => 'import ' + mod), 'set_option format.width 10000'];
  for (const decl of declarations) {
    assert.match(decl, /^Authz(?:\.[a-zA-Z_]\w*)+$/);
    commands.push('#check ' + decl);
  }
  // Read the compiled environment. This includes private declarations and generated theorems.
  commands.push(
    'open Lean Elab Command in',
    'run_cmd do',
    '  let env ← getEnv',
    '  let mut names := #[]',
    '  for (name, info) in env.constants.toList do',
    '    let some idx := env.getModuleIdxFor? name | continue',
    '    let mod := env.header.moduleNames[idx.toNat]!',
    '    if ((`Authz).isPrefixOf mod || mod == `Main) && (info matches .thmInfo _) then',
    '      names := names.push name',
    '  logInfo m!"Kernel theorem count {names.size}"',
    '  for name in names do elabCommand (← `(#print axioms $(mkCIdent name)))'
  );
  const result = command('lake', ['env', 'lean', '--stdin'], { cwd: formal, input: commands.join('\n') });
  const standard = new Set(['propext','Classical.choice','Quot.sound']);
  const seen = new Set(), used = new Set();
  for (const match of result.matchAll(/^'(.+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])/gm)) {
    seen.add(match[1]);
    for (const axiom of (match[2] || '').split(',').map(x => x.trim()).filter(Boolean)) {
      assert.ok(standard.has(axiom), `${match[1]} depends on ${axiom}`);
      used.add(axiom);
    }
  }
  const count = result.match(/^Kernel theorem count (\d+)$/m);
  assert.ok(count && seen.size === Number(count[1]), 'missing kernel audit results');
  for (const name of proofs) assert.ok(seen.has(name), 'missing manifest theorem ' + name);
  console.log(`Audited ${seen.size} compiled Lean theorems, including private and generated declarations. Axioms: ${[...used].sort().join(', ')}.`);
}
// Compiled-environment transitive-closure audit. Each named root is walked
// through the constants of its type and value, following @[implemented_by]
// overrides, and checked against the primitive blacklist. The allowlist is
// monotonic: a new violation fails, and so does an allowlisted one that is gone.
function closureAudit() {
  const roots = ['Authz.Inhabitation.Minimal.store_admissible', 'Authz.Inhabitation.Minimal.descriptor_wellFormed',
    'Authz.Inhabitation.demoContext_valid', 'Authz.Inhabitation.demoRootReply_complete',
    'Authz.Descriptor.valid', 'Authz.PolicyStore.admissible', 'Authz.contextValid',
    'Authz.GroupedReply.receive?', 'Authz.decodeSnapshotToken', 'Authz.GroupedReply.part'];
  const oracleRoot = 'Authz.Oracle.handle';
  const banned = ['String.splitOn', 'String.splitOnAux', 'String.toNat?', 'String.toByteArray',
    'Std.Time.DateTime.fromISO8601String', 'List.getLast!', 'List.head!', 'List.mergeSort'];
  const allowlist = JSON.parse(read(path.join(formal, 'closure-allowlist.json')));
  const allowed = new Set(allowlist.allowed.map(([root, name]) => root + ' ' + name));
  const nameList = (names) => names.map(name => '`' + name).join(', ');
  const scan = (imports, rootNames) => ['import Lean', ...imports.map(name => 'import ' + name),
    'set_option format.width 10000',
    'open Lean Elab Command in', 'run_cmd do',
    '  let env ← getEnv',
    `  let roots : List Name := [${nameList(rootNames)}]`,
    `  let banned : List Name := [${nameList(banned)}]`,
    '  let rec walk (seen : NameSet) (todo : List Name) : NameSet :=',
    '    match todo with',
    '    | [] => seen',
    '    | n :: rest =>',
    '      if seen.contains n then walk seen rest',
    '      else',
    '        let seen := seen.insert n',
    '        let todo := match env.find? n with',
    '          | none => rest',
    '          | some info =>',
    '            let exprs := info.type :: info.value?.toList',
    '            exprs.foldl (fun acc e => e.getUsedConstants.toList ++ acc) rest',
    '        let todo := match Lean.Compiler.getImplementedBy? env n with',
    '          | some impl => impl :: todo',
    '          | none => todo',
    '        walk seen todo',
    '  for root in roots do',
    '    unless (env.find? root).isSome do throwError "missing closure root {root}"',
    '    let seen := walk {} [root]',
    '    logInfo m!"CLOSURE {root} {seen.size}"',
    '    for h in banned do if seen.contains h then logInfo m!"BANNED {root} {h}"'];
  const observations = (stdout, skip) => {
    const out = new Set();
    for (const match of stdout.matchAll(/^BANNED (\S+) (\S+)$/gm)) if (match[1] !== skip) out.add(match[1] + ' ' + match[2]);
    return out;
  };
  const result = command('lake', ['env', 'lean', '--stdin'], { cwd: formal, input: scan(['Authz'], [...roots, oracleRoot]).join('\n') });
  const closures = new Map();
  for (const match of result.matchAll(/^CLOSURE (\S+) (\d+)$/gm)) closures.set(match[1], Number(match[2]));
  for (const root of [...roots, oracleRoot]) assert.ok(closures.has(root), 'missing closure result for ' + root);
  // The compiled-oracle root is the fast-path root: its primitives are reported, never gated.
  const observed = observations(result, oracleRoot);
  const added = [...observed].filter(x => !allowed.has(x)).sort();
  assert.equal(added.length, 0, 'banned primitives reachable from an audited root: ' + added.join('; '));
  const stale = [...allowed].filter(x => !observed.has(x)).sort();
  assert.equal(stale.length, 0, 'allowlisted closure violations are gone; shrink formal/closure-allowlist.json: ' + stale.join('; '));
  // Planted relocation: the same scanner must find banned primitives moved into
  // a new top-level module and into a new subdirectory module, and the gate must
  // reject them.
  // Lake only compiles sources inside the package root; the build tree is ignored and removed below.
  const temp = fs.mkdtempSync(path.join(formal, '.lake', 'build', 'planted-'));
  try {
    fs.mkdirSync(path.join(temp, 'Planted'));
    fs.writeFileSync(path.join(temp, 'Planted.lean'), 'namespace Planted\ndef leak := String.splitOn "a" "b"\nend Planted\n');
    fs.writeFileSync(path.join(temp, 'Planted', 'Sub.lean'), 'namespace Planted.Sub\ndef leak2 : Option Nat := String.toNat? "12"\nend Planted.Sub\n');
    const env = { ...process.env, LEAN_PATH: temp + path.delimiter + (process.env.LEAN_PATH || '') };
    for (const [source, out] of [['Planted.lean', 'Planted.olean'], ['Planted/Sub.lean', 'Planted/Sub.olean']])
      command('lake', ['env', 'lean', '-o', path.join(temp, out), path.join(temp, source)], { cwd: formal, env });
    const planted = observations(command('lake', ['env', 'lean', '--stdin'],
      { cwd: formal, env, input: scan(['Planted', 'Planted.Sub'], ['Planted.leak', 'Planted.Sub.leak2']).join('\n') }));
    assert.ok(planted.has('Planted.leak String.splitOn'), 'a top-level planted primitive was not found');
    assert.ok(planted.has('Planted.Sub.leak2 String.toNat?'), 'a subdirectory planted primitive was not found');
    assert.ok([...planted].every(x => !allowed.has(x)), 'a planted relocation must fail the allowlist');
  } finally {
    fs.rmSync(temp, { recursive: true, force: true });
  }
  console.log(`Closure audit: ${roots.length} gated roots (${[...closures].filter(([r]) => r !== oracleRoot).map(([, n]) => n).join('/')} constants); ` +
    `${observed.size} allowlisted violations remain; compiled-oracle root walks ${closures.get(oracleRoot)} constants; planted modules are caught.`);
}
function main() {
  const args = process.argv.slice(2);
  const record = args[0] === '--record';
  const probe = args[0] === '--check-source';
  if (args.length && !(record && args.length === 1) && !(probe && args.length === 2)) throw new Error('Unexpected verification arguments');
  const html = read(probe ? args[1] : path.join(root, 'index.html'));
  const current = hashes(html);
  if (!record) fresh(manifest.hashes, current);
  inhabitation();
  slopGate();
  ledger();
  command('node', ['hack/formal/gen-inhabitation.js', '--digests', '--check']);
  command('node', ['hack/formal/gen-ledger-table.js', '--check']);
  if (probe) return;
  command('lake', ['--wfail', 'build'], { cwd: formal });
  audit(html);
  closureAudit();
  command(process.execPath, ['hack/formal/audit-defaults.js']);
  command(process.execPath, ['hack/run-checks.js']);
  command(process.execPath, ['hack/formal/verify-cases.js']);
  mutations.run();
  const temp = fs.mkdtempSync(path.join(os.tmpdir(), 'authz-drift-'));
  try {
    const drift = path.join(temp, 'index.html');
    const injected = html.replace('window.AuthzModel = api', '/* deliberate model drift */ window.AuthzModel = api');
    assert.notEqual(injected, html);
    assert.notEqual(hashes(injected).modelSha256, current.modelSha256);
    fs.writeFileSync(drift, injected);
    // Exercise the same preflight used by the verification command before any model execution.
    const r = spawnSync(process.execPath, [__filename, '--check-source', drift], { encoding: 'utf8' });
    assert.notEqual(r.status, 0);
    assert.match(r.stderr, /STALE FORMAL MANIFEST: [^\n]*modelSha256/);
    console.log('Rejected deliberate drift in the embedded reference model.');
  } finally {
    fs.rmSync(temp, { recursive: true, force: true });
  }
  const end = hashes(read(path.join(root, 'index.html')));
  assert.deepEqual(end, current, 'Specification changed during verification');
  if (record) {
    const tmp = filename + '.' + process.pid + '.tmp';
    try {
      fs.writeFileSync(tmp, JSON.stringify({ ...manifest, hashes: current }, null, 2) + '\n', { flag: 'wx' });
      fs.renameSync(tmp, filename);
    } finally { fs.rmSync(tmp, { force: true }); }
  }
}
if (require.main === module) main();
