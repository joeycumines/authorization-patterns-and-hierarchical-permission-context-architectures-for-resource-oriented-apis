#!/usr/bin/env python3
"""Regenerate or check formal/INHABITATION.md.

The witness map comes from the artifact: a `demo*` theorem in
formal/Authz/Inhabitation.lean witnesses a T1-T6 theorem when it invokes it. A
witness declared with top-level binders is labelled general, because it is an
application scheme (∀-quantified) rather than a closed concrete instance.

Every other row is classified from the premises of its extracted signature
(the part before the final top-level colon), never from its conclusion.

Usage: gen-inhabitation.py [--check]
"""

import glob
import json
import re
import sys

FORMAL = 'formal'
DIGESTS = 'docs/security/theorem-digests.json'

HEADER = '''# Inhabitation of theorem preconditions

Every theorem in the Lean development is conditional. This file records, for the theorems the formal manifest inventories as the semantic core, whether their combined preconditions are known to be satisfiable on a non-trivial instance.

Method: each theorem's signature is extracted from its source declaration and only its **premises** (the part before the final top-level colon) are classified; conclusions never decide a row. A `demo*` theorem in `Authz/Inhabitation.lean` that invokes a row is recorded as its witness; witnesses declared with top-level binders are marked *general* because they are ∀-quantified application schemes, not closed concrete instances. `Authz.Inhabitation.Witnessed` conjoins the principal predicates into one auditable certificate. A row marked *kernel-stuck* needs a primitive the kernel cannot reduce; `native_decide` discharges those propositions, which is how they are known to be true, but the repository's axiom audit forbids it. *Open* means a propositional premise with no witness and no established blocker; it does not assert the premise is unsatisfiable.

## Witnessed classes

Kernel-checked in `Authz/Inhabitation.lean`: `Descriptor.WellFormed` and `PolicyStore.admissible` (minimal descriptor and store), `ValidKeyDomains`, `Claim.WellFormed`, `contextValid`, `RootReply.complete`, `GroupedReply.CanonicalFields`, `ProducedState`, `Query.ValidMappings`, `PolicyStore.QueryAgreement`, `Facts.Extends`, `Authorization.complete`, `SelectionFloor`, `SerialsBounded`, `RootFresh`, `Nameable`, `DownwardMonotone`, concrete `pathOk`/`Pattern.matches`/`Domain.contains`, `offer = ALLOW`, `offer = DENY`, `RequestAllowed`, `RequestDenied`, `directGrants` acceptance, and the preconditions of `served_later`.

Executable `#guard` evidence (no kernel proof): the endpoint-scale `Descriptor.valid` and `PolicyStore.admissible`.

## Kernel boundaries

- `String.splitOnAux` is `@[irreducible]`; `String` is ByteArray-backed, so `toList`/`ofList` do not round-trip definitionally, though string equality does reduce on concrete strings. `splitOnString` (structural, fuel-bounded) now replaces `String.splitOn` in `MethodDecl.hoistedItemField?`.
- `List.mergeSort` is `@[irreducible]`, even on a singleton. Where a concrete list is pairwise sorted, `List.mergeSort_of_pairwise` still proves its sort result.
- `Except` has no `DecidableEq`. The derived `Json` codecs for lists are partial in the kernel: `toJson` and `fromJson?` reduce for `String` and `Nat` but not for `List`.
- The private monadic registration helpers (`reflectedType`, requirement-source matching) do not reduce either, so a descriptor carrying a requirement-bearing method beyond the minimal shape cannot be proved valid in the kernel.

Labels record the primitive a row needs, established from its premise types; the premise quoted beside each row is the evidence. A per-row failed proof is not stored for every row. The propositions themselves are true where the executable reference model evaluates them: the embedded model checks pass, `#guard` records the endpoint descriptor, the store and the token codec, and a scratch probe showed `native_decide` proves the endpoint descriptor (not committed, because the axiom audit forbids it).

## Per-theorem classification

'''

CLASSES = ['WellFormed', 'admissible', 'ValidKeyDomains', 'CanonicalFields', 'ValidMappings', 'ProducedState',
           'DownwardMonotone', 'SelectionFloor', 'SerialsBounded', 'RootFresh', 'Nameable', 'Facts.Extends',
           'RequestAllowed', 'RequestDenied', 'RootReply.complete']
BLOCKED = ['ConformingReply', 'ConformingEvent', 'RevisionBarrier', 'RootRevisionBarrier', 'RootFencedTrace',
           'RootConformingReply', 'decodeSnapshotToken']
MERGE = ['regionAllowed', 'regionClaims', 'projectKey', 'mergeCells', 'usableRegions', 'queryPermissionContexts',
         'requestedNames', 'effectiveMask']
JSONSTUCK = ['readAuthorized', 'written', 'bindResourceLookup', 'completeResourceLookup', 'serverBindings',
             'requestField', 'offerRequest', 'handleResourceRequest', 'requirementsFor']
ROW_BLOCKED = {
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
    'Authz.checkTarget_row_complete': 'Except has no DecidableEq',
}
DATA_ONLY = {'Authz.trace_preserves_service', 'Authz.sign_in_clears_history'}


def signatures():
    manifest = json.load(open(FORMAL + '/sync-manifest.json'))
    theorems = [t for g in manifest['theorems'].values() for t in g]
    files = sorted(glob.glob(FORMAL + '/Authz/*.lean')) + [FORMAL + '/Main.lean', FORMAL + '/Authz.lean']
    texts = {f: open(f).read() for f in files}

    def extract(src, name):
        for m in re.finditer(r'\btheorem\s+(?:[A-Za-z_]\w*\.)*' + re.escape(name) + r'\b', src):
            i, depth, out = m.end(), 0, []
            while i < len(src):
                ch = src[i]
                if ch in '([{⟨':
                    depth += 1
                elif ch in ')]}⟩':
                    depth -= 1
                if depth == 0 and src.startswith(':=', i):
                    break
                out.append(ch)
                i += 1
            return re.sub(r'\s+', ' ', ''.join(out)).strip()
        return None

    out = {}
    for t in theorems:
        n = t.split('.')[-1]
        for f, src in texts.items():
            sig = extract(src, n)
            if sig is not None:
                out[t] = sig
                break
    return theorems, out


def witnesses():
    source = open(FORMAL + '/Authz/Inhabitation.lean').read()
    decls = re.split(r'\n(?=(?:private\s+)?(?:theorem|def|structure)\s)', source)
    out = {}
    for decl in decls:
        m = re.match(r'(?:private\s+)?(?:theorem|def|structure)\s+(\w+)', decl)
        if not m or not m.group(1).startswith('demo'):
            continue
        name = m.group(1)
        rest = decl[m.end():]
        depth, general = 0, False
        for i, ch in enumerate(rest):
            if ch in '([{⟨':
                if depth == 0 and ch in '({':
                    general = True
                depth += 1
            elif ch in ')]}⟩':
                depth -= 1
            elif ch == ':' and depth == 0:
                break
        idents = set(re.findall(r'[A-Za-z_][A-Za-z0-9_?]*', decl))
        out[name] = (idents, general)
    return out


def split_premises(sig):
    depth, cut = 0, None
    for i, ch in enumerate(sig):
        if ch in '([{⟨':
            depth += 1
        elif ch in ')]}⟩':
            depth -= 1
        elif ch == ':' and depth == 0:
            cut = i
    return (sig[:cut], sig[cut + 1:]) if cut is not None else (sig, '')


def groups(text):
    out, depth, start = [], 0, None
    for i, ch in enumerate(text):
        if ch in '([{⟨':
            if depth == 0:
                start = i
            depth += 1
        elif ch in ')]}⟩':
            depth -= 1
            if depth == 0 and start is not None:
                out.append(text[start:i + 1])
                start = None
    return out


def group_type(g):
    inner = g[1:-1]
    depth, cut = 0, None
    for i, ch in enumerate(inner):
        if ch in '([{⟨':
            depth += 1
        elif ch in ')]}⟩':
            depth -= 1
        elif ch == ':' and depth == 0:
            cut = i
            break
    return inner[cut + 1:].strip() if cut is not None else inner.strip()


def is_prop(t):
    return any(w in t for w in ['=', '≠', '∈', '→', '↔', '<+:', 'Prop']) or any(k in t for k in CLASSES + BLOCKED)


def build():
    theorems, sigs = signatures()
    demos = witnesses()
    short = {}
    for t in theorems:
        short.setdefault(t.split('.')[-1], []).append(t)
    witness = {}
    for name, (idents, general) in demos.items():
        for ident in idents:
            owners = short.get(ident, [])
            if len(owners) == 1:
                witness.setdefault(owners[0], (name, general))
    out = {k: [] for k in ['WITNESSED-CLASS', 'DATA-ONLY', 'KERNEL-STUCK', 'BLOCKED', 'OPEN']}
    for t in theorems:
        sig = sigs.get(t, '')
        if t in witness:
            name, general = witness[t]
            out['WITNESSED-CLASS'].append(f'- `{t}` [' + ('witness ∀-general' if general else 'witness') + f': `{name}`]')
            continue
        if t in ROW_BLOCKED:
            out['BLOCKED'].append(f'- `{t}` [needs {ROW_BLOCKED[t]}; the kernel cannot reduce it]')
            continue
        if t in DATA_ONLY:
            out['DATA-ONLY'].append(f'- `{t}`')
            continue
        premises, _ = split_premises(sig)
        types = [group_type(g) for g in groups(premises)]
        prop_types = [x for x in types if is_prop(x)]
        if not prop_types:
            out['DATA-ONLY'].append(f'- `{t}`')
            continue
        joined = ' '.join(prop_types)

        def basis(markers):
            for x in prop_types:
                if any(k in x for k in markers):
                    x = ' '.join(x.split())
                    return x if len(x) <= 130 else x[:127] + '...'
            return ''

        if any(k in joined for k in BLOCKED):
            out['BLOCKED'].append(f'- `{t}` [kernel-stuck: `String.splitOnAux` is @[irreducible]; premise `{basis(BLOCKED)}`]')
        elif any(k in joined for k in MERGE):
            out['KERNEL-STUCK'].append(f'- `{t}` [kernel-stuck: `List.mergeSort` is @[irreducible]; premise `{basis(MERGE)}`]')
        elif any(k in joined for k in JSONSTUCK):
            out['KERNEL-STUCK'].append(f'- `{t}` [kernel-stuck: Json decoding does not reduce; premise `{basis(JSONSTUCK)}`]')
        elif any(k in joined for k in CLASSES):
            out['WITNESSED-CLASS'].append(f'- `{t}` [precondition class witnessed]')
        else:
            out['OPEN'].append(f'- `{t}`')
    body = ''
    for k in ['WITNESSED-CLASS', 'DATA-ONLY', 'KERNEL-STUCK', 'BLOCKED', 'OPEN']:
        body += f'### {k}\n\n' + '\n'.join(out[k]) + '\n\n'
    return HEADER + body, {k: len(v) for k, v in out.items()}


def digests(args):
    import hashlib
    theorems, sigs = signatures()
    data = {'algorithm': 'sha256',
            'digests': {t: hashlib.sha256((sigs.get(t) or '').encode()).hexdigest() for t in theorems}}
    text = json.dumps(data, indent=2, sort_keys=True) + '\n'
    if args[:1] == ['--check']:
        try:
            current = open(DIGESTS).read()
        except FileNotFoundError:
            print(DIGESTS + ' is missing; run hack/formal/gen-inhabitation.py --digests')
            return 1
        if current != text:
            print('theorem statement digests are stale: a theorem statement or premise changed; '
                  'review the assurance ledger, then run hack/formal/gen-inhabitation.py --digests')
            return 1
        print('theorem statement digests match the sources')
        return 0
    open(DIGESTS, 'w').write(text)
    print('wrote ' + DIGESTS)
    return 0


def main(args):
    if args[:1] == ['--digests']:
        return digests(args[1:])
    document, counts = build()
    path = FORMAL + '/INHABITATION.md'
    if args[:1] == ['--check']:
        try:
            current = open(path).read()
        except FileNotFoundError:
            print(f'{path} is missing; run hack/formal/gen-inhabitation.py')
            return 1
        if current != document:
            print(f'{path} is stale; run hack/formal/gen-inhabitation.py')
            return 1
        print(f'{path} matches the artifact ({counts})')
        return 0
    open(path, 'w').write(document)
    print(counts)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
