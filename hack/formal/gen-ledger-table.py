#!/usr/bin/env python3
"""Render or check the assurance-ledger table inside the threat model.

The table between the assurance-ledger markers is derived from
docs/security/assurance-ledger.json, so prose cannot drift from the ledger.
Usage: gen-ledger-table.py [--check]
"""
import json
import sys

LEDGER = 'docs/security/assurance-ledger.json'
DOC = 'docs/security/threat-model.md'
START = '<!-- assurance-ledger:start -->'
END = '<!-- assurance-ledger:end -->'
PREMISES = ['P1', 'P2', 'P3', 'P4', 'P5', 'P6']


def render():
    data = json.load(open(LEDGER))
    lines = [START, '', '| Premise | Claim | Class | Evidence |', '| --- | --- | --- | --- |']
    for premise in PREMISES:
        for row in data['premises'].get(premise, []):
            evidence = row.get('evidence') or {}
            parts = ['`' + n + '`' for n in evidence.get('theorems', [])]
            parts += ['`' + n + '`' for n in evidence.get('cases', [])]
            if evidence.get('command'):
                parts.append('`' + evidence['command'] + '`')
            if row.get('obligation'):
                parts.append(row['obligation'])
            lines.append('| %s | %s | %s | %s |' % (premise, row['claim'], row['classification'], '; '.join(parts)))
    lines += ['', END]
    return '\n'.join(lines)


def main(args):
    block = render()
    text = open(DOC).read()
    current = text[text.index(START):text.index(END) + len(END)] if START in text and END in text else None
    if args[:1] == ['--check']:
        if current != block:
            print('the threat-model assurance table is stale; run hack/formal/gen-ledger-table.py')
            return 1
        print('the threat-model assurance table matches the ledger')
        return 0
    if current is None:
        anchor = '### 7.3 Outside the formal gate'
        if anchor not in text:
            print('cannot find the 7.3 anchor for the table')
            return 1
        text = text.replace(anchor, block + '\n\n' + anchor)
    else:
        text = text.replace(current, block)
    open(DOC, 'w').write(text)
    print('wrote the assurance-ledger table into the threat model')
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
