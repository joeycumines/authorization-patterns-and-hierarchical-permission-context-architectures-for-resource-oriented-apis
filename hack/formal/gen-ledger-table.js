#!/usr/bin/env node
'use strict';
/* Render or check the assurance-ledger table inside the threat model.
 *
 * The table between the assurance-ledger markers is derived from
 * docs/security/assurance-ledger.json, so prose cannot drift from the ledger.
 * Usage: gen-ledger-table.js [--check]
 * Node port of the deleted Python generator; output is byte-identical.
 */
const fs = require('fs');

const LEDGER = 'docs/security/assurance-ledger.json';
const DOC = 'docs/security/threat-model.md';
const START = '<!-- assurance-ledger:start -->';
const END = '<!-- assurance-ledger:end -->';
const PREMISES = ['P1', 'P2', 'P3', 'P4', 'P5', 'P6'];

function render() {
  const data = JSON.parse(fs.readFileSync(LEDGER, 'utf8'));
  const lines = [START, '', '| Premise | Claim | Class | Evidence |', '| --- | --- | --- | --- |'];
  for (const premise of PREMISES) {
    for (const row of (data.premises[premise] || [])) {
      const evidence = row.evidence || {};
      const parts = (evidence.theorems || []).map((n) => '`' + n + '`');
      parts.push(...(evidence.cases || []).map((n) => '`' + n + '`'));
      if (evidence.command) parts.push('`' + evidence.command + '`');
      if (row.obligation) parts.push(row.obligation);
      lines.push('| ' + premise + ' | ' + row.claim + ' | ' + row.classification + ' | ' + parts.join('; ') + ' |');
    }
  }
  lines.push('', END);
  return lines.join('\n');
}

function main(args) {
  const block = render();
  const text = fs.readFileSync(DOC, 'utf8');
  const start = text.indexOf(START);
  const end = text.indexOf(END);
  const current = start !== -1 && end !== -1 ? text.slice(start, end + END.length) : null;
  if (args[0] === '--check') {
    if (current !== block) {
      console.log('the threat-model assurance table is stale; run node hack/formal/gen-ledger-table.js');
      return 1;
    }
    console.log('the threat-model assurance table matches the ledger');
    return 0;
  }
  let updated;
  if (current === null) {
    const anchor = '### 7.3 Outside the formal gate';
    if (!text.includes(anchor)) {
      console.log('cannot find the 7.3 anchor for the table');
      return 1;
    }
    updated = text.replace(anchor, () => block + '\n\n' + anchor);
  } else {
    updated = text.replace(current, () => block);
  }
  fs.writeFileSync(DOC, updated);
  console.log('wrote the assurance-ledger table into the threat model');
  return 0;
}

process.exitCode = main(process.argv.slice(2));
