#!/usr/bin/env node
'use strict';
/* Extract the published protobuf blocks in sections 4.1 and 4.5.
 * Node port of the deleted Python extractor; output is byte-identical.
 * Usage: extract-protos.js <index.html> <output-dir> [expected-name ...]
 */
const fs = require('fs');
const path = require('path');

const USER = process.argv.slice(2);
const [source, output, ...expected] = USER;

const NAMED = {
  lt: '<', gt: '>', amp: '&', quot: '"', apos: "'", nbsp: '\u00a0',
  copy: '\u00a9', reg: '\u00ae', trade: '\u2122', hellip: '\u2026',
  mdash: '\u2014', ndash: '\u2013', lsquo: '\u2018', rsquo: '\u2019',
  ldquo: '\u201c', rdquo: '\u201d', laquo: '\u00ab', raquo: '\u00bb',
  times: '\u00d7', divide: '\u00f7', plusmn: '\u00b1', deg: '\u00b0'
};

function unescape(text) {
  return text.replace(/&(#x[0-9a-fA-F]+|#[0-9]+|[A-Za-z][A-Za-z0-9]+);/g, (whole, body) => {
    if (body.startsWith('#x') || body.startsWith('#X')) {
      const n = parseInt(body.slice(2), 16);
      return Number.isInteger(n) && n >= 0 && n <= 0x10ffff ? String.fromCodePoint(n) : whole;
    }
    if (body.startsWith('#')) {
      const n = parseInt(body.slice(1), 10);
      return Number.isInteger(n) && n >= 0 && n <= 0x10ffff ? String.fromCodePoint(n) : whole;
    }
    return Object.prototype.hasOwnProperty.call(NAMED, body) ? NAMED[body] : whole;
  });
}

const html = fs.readFileSync(source, 'utf8');
const re = /<span>(authz\/v1\/[a-z_]+\.proto)[^<]*<\/span>.*?<\/div>\s*<pre><code>(.*?)<\/code><\/pre>/gs;
const blocks = [...html.matchAll(re)].map((m) => [m[1], m[2]]);
const names = blocks.map(([name]) => name);
const expectedSet = new Set(expected);
if (!names.length || new Set(names).size !== names.length ||
    (expected.length && (expectedSet.size !== names.length || !names.every((n) => expectedSet.has(n))))) {
  console.error('Unexpected protobuf blocks in ' + source + ': ' + JSON.stringify(names) +
    ' (expected ' + JSON.stringify(expected) + ')');
  process.exit(1);
}

for (const [name, markup] of blocks) {
  const body = unescape(markup.replace(/<[^>]+>/g, ''));
  const dest = path.join(output, name);
  fs.mkdirSync(path.dirname(dest), { recursive: true });
  fs.writeFileSync(dest, body.endsWith('\n') ? body : body + '\n', 'utf8');
}
