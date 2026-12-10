#!/usr/bin/env node
'use strict';

/*
 * Validates a PICS or PIXIT document against conformance/{pics,pixit}.schema.json
 * (a small JSON-Schema subset: type, enum, const, required, properties,
 * additionalProperties, items, minItems, uniqueItems, minLength, pattern,
 * minimum, maximum) plus the cross-field rules JSON Schema cannot express.
 *
 * Usage:
 *   node conformance/check.js <document.json> [...]
 *   node conformance/check.js --selftest
 *
 * Exit status is non-zero if any document is rejected or any selftest example
 * disagrees with its expected verdict.
 */

const fs = require('node:fs');
const path = require('node:path');

const root = path.resolve(__dirname);

function typeOf(value) {
  if (Array.isArray(value)) return 'array';
  if (value === null) return 'null';
  if (Number.isInteger(value)) return 'integer';
  return typeof value;
}

function matchesType(value, type) {
  const actual = typeOf(value);
  if (type === 'number') return actual === 'integer' || actual === 'number';
  if (type === 'integer') return actual === 'integer';
  return actual === type;
}

function validate(schema, value, at, errors) {
  if (schema.type !== undefined && !matchesType(value, schema.type)) {
    errors.push(`${at}: expected ${schema.type}, got ${typeOf(value)}`);
    return;
  }
  if (schema.enum !== undefined && !schema.enum.some((x) => JSON.stringify(x) === JSON.stringify(value))) {
    errors.push(`${at}: ${JSON.stringify(value)} is not one of ${schema.enum.join(', ')}`);
  }
  if (schema.type === 'object' || schema.properties !== undefined) {
    if (typeOf(value) !== 'object') return;
    for (const name of schema.required || []) if (!Object.hasOwn(value, name)) errors.push(`${at}: missing required property '${name}'`);
    for (const [name, child] of Object.entries(value)) {
      const sub = (schema.properties || {})[name];
      if (sub !== undefined) validate(sub, child, `${at}.${name}`, errors);
      else if (schema.additionalProperties === false) errors.push(`${at}: unexpected property '${name}'`);
    }
  }
  if (schema.type === 'array' && Array.isArray(value)) {
    if (schema.minItems !== undefined && value.length < schema.minItems) errors.push(`${at}: needs at least ${schema.minItems} item(s)`);
    if (schema.uniqueItems) {
      const seen = new Set(value.map((x) => JSON.stringify(x)));
      if (seen.size !== value.length) errors.push(`${at}: items must be unique`);
    }
    if (schema.items !== undefined) value.forEach((x, i) => validate(schema.items, x, `${at}[${i}]`, errors));
  }
  if (typeof value === 'string') {
    if (schema.minLength !== undefined && value.length < schema.minLength) errors.push(`${at}: shorter than ${schema.minLength}`);
    if (schema.pattern !== undefined && !new RegExp(schema.pattern).test(value)) errors.push(`${at}: does not match ${schema.pattern}`);
  }
  if (typeof value === 'number') {
    if (schema.minimum !== undefined && value < schema.minimum) errors.push(`${at}: below minimum ${schema.minimum}`);
    if (schema.maximum !== undefined && value > schema.maximum) errors.push(`${at}: above maximum ${schema.maximum}`);
  }
}

const PROFILES = ['DECLARATIONS', 'GRANT_SHAPED', 'SCOPED_CLAIMS'];

// Rules JSON Schema cannot express. Each cites the specification obligation it
// protects; a violation is a claim the specification cannot honour.
function semantics(doc, errors) {
  const has = (x) => (doc.productClasses || []).includes(x);
  const choice = doc.choices;
  if (choice) {
    const claimed = new Set(doc.profiles || []);
    if (claimed.has('GRANT_SHAPED') && !claimed.has('DECLARATIONS')) errors.push('profiles must nest: GRANT_SHAPED requires DECLARATIONS');
    if (claimed.has('SCOPED_CLAIMS') && !claimed.has('GRANT_SHAPED')) errors.push('profiles must nest: SCOPED_CLAIMS requires GRANT_SHAPED');
    if (has('projector-direct') && choice.projectionEngine !== 'direct-additive') errors.push('projector-direct requires projectionEngine direct-additive');
    if (has('projector-indexed') && choice.projectionEngine !== 'indexed') errors.push('projector-indexed requires projectionEngine indexed');
    if ((has('projector-direct') || has('projector-indexed')) && !claimed.has('GRANT_SHAPED')) errors.push('a projector class requires a GRANT_SHAPED profile');
    if (choice.clientRetention === 'multi-snapshot' && choice.snapshotTokens === 'pure-content-digest') errors.push('Multi-Snapshot Clients cannot use a pure content digest (TH-09)');
    if (choice.privateRules === 'privacy-boundaries' && choice.snapshotTokens !== 'monotonic-revision') errors.push('private rules require a cross-caller shared monotonic revision (3.6)');
    if (choice.entitlementSourcing === 'lagging-replicas' && choice.snapshotTokens !== 'monotonic-revision') errors.push('replica fencing requires monotonic revision tokens (3.8)');
    if (choice.fieldGuards === 'enabled' && !has('field-guards')) errors.push('fieldGuards enabled requires the field-guards product class');
    if (has('manifest-consumer') && choice.descriptorDelivery !== 'first-party-manifest') errors.push('manifest-consumer requires first-party-manifest delivery');
    if (has('agent-effect-gating') && !has('descriptor-interpreter')) errors.push('agent-effect-gating consumes interpretations and requires descriptor-interpreter');
    if (choice.fieldGuards === 'enabled' && !(doc.extensions || []).includes('field-guards')) errors.push('fieldGuards enabled requires the field-guards extension');
    if ((doc.delegatedPhases || []).includes('descriptor-interpretation')) errors.push('descriptor interpretation is never delegable (conformance/oracle-v1.schema.json delegation)');
    if ((doc.delegatedPhases || []).length && !doc.productClasses.some((x) => x.startsWith('client-'))) errors.push('delegation is only for evaluator-only client classes');
  }
}

function check(document, schemaName) {
  const schema = JSON.parse(fs.readFileSync(path.join(root, schemaName), 'utf8'));
  const errors = [];
  validate(schema, document, '$', errors);
  if (schemaName === 'pics.schema.json') semantics(document, errors);
  return errors;
}

function load(file) {
  const document = JSON.parse(fs.readFileSync(file, 'utf8'));
  const kind = document.productClasses !== undefined ? 'pics.schema.json'
    : document.iut !== undefined ? 'pixit.schema.json' : null;
  if (kind === null) throw new Error(`${file}: neither a PICS (productClasses) nor a PIXIT (iut)`);
  return { document, kind };
}

function selftest() {
  let failures = 0;
  const expect = (dir, want) => {
    const base = path.join(root, 'examples', dir);
    for (const name of fs.readdirSync(base).sort()) {
      if (!name.endsWith('.json')) continue;
      const file = path.join(base, name);
      const { document, kind } = load(file);
      const errors = check(document, kind);
      const got = errors.length === 0;
      if (got !== want) {
        failures++;
        console.error(`FAIL ${dir}/${name}: expected ${want ? 'accept' : 'reject'}, got ${got ? 'accept' : 'reject'}`);
        for (const error of errors) console.error('  ' + error);
      } else {
        console.log(`${want ? 'accept' : 'reject'} ${dir}/${name}`);
      }
    }
  };
  expect('valid', true);
  expect('invalid', false);
  if (failures) throw new Error(`${failures} selftest example(s) disagreed`);
  console.log('selftest: every example matched its expected verdict');
}

function main(args) {
  if (args[0] === '--selftest') return selftest();
  if (!args.length) throw new Error('usage: node conformance/check.js <document.json> [...] | --selftest');
  let failures = 0;
  for (const file of args) {
    const { document, kind } = load(file);
    const errors = check(document, kind);
    if (errors.length) {
      failures++;
      console.error(`REJECT ${file}`);
      for (const error of errors) console.error('  ' + error);
    } else console.log(`ACCEPT ${file} (${kind})`);
  }
  if (failures) throw new Error(`${failures} document(s) rejected`);
}

module.exports = { check, load };

if (require.main === module) {
  try {
    main(process.argv.slice(2));
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
