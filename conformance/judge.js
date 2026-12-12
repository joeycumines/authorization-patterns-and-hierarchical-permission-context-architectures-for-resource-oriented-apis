'use strict';

/*
 * Decides one corpus case from the oracle records it produced. The verdicts
 * are the runner taxonomy (conformance/oracle-v1.schema.json): pass, fail,
 * inconclusive or error. A missing record is an error of the harness, a
 * mismatched answer is a failure of the IUT.
 */

function judgeCase(c, records, at) {
  const expected = c.expectations || {};
  // Exact means equal as JSON values: object member order is not semantic, array order is.
  const canonical = (value) => Array.isArray(value) ? value.map(canonical)
    : value && typeof value === 'object'
      ? Object.fromEntries(Object.keys(value).sort().map((k) => [k, canonical(value[k])])) : value;
  const sameValue = (a, b) => JSON.stringify(canonical(a)) === JSON.stringify(canonical(b));
  if (c.acceptance === 'relational') {
    const left = records[at], right = records[at + 1];
    if (left === undefined || right === undefined) return { verdict: 'error', why: 'missing oracle record' };
    const same = JSON.stringify(left) === JSON.stringify(right);
    if (expected.equal && !same) return { verdict: 'fail', why: 'twin responses differ' };
    if (expected.different && same) return { verdict: 'fail', why: 'responses must differ' };
    return { verdict: 'pass' };
  }
  const record = records[at];
  if (record === undefined) return { verdict: 'error', why: 'missing oracle record' };
  if (Object.hasOwn(expected, 'refused')) {
    return Object.hasOwn(record, 'error') || record.ok === false
      ? { verdict: 'pass' } : { verdict: 'fail', why: 'expected a refusal' };
  }
  if (Object.hasOwn(expected, 'error')) {
    return Object.hasOwn(record, 'error') ? { verdict: 'pass' } : { verdict: 'fail', why: 'expected an isolated error' };
  }
  return sameValue(record.ok, expected.ok)
    ? { verdict: 'pass' } : { verdict: 'fail', why: `ok ${JSON.stringify(record.ok)} != ${JSON.stringify(expected.ok)}` };
}

module.exports = { judgeCase };
