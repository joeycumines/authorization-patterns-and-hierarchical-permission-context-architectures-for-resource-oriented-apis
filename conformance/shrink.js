'use strict';

/*
 * Greedy, relation-preserving minimization. The caller supplies the failure
 * predicate; the shrinker only ever proposes smaller candidates and keeps one
 * when the same failure persists. For a relational case the caller edits both
 * worlds together, so an equality failure stays an equality failure while it
 * shrinks.
 */

function candidates(value) {
  if (Array.isArray(value)) {
    const out = [[]];
    for (let i = 0; i < value.length; i++) out.push(value.filter((_, j) => j !== i));
    for (let i = 0; i < value.length; i++) {
      for (const smaller of candidates(value[i])) out.push(value.map((x, j) => (j === i ? smaller : x)));
    }
    return out;
  }
  if (value && typeof value === 'object') {
    const out = [];
    for (const k of Object.keys(value)) {
      const copy = { ...value };
      delete copy[k];
      out.push(copy);
    }
    for (const k of Object.keys(value)) {
      for (const smaller of candidates(value[k])) out.push({ ...value, [k]: smaller });
    }
    return out;
  }
  if (typeof value === 'string') return value === '' ? [] : [''];
  if (typeof value === 'number') return value === 0 ? [] : [0];
  if (value === true) return [false];
  return [];
}

function shrink(value, stillFails) {
  let current = value;
  let smaller = true;
  while (smaller) {
    smaller = false;
    for (const candidate of candidates(current)) {
      if (JSON.stringify(candidate) === JSON.stringify(current)) continue;
      if (stillFails(candidate)) { current = candidate; smaller = true; break; }
    }
  }
  return current;
}

module.exports = { shrink, candidates };
