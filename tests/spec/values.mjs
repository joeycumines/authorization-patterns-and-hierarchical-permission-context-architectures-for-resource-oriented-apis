// The text form of calls and values that tests/supplemental/trace/val.rs
// writes. Bytes are Uint8Array, integers bigint, lists arrays, and everything
// else is {con, args}, {slot} or {update}.
import { readFileSync } from 'node:fs';
import path from 'node:path';

/** Every value on a line. Files are read from `fixtures`. */
export function parse(line, fixtures) {
  let at = 0;
  const space = () => { while (line[at] === ' ') at++; };
  const word = () => { const start = at; while (at < line.length && !' ()[]"'.includes(line[at])) at++; return line.slice(start, at); };
  const quoted = () => {
    const out = [];
    for (at++; line[at] !== '"'; at++) {
      if (at >= line.length) throw Error('unterminated text');
      if (line[at] !== '\\') { out.push(...Buffer.from(String.fromCodePoint(line.codePointAt(at)))); if (line.codePointAt(at) > 0xffff) at++; continue; }
      at++;
      if (line[at] === 'x') { out.push(parseInt(line.slice(at + 1, at + 3), 16)); at += 2; } else out.push(line.charCodeAt(at));
    }
    at++;
    return Uint8Array.from(out);
  };
  const until = (end) => {
    const out = [];
    for (space(); line[at] !== end; space()) {
      if (at >= line.length) throw Error('unterminated ' + end);
      out.push(value());
    }
    at++;
    return out;
  };
  const value = () => {
    space();
    if (line[at] === '"') return quoted();
    if (line[at] === '[') { at++; return until(']'); }
    if (line[at] === '(') {
      at++;
      const con = word(), args = until(')');
      return con === 'cat' ? new Uint8Array(Buffer.concat(args)) : { con, args };
    }
    if (line[at] === '@') { at++; return new Uint8Array(readFileSync(path.join(fixtures, text(quoted())))); }
    const token = word();
    if (!token) throw Error('unexpected ' + line[at]);
    if (/^-?\d+$/.test(token)) return BigInt(token);
    if (token[0] === '#') return { slot: Number(token.slice(1)) };
    if (token[0] === '!') return { update: Number(token.slice(1)) };
    return { con: token, args: [] };
  };
  const out = [];
  for (space(); at < line.length; space()) out.push(value());
  return out;
}

export const text = (bytes) => new TextDecoder().decode(bytes);
export const con = (name, ...args) => ({ con: name, args });
export const some = (value) => con('some', value);
export const none = con('none');
/** Stands for a part that the model does not state. */
export const ANY = con('_');
export const bytes = (value) => new TextEncoder().encode(value);

function quote(value) {
  let out = '"';
  for (const byte of value) {
    if (byte === 34 || byte === 92) out += '\\' + String.fromCharCode(byte);
    else if (byte >= 32 && byte < 127) out += String.fromCharCode(byte);
    else out += '\\x' + byte.toString(16).padStart(2, '0');
  }
  return out + '"';
}

export function print(value) {
  if (value instanceof Uint8Array) return quote(value);
  if (Array.isArray(value)) return '[' + value.map(print).join(' ') + ']';
  if (typeof value !== 'object') return String(value);
  if ('slot' in value) return '#' + value.slot;
  if ('update' in value) return '!' + value.update;
  return value.args.length ? '(' + [value.con, ...value.args.map(print)].join(' ') + ')' : value.con;
}
