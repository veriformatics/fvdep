import { encode, decode, escape } from './reference.mjs';
import { random, texts, invalid } from './u21-reference.mjs';
import { rows } from './u21-answers.mjs';
import known from './vectors.mjs';

export function check(value, label) { if (!value) throw new Error(label); }
function show(x) {
  if (typeof x === 'string') return JSON.stringify(x.slice(0, 36)) + ' (' + x.length + ' units)';
  if (x instanceof Uint8Array) return 'bytes ' + x.slice(0, 12) + ' (' + x.length + ')';
  return String(x);
}
export function same(got, want, where) {
  if (want instanceof Uint8Array) {
    if (Object.getPrototypeOf(got ?? {}) === Uint8Array.prototype && got.length === want.length) {
      for (let i = 0; i < want.length; i++) {
        if (got[i] !== want[i]) throw new Error(where + ' byte ' + i + ': ' + got[i] + ' != ' + want[i]);
      }
      return;
    }
  } else if (got === want) return;
  throw new Error(where + ': got ' + show(got) + ', expected ' + show(want));
}
export function throws(call, kind, where) {
  try { call(); } catch (error) {
    check(error instanceof kind, where + ': expected ' + kind.name + ', saw ' + error);
    return error;
  }
  throw new Error(where + ': no ' + kind.name);
}
export const methods = {encode: 'base64.encode', encodeUrl: 'base64.encode_url',
  decode: 'base64.decode', decodeUrl: 'base64.decode_url', escape: 'regexp.escape'};
export function api(escapeStringRegexp, base64) {
  same(typeof escapeStringRegexp, 'function', 'escape default');
  same(typeof base64, 'object', 'base64 namespace');
  const keys = Object.getOwnPropertyNames(base64).sort();
  same(keys.join(','), 'decode,decodeUrl,encode,encodeUrl', 'base64 names');
  for (const name of keys) same(typeof base64[name], 'function', name);
  return {escape: escapeStringRegexp, ...base64};
}

function invalidTypes(f) {
  const throwsIfRead = new Proxy({}, {get() { throw new Error('coerced argument'); }});
  const other = [undefined, null, true, 0, NaN, 0n, Symbol(), () => {}, new String('x'), [], {}, throwsIfRead,
    new Uint16Array(0), new Int8Array(0), new Uint8ClampedArray(3), new DataView(new ArrayBuffer(1)),
    Object.create(Uint8Array.prototype), {[Symbol.toStringTag]:'Uint8Array'}, new Proxy(new Uint8Array(0), {})];
  const detached = new Uint8Array(1);
  structuredClone(detached.buffer, {transfer: [detached.buffer]});
  const rab = new ArrayBuffer(4, {maxByteLength: 8}), past = new Uint8Array(rab, 1, 2);
  rab.resize(2);
  const good = new Uint8Array(rab, 1);
  for (const [name, fn] of Object.entries(f)) {
    const bad = name.startsWith('encode') ? ['', 'abc', detached, past, good.buffer] : [good, detached, past];
    if (typeof SharedArrayBuffer === 'function') bad.push(new SharedArrayBuffer(2));
    for (const [index,x] of [[/* omitted */], ...[...bad,...other].map(x => [x])].entries()) {
      const error = throws(() => fn(...x), TypeError, name + ' wrong argument #' + index);
      if (name === 'escape') same(error.message, 'Expected a string', 'escape error message');
    }
  }
  rab.resize(4);
  same(f.encode(past), 'AAA=', 'a view back in bounds');
  rab.resize(1);
  same(f.encodeUrl(good), '', 'a length-tracking empty view');
}

function views(f, foreign) {
  class Misleading extends Uint8Array {
    get length() { return 0; }
    get byteOffset() { return 0; }
    get byteLength() { return 70; }
    get buffer() { throw new Error('read subclass buffer'); }
    get [Symbol.toStringTag]() { return 'Other'; }
    [Symbol.iterator]() { throw new Error('read iterator'); }
    subarray() { throw new Error('called subclass'); }
  }
  const buf = Uint8Array.of(0, 251, 255, 10);
  const inputs = [buf.subarray(1, 3), new Misleading(buf.buffer, 1, 2)];
  if (typeof SharedArrayBuffer === 'function') {
    const shared = new Uint8Array(new SharedArrayBuffer(4));
    shared.set(buf);
    inputs.push(shared.subarray(1, 3));
  }
  if (typeof Buffer === 'function') inputs.push(Buffer.from(buf).subarray(1, 3));
  if (foreign) inputs.push(foreign);
  for (const input of inputs) {
    same(f.encode(input), '+/8=', 'view of a buffer');
    same(f.encodeUrl(input), '-_8=', 'view of a buffer (url)');
    same(input[0], 251, 'first byte after call');
    same(input[1], 255, 'last byte after call');
  }
  same(buf, Uint8Array.of(0, 251, 255, 10), 'surrounding bytes');
  for (const fn of [f.decode, f.decodeUrl]) {
    for (const text of ['', 'TQ==', 'AAECAw==']) {
      const a = fn(text), b = fn(text), want = decode(text, false);
      check(a !== b && a.buffer !== b.buffer, 'decoder reused its result');
      check(a.buffer instanceof ArrayBuffer, 'not a plain ArrayBuffer');
      a.fill(0xff);
      same(b, want, 'second result after change');
      same(fn(text), want, 'next call after change');
      same(b, want, 'old result after next call');
    }
  }
}

function textAnswer(f, text) {
  const want = escape(text);
  same(f.escape(text), want, 'escape ' + show(text));
  if (RegExp.escape) same(RegExp.escape(text), want, 'engine escape ' + show(text));
}

const oracle = rows(known, 0);
function recorded(f) {
  const names = Object.fromEntries(Object.entries(methods).map(([k, v]) => [v,k]));
  for (const [id,x,want] of oracle) {
    const name = names[id], url = name.endsWith('Url');
    const ref = name === 'escape' ? escape(x) : name.startsWith('encode') ? encode(x, url) : decode(x, url);
    same(ref, want, 'reference vs N3: ' + id + ' ' + show(x));
    same(f[name](x), want, id + ' ' + show(x));
    if (name === 'escape' && RegExp.escape) same(RegExp.escape(x), want, 'engine escape ' + show(x));
  }
}

export function exercise(f, seed, foreign) {
  invalidTypes(f);
  views(f, foreign);
  recorded(f);
  const draw = random(Number(BigInt(seed) & 0xffffffffn));
  for (const s of texts(draw)) textAnswer(f, s);
  const sets = ['azAZ09', '^$\\.*+?()[]{}|/', ', -\'"=<>#&!%:;@~', '\t\r\n\v\f\0',
    '\u0085\u00a0\u2002\u2028\u3000\ufeff', '\ud800\udbff', '\udc00\udfff', '雪é💡\uffff'];
  for (const group of sets) {
    for (let i = 0; i < 32; i++) {
      const s = Array.from(draw(64), x => group[x % group.length]).join('');
      textAnswer(f, s);
      check(new RegExp('^(?:' + f.escape(s) + ')$', 'u').test(s), 'escaped pattern does not match input');
    }
  }
  textAnswer(f, 'z'.repeat(524286) + '\ud800a'); // 1 MiB of UTF-16
  for (const url of [false, true]) {
    const enc = url ? f.encodeUrl : f.encode, dec = url ? f.decodeUrl : f.decode;
    for (const n of [...Array(128).keys(), 255, 256, 257, 16383, 16384, 16385, 1048576]) {
      const data = draw(n), copy = data.slice(), want = encode(data, url);
      const text = enc(data);
      same(text, want, 'encode ' + n + ' bytes');
      same(data, copy, 'input changed');
      same(dec(text), copy, 'decode(encode) ' + n);
      if (n < 256) {
        for (let j = 0; j < text.length; j += 7) {
          const s = text.slice(0,j) + String.fromCharCode(draw(1)[0]) + text.slice(j+1);
          same(dec(s), decode(s, url), 'one substitution ' + show(s));
        }
      }
    }
    const cases = [...invalid, 'A===', 'AAAA====', 'AA==AAAA', 'AAA=AAAA', 'AA=A', 'A=AA', '=AAA',
      'AA\rA', 'AAA\t', 'AAA ', 'AA\nA', 'AA\0A', 'AA💡', 'AAA\ud800', '\udfffAAA', 'TQ', 'TWE'];
    for (const c of 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/-_') {
      cases.push('A' + c + '==', 'AA' + c + '=', c + 'AAA');
    }
    for (const s of cases) same(dec(s), decode(s, url), 'decode ' + show(s));
  }
}
