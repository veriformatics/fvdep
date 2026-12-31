// What the written files must do, in any engine: host.mjs runs it in Node, page.mjs in a browser. A failed probe throws
// one reproducible, bounded mismatch.
import { enc, dec, url, fromUrl, esc, all, encode, decode, escape, units, texts, invalid, random } from './reference.mjs';

// The engine's side: paths = the builds; input(path) = the bytes of <path>.wasm; load(path) = the module <path>.mjs;
// stream(path) = its module, compiled from a response; realm() = the global object of another realm; answers(path) =
// [id, input, answer] known without the build.
let paths, input, load, realm, answers, stream, draw;
export function setup(host) {
  ({ paths, input, load, realm, answers, stream } = host);
  draw = random(Number(BigInt(host.seed) & 0xffffffffn));
}

const MiB = 1024 * 1024;
const bytes = (...args) => Uint8Array.of(...args);
const ascii = s => new TextEncoder().encode(s);
const symbol = op => 'fvdep_call_' + op.replace('.', '_');
function check(ok, why) { if (!ok) throw new Error(why); }
function summary(x) {
  if (typeof x === 'string') return JSON.stringify(x.slice(0, 40)) + ' length ' + x.length;
  if (x instanceof Uint8Array) return 'bytes ' + x.slice(0, 15) + ' length ' + x.length;
  return String(x);
}
function equal(a, b, what) {
  if (b instanceof Uint8Array) {
    if (a instanceof Uint8Array && a.length === b.length) {
      for (let j = 0; j < b.length; ++j) {
        if (a[j] !== b[j]) throw new Error(what + ' byte ' + j + ': ' + a[j] + ' != ' + b[j]);
      }
      return;
    }
  } else if (a === b) return;
  throw new Error(what + ': got ' + summary(a) + ', expected ' + summary(b));
}
function throws(action, type, why) {
  try { action(); }
  catch (error) {
    check(error instanceof type, why + ': ' + error + ', expected ' + type.name);
    return error;
  }
  throw new Error(why + ': expected ' + type.name + ', got no exception');
}
function checkAnswer(api, op, x, target) {
  equal(api[op](x), target, op + '(' + summary(x) + ')');
}

function raw(path = paths[0]) {
  const module = new WebAssembly.Module(input(path));
  equal(WebAssembly.Module.imports(module).length, 0, 'import count');
  return new WebAssembly.Instance(module).exports;
}

// W2: address zero invalid for allocation. The result's empty answer address is never read.
function invoke(ex, op, data, extra = 0) {
  const n = data.length + extra, p = ex.fvdep_alloc(n) >>> 0;
  check(p !== 0 && p+n <= ex.memory.buffer.byteLength, 'bad place for ' + n);
  new Uint8Array(ex.memory.buffer, p, data.length).set(data);
  const r = ex[symbol(op)](p, data.length) >>> 0;
  const buf = ex.memory.buffer;
  check(r + 12 <= buf.byteLength, 'result outside memory');
  const v = new DataView(buf, r, 12);
  const state = v.getUint32(0, true), addr = v.getUint32(4, true), len = v.getUint32(8, true);
  if (state === 1) {
    check(addr === 0 && len === 0, 'refusal triple 1,' + addr + ',' + len);
    return null;
  }
  equal(state, 0, 'answer status');
  if (!len) return bytes();
  check(addr + len <= buf.byteLength, 'answer outside memory');
  return new Uint8Array(buf, addr, len).slice();
}

const rawCases = {
  'W2.answers'() {
    const ex = raw(), regexp = raw(paths[1]);
    for (const n of [0, 1, 2, 3, 4, 253, 254, 255, 256, 257, 4097, 65537, ...draw(80)]) {
      const data = draw(n);
      for (const web of [false, true]) {
        const [to, from] = web ? [url, fromUrl] : [enc, dec];
        const text = ascii(encode(data, web));
        equal(invoke(ex, to, data), text, to + ' n=' + n);
        equal(invoke(ex, from, text), data, from + ' n=' + n);
      }
    }
    for (const s of texts(draw)) equal(invoke(regexp, esc, units(s)), units(escape(s)), 'escape ' + summary(s));
  },
  'W2.refusal'() {
    const ex = raw(), regexp = raw(paths[1]);
    for (const op of all) equal(invoke(ex, op, bytes()), bytes(), op + ' empty');
    equal(invoke(regexp, esc, bytes()), bytes(), 'escape empty');
    for (const n of [1, 3, 65, 257]) equal(invoke(regexp, esc, draw(n)), null, 'odd length ' + n);
    for (const op of [dec, fromUrl]) {
      for (const s of invalid) equal(invoke(ex, op, ascii(s)), decode(s, op === fromUrl), op + ' ' + summary(s));
      for (const bad of [bytes(255), bytes(0xc0,128), bytes(0xe2,0x82), bytes(0xed,160,128), bytes(0xf4,144,128,128)])
        equal(invoke(ex, op, bad), null, 'invalid UTF-8 ' + bad);
    }
  },
  'W2.place'() {
    const ex = raw();
    equal(invoke(ex, enc, bytes()), bytes(), 'zero-length place');
    for (const n of [0x80000000, 0xfffffffe, 0xffffffff]) {
      equal(ex.fvdep_alloc(n), 0, 'allocation ' + n);
      equal(invoke(ex, enc, bytes(251), 31), ascii('+w=='), 'shorter after refused alloc');
    }
  },
  'W2.traps'() {
    function trap(label, action) { throws(() => action(raw()), WebAssembly.RuntimeError, label); }
    trap('before alloc', ex => ex[symbol(enc)](1, 0));
    trap('zero place', ex => { ex.fvdep_alloc(1); ex[symbol(enc)](0, 1); });
    trap('offset place', ex => ex[symbol(enc)](ex.fvdep_alloc(4)+1, 1));
    trap('too long', ex => ex[symbol(enc)](ex.fvdep_alloc(1), 2));
    trap('unsigned length', ex => ex[symbol(enc)](ex.fvdep_alloc(1), -1));
    trap('expired on alloc failure', ex => {
      const p = ex.fvdep_alloc(1);
      equal(ex.fvdep_alloc(-1), 0, 'oversize');
      ex[symbol(enc)](p, 1);
    });
    trap('same place across ids', ex => {
      const p = ex.fvdep_alloc(0);
      ex[symbol(enc)](p, 0);
      ex[symbol(url)](p, 0);
    });
  },
  'W2.names'() {
    const ex = raw();
    for (const [op, expected] of [[enc, '+w=='], [url, '-w==']])
      equal(invoke(ex, op, bytes(251)), ascii(expected), op + ' 0xFB');
  },
  'R5.apart'() {
    for (const [j, op] of [enc, url].entries()) {
      const ex = raw(paths[j]);
      equal(invoke(ex, op, bytes(251)), ascii(j ? '-w==' : '+w=='), 'separate ' + op);
      check(!ex[symbol(j ? enc : url)], 'extra export in single-id file');
    }
  },
  W3() {
    const ex = exhaust();
    throws(() => ex.fvdep_alloc(0), WebAssembly.RuntimeError, 'alloc after in-program trap');
    throws(() => ex[symbol(url)](0, 0), WebAssembly.RuntimeError, 'call after in-program trap');
  },
  W4() {
    const ex = raw(), regexp = raw(paths[1]);
    const data = draw(1800), text = ascii(encode(data)), web = ascii(encode(data, true));
    const string = 'x-&\t{}💡\uD800', u = units(string), answer = units(escape(string));
    function round() {
      equal(invoke(ex, enc, data), text, 'encoder constant');
      equal(invoke(ex, fromUrl, web), data, 'decoder constant');
      equal(invoke(regexp, esc, u), answer, 'escape table');
    }
    for (let i = 0; i < 12; ++i) round();
    const sizes = () => ex.memory.buffer.byteLength + regexp.memory.buffer.byteLength;
    const warm = sizes();
    for (let i = 0; i < 300; ++i) round();
    equal(sizes(), warm, 'retained memory after warmup');
  },
  W5() {
    const ex = raw();
    equal(ex.fvdep_alloc(16*MiB), 0, 'allocation over engine limit');
    equal(invoke(ex, enc, bytes(1)), ascii('AQ=='), 'after capacity refusal');
    exhaust();
  },
};

// Its callers run with --wasm-max-mem-pages=256. A call can fit the input, but not its answer too.
function exhaust() {
  const ex = raw(), n = 8*MiB;
  const p = ex.fvdep_alloc(n);
  check(p > 0, '8 MiB did not fit before entry');
  new Uint8Array(ex.memory.buffer, p, n).fill(0);
  throws(() => ex[symbol(enc)](p, n), WebAssembly.RuntimeError, 'W5 memory ends inside program');
  return ex;
}

// Observe the public WebAssembly constructor without substituting a module, instance or export.
const made = [];
WebAssembly.Instance = new Proxy(WebAssembly.Instance, {
  construct(target, args, receiver) {
    const instance = Reflect.construct(target, args, receiver);
    made.push(new WeakRef(instance.exports.memory));
    return instance;
  },
});
async function open(path = paths[0]) {
  const module = await load(path);
  equal(Object.keys(module).join(), 'instantiate', 'loader exports');
  const source = Uint8Array.from(input(path));
  const instantiate = module.instantiate;
  const api = instantiate(source);
  return { source, instantiate, api };
}
function checkApi(api, ids) {
  check(Object.isFrozen(api), 'answer is not frozen');
  const keys = Reflect.ownKeys(api);
  equal(keys.length, ids.length, 'own keys');
  for (let i = 0; i < ids.length; ++i) {
    equal(keys[i], ids[i], 'own key order');
    equal(typeof api[ids[i]], 'function', ids[i]);
  }
}

// A valid foreign binary: same names with one wrong kind, or one extra export.
function foreign(wrong) {
  const names = ['memory', 'fvdep_alloc', ...all.map(symbol)];
  if (!wrong) names.push('extra');
  const exports = names.flatMap((name, i) => [name.length, ...ascii(name), !i || wrong && i === 1 ? 2 : 0, 0]);
  check(exports.length+1 < 256, 'fixture export section');
  return new WebAssembly.Module(bytes(0,97,115,109,1,0,0,0, 1,4,1,96,0,0, 3,2,1,0, 5,3,1,0,1,
      7, (exports.length+1) | 128, exports.length+1 >> 7, names.length, ...exports, 10,4,1,2,0,11));
}

// The same bytes as values of another realm.
function foreignSources(source) {
  const { Uint8Array: Bytes, WebAssembly: Wasm } = realm();
  const b = Bytes.from(source);
  check(!(b instanceof Uint8Array), 'the other realm is this one');
  return [b.buffer, b, new Wasm.Module(b)];
}

// The bytes of the newest instance's memory, 0 once it is gone.
const held = () => made.at(-1).deref()?.buffer.byteLength ?? 0;

// n zero bytes; null: this engine makes no such array (Node makes each one that is asked for here).
function sparse(n) {
  try { return new Uint8Array(n); }
  catch (e) {
    check(e instanceof RangeError && !globalThis.process, 'no array of ' + n + ' bytes: ' + e);
    return null;
  }
}

// action() from the end of the engine's stack upwards, at each 64th depth, until it answers: every failure makes a new
// instance, + a browser reserves gigabytes of addresses for each.
function deep(action, depth = 0) {
  try { return deep(action, depth + 1); }
  catch (e) {
    if (depth % 64) throw e;
    return action();
  }
}

const loaderCases = {
  async 'L1.source'() {
    const { source, instantiate } = await open();
    const local = Uint8Array.from(source);
    const padded = new Uint8Array(source.length + 11).fill(255);
    padded.set(source, 6);
    const inputs = [local.buffer, local, new WebAssembly.Module(local), padded.subarray(6, -5), input(paths[0]),
      ...foreignSources(source)];
    for (const item of inputs) {
      const count = made.length;
      const api = instantiate(item);
      check(made.length > count, 'deferred instantiation');
      checkAnswer(api, url, bytes(251), '-w==');
    }
    const subclass = class extends Uint8Array { get length() { return 1; } get byteOffset() { return 0; } };
    checkAnswer(instantiate(new subclass(padded.buffer, 6, source.length)), enc, bytes(251), '+w==');
    for (const value of [undefined, null, false, 42, 'wasm', {}, [], new DataView(local.buffer),
      new Uint16Array(4), new Uint8ClampedArray(local), new Int8Array(local),
      { [Symbol.toStringTag]: 'Uint8Array', buffer: local.buffer }, new SharedArrayBuffer(1)])
      throws(() => instantiate(value), TypeError, 'non-source');
    for (const b of [bytes(), bytes(0, 0, 0, 0), local.subarray(0, -1)])
      throws(() => instantiate(b), WebAssembly.CompileError, 'malformed bytes');
    const empty = new WebAssembly.Module(bytes(0,97,115,109,1,0,0,0));
    for (const other of [empty, foreign(true), foreign(false)])
      throws(() => instantiate(other), Error, 'foreign module');
  },
  async 'L1.answer'() {
    const { source, api, instantiate } = await open();
    checkApi(api, all);
    const one = made.at(-1).deref();
    const second = instantiate(source);
    checkApi(second, all);
    check(!!one && one !== made.at(-1).deref(), 'shared instance memory');
    checkAnswer(api, enc, bytes(251), '+w==');
    checkAnswer(second, url, bytes(251), '-w==');
    checkApi((await open(paths[1])).api, [esc]);
    checkApi((await open(paths[2])).api, [enc, url]);
  },
  async 'L2.encoder'() {
    const { api } = await open();
    for (const n of [0,1,2,3,4,5,6,7,8, MiB, ...draw(100)]) {
      const data = draw(n);
      for (const op of [enc, url]) checkAnswer(api, op, data, encode(data, op === url));
    }
  },
  async 'L2.decoder'() {
    const { api } = await open();
    for (const op of [dec, fromUrl]) {
      const web = op === fromUrl;
      const checkText = s => checkAnswer(api, op, s, decode(s, web));
      for (const s of invalid) checkText(s);
      for (const n of [0,1,2,3,4,5, ...draw(100)]) {
        const x = draw(n), text = encode(x, web);
        checkAnswer(api, op, text, x);
        if (n) {
          const i = (draw(1)[0] * text.length) >> 8;
          checkText(text.slice(0, i) + String.fromCharCode(draw(1)[0]) + text.slice(i+1));
        }
      }
      // The last sextet's unused bits must vanish, in both padded forms.
      for (const c of 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/-_') {
        checkText('A' + c + '==');
        checkText('AA' + c + '=');
      }
    }
  },
  async 'L2.utf16le'() {
    const { api } = await open(paths[1] ?? paths[0]);
    function run(s) {
      const expected = escape(s);
      if (RegExp.escape) equal(expected, RegExp.escape(s), 'independent reference vs engine');
      checkAnswer(api, esc, s, expected);
    }
    for (let i = 0; i < 65536; ++i) run(String.fromCharCode(i));
    for (const s of texts(draw)) run(s);
  },
  async 'L2.arguments'() {
    const { api } = await open();
    const other = (await open(paths[1])).api;
    class Child extends Uint8Array {}
    class Liar extends Uint8Array {
      get length() { return 2; }
      get byteOffset() { return 0; }
      get byteLength() { return 0; }
      get buffer() { return new ArrayBuffer(0); }
      get [Symbol.toStringTag]() { return 'Int8Array'; }
    }
    const block = bytes(99, 251, 77).buffer;
    const shared = new Uint8Array(new SharedArrayBuffer(1));
    shared[0] = 251;
    const own = globalThis.Buffer ? [Buffer.from(block, 1, 1)] : [];
    for (const x of [...own, new Child(block, 1, 1), new Liar(block, 1, 1), shared, realm().Uint8Array.of(251)]) {
      try {
        checkAnswer(api, enc, x, '+w==');
        checkAnswer(api, url, x, '-w==');
      } catch (e) { throw new Error(x.constructor.name + ': ' + e); }
    }
    const detached = bytes(251);
    structuredClone(detached.buffer, { transfer: [detached.buffer] });
    const shrunk = new ArrayBuffer(2, { maxByteLength: 2 }), cut = new Uint8Array(shrunk, 1, 1);
    shrunk.resize(1); // the view's one byte is gone
    const count = made.length;
    for (const x of [block, [251], undefined, null, 251, 'x', {}, new DataView(block), detached, cut,
      new Int8Array(block), new Uint16Array(2), new Uint8ClampedArray(block), { [Symbol.toStringTag]: 'Uint8Array' }])
      throws(() => api[enc](x), TypeError, 'invalid encoder argument');
    for (const f of [api[dec], api[fromUrl], other[esc]]) {
      for (const x of [new String(''), 1, [], {}, bytes(1), null, undefined]) throws(() => f(x), TypeError, 'non-string');
      throws(f, TypeError, 'missing text');
    }
    throws(api[url], TypeError, 'missing bytes');
    checkAnswer(api, enc, bytes(251), '+w==');
    checkAnswer(other, esc, 'z', '\\x7a');
    equal(made.length, count, 'argument error discarded an instance');
  },
  async 'L2.fresh'() {
    const { api } = await open();
    const x = draw(1000), copy = x.slice();
    const encoded = api[enc](x);
    equal(x, copy, 'input changed');
    const a = api[dec](encoded), b = api[dec](encoded);
    equal(a, copy, 'first decode');
    equal(b, copy, 'second decode');
    check(a !== b && a.buffer !== b.buffer, 'shared result storage');
    a[0] ^= 255;
    equal(b, copy, 'write leaked to another result');
    checkAnswer(api, dec, encoded, copy);
    const other = draw(3000);
    checkAnswer(api, url, other, encode(other, true));
    equal(b, copy, 'later call changed retained bytes');
    check(api[dec]('') !== api[dec](''), 'empty answer reused');
  },
  async 'L4.size'() {
    const { api } = await open();
    // Sparse zero pages only: never initialize, copy or iterate these views in the harness.
    for (const n of [2**31, 2**32 + 1]) {
      const huge = sparse(n);
      if (!huge) continue;
      const count = made.length;
      const e = throws(() => api[enc](huge), Error, 'over 31-bit input');
      check(e.message.includes(enc), 'large-input error omits id');
      checkAnswer(api, enc, bytes(251), '+w==');
      check(made.length > count, 'retained instance after size limit');
    }
  },
  async 'L4.exhausted'() {
    const { api } = await open();
    for (const n of [8, 16]) {
      const count = made.length;
      const e = throws(() => api[enc](new Uint8Array(n*MiB)), Error, 'memory exhausted');
      check(e.message.includes(enc), 'exhaustion error omits id');
      if (n === 8) check(e.cause instanceof WebAssembly.RuntimeError, 'lost trap cause');
      checkAnswer(api, enc, bytes(251), '+w==');
      check(made.length > count, 'retained exhausted instance');
    }
  },
  async 'L4.large'() {
    const { api } = await open();
    for (const n of [1,2,4,8,16,32]) {
      const size = n * MiB;
      const result = api[enc](new Uint8Array(size));
      equal(result.length, Math.ceil(size/3)*4, 'large answer length');
      equal(result.slice(0,4), 'AAAA', 'large answer prefix');
      if (held() > 64*MiB) {
        const count = made.length;
        for (let i = 0; i < 3; ++i) checkAnswer(api, enc, bytes(251), '+w==');
        equal(made.length, count, 'instances after calls in a row');
        // Its memory never shrinks: it must be the engine's to take back as soon as no call runs.
        for (let i = 0; globalThis.gc && i < 5 && held(); ++i) {
          await new Promise(done => setTimeout(done));
          gc();
        }
        check(!globalThis.gc || !held(), 'an instance of ' + held() + ' bytes that nothing takes back');
        // After a call that failed, the next one never gets the same instance.
        api[enc](new Uint8Array(size));
        const huge = sparse(2**31), next = made.length;
        if (huge) {
          throws(() => api[enc](huge), Error, 'too large, after a large call');
          checkAnswer(api, enc, bytes(251), '+w==');
          equal(made.length, next + 1, 'instances after a failed call');
        }
        return;
      }
    }
    throw new Error('no call crossed 64 MiB');
  },
};

// A module with W2's exports, one page of memory + one function behind every id: `code` = its body, `block` = the bytes
// at place 16. fvdep_alloc gives 1024 whatever it is asked for, or what `place` pushes.
function module_(ids, code, block, place = [65,128,8]) {
  const list = items => [items.length, ...items.flat()];
  const section = (code, items) => { const body = list(items); check(body.length < 128, 'fixture section'); return [code, body.length, ...body]; };
  const name = (text, kind, index) => [text.length, ...ascii(text), kind, index];
  const exports = [name('memory', 2, 0), name('fvdep_alloc', 0, 0), ...ids.map(op => name(symbol(op), 0, 1))].flat();
  return new WebAssembly.Module(bytes(0,97,115,109, 1,0,0,0,
    ...section(1, [[96,1,127,1,127], [96,2,127,127,1,127]]), ...section(3, [[0], [1]]), ...section(5, [[1,1,1]]),
    7, (exports.length+1) | 128, (exports.length+1) >> 7, ids.length + 2, ...exports,
    ...section(10, [[place.length + 2, 0, ...place, 11], [code.length + 2, 0, ...code, 11]]), ...section(11, [[0,65,16,11, block.length, ...block]])));
}
// Every call gives the same three numbers + the bytes at place 64: what a loader makes of an answer that no program of
// ours gives.
function canned(ids, [status, place, size], data, alloc = undefined) {
  const block = new Uint8Array(48 + data.length), view = new DataView(block.buffer);
  [status, place, size].forEach((n, i) => view.setUint32(4 * i, n, true));
  block.set(data, 48);
  return module_(ids, [65,16], block, alloc);
}
// Every call answers its own input: what a loader makes of a value on the way in + on the way out.
const echo = ids => module_(ids, [65,16, 32,0, 54,2,4, 65,16, 32,1, 54,2,8, 65,16], bytes(0,0,0,0, 0,0,0,0, 0,0,0,0));

// N3: every engine, the answers known without the build among them.
const engineCases = {
  async 'N3.answers'() {
    for (const path of paths) {
      const { api } = await open(path);
      const rows = answers(path);
      check(rows.length > 99, 'too few answers for ' + path);
      for (const [op, x, answer] of rows) checkAnswer(api, op, x, answer);
    }
  },
  async 'N3.large'() {
    const { api } = await open(), other = (await open(paths[1])).api;
    for (const web of [false, true]) {
      const data = draw(MiB + web), text = encode(data, web);
      checkAnswer(api, web ? url : enc, data, text);
      checkAnswer(api, web ? fromUrl : dec, text, data);
      checkAnswer(api, web ? fromUrl : dec, text.slice(0, -1) + '!', null);
    }
    const some = [...texts(draw)].join('a+b 雪');
    const text = some.repeat(Math.ceil(MiB / some.length));
    checkAnswer(other, esc, text, escape(text));
  },
  // Two builds of the same ids live at once, + the module of one behind the loader of the other: names are all that it
  // checks, + they must be its own, no more.
  async 'N3.beside'() {
    const one = await open(paths[2]), two = await open(paths[3]);
    const crossed = two.instantiate(one.source);
    throws(() => two.instantiate(input(paths[0])), Error, 'the module of a larger build');
    for (let n = 0; n < 40; ++n) {
      const data = draw(n);
      for (const api of [one.api, two.api, crossed])
        for (const op of [enc, url]) checkAnswer(api, op, data, encode(data, op === url));
    }
  },
  async 'L2.echo'() {
    const api = (await open()).instantiate(echo(all));
    const other = (await open(paths[1])).instantiate(echo([esc]));
    const fits = [...texts(draw)].filter(s => s.length < 20_000);
    for (let i = 0; i < 65536; ++i) fits.push(String.fromCharCode(i), 'a' + String.fromCharCode(i, 0xdc00));
    for (const s of fits) {
      checkAnswer(other, esc, s, s);
      checkAnswer(api, dec, s, s.isWellFormed() ? ascii(s) : null);
      if (s.isWellFormed()) checkAnswer(api, enc, ascii(s), s);
    }
  },
  async 'L4.answers'() {
    const { instantiate } = await open(), other = (await open(paths[1])).instantiate;
    const failed = (f, x, op, why) => {
      const e = throws(() => f(x), Error, why);
      check(e.message.includes(op) && e.cause instanceof Error, why + ': ' + e);
    };
    const end = 65536, bad = [[2, 64, 0], [0, 64, end], [0, end - 1, 4], [0, 0xfffffffc, 4]];
    for (const triple of bad) {
      const api = instantiate(canned(all, triple, bytes(65)));
      failed(api[enc], bytes(1), enc, 'encoder ' + triple);
      failed(api[dec], 'QQ==', dec, 'decoder ' + triple);
      failed(other(canned([esc], triple, bytes(65)))[esc], 'a', esc, 'utf16le ' + triple);
    }
    const give = data => canned(all, [0, 64, data.length], data);
    checkAnswer(instantiate(give(bytes(0xef,0xbb,0xbf,65))), enc, bytes(1), '\uFEFFA');
    for (const data of [bytes(255), bytes(0xe2,0x82), bytes(0xed,160,128)])
      failed(instantiate(give(data))[enc], bytes(1), enc, 'no UTF-8 ' + data);
    checkAnswer(instantiate(give(bytes(0,255))), dec, 'QQ==', bytes(0,255));
    // No place: the program must not run, whatever it would say.
    failed(instantiate(canned(all, [0, 64, 1], bytes(65), [65,0]))[enc], bytes(1), enc, 'no place');
    const refused = canned(all, [1, 0, 0], bytes());
    checkAnswer(instantiate(refused), dec, 'QQ==', null);
    failed(instantiate(refused)[enc], bytes(1), enc, 'an encoder that refuses');
    failed(other(canned([esc], [0, 64, 3], bytes(97,0,98)))[esc], 'a', esc, 'half a code unit');
    checkAnswer(other(canned([esc], [0, 64, 4], bytes(0x3d,0xd8,0,0xfe))), esc, 'a', '\uD83D\uFE00');
  },
  // A page whose policy forbids WebAssembly gets the engine's own error.
  async 'L1.policy'() {
    const { instantiate } = await load(paths[0]);
    const e = throws(() => instantiate(input(paths[0])), Error, 'compiled against the policy');
    check(!(e instanceof TypeError) && !/fvdep/.test(e.message), 'not the engine\'s error: ' + e);
  },
  async 'N3.stream'() {
    const { instantiate } = await open();
    checkAnswer(instantiate(await stream(paths[0])), enc, bytes(251), '+w==');
  },
  async 'L4.stack'() {
    const { api } = await open(), other = (await open(paths[1])).api;
    const data = draw(5000), text = encode(data), odd = '-x&\t{}💡\uD800'.repeat(500);
    for (let n = 0; n < 5; ++n) {
      equal(deep(() => api[enc](data)), text, 'encoder at the end of the stack');
      equal(deep(() => api[dec](text)), data, 'decoder at the end of the stack');
      equal(deep(() => other[esc](odd)), escape(odd), 'escape at the end of the stack');
      checkAnswer(api, enc, bytes(251), '+w==');
    }
  },
};

export const probes = { ...rawCases, ...loaderCases, ...engineCases };
// Each of these needs its own builds, a lower limit of the engine's memory (Node has a switch for it, a page has none) or
// a page of its own.
const alone = ['R5.apart', 'W3', 'W5', 'L4.exhausted', 'L1.policy'];
export const everywhere = Object.keys(probes).filter(label => !alone.includes(label));
