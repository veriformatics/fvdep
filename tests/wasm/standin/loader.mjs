// %HEAD%  Record: %NAME%.wasm.json
// Node: instantiate(readFileSync(path))
// Browser: instantiate(await WebAssembly.compileStreaming(fetch(url)))
// Lean: Apache-2.0; fvdep: Apache-2.0 WITH LLVM-exception. Project: publisher's licence.
const forms = /* FORMS */ {};
const tag = Object.getOwnPropertyDescriptor(Object.getPrototypeOf(Uint8Array.prototype), Symbol.toStringTag).get;
const length = Object.getOwnPropertyDescriptor(Object.getPrototypeOf(Uint8Array.prototype), 'byteLength').get;
const bufferLength = Object.getOwnPropertyDescriptor(ArrayBuffer.prototype, 'byteLength').get;
const bytes = x => tag.call(x) === 'Uint8Array';
const symbol = id => 'fvdep_call_' + id.replace('.', '_');

function compile(x) {
  if (!bytes(x)) {
    try {
      WebAssembly.Module.exports(x);
      return x;
    } catch {
      bufferLength.call(x);
    }
  }
  return new WebAssembly.Module(x);
}

function fromUnits(b) {
  if (b.length % 2) throw new Error('odd length');
  const result = [];
  for (let i = 0; i < b.length;) {
    let part = '';
    const end = Math.min(i + 16384, b.length);
    while (i < end) {
      part += String.fromCharCode(b[i] + 256 * b[i+1]);
      i += 2;
    }
    result.push(part);
  }
  return result.join('');
}

export function instantiate(source) {
  const mod = compile(source);
  const names = new Map([['memory', 'memory'], ['fvdep_alloc', 'function']]);
  for (const id in forms) names.set(symbol(id), 'function');
  for (const { name, kind } of WebAssembly.Module.exports(mod)) {
    if (names.get(name) !== kind) throw new Error('unexpected export');
    names.delete(name);
  }
  if (names.size) throw new Error('missing export');
  let instance = new WebAssembly.Instance(mod), large;
  function run(id, x) {
    const a = forms[id];
    let size, input;
    if (a === 'encoder') {
      if (!bytes(x)) throw new TypeError();
      // Throws for a detached view, without reading a subclass property.
      Uint8Array.prototype.values.call(x);
      size = length.call(x);
      input = x;
    } else {
      if (typeof x !== 'string') throw new TypeError();
      if (a === 'decoder') {
        if (!x.isWellFormed()) return null;
        input = new TextEncoder().encode(x);
        size = input.length;
      } else size = x.length * 2;
    }
    try {
      if (size > 0x7fffffff) throw new Error('size limit');
      instance ??= large?.deref() ?? new WebAssembly.Instance(mod);
      const ex = instance.exports;
      const p = ex.fvdep_alloc(size);
      if (!p) throw new Error('no space');
      const view = new Uint8Array(ex.memory.buffer, p, size);
      if (input) view.set(input);
      else for (let i = 0; i < size; i += 2) {
        view[i] = x.charCodeAt(i / 2);
        view[i+1] = x.charCodeAt(i / 2) >> 8;
      }
      const r = ex[symbol(id)](p, size);
      const buffer = ex.memory.buffer;
      if (buffer.byteLength > 64 * 1024 * 1024) {
        large = new WeakRef(instance);
        instance = null;
      }
      const result = new DataView(buffer, r, 12);
      if (result.getUint32(0, true)) return null;
      const n = result.getUint32(8, true);
      const data = new Uint8Array(buffer, n ? result.getUint32(4, true) : 0, n);
      if (a === 'encoder') return new TextDecoder('utf-8', { fatal: true, ignoreBOM: true }).decode(data);
      if (a === 'decoder') return data.slice();
      return fromUnits(data);
    } catch (cause) {
      instance = large = null;
      throw new Error(id + ': failed', { cause });
    }
  }
  const api = {};
  for (const id in forms) api[id] = value => run(id, value);
  return Object.freeze(api);
}
