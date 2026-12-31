const programs = [];

const KEPT = 64 * 1024 * 1024; // of an instance that holds more memory, the engine decides how long it lives

// What a value is, from any realm, whatever its class says about itself.
const ask = Reflect.apply;
const getter = (of, key) => Object.getOwnPropertyDescriptor(of, key).get;
const arrays = Object.getPrototypeOf(Uint8Array.prototype);
const kind = getter(arrays, Symbol.toStringTag);
const buffer = getter(arrays, "buffer");
const offset = getter(arrays, "byteOffset");
const length = getter(arrays, "byteLength");
const { values } = arrays; // it refuses an array that its buffer no longer holds
const extent = getter(ArrayBuffer.prototype, "byteLength");

const isBytes = (value) => ask(kind, value, []) === "Uint8Array";

/** The bytes of a Uint8Array as a plain view; its buffer detached or shrunk below it: a TypeError. */
const plain = (value) => {
  ask(values, value, []);
  return new Uint8Array(ask(buffer, value, []), ask(offset, value, []), ask(length, value, []));
};

/** The compiled module of the bytes, or of the module given. */
function compile(source) {
  if (isBytes(source)) return new WebAssembly.Module(plain(source));
  let bytes = true;
  try {
    ask(extent, source, []);
  } catch {
    bytes = false;
  }
  if (bytes) return new WebAssembly.Module(source);
  WebAssembly.Module.exports(source); // a TypeError for all but a compiled module
  return source;
}

/** The size of a text in UTF-8; -1: it holds a half of a character without the other half. */
function sizeOf(text) {
  let size = 0;
  for (let i = 0; i < text.length; i++) {
    const unit = text.charCodeAt(i);
    if (unit < 0x80) size += 1;
    else if (unit < 0x800) size += 2;
    else if (unit < 0xd800 || unit > 0xdfff) size += 3;
    else {
      const next = text.charCodeAt(++i);
      if (unit > 0xdbff || !(next >= 0xdc00 && next <= 0xdfff)) return -1;
      size += 4;
    }
  }
  return size;
}

/** A text of UTF-16 code units, the low byte first. */
function units(memory, place, size) {
  const view = new DataView(memory, place, size);
  let text = "";
  let codes = [];
  for (let i = 0; i < size; i += 2) {
    if (codes.push(view.getUint16(i, true)) === 4096) {
      text += String.fromCharCode(...codes);
      codes = [];
    }
  }
  return text + String.fromCharCode(...codes);
}

const wants = (id, what) => new TypeError(`${id} takes ${what}`);

/** For each shape: a function of the caller's value. `run` = the program on `size` bytes: how to write
 * them, how to read its answer, whether it can refuse them. */
const shapes = {
  encoder: (id, run) => (bytes) => {
    if (!isBytes(bytes)) throw wants(id, "a Uint8Array");
    const own = plain(bytes);
    return run(
      own.length,
      (memory, place) => new Uint8Array(memory, place, own.length).set(own),
      (memory, place, size) =>
        new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(
          new Uint8Array(memory, place, size),
        ),
    );
  },
  decoder: (id, run) => (text) => {
    if (typeof text !== "string") throw wants(id, "a string");
    const size = sizeOf(text);
    if (size < 0) return null;
    return run(
      size,
      (memory, place) => new TextEncoder().encodeInto(text, new Uint8Array(memory, place, size)),
      (memory, place, size) => new Uint8Array(new Uint8Array(memory, place, size)),
      true,
    );
  },
  utf16le: (id, run) => (text) => {
    if (typeof text !== "string") throw wants(id, "a string");
    return run(
      2 * text.length,
      (memory, place) => {
        const view = new DataView(memory, place, 2 * text.length);
        for (let i = 0; i < text.length; i++) view.setUint16(2 * i, text.charCodeAt(i), true);
      },
      units,
    );
  },
};

export function instantiate(source) {
  const module = compile(source);
  const exported = new Map(WebAssembly.Module.exports(module).map((e) => [e.name, e.kind]));
  const needed = new Map([["memory", "memory"], ["fvdep_alloc", "function"]]);
  for (const [, name] of programs) needed.set(name, "function");
  for (const [name, is] of needed)
    if (exported.get(name) !== is) throw new Error(`the WebAssembly module exports no ${is} ${name}`);
  for (const name of exported.keys())
    if (!needed.has(name)) throw new Error(`the WebAssembly module also exports ${name}`);
  let live = new WebAssembly.Instance(module).exports;
  let large; // a WeakRef: its memory never shrinks, but calls in a row need not make it anew
  const runs = (id, name) => (size, write, answer, refuses = false) => {
    try {
      live ??= large?.deref() ?? new WebAssembly.Instance(module).exports;
      const { memory, fvdep_alloc: allocate, [name]: program } = live;
      const place = allocate(size) >>> 0;
      if (place === 0) throw new RangeError("no memory for the input");
      write(memory.buffer, place);
      const at = program(place, size) >>> 0;
      const result = new DataView(memory.buffer, at, 12);
      const [status, start, count] = [0, 4, 8].map((i) => result.getUint32(i, true));
      const refused = refuses && status === 1;
      if (status !== 0 && !refused) throw new RangeError("no answer");
      const value = refused ? null : answer(memory.buffer, start, count);
      if (memory.buffer.byteLength > KEPT) {
        large = new WeakRef(live);
        live = undefined;
      }
      return value;
    } catch (cause) {
      live = large = undefined;
      throw new Error(`${id} did not finish`, { cause });
    }
  };
  return Object.freeze(
    Object.fromEntries(programs.map(([id, name, shape]) => [id, shapes[shape](id, runs(id, name))])),
  );
}
