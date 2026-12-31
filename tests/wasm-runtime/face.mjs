// The memory + the entry of c/wasm (contract docs/contracts/U21-wasm.md W2 to W5) from outside, over
// the programs of face.c: node face.mjs <seed> <module>
// FVDEP_WASM_REACHED=<file>: the functions of a module built with cover.c that ran.
import { readFileSync, writeFileSync } from "node:fs";
import { reached } from "./cover.mjs";

const [seed, path] = process.argv.slice(2);
const module = new WebAssembly.Module(readFileSync(path));
const instances = [];
const make = () => {
  const face = new WebAssembly.Instance(module).exports;
  if (face.cover_count) instances.push(face);
  return face;
};
const MiB = 2 ** 20;
let failed = 0, ran = 0, slowest = { name: "", ms: 0 };

const must = (what, truth) => {
  if (!truth) throw new Error(what);
};
const test = (name, body) => {
  const from = performance.now();
  ran++;
  try {
    body();
  } catch (error) {
    failed++;
    console.log(`FAIL ${name}: ${error.message}`);
  }
  if (performance.now() - from > slowest.ms) slowest = { name, ms: performance.now() - from };
};
const traps = (what, action) => {
  let result;
  try {
    result = action();
  } catch (error) {
    must(`${what}: ${error}`, error instanceof WebAssembly.RuntimeError || error instanceof RangeError);
    return;
  }
  throw new Error(`${what}: no trap, but ${result}`);
};
const pages = (face) => face.memory.buffer.byteLength / 65536;
const empty = pages(make()); // the module's own data + stack

const random = (() => {
  let s = Number(seed) >>> 0;
  return (n) => {
    s = (s + 0x9e3779b9) >>> 0;
    let x = s;
    x = Math.imul(x ^ x >>> 16, 0x21f0aaad);
    x = Math.imul(x ^ x >>> 15, 0x735a2d97);
    return ((x ^ x >>> 15) >>> 0) % n;
  };
})();

// One call as a host makes it: status + a copy of the answer.
const call = (face, name, bytes) => {
  const place = face.fvdep_alloc(bytes.length) >>> 0;
  must("a place", place !== 0);
  new Uint8Array(face.memory.buffer, place, bytes.length).set(bytes);
  const at = face[`fvdep_call_${name}`](place, bytes.length) >>> 0;
  const view = new DataView(face.memory.buffer);
  const [status, answer, size] = [0, 4, 8].map((i) => view.getUint32(at + i, true));
  return { status, answer, size, bytes: new Uint8Array(face.memory.buffer).slice(answer, answer + size) };
};
const row = (n, first = 0) => Uint8Array.from({ length: n }, (_, i) => first + i);
const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
const number = (n) => new Uint8Array(new Uint32Array([n]).buffer);

test("answers", () => {
  const face = make();
  for (const n of [0, 1, 2, 3, 255, 256, 257, 4096, 65536, MiB]) {
    const { status, bytes } = call(face, "echo", row(n, n));
    must(`${n} bytes come back`, status === 0 && same(bytes, row(n, n)));
  }
});
test("a refusal", () => {
  const face = make();
  const no = call(face, "maybe", new TextEncoder().encode("no")), yes = call(face, "maybe", new TextEncoder().encode("yes"));
  must("refused: 1, 0, 0", no.status === 1 && no.answer === 0 && no.size === 0);
  must("an answer in the shape of a decoder", yes.status === 0 && same(yes.bytes, new TextEncoder().encode("yes")));
  must("an empty answer is no refusal", call(face, "maybe", row(0)).status === 0);
});
test("the constants stay", () => {
  const face = make();
  const lazy = call(face, "once", row(0)).bytes;
  must("four bytes", lazy.length === 4);
  for (let i = 0; i < 300; i++) {
    must("the start's constant", same(call(face, "constant", row(i)).bytes, row(300, 7)));
    must("the lazy constant", same(call(face, "once", row(3)).bytes, lazy));
    call(face, "reuse", number(200 + i));
    call(face, "echo", row(70000).fill(255));
  }
  must("made again in another instance: the same", same(call(make(), "once", row(0)).bytes, lazy));
  must("the start ran once", same(call(face, "starts", row(0)).bytes, row(1, 1)));
  must(`each call gives its memory back (${pages(face)} pages)`, pages(face) < empty + 40);
});
test("sizes", () => {
  const face = make();
  must("0 bytes have a place", face.fvdep_alloc(0) >>> 0 !== 0);
  for (const size of [0xffffffff, 0xfffffff0, 0x80000000, 0x7fffffff, 0x7ffffff0]) {
    must(`${size} bytes: 0`, face.fvdep_alloc(size) === 0);
    traps("0 is no place", () => make().fvdep_call_echo(0, 0));
    must("the instance is usable", same(call(face, "echo", row(9)).bytes, row(9)));
  }
  must("no memory was taken for them", pages(face) < empty + 8);
  for (const size of [0xffffffff, 0xc0000000, 0x80000001]) must(`a block of ${size} bytes: 0`, face.face_malloc(size) === 0);
  traps("a program that asks for 2^31 bytes", () => call(make(), "take", number(0x7fffffff)));
});
test("numbers at the end of the memory", () => {
  for (const which of [0, 1, 2]) traps(`number ${which}`, () => call(make(), "far", number(which)));
  // 2^(2^31) = 2^(0 modulo 4) = 1 modulo 5
  for (const [which, answer] of [[3, 1], [4, 0], [5, 0]])
    must(`number ${which}`, same(call(make(), "far", number(which)).bytes, [answer]));
});
test("a place is used once, by a size that was asked for", () => {
  traps("no fvdep_alloc before", () => make().fvdep_call_echo(65540, 0));
  traps("a place of 0", () => {
    const face = make();
    face.fvdep_alloc(4);
    return face.fvdep_call_echo(0, 0);
  });
  traps("the place of 0 after a size that does not fit", () => {
    const face = make();
    return face.fvdep_call_echo(face.fvdep_alloc(0xffffffff), 0);
  });
  traps("a second call", () => {
    const face = make(), place = face.fvdep_alloc(4);
    face.fvdep_call_echo(place, 4);
    return face.fvdep_call_echo(place, 4);
  });
  traps("a longer input", () => {
    const face = make();
    return face.fvdep_call_echo(face.fvdep_alloc(4), 5);
  });
  traps("a place beside the place", () => {
    const face = make();
    return face.fvdep_call_echo(face.fvdep_alloc(64) + 8, 4);
  });
  traps("the place of an earlier call", () => {
    const face = make(), place = face.fvdep_alloc(4);
    must("another place", face.fvdep_alloc(MiB) !== place + 1);
    return face.fvdep_call_echo(place + 16, 4);
  });
  const face = make(), place = face.fvdep_alloc(100);
  new Uint8Array(face.memory.buffer, place, 3).set(row(3, 5));
  const at = face.fvdep_call_echo(place, 3), size = new DataView(face.memory.buffer).getUint32(at + 8, true);
  must("a shorter input", size === 3);
});
test("after a trap every call traps", () => {
  for (const name of ["stop", "panic", "overflow", "deep", "eat"]) {
    const face = make(), place = face.fvdep_alloc(4);
    traps(name, () => face[`fvdep_call_${name}`](place, 4));
    traps(`fvdep_alloc after ${name}`, () => face.fvdep_alloc(4));
    traps(`a call after ${name}`, () => face.fvdep_call_echo(place, 4));
  }
});
test("memory is bounded", () => {
  const face = make();
  for (let i = 0; i < 40; i++) call(face, "reuse", number(20000));
  must(`freed blocks come back (${pages(face)} pages)`, pages(face) < empty + 40);
  const large = make(), first = row(8 * MiB, 3);
  must("a row in the place of the input", same(call(large, "replace", first).bytes, first));
  must(`the input's block is used again (${pages(large)} pages)`, pages(large) - empty < 2 * 8 * MiB / 65536);
  call(face, "grow", number(200000));
  // 200,000 places of 1, 4 + 1 byte, doubled: at most 4 * 6 * 200,000 bytes with the copies.
  must(`a row that grows in place (${pages(face)} pages)`, (pages(face) - empty) * 65536 < 24 * 200000 + 64 * 65536);
  const { bytes } = call(face, "grow", number(1000));
  must("its length", same(bytes, number(3000)));
  const before = pages(face);
  for (let i = 0; i < 50; i++) call(face, "grow", number(200000 - i));
  must("equal calls take no more", pages(face) === before);
});
test("a large first call does not hold its memory", () => {
  const face = make();
  call(face, "take", number(16 * MiB));
  const first = pages(face);
  call(face, "once", row(0)); // its constant goes behind the input
  for (let i = 0; i < 20; i++) call(face, "take", number(16 * MiB));
  must(`${pages(face)} pages after ${first}`, pages(face) <= first * 1.3 + 8);
});
test("a constant behind a large block", () => {
  // The lazy constant is made while the call holds 16 MiB before it; both sides of it are used again.
  const face = make();
  face.face_start();
  const big = face.face_malloc(16 * MiB) >>> 0;
  face.face_begin();
  const pinned = face.face_malloc(100) >>> 0;
  face.face_end();
  must("above the block", pinned > big + 16 * MiB - 1);
  const before = pages(face);
  face.face_forget();
  for (let i = 0; i < 7; i++) must("before the constant", (face.face_malloc(2 * MiB - 16) >>> 0) + 2 * MiB - 16 <= pinned);
  must("without new memory", pages(face) === before);
  must("the next one goes past it", face.face_malloc(8 * MiB) >>> 0 > pinned);
});

test("bytes copied, moved, set, compared", () => {
  const face = make();
  face.face_start();
  const at = face.face_malloc(600) >>> 0, all = () => Buffer.from(face.memory.buffer, at, 600);
  for (let round = 0; round < 400; round++) {
    const [a, b, n] = [random(250), random(250), random(300)], model = Buffer.from(all().map(() => random(3)));
    const apart = Math.abs(a - b) >= n;
    for (const [name, act] of [
      ["memset", (m) => m.fill(round & 255, a, a + n)],
      ["memmove", (m) => m.copy(m, a, b, b + n)],
      ...(apart ? [["memcpy", (m) => m.copy(m, a, b, b + n)]] : []),
    ]) {
      const expected = Buffer.from(model);
      all().set(model);
      const back = face[`face_${name}`](at + a, name === "memset" ? 0x5500 | (round & 255) : at + b, n) >>> 0;
      act(expected);
      must(`${name} of ${n} bytes from ${b} to ${a}`, back === at + a && all().equals(expected));
    }
    all().set(model);
    const order = Math.sign(face.face_memcmp(at + a, at + b, n));
    must(`memcmp of ${n} bytes at ${a} + ${b}`, order === model.compare(model, b, b + n, a, a + n));
  }
});

// A model of the memory: blocks are filled with bytes of their own + read again before they go.
test("the memory as a model", () => {
  for (let round = 0; round < 6; round++) {
    const face = make();
    face.face_start();
    const base = face.face_malloc(8) >>> 0;
    face.face_forget();
    let called = [], fixed = [], depth = 0, own = [];
    const size = () => {
      const kind = random(20);
      return kind < 12 ? random(300) : kind < 17 ? random(5000) : kind < 19 ? random(90000) : random(round ? 400000 : 3 * MiB);
    };
    const take = (into) => {
      const n = size(), place = face.face_malloc(n) >>> 0, mark = random(256);
      must("a place", place !== 0);
      must(`${place} is 4 mod 8, above the module's data`, place % 8 === 4 && place >= base);
      must("inside the memory", place + n <= face.memory.buffer.byteLength);
      new Uint8Array(face.memory.buffer, place, n).fill(mark);
      into.push({ place, n, mark });
    };
    const read = ({ place, n, mark }) => {
      if (n === 0) return;
      const all = Buffer.from(face.memory.buffer, place, n); // its first byte is right + each one equals the next
      must(`the ${n} bytes at ${place} are as they were`, all[0] === mark && all.subarray(1).equals(all.subarray(0, n - 1)));
    };
    const give = (from) => {
      const at = random(from.length), block = from[at];
      read(block);
      face.face_free(block.place, block.n);
      from[at] = from.at(-1);
      from.pop();
    };
    for (let step = 0; step < 30000; step++) {
      const kind = random(1000);
      if (depth === 0 && kind < 2) {
        [...called, ...fixed].forEach(read);
        face.face_forget();
        called = [];
      } else if (kind < 8 && depth < 3) {
        face.face_begin();
        depth++;
      } else if (kind < 16 && depth > 0) {
        face.face_end();
        if (--depth === 0) fixed.push(...own.splice(0)); // a finished constant is never freed
      } else if (depth > 0) {
        if (own.length && random(5) < 2) give(own);
        else if (fixed.length < 3000) take(own);
      } else if (called.length && random(9) < 4) give(called);
      else take(called);
    }
    [...called, ...fixed, ...own].forEach(read);
  }
});

console.log(`face: ${ran} tests, ${failed} failed; the slowest: ${slowest.name}, ${Math.round(slowest.ms)} ms`);
if (process.env.FVDEP_WASM_REACHED) {
  const ran = new Set();
  for (const face of instances) reached(face, ran);
  writeFileSync(process.env.FVDEP_WASM_REACHED, [...ran].join("\n"));
}
process.exitCode = failed ? 1 : 0;
