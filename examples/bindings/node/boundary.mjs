// Boundary tests (docs/contracts/U9-clib.md G2) of the Node binding: argv = <cases.jsonl> <library>…;
// modes + output as examples/bindings/python/boundary.py's (threads = 4 worker threads, each loading
// the libraries: a later init returns OK at once). Run: node --expose-gc boundary.mjs …
import { readFileSync } from 'node:fs';
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads';
import { load } from './fvdep_base64.mjs';

function readCases(file) {
  return readFileSync(file, 'utf8').split('\n').filter(Boolean).map((line) => {
    const c = JSON.parse(line);
    const want = c.out === null ? null : Buffer.from(c.out, 'hex');
    return { stem: c.stem, name: c.name, input: Buffer.from(c.in, 'hex'), want };
  });
}

function loadAll(libs) {
  return Object.fromEntries(libs.map((p) => {
    const m = load(p);
    return [m.stem, m];
  }));
}

function check(mods, c, input = c.input) {
  const got = mods[c.stem].call(input);
  if (got === null ? c.want === null : c.want !== null && got.equals(c.want)) return null;
  const show = got === null ? 'rejected' : got.subarray(0, 24).toString('hex');
  return `${c.stem}.${c.name}: got ${show}`;
}

if (!isMainThread) {
  const mods = loadAll(workerData.libs);
  const tiny = readCases(workerData.file).filter((c) => c.input.length <= 4096);
  const bad = [];
  for (let round = 0; round < 3; round++) {
    for (const c of tiny) {
      const b = check(mods, c);
      if (b) bad.push(b);
    }
  }
  parentPort.postMessage({ bad, count: 3 * tiny.length });
} else {
  const [file, ...libs] = process.argv.slice(2);
  const mods = loadAll(libs);
  const cases = readCases(file);
  let failed = 0;
  const report = (mode, bad, count) => {
    for (const b of bad.slice(0, 10)) console.log(`FAIL ${mode} ${b}`);
    failed += bad.length;
    if (bad.length === 0) console.log(`PASS ${mode} ${count}`);
  };

  report('plain', cases.map((c) => check(mods, c)).filter(Boolean), cases.length);

  const small = cases.filter((c) => c.input.length <= 65536);
  report('offset', small.map((c) => {
    const buf = Buffer.concat([Buffer.alloc(3, 0xa5), c.input, Buffer.alloc(5, 0x5a)]);
    return check(mods, c, buf.subarray(3, 3 + c.input.length));
  }).filter(Boolean), small.length);

  const results = await Promise.all([0, 1, 2, 3].map(() => new Promise((resolve, reject) => {
    const w = new Worker(new URL(import.meta.url), { workerData: { file, libs } });
    w.once('message', resolve);
    w.once('error', reject);
  })));
  report('threads', results.flatMap((r) => r.bad), results.reduce((n, r) => n + r.count, 0));

  const enc = mods.base64_encode;
  const dec = mods.base64_decode;
  const data = Buffer.alloc(256 * 1024);
  for (let i = 0; i < data.length; i++) data[i] = i & 255;
  for (let i = 0; i < 30; i++) dec.call(enc.call(data));
  globalThis.gc?.();
  const before = process.memoryUsage.rss();
  const bad = [];
  for (let i = 0; i < 300; i++) {
    const back = dec.call(enc.call(data));
    if (back === null || !back.equals(data)) {
      bad.push(`round trip ${i}`);
      break;
    }
  }
  globalThis.gc?.();
  const grown = process.memoryUsage.rss() - before;
  if (grown >= 64 * 1024 * 1024) bad.push(`resident set grew ${grown >> 20} MiB over 300 round trips`);
  report('own', bad, 300);
  process.exitCode = failed ? 1 : 0;
}
