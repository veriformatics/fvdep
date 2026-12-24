// Time + peak memory of one base64 round trip in a process of its own (run.py, contract U9 G6):
//   node cost.mjs fvdep <libfvdep_base64_encode.so> <libfvdep_base64_decode.so> <bytes>
//   node cost.mjs base64-js <package directory> <bytes>
// Bytes in, a string out, the string in, bytes out: what a caller of base64-js holds. Prints one JSON
// line: the best of 5 runs of each direction (ms), the process's peak resident set (MiB), a digest of
// both results. Run from the directory that holds the binding + its node_modules.
import { createHash } from 'node:crypto';
import { createRequire } from 'node:module';
import { join } from 'node:path';
import { load } from './fvdep_base64.mjs';

const [which, ...rest] = process.argv.slice(2);
const size = Number(rest.pop());
const data = new Uint8Array(size);
for (let i = 0; i < size; i++) data[i] = Math.imul(i, 2654435761) >>> 13;

function fvdep(encoder, decoder) {
  const [enc, dec] = [load(encoder), load(decoder)];
  return [(d) => enc.call(d).toString('latin1'), (s) => dec.call(Buffer.from(s, 'latin1'))];
}
function base64js(dir) {
  const b64 = createRequire(import.meta.url)(join(dir, 'index.js'));
  return [b64.fromByteArray, b64.toByteArray];
}
const [encode, decode] = which === 'fvdep' ? fvdep(...rest) : base64js(...rest);

function best(f, arg) {
  let [ms, out] = [Infinity, null];
  for (let i = 0; i < 5; i++) {
    out = null;
    const t = process.hrtime.bigint();
    out = f(arg);
    ms = Math.min(ms, Number(process.hrtime.bigint() - t) / 1e6);
  }
  return [ms, out];
}
const [encodeMs, text] = best(encode, data);
const [decodeMs, back] = best(decode, text);
const digest = createHash('sha256').update(text, 'latin1').update(back).digest('hex');
console.log(JSON.stringify({ encodeMs, decodeMs, peakMiB: process.resourceUsage().maxRSS / 1024, digest }));
