// Adapter protocol v1 (docs/interface.md §8) over one fvdep base64 C library (argv[2]): the
// library's module picks the one operation it serves; any other op = an unknown op (invalid), so a
// differential run compares every request it sends.
import { createInterface } from 'node:readline';
import { load } from './fvdep_base64.mjs';

const OPS = {
  base64_encode: ['encode', 'encoder'],
  base64_decode: ['decode', 'decoder'],
  base64_encode_url: ['encodeUrl', 'encoder'],
  base64_decode_url: ['decodeUrl', 'decoder'],
};
const lib = load(process.argv[2]);
if (!(lib.stem in OPS)) throw new Error(`no base64 operation for ${lib.stem}`);
const [op, kind] = OPS[lib.stem];
const utf8 = new TextDecoder('utf-8', { fatal: true });

function reply(line) {
  let req;
  try {
    req = JSON.parse(line);
  } catch {
    return { invalid: 'not JSON' };
  }
  if (req === null || typeof req !== 'object' || Array.isArray(req) || typeof req.op !== 'string' ||
      !Array.isArray(req.args) || Object.keys(req).length !== 2) {
    return { invalid: 'not a request' };
  }
  if (req.op !== op) return { invalid: `unknown op ${req.op}` };
  if (req.args.length !== 1 || typeof req.args[0] !== 'string') return { invalid: 'arity or type' };
  const arg = req.args[0];
  if (kind === 'encoder') {
    // bytes = lowercase hex, even length; the result = the C bytes read as UTF-8 text
    if (!/^(?:[0-9a-f]{2})*$/.test(arg)) return { invalid: 'bytes are not lowercase hex' };
    return { ok: utf8.decode(lib.call(Buffer.from(arg, 'hex'))) };
  }
  // text = Unicode scalar values (a lone surrogate = invalid) → UTF-8 bytes → the C call
  if (!arg.isWellFormed()) return { invalid: 'text holds a lone surrogate' };
  const out = lib.call(Buffer.from(arg, 'utf8'));
  return out === null ? { err: 'rejected' } : { ok: out.toString('hex') };
}

const rl = createInterface({ input: process.stdin, crlfDelay: Infinity });
rl.on('line', (line) => {
  process.stdout.write(`${JSON.stringify(reply(line))}\n`);
});
