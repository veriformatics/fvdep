// Example binding (docs/contracts/U9-clib.md G2): fvdep's base64 C libraries through Koffi.
// One library = one module: `libfvdep_<m>.so` exports fvdep_{init,call,free}_<m> (S3, S7).
import { basename } from 'node:path';
import koffi from 'koffi';

const REJECTED = 1;

/** A status other than OK + REJECTED (S3: ERR_INIT 2, ERR_ARG 3, ERR_NOMEM 4, ERR_FORKED 5). */
export class FvdepError extends Error {
  constructor(stem, status) {
    super(`fvdep_${stem}: status ${status}`);
    this.status = status;
  }
}

/**
 * Loads the library at `path` + runs its module's initializer (once per process: a later init
 * returns OK at once). `call(bytes)` = the result's bytes (a fresh Buffer), or null for a
 * rejection; the C buffer is copied, then freed once, also when the copy throws.
 */
export function load(path) {
  const m = /^libfvdep_([a-z0-9_]+)\.so$/.exec(basename(path));
  if (!m) throw new Error(`not an fvdep C library: ${path}`);
  const stem = m[1];
  const lib = koffi.load(path);
  const init = lib.func(`int fvdep_init_${stem}(void)`);
  const call = lib.func(
    `int fvdep_call_${stem}(const uint8_t *in, size_t in_len, _Out_ void **out, _Out_ size_t *out_len)`,
  );
  const free = lib.func(`void fvdep_free_${stem}(void *p)`);
  const status = init();
  if (status !== 0) throw new FvdepError(stem, status);
  return {
    stem,
    call(bytes) {
      const out = [null];
      const len = [0];
      const st = call(bytes, bytes.length, out, len);
      if (st === REJECTED) return null;
      if (st !== 0) throw new FvdepError(stem, st);
      try {
        const n = Number(len[0]);
        return n === 0 ? Buffer.alloc(0) : Buffer.from(new Uint8Array(koffi.view(out[0], n)));
      } finally {
        free(out[0]);
      }
    },
  };
}
