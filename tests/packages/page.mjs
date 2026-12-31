import { api, exercise } from './probes.mjs';
import { watch, quiet, once, deny, recover } from './observe.mjs';
import { seed, allowed } from './config.mjs';

async function probe() {
  const state = watch();
  const root = './node_modules/@veriformatics/';
  const esc = (await import(root + 'regexp-escape/index.mjs')).default;
  const base64 = await import(root + 'base64/index.mjs');
  const f = api(esc, base64);
  quiet(state);
  if (!allowed) { deny(f); return; }
  once(f, state);
  recover(f, state);
  exercise(f, seed);
  if (typeof document !== 'undefined') {
    for (const kind of ['esm','cjs']) {
      const data = (await import('./browser-' + kind + '.mjs')).default;
      const bundled = api(data.escape, data.base64);
      once(bundled, state);
      exercise(bundled, seed);
    }
  }
}

async function main() {
  try {
    await probe();
    if (typeof document === 'undefined') { postMessage('OK'); return; }
    const worker = new Worker('./page.mjs', {type:'module'});
    const answer = await new Promise(resolve => {
      worker.onmessage = e => resolve(e.data);
      worker.onerror = e => resolve(e.message || 'failed to load');
    });
    worker.terminate();
    return answer === 'OK' ? 'OK' : 'worker: ' + answer;
  } catch (error) {
    if (typeof document === 'undefined') postMessage(String(error));
    return String(error);
  }
}
const answer = await main();
// Navigation, not fetch: the contract's exact policy forbids every connection.
if (typeof document !== 'undefined') location.replace('/result?' + encodeURIComponent(answer));
