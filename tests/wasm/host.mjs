// The probes in Node: node host.mjs <probe>|all <seed> <answers file or -> <build>…; all = every probe that needs no
// builds, memory limit or page of its own, one line each.
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';
import { runInNewContext } from 'node:vm';
import { rows } from './answers.mjs';
import { everywhere, probes, setup } from './probes.mjs';

const [id, seed, known, ...paths] = process.argv.slice(2);
const input = path => readFileSync(path + '.wasm');
setup({
  paths, seed, input,
  load: path => import(pathToFileURL(path + '.mjs')),
  realm: () => runInNewContext('globalThis'),
  answers: path => rows(JSON.parse(readFileSync(known)), paths.indexOf(path)),
  stream: path => WebAssembly.compileStreaming(
    new Response(input(path), { headers: { 'content-type': 'application/wasm' } })),
});
for (const label of id === 'all' ? everywhere : [id]) {
  try {
    if (!Object.hasOwn(probes, label)) throw new Error('no probe ' + label);
    await probes[label]();
    console.log('OK ' + label);
  } catch (e) {
    console.error((id === 'all' ? label + ': ' : '') + String(e).slice(0, 320));
    process.exitCode = 1;
  }
}
