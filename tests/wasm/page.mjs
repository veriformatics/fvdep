// The probes in a browser: plan.json says which; each line goes back to the server that gave the page as soon as it is
// known (a page that ends in the middle still says where), `end` after the last one.
import { rows } from './answers.mjs';
import { everywhere, probes, setup } from './probes.mjs';

const get = async name => {
  const response = await fetch(name);
  if (!response.ok) throw new Error(name + ': ' + response.status);
  return response;
};
const tell = line => fetch('said', { method: 'POST', body: line });
try {
  const { seed, paths, only } = await (await get('plan.json')).json();
  const known = await (await get('answers.json')).json();
  const files = new Map();
  for (const path of paths) files.set(path, new Uint8Array(await (await get(path + '.wasm')).arrayBuffer()));
  const frame = document.body.appendChild(document.createElement('iframe'));
  setup({
    paths, seed,
    input: path => files.get(path).slice(),
    load: path => import('./' + path + '.mjs'),
    realm: () => frame.contentWindow,
    answers: path => rows(known, paths.indexOf(path)),
    stream: path => WebAssembly.compileStreaming(fetch(path + '.wasm')),
  });
  for (const label of only ?? everywhere) {
    try {
      await probes[label]();
      await tell('OK ' + label);
    } catch (e) { await tell(label + ': ' + String(e).slice(0, 320)); }
  }
} catch (e) { await tell('page: ' + String(e).slice(0, 320)); }
await tell('end');
