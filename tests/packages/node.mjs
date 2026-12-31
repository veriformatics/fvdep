import { createRequire } from 'node:module';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { Script, createContext, runInContext, runInNewContext } from 'node:vm';
import { api, exercise, same, throws, check } from './probes.mjs';
import { watch, once, recover, quiet, deny, inputs } from './observe.mjs';

const req = createRequire(import.meta.url);
const rx = '@veriformatics/regexp-escape', b64 = '@veriformatics/base64';
const esm = async () => api((await import(rx)).default, await import(b64));
const cjs = () => api(req(rx), req(b64));
const [mode, seed] = process.argv.slice(2);
const other = runInNewContext('new Uint8Array([0,251,255,0]).subarray(1,3)');

async function paths() {
  for (const pkg of [rx, b64]) {
    const sub = pkg + '/package.json';
    same(req(sub).name, pkg, 'require metadata');
    same((await import(sub, {with: {type:'json'}})).default.name, pkg, 'import metadata');
    check(req.resolve(pkg).endsWith('/index.cjs'), 'require root');
    check(import.meta.resolve(pkg).endsWith('/index.mjs'), 'import root');
    for (const path of ['README.md', 'LICENSE', 'index.mjs', 'index.cjs', 'index.d.mts', 'index.d.cts',
                        'proof/fvdep.lock', 'proof/fvdep.toml', 'x', '', pkg.split('/')[1] + '.wasm.json']) {
      const name = pkg + '/' + path;
      for (const fn of [() => req.resolve(name), () => import.meta.resolve(name)]) {
        same(throws(fn, Error, name).code, 'ERR_PACKAGE_PATH_NOT_EXPORTED', name);
      }
    }
  }
}

function globals() {
  return new Map(Reflect.ownKeys(globalThis).map(k => [k, Object.getOwnPropertyDescriptor(globalThis,k)]));
}
function unchanged(before) {
  const after = globals();
  for (const key of after.keys()) check(before.has(key), 'new global ' + String(key));
  for (const [k,d] of before) {
    check(after.has(k), 'deleted global ' + String(k));
    for (const field of Object.keys(d)) {
      check(Object.is(after.get(k)[field], d[field]), 'changed global ' + String(k));
    }
  }
}
async function versions(state) {
  const two = await import('./second/use.mjs');
  const a = await esm(), b = two.api;
  const order = [a,b];
  for (let i = 0; i < order.length; ++i) {
    const prefix = i ? 'second/' : '';
    once(order[i], state);
    for (const [j, pkg] of [b64,rx].entries()) {
      const dir = prefix + 'node_modules/' + pkg + '/';
      const meta = JSON.parse(readFileSync(dir + 'package.json'));
      if (i) check(meta.version !== req(pkg + '/package.json').version, 'same version twice');
      const record = JSON.parse(readFileSync(dir + pkg.split('/')[1] + '.wasm.json'));
      const actual = createHash('sha256').update(state.compiled[2*i+j]).digest('hex');
      same(actual, record.wasm, pkg + '@' + meta.version + ' compiled another module');
    }
  }
  for (const f of [a,b,a]) same(f.encode(Uint8Array.of(77)), 'TQ==', 'side by side');
  same(state.compiled.length, 4, 'recompiled after loading another copy');
}

function realms() {
  // Two V8 realms in one thread; no require, filesystem, network, or code from strings in either program.
  const modules = [rx,b64].map(pkg => new Script('(function (module, exports) {\n' +
    readFileSync(req.resolve(pkg), 'utf8') + '\n})'));
  for (let i = 0; i < 2; i++) {
    const ctx = createContext({TextEncoder, TextDecoder, atob, Buffer}, {codeGeneration:{strings:false, wasm:true}});
    const count = runInContext('({compiled: 0})', ctx);
    const wasm = runInContext('WebAssembly', ctx);
    wasm.Module = new Proxy(wasm.Module, {construct(target, args) {
      count.compiled++;
      return Reflect.construct(target, args);
    }});
    const [escape, base64] = modules.map(script => {
      const module = {exports:{}};
      script.runInContext(ctx)(module, module.exports);
      return module.exports;
    });
    same(count.compiled, 0, 'realm load');
    for (let j = 0; j < 4; j++) {
      same(base64.encodeUrl(other), '-_8=', 'third-realm view');
      same(escape('\ud800'), '\\ud800', 'realm escape');
      const answer = base64.decode('TQ==');
      check(answer instanceof runInContext('Uint8Array', ctx), 'answer allocated in another realm');
      same(answer[0], 77, 'realm decoder');
    }
    same(count.compiled, 2, 'compilation count in realm ' + i);
  }
}

if (mode === 'paths') await paths();
else if (mode === 'realms') realms();
else if (mode === 'answers') {
  for (const f of [await esm(), cjs()]) exercise(f, seed, other);
} else if (mode === 'bundle') {
  for (const entry of ['esm', 'cjs']) {
    const {escape, base64} = (await import('./node-' + entry + '.mjs')).default;
    exercise(api(escape, base64), seed, other);
  }
} else if (mode === 'none') {
  delete globalThis.WebAssembly;
  for (const f of [await esm(), cjs()]) {
    for (const [key, fn] of Object.entries(f)) {
      const error = throws(() => fn(inputs[key]), Error, key + ' without WebAssembly');
      check(error.message.includes('WebAssembly'), key + ' error: ' + error.message);
    }
    same(throws(() => f.escape(null), TypeError, 'escape type').message, 'Expected a string', 'escape error');
  }
} else {
  const state = watch();
  if (mode === 'versions') await versions(state);
  else {
    globals(); // In Node 26 reading the descriptors itself creates two undici dispatcher symbols.
    const before = globals();
    const both = [await esm(), cjs()];
    if (mode === 'load') { quiet(state); unchanged(before); }
    for (const f of both) {
      if (mode === 'retry') { state.blocked = true; deny(f); state.blocked = false; }
      if (mode === 'trap') recover(f, state);
      else once(f, state);
    }
    if (mode === 'trap') {
      // Virtual address space only: the loader must reject this length before any read or conversion.
      const over = new Uint8Array(2 ** 31);
      for (const f of both) {
        const count = state.instances;
        const error = throws(() => f.encode(over), Error, 'over the ABI limit');
        check(error.message.includes('base64.encode'), 'oversize error without id');
        same(f.encode(inputs.encode), '+w==', 'after oversize');
        same(state.instances, count + 1, 'reused instance after oversize');
      }
    }
  }
}
console.log('OK ' + mode);
