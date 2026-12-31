// Synchronous observations: the compiled bytes, allocations, calls, instance identity and propagated engine errors.
import {same, throws, check, methods} from './probes.mjs';

export const inputs = {escape: 'a', encode: Uint8Array.of(251), encodeUrl: Uint8Array.of(251),
                       decode: '+w==', decodeUrl: '-w=='};
const wants = {escape: '\\x61', encode: '+w==', encodeUrl: '-w==', decode: inputs.encode, decodeUrl: inputs.encode};
export function watch() {
  const state = {compiled: [], instances: 0, decodes: 0, calls: [], blocked: false, trap: null, zero: false};
  for (const [owner, key] of [[globalThis, 'atob'], [Uint8Array, 'fromBase64'],
                             [Uint8Array.prototype, 'setFromBase64'], [globalThis.Buffer ?? {}, 'from']]) {
    const fn = owner[key];
    if (!fn) continue;
    owner[key] = new Proxy(fn, { apply(target, self, args) {
      if (key !== 'from' || args[1] === 'base64') state.decodes++;
      return Reflect.apply(target, self, args);
    }});
  }
  WebAssembly.Module = new Proxy(WebAssembly.Module, {construct(target, args) {
    state.compiled.push(new Uint8Array(args[0]).slice());
    if (state.blocked) throw new WebAssembly.CompileError('compile control');
    return Reflect.construct(target, args);
  }});
  WebAssembly.Instance = new Proxy(WebAssembly.Instance, {construct(target, args) {
    const instance = Reflect.construct(target, args);
    const generation = ++state.instances;
    const exports = {};
    for (const [key, value] of Object.entries(instance.exports)) {
      exports[key] = typeof value !== 'function' ? value : (...xs) => {
        if (key === 'fvdep_alloc') {
          if (state.zero) return 0;
        } else {
          state.calls.push([generation,key]);
          if (state.trap) throw state.trap;
        }
        return value(...xs);
      };
    }
    return Object.create(instance, {exports: {value: exports}});
  }});
  return state;
}
export function quiet(state) {
  same(state.compiled.length, 0, 'compiled at load');
  same(state.decodes, 0, 'decoded at load');
  same(state.instances, 0, 'instantiated at load');
}
export function deny(f) {
  for (const [name, fn] of Object.entries(f)) {
    for (const x of [null,inputs[name],inputs[name]]) {
      if (name === 'escape' && x === null) {
        same(throws(() => fn(x), TypeError, name).message, 'Expected a string', 'before compile');
      } else throws(() => fn(x), WebAssembly.CompileError, name + ' blocked by policy');
    }
  }
}
export function once(f, state) {
  const before = state.compiled.length;
  same(throws(() => f.escape(), TypeError, 'escape()').message, 'Expected a string', 'escape error');
  same(state.compiled.length, before, 'compiled before escape validated its argument');
  throws(() => f.decode(null), TypeError, 'decode(null)');
  same(state.compiled.length, before+1, 'base64 did not compile before argument check');
  for (let i = 0; i < 12; ++i) {
    for (const [name, fn] of Object.entries(f)) {
      const n = state.calls.length;
      same(fn(inputs[name]), wants[name], name);
      same(state.calls.length, n+1, name + ' must call the module');
      same(state.calls.at(-1)[1], 'fvdep_call_' + methods[name].replace('.', '_'), name + ' entry');
    }
  }
  same(state.compiled.length, before+2, 'one compilation per package copy');
}
export function recover(f, state) {
  for (const [name, fn] of Object.entries(f)) {
    same(fn(inputs[name]), wants[name], name + ' control');
    for (const reason of ['trap','allocation']) {
      const n = state.instances, count = state.compiled.length;
      if (reason === 'trap') state.trap = new WebAssembly.RuntimeError('trap control');
      else state.zero = true;
      const error = throws(() => fn(inputs[name]), Error, name + ' ' + reason);
      check(error.message.includes(methods[name]), name + ' error without operation id: ' + error.message);
      if (state.trap) same(error.cause, state.trap, name + ' cause');
      state.trap = null;
      state.zero = false;
      same(fn(inputs[name]), wants[name], name + ' after ' + reason);
      same(state.instances, n+1, name + ' instance was not replaced');
      same(state.calls.at(-1)[0], n+1, name + ' call used a stale instance');
      same(state.compiled.length, count, name + ' recompiled after ' + reason);
    }
  }
}
