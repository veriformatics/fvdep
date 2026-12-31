let functions;

/** Run one operation on a value. The first call compiles the module. */
function call(id, value) {
  functions ??= instantiate(Uint8Array.from(atob(wasm), (c) => c.charCodeAt(0)));
  return functions[id](value);
}
