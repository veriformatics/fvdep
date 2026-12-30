// The runtime of c/wasm inside WebAssembly modules, against the numbers of Lean's own runtime that
// `lane … hashes` wrote: node lanes.mjs <seed> <cases> <numbers> <module>…
// FVDEP_WASM_REACHED=<file>: the functions of a module built with cover.c that ran.
import { readFileSync, writeFileSync } from "node:fs";
import { reached } from "./cover.mjs";

const [seed, cases, numbers, ...modules] = process.argv.slice(2);
const expected = new Uint32Array(readFileSync(numbers).buffer.slice(0));
const faults = ["a mark beside a block is overwritten", "a freed block is written", "a block is lost"];
const ran_functions = new Set();
let failed = 0;

for (const path of modules) {
  const module = new WebAssembly.Module(readFileSync(path));
  if (WebAssembly.Module.imports(module).length > 0) throw new Error(`${path} imports something`);
  let lane;
  const start = () => {
    lane = new WebAssembly.Instance(module).exports;
    lane.lane_start();
  };
  const text = (at, n) => new TextDecoder().decode(new Uint8Array(lane.memory.buffer, at, n));
  const nameAt = (at) => {
    const bytes = new Uint8Array(lane.memory.buffer);
    return text(at, bytes.indexOf(0, at) - at);
  };
  start();
  const count = lane.lane_count();
  let place = 0, ran = 0;
  for (let operation = 0; operation < count; operation++) {
    const name = nameAt(lane.lane_name(operation));
    const n = lane.lane_heavy(operation) ? Math.ceil(cases / 100) : Number(cases);
    let fault = "";
    for (let k = 0; k < n && !fault; k++, ran++) {
      try {
        const number = lane.lane_run(seed, operation, k) >>> 0;
        if (number !== expected[place + k])
          fault = `differs from Lean's runtime: ${text(lane.lane_text(), Math.min(lane.lane_size(), 2000))}`;
        const found = lane.lane_look();
        if (found) fault = faults.filter((_, bit) => found >> bit & 1).join(", ");
      } catch (error) {
        fault = `trap: ${error.message}\n${error.stack.split("\n").slice(1, 9).join("\n")}`;
      }
      if (fault) console.log(`FAIL ${name} in ${path.split("/").pop()}: case ${k} of seed ${seed} ${fault}`);
    }
    if (fault) failed++, start();
    place += n;
  }
  if (place !== expected.length) throw new Error("the numbers are of another run");
  reached(lane, ran_functions);
  console.log(`${path.split("/").pop()}: ${count} operations, ${ran} cases, memory ${lane.memory.buffer.byteLength}`);
}
if (process.env.FVDEP_WASM_REACHED)
  writeFileSync(process.env.FVDEP_WASM_REACHED, [...ran_functions].join("\n"));
process.exitCode = failed ? 1 : 0;
