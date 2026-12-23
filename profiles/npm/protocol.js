'use strict'
// What the npm harnesses share: adapter protocol v1 (docs/interface.md §8; contract
// docs/contracts/U10-profiles.md H1). An adapter = `node <adapter.js> --runtime node <version>`: it refuses
// another runtime before it loads its package, then answers each JSON request line on stdin with one JSON
// reply line on stdout.
const fs = require('fs')

function checkRuntime () {
  const args = process.argv.slice(2)
  if (args.length !== 3 || args[0] !== '--runtime' || args[1] !== 'node') {
    process.stderr.write('usage: adapter.js --runtime node <version>\n')
    process.exit(2)
  }
  if (process.version !== 'v' + args[2] || process.arch !== 'x64') {
    process.stderr.write('runtime: node ' + process.version.slice(1) + ' ' + process.arch +
      " is not the profile's node " + args[2] + ' x64\n')
    process.exit(3)
  }
}

// UTF-16 text = an array of code units 0–65535; null for any other value.
function textOf (v) {
  if (!Array.isArray(v) || !v.every((u) => Number.isInteger(u) && u >= 0 && u <= 65535)) return null
  let s = ''
  for (let i = 0; i < v.length; i += 4096) s += String.fromCharCode.apply(null, v.slice(i, i + 4096))
  return s
}
function unitsOf (s) {
  const units = new Array(s.length)
  for (let i = 0; i < s.length; i++) units[i] = s.charCodeAt(i)
  return units
}

// `load` runs once the runtime is the profile's: it loads the package + returns (op, args) → a reply
// (`{ ok }`, `{ err }` for the package's deterministic rejections alone, `{ invalid }`). A throw is no
// answer: the adapter exits nonzero.
function serve (load) {
  checkRuntime()
  const operation = load()
  const reply = (line) => {
    let req
    try {
      req = JSON.parse(line)
    } catch (e) {
      return { invalid: 'not JSON' }
    }
    if (req === null || typeof req !== 'object' || Array.isArray(req) || !Array.isArray(req.args) ||
        typeof req.op !== 'string' || Object.keys(req).length !== 2) {
      return { invalid: 'not a request' }
    }
    return operation(req.op, req.args)
  }
  const lines = fs.readFileSync(0, 'utf8').split('\n')
  if (lines[lines.length - 1] === '') lines.pop()
  const out = lines.map((line) => JSON.stringify(reply(line)))
  if (out.length > 0) process.stdout.write(out.join('\n') + '\n')
}

module.exports = { serve, textOf, unitsOf }
