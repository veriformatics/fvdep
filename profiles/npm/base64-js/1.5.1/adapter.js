'use strict'
// Protocol-v1 adapter (docs/interface.md §8) for npm:base64-js@1.5.1 (contract
// docs/contracts/U10-profiles.md L3 + H1): the pinned tarball's index.js (tools/trees.lock tree
// `base64-js`, at .tools/base64-js) under the pinned Node. Refuses another runtime before any reply.
// Usage: node adapter.js --runtime node <version>
const fs = require('fs')
const path = require('path')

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

const lib = require(path.resolve(__dirname, '../../../../.tools/base64-js'))

// bytes = lowercase hex, even length; UTF-16 text = an array of code units 0–65535.
function bytesOf (v) {
  if (typeof v !== 'string' || !/^(?:[0-9a-f]{2})*$/.test(v)) return null
  const out = new Uint8Array(v.length / 2)
  for (let i = 0; i < out.length; i++) out[i] = parseInt(v.slice(2 * i, 2 * i + 2), 16)
  return out
}
function textOf (v) {
  if (!Array.isArray(v) || !v.every((u) => Number.isInteger(u) && u >= 0 && u <= 65535)) return null
  let s = ''
  for (let i = 0; i < v.length; i += 4096) s += String.fromCharCode.apply(null, v.slice(i, i + 4096))
  return s
}
function hexOf (bytes) {
  let h = ''
  for (const b of bytes) h += (b < 16 ? '0' : '') + b.toString(16)
  return h
}
function unitsOf (s) {
  const units = new Array(s.length)
  for (let i = 0; i < s.length; i++) units[i] = s.charCodeAt(i)
  return units
}

function answer (req) {
  if (req === null || typeof req !== 'object' || Array.isArray(req) || !Array.isArray(req.args) ||
      typeof req.op !== 'string' || Object.keys(req).length !== 2) {
    return { invalid: 'not a request' }
  }
  if (req.args.length !== 1) return { invalid: 'one argument expected' }
  if (req.op === 'fromByteArray') {
    const bytes = bytesOf(req.args[0])
    if (bytes === null) return { invalid: 'bytes expected' }
    return { ok: unitsOf(lib.fromByteArray(bytes)) }
  }
  if (req.op === 'toByteArray') {
    const text = textOf(req.args[0])
    if (text === null) return { invalid: 'UTF-16 text expected' }
    try {
      return { ok: hexOf(lib.toByteArray(text)) }
    } catch (e) {
      // The package's two deterministic rejections (getLens' length check; a leading `=` makes the
      // byte length negative); any other failure is no answer: rethrown, the adapter exits nonzero.
      if ((e instanceof RangeError && /^Invalid typed array length: -\d+$/.test(e.message)) ||
          (e instanceof Error && e.message === 'Invalid string. Length must be a multiple of 4')) {
        return { err: e.message }
      }
      throw e
    }
  }
  return { invalid: 'unknown op ' + req.op }
}

const lines = fs.readFileSync(0, 'utf8').split('\n')
if (lines[lines.length - 1] === '') lines.pop()
const out = []
for (const line of lines) {
  let req
  try {
    req = JSON.parse(line)
  } catch (e) {
    out.push(JSON.stringify({ invalid: 'not JSON' }))
    continue
  }
  out.push(JSON.stringify(answer(req)))
}
if (out.length > 0) process.stdout.write(out.join('\n') + '\n')
