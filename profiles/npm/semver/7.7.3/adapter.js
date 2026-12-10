'use strict'
// Protocol-v1 adapter (docs/interface.md §8) for npm:semver@7.7.3 (contract
// docs/contracts/U10-profiles.md L4 + H1): the pinned tarball (tools/trees.lock tree `semver`, at
// .tools/semver) under the pinned Node, default options (strict). Refuses another runtime before any
// reply. Usage: node adapter.js --runtime node <version>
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

const semver = require(path.resolve(__dirname, '../../../../.tools/semver'))

const SAFE = 9007199254740991n

// UTF-16 text = an array of code units 0–65535.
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
// Nat = a JSON integer within 2^53 − 1, beyond it a canonical decimal string.
function natOf (digits) {
  return BigInt(digits) <= SAFE ? Number(digits) : digits
}
function natText (v) {
  if (Number.isSafeInteger(v) && v >= 0) return String(v)
  if (typeof v === 'string' && /^[1-9][0-9]*$/.test(v) && BigInt(v) > SAFE) return v
  return null
}
// 7.7.3 keeps a numeric pre-release identifier below MAX_SAFE_INTEGER as a number, any other as text.
function identOf (id) {
  if (typeof id === 'number') return { num: id }
  if (/^[0-9]+$/.test(id)) return { num: natOf(id) }
  return { alnum: id }
}
function versionOf (v) {
  return {
    build: v.build.slice(),
    major: natOf(String(v.major)),
    minor: natOf(String(v.minor)),
    patch: natOf(String(v.patch)),
    pre: v.prerelease.map(identOf)
  }
}
// A protocol Version → its SemVer text (core, `-` + pre-release, `+` + build).
function render (v) {
  if (v === null || typeof v !== 'object' || Array.isArray(v)) return null
  const keys = Object.keys(v).sort().join(',')
  if (keys !== 'build,major,minor,patch,pre' || !Array.isArray(v.pre) || !Array.isArray(v.build)) {
    return null
  }
  const core = [v.major, v.minor, v.patch].map(natText)
  if (core.includes(null)) return null
  const pre = []
  for (const id of v.pre) {
    if (id === null || typeof id !== 'object' || Object.keys(id).length !== 1) return null
    if ('num' in id) {
      const t = natText(id.num)
      if (t === null) return null
      pre.push(t)
    } else if (typeof id.alnum === 'string') {
      pre.push(id.alnum)
    } else {
      return null
    }
  }
  if (!v.build.every((b) => typeof b === 'string')) return null
  return core.join('.') + (pre.length ? '-' + pre.join('.') : '') +
    (v.build.length ? '+' + v.build.join('.') : '')
}

function answer (req) {
  if (req === null || typeof req !== 'object' || Array.isArray(req) || !Array.isArray(req.args) ||
      typeof req.op !== 'string' || Object.keys(req).length !== 2) {
    return { invalid: 'not a request' }
  }
  if (req.op === 'parse' || req.op === 'valid') {
    if (req.args.length !== 1) return { invalid: 'one argument expected' }
    const text = textOf(req.args[0])
    if (text === null) return { invalid: 'UTF-16 text expected' }
    if (req.op === 'parse') {
      const v = semver.parse(text)
      return v === null ? { err: 'null' } : { ok: versionOf(v) }
    }
    const s = semver.valid(text)
    return s === null ? { err: 'null' } : { ok: unitsOf(s) }
  }
  if (req.op === 'compare') {
    if (req.args.length !== 2) return { invalid: 'two arguments expected' }
    const a = render(req.args[0])
    const b = render(req.args[1])
    if (a === null || b === null) return { invalid: 'Version expected' }
    // Inside the domain both operands are valid: a throw is no answer (the adapter exits nonzero).
    return { ok: ['lt', 'eq', 'gt'][semver.compare(a, b) + 1] }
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
