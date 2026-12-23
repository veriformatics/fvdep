'use strict'
// npm:semver's profiled operations over ../protocol.js: `parse`, `valid` + `compare` with default options
// (strict). Each measured version's adapter passes its tree (tools/trees.lock, under .tools/).
const path = require('path')
const { serve, textOf, unitsOf } = require('../protocol.js')

const SAFE = 9007199254740991n

// Nat = a JSON integer within 2^53 − 1, beyond it a canonical decimal string.
function natOf (digits) {
  return BigInt(digits) <= SAFE ? Number(digits) : digits
}
function natText (v) {
  if (Number.isSafeInteger(v) && v >= 0) return String(v)
  if (typeof v === 'string' && /^[1-9][0-9]*$/.test(v) && BigInt(v) > SAFE) return v
  return null
}
// The package keeps a numeric pre-release identifier below MAX_SAFE_INTEGER as a number, any other as text.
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

module.exports = (tree) => serve(() => {
  const semver = require(path.resolve(__dirname, '../../../.tools', tree))
  return (op, args) => {
    if (op === 'parse' || op === 'valid') {
      if (args.length !== 1) return { invalid: 'one argument expected' }
      const text = textOf(args[0])
      if (text === null) return { invalid: 'UTF-16 text expected' }
      if (op === 'parse') {
        const v = semver.parse(text)
        return v === null ? { err: 'null' } : { ok: versionOf(v) }
      }
      const s = semver.valid(text)
      return s === null ? { err: 'null' } : { ok: unitsOf(s) }
    }
    if (op === 'compare') {
      if (args.length !== 2) return { invalid: 'two arguments expected' }
      const a = render(args[0])
      const b = render(args[1])
      if (a === null || b === null) return { invalid: 'Version expected' }
      // Inside the domain both operands are valid: a throw is no answer.
      return { ok: ['lt', 'eq', 'gt'][semver.compare(a, b) + 1] }
    }
    return { invalid: 'unknown op ' + op }
  }
})
