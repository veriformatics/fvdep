'use strict'
// Adapter for npm:base64-js@1.5.1 (contract docs/contracts/U10-profiles.md L3 + H1) over ../../protocol.js:
// the pinned tarball's index.js. Usage: node adapter.js --runtime node <version>
const path = require('path')
const { serve, textOf, unitsOf } = require('../../protocol.js')

// bytes = lowercase hex, even length.
function bytesOf (v) {
  if (typeof v !== 'string' || !/^(?:[0-9a-f]{2})*$/.test(v)) return null
  const out = new Uint8Array(v.length / 2)
  for (let i = 0; i < out.length; i++) out[i] = parseInt(v.slice(2 * i, 2 * i + 2), 16)
  return out
}
function hexOf (bytes) {
  let h = ''
  for (const b of bytes) h += (b < 16 ? '0' : '') + b.toString(16)
  return h
}

serve(() => {
  const lib = require(path.resolve(__dirname, '../../../../.tools/base64-js'))
  return (op, args) => {
    if (args.length !== 1) return { invalid: 'one argument expected' }
    if (op === 'fromByteArray') {
      const bytes = bytesOf(args[0])
      if (bytes === null) return { invalid: 'bytes expected' }
      return { ok: unitsOf(lib.fromByteArray(bytes)) }
    }
    if (op === 'toByteArray') {
      const text = textOf(args[0])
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
    return { invalid: 'unknown op ' + op }
  }
})
