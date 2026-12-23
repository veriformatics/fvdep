'use strict'
// Adapter for npm:escape-string-regexp@5.0.0 over ../../protocol.js: the default export of its ES module.
// Usage: node adapter.js --runtime node <version>
const path = require('path')
const { serve, textOf, unitsOf } = require('../../protocol.js')

serve(() => {
  const tree = path.resolve(__dirname, '../../../../.tools/escape-string-regexp')
  const escapeStringRegexp = require(path.join(tree, 'index.js')).default
  return (op, args) => {
    if (op !== 'escapeStringRegexp') return { invalid: 'unknown op ' + op }
    if (args.length !== 1) return { invalid: 'one argument expected' }
    const text = textOf(args[0])
    if (text === null) return { invalid: 'UTF-16 text expected' }
    return { ok: unitsOf(escapeStringRegexp(text)) }
  }
})
