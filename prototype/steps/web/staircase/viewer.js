'use strict'

const {operations, measured} = window.STEPS
const $ = selector => document.querySelector(selector)
const $$ = selector => Array.from(document.querySelectorAll(selector))
const esc = value => String(value).replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;').replaceAll('"','&quot;')
const fmt = (n, precision = 2) => n.toLocaleString('en-US', { maximumFractionDigits: precision })
const signs = n => (n > 0 ? '+' : '') + n
const icons = {
  left: 'M14 5l-7 7 7 7', right: 'M9 5l7 7-7 7', down: 'M5 9l7 7 7-7',
  proven: 'M21.5 12a9.5 9.5 0 1 1-19 0 9.5 9.5 0 0 1 19 0M7.75 12l3 3 5.75-6',
  open: 'M21.5 12a9.5 9.5 0 1 1-19 0 9.5 9.5 0 0 1 19 0M12 7v5.5m0 4v.01',
  table: 'M3 4h18v16H3zM3 10h18M3 15h18M10 4v16',
  stair: 'M2 19h6v-6h6V7h7M17 3h4v4',
  book: 'M12 6v15C8.5 18 4 19 2 19V4c4-.5 7 0 10 2a14 14 0 0 1 10-2v15c-2 0-6.5-1-10 2',
  change: 'M3 7h7m3 10h8m-4-4v8',
}
const icon = name => `<svg class="icon" aria-hidden="true" viewBox="0 0 24 24"><path d="${icons[name]}"/></svg>`
const mark = '<svg aria-hidden="true" class="mark" viewBox="0 0 34 32"><path fill="currentColor" d="M1 24h8v-8h8V8h8V0h8v32H1z"/><path fill="white" d="M9 29h4v-4h4v-4h4v-4h4v-4h4v4h-4v4h-4v4h-4v4h-4v3H9z"/></svg>'
let op, step, comparison, size, sizes, pane, previousPlace
const speed = s => s?.speed[size]?.megabytesPerSecond
const path = n => '#' + op.id + '/' + n
const name = s => 'Step ' + s.number + ': ' + s.title
const sizeText = bytes => +bytes >= 1e6 ? (+bytes / 1e6) + ' MB' : (+bytes / 1e3) + ' kB'
const sizeInfo = () => fmt(+size) + ' bytes'
const quantity = (n, unit) => fmt(n) + ' ' + unit + (n === 1 ? '' : 's')
const compact = matchMedia('(max-width: 830px)')

function header() {
  const pos = step?.number ?? 0
  const next = op.steps[pos]
  const prev = op.steps[pos - 2]
  const last = previousPlace ?? op.steps[0].number
  $('#top').innerHTML = `<div class="identity">
      <span class="brand">${mark}fvdep</span>
      <label class="switch">
        <span aria-hidden="true">${esc(op.id)}${icon('down')}</span>
        <select id="operations" aria-label="Operation">${operations.map(o =>
          `<option value="${esc(o.id)}" ${o === op ? 'selected' : ''}>${esc(o.id)}: ${esc(o.title)}</option>`).join('')}</select>
      </label>
    </div>
    <nav aria-label="Read in order">
      <a class="home" href="${path(0)}" ${!pos && !comparison ? 'aria-current="page"' : ''}>${icon('book')}Statement</a>
      ${comparison ? `<a class="next" href="${path(last)}">${last ? 'Step ' + last : 'Read'}${icon('right')}</a>` : `
        ${pos ? `<a class="previous" href="${path(pos-1)}" aria-label="Previous: ${prev ? esc(name(prev)) : 'Statement'}" title="${prev ? esc(name(prev)) : 'Statement'}">${icon('left')}</a>` : ''}
        ${next ? `<a class="next" href="${path(next.number)}" title="${esc(name(next))}">${pos ? 'Step ' : 'Start at step '}${next.number}${icon('right')}</a>` :
        `<a class="next" href="${path('compare')}">${op.steps.length > 1 ? 'Compare' : 'Details'}${icon('table')}</a>`}`}
    </nav>`
  $('#operations').onchange = e => { location.hash = e.target.value + '/0' }
}

// Keep newlines in the token stream. Lean doc comments can span lines.
function color(source) {
  const token = /\/-[\s\S]*?(?:-\/|$)|--[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])'|\b\d+\b|\b(?:def|theorem|termination_by|decreasing_by|if|then|else|match|with|fun|by|do|let|using|show|only)\b|[∀∃↔∧∨]|\b(?:true|false|none|some|True|False)\b/g
  let pos = 0, html = ''
  for (const match of source.matchAll(token)) {
    const text = match[0]
    const cl = /^(\/-|--)/.test(text) ? 'comment' : /^(?:["'0-9]|true|false|none|some|True|False)/.test(text) ? 'literal' : 'keyword'
    html += esc(source.slice(pos, match.index)) + text.split('\n').map(line => `<span class="${cl}">${esc(line)}</span>`).join('\n')
    pos = match.index + text.length
  }
  return html + esc(source.slice(pos))
}
function lean(source, label = 'Lean code') {
  return `<pre tabindex="0" aria-label="${esc(label)}"><code>${color(source)}</code></pre>`
}
function program(s, changes = false) {
  const rows = changes ? s.change : s.code.split('\n').map(text => ({kind: 'same', text}))
  const before = changes && color(rows.filter(row => row.kind !== 'added').map(row => row.text).join('\n')).split('\n')
  const after = color(s.code).split('\n')
  let old = 0, current = 0
  const lines = rows.map(({kind}) => {
    const left = kind !== 'added' ? ++old : ''
    const right = kind !== 'removed' ? ++current : ''
    const sign = kind === 'same' ? '' : kind === 'removed' ? '−' : '+'
    const gutter = changes ? `${String(left).padStart(2)} ${String(right).padStart(2)}  ${sign || ' '}` : right
    return `<span class="line ${kind}" data-prefix="${gutter}">${right ? after[right-1] : before[left-1]}</span>`
  })
  return `<pre class="listing ${changes ? 'diff' : ''}" tabindex="0" aria-label="${changes ? 'Changes in the Lean code' : 'Lean program'}"><code>${lines.join('\n')}</code></pre>`
}
function status(proof) {
  const proven = proof.status === 'proven'
  return `<span class="proof-state ${proven ? 'proven' : ''}">${icon(proven ? 'proven' : 'open')}${proven ? 'Proven' : esc(proof.status)}</span>`
}
function proofView(p) {
  return `<h2>${status(p)}</h2>${p.status === 'proven' ? '<p>A machine checked the proof.</p>' : ''}
    ${p.plain ? `<p>${esc(p.plain)}</p>` : ''}
    <h3>What the theorem says</h3>${lean(p.statement, 'Theorem statement')}
    <dl class="details"><dt>Theorem</dt><dd><code>${esc(p.theorem)}</code></dd>
    ${p.lines != null ? `<dt>Proof length</dt><dd>${quantity(p.lines, 'line')}</dd>` : ''}</dl>`
}
function example() {
  const {input, bytes, result} = op.example
  if (!bytes) return `<p class="example">Example: <code>${esc(input)}</code> gives <code>${esc(result)}</code>.</p>`
  const text = String.fromCharCode(...bytes)
  const encode = text === input
  const symbols = encode ? result : input
  const bitstring = bytes.map(n => n.toString(2).padStart(8, '0')).join('')
  if (text !== (encode ? input : result) || bitstring.length !== 6 * symbols.length) {
    return `<p class="example">Example: <code>${esc(input)}</code> gives <code>${esc(result)}</code>.</p>`
  }
  const row = (label, letters, cl) => `<div class="${cl}"><span>${label}</span><code>${Array.from(letters).map(c => `<span>${esc(c)}</span>`).join('')}</code></div>`
  const ends = [row('Bytes', text, 'bytes'), row('Text', symbols, 'symbols')]
  if (!encode) ends.reverse()
  return `<figure class="bits" aria-label="Example: ${esc(input)} gives ${esc(result)}">
    ${ends[0]}${row('Bits', bitstring, 'digits')}${ends[1]}</figure>`
}
function statement() {
  const a = op.statement
  return `<div class="lead"><div class="context"><span>${esc(op.title)}</span><span>${esc(op.standard)}</span></div>
    <h1>${esc(a.short)}</h1><p class="idea">${esc(a.says)}</p>${example()}</div>
    ${tabs({pairs: 'Clauses', lean: 'Lean statement', helpers: 'Helpers', proof: status(a.only)})}`
}
function stepView(s) {
  return `<div class="lead"><div class="context"><span>Step ${s.number} of ${op.steps.length}</span><span>${esc(op.title)}</span></div>
    <h1>${esc(s.title)}</h1><p class="idea">${esc(s.idea)}</p>
    <div class="notes"><p><strong>Why</strong> ${esc(s.why)}</p><p><strong>What to learn</strong> ${esc(s.learn)}</p></div>
    <div id="stats"></div></div>
    ${tabs({code: 'Lean code', ...(s.change && {diff: `Changes from step ${s.number-1}`}), proof: status(s.proof)})}`
}
function describeSpeed(s) {
  const n = speed(s), prev = op.steps[s.number - 2]
  if (!n) return 'Not measured'
  if (!speed(prev)) return ''
  const ratio = n / speed(prev)
  return ratio < 1 ? `${fmt((1-ratio)*100, 1)}% slower` : ratio === 1 ? 'Same speed' : `${fmt(ratio)}× as fast`
}
function stats(s) {
  const v = speed(s), prev = op.steps[s.number - 2], delta = s.lines - prev?.lines
  return `<span>${quantity(s.lines, 'line')}${prev ? ` <small>(${signs(delta)})</small>` : ''}</span>
    <span>${v ? `${fmt(v)} MB/s` : 'Speed not measured'}${v && speed(prev) ? ` <small>${describeSpeed(s)} ${v < speed(prev) ? 'than' : 'as'} step ${prev.number}</small>` : ''}</span>`
}
function tabs(map) {
  return `<div id="tabs" role="group" aria-label="Reading options">${Object.entries(map).map(([key,label]) =>
    `<button data-pane="${key}" aria-controls="content" aria-pressed="${pane === key}" ${key === 'proof' ? 'aria-label="Proof: ' + esc((step?.proof || op.statement.only).status) + '"' : ''}>${label}</button>`).join('')}</div>
    <div id="content"></div>`
}
function readPane() {
  const a = op.statement
  const views = {
    pairs: () => a.clauses.map(({plain,lean: expr}) => `<div class="pair"><p>${esc(plain)}</p>${lean(expr, 'Clause in Lean')}</div>`).join(''),
    lean: () => `<h3>${esc(a.relation)}</h3>${lean(a.lean)}<h3>${esc(a.correct)}</h3>${lean(a.correctLean)}`,
    helpers: () => a.helpers.map(h => `<h3>${esc(h.name)}</h3>${lean(h.lean, h.name)}`).join(''),
    proof: () => proofView(step?.proof ?? a.only) + (step ? `<h3>What a correct result means</h3><p>${esc(a.says)}</p><a class="link" href="${path(0)}">Read the statement</a>` : a.library ? `<h3>Published specification: ${esc(a.library.id)}</h3>${proofView(a.library)}` : ''),
    code: () => program(step),
    diff: () => program(step, true)
  }
  $('#content').innerHTML = views[pane]()
  $$('[data-pane]').forEach(el => el.setAttribute('aria-pressed', el.dataset.pane === pane))
  connect()
}

function comparisonView() {
  return `<div class="lead"><div class="context"><span>${esc(op.title)}</span></div>
    <h1>Compare steps</h1><div id="summary"></div></div>
    <div id="compare"></div>`
}
function table() {
  const speeds = op.steps.filter(speed)
  const first = speeds[0], fastest = speeds.reduce((p,s) => speed(s) > speed(p) ? s : p, first)
  const cols = sizes.length ? '<th>MB/s</th><th>Time<br>(ms)</th><th>Memory<br>(MiB)</th>' : ''
  const summary = sizes.length ? `<p class="idea">Fastest for ${sizeInfo()}: <a href="${path(fastest.number)}">step ${fastest.number}</a>.
      ${fastest !== first ? `It is ${fmt(speed(fastest) / speed(first), 1)}× as fast as step ${first.number}.` : ''}</p>` : ''
  $('#summary').innerHTML = summary
  const rows = op.steps.map(s => {
    const v = s.speed[size], slower = speed(s) < speed(op.steps[s.number - 2])
    return `<tr data-step="${s.number}">
      <th scope="row"><a href="${path(s.number)}"><span>${s.number}</span>${esc(s.title)}</a></th>
      <td>${s.lines}</td>${v ? `<td class="pace">${fmt(speed(s))}${slower ? `<small>${describeSpeed(s)}</small>` : ''}</td>
      <td>${fmt(v.milliseconds,3)}</td><td>${fmt(v.memoryMiB,1)}</td>` : cols ? '<td colspan="3">Not measured</td>' : ''}</tr>`
  }).join('')
  return `<div class="wide" tabindex="0"><table><thead><tr><th>Step</th><th>Lines</th>${cols}</tr></thead><tbody>${rows}</tbody></table></div>
    <div class="footnote"><p>Lines of code exclude comments and blank lines.</p>${sizes.length ? `<p>Time is for ${sizeInfo()} of input. Memory is for the whole process.</p>
      <p>${esc(measured.processor)}<br>${esc(measured.date)}</p>` : '<p>Speed has not been measured.</p>'}</div>`
}

function rail() {
  return `<div class="frame"><div class="rail-title"><h2>${quantity(op.steps.length, 'program')}${op.steps.every(s => s.proof.status === 'proven') ? `<span class="proof-state proven">${icon('proven')}${op.steps.length === 1 ? 'Proven' : 'All proven'}</span>` : ''}</h2>
    <a class="compare-link" href="${path('compare')}" ${comparison ? 'aria-current="page"' : ''}>${icon('table')}${op.steps.length > 1 ? 'Compare steps' : 'Step details'}</a></div>
    ${sizes.length ? `<div class="inputs"><span>Input size</span><div role="group" aria-label="Input size">
      ${sizes.map(n => `<button data-size="${n}" aria-pressed="${n === size}" aria-label="${fmt(+n)} bytes">${sizeText(n)}</button>`).join('')}
    </div></div><div class="vertical">Lines of code</div>
    <nav id="plot" aria-label="Choose a step"></nav>
    <div class="horizontal">Speed in MB/s <span>(log scale)</span></div>
    <div id="unmeasured"></div><div id="preview" aria-live="polite"></div>` : `
    <div class="single"><p>${esc(op.note)}</p>
    ${op.steps.map(s => `<a class="first" href="${path(s.number)}"><span class="point">${s.number}</span>${esc(s.title)}</a>
      <span>${quantity(s.lines, 'line')}. Speed not measured.</span>`).join('')}</div>`}</div>`
}
function preview(s) {
  if (!$('#preview')) return
  const active = s ?? step
  const measuredSteps = op.steps.filter(speed)
  const slow = measuredSteps.find(s => speed(s) < speed(op.steps[s.number - 2]))
  if (active) {
    $('#preview').innerHTML = `<div class="summary"><strong>${esc(name(active))}</strong>
      <span>${quantity(active.lines,'line')}${speed(active) ? ` at ${fmt(speed(active))} MB/s` : '. Speed not measured.'}</span></div>`
  } else if (slow) {
    $('#preview').innerHTML = `<div class="summary"><strong>At ${sizeInfo()} of input</strong>
      <span>Step ${slow.number} is ${describeSpeed(slow)} than step ${slow.number - 1}.</span></div>`
  } else {
    $('#preview').innerHTML = `<div class="summary"><strong>Choose a step to read its code.</strong>
      <span>Higher means more lines. Farther right means faster.</span></div>`
  }
}
function draw() {
  const plot = $('#plot')
  if (!plot) return
  const w = plot.clientWidth, h = plot.clientHeight, small = compact.matches
  const top = small ? 14 : 20, bottom = h - (small ? 28 : 34)
  const left = small ? 27 : 35, right = w - (small ? 14 : 20)
  const measuredSteps = op.steps.filter(speed), missing = op.steps.filter(s => !speed(s))
  const values = measuredSteps.map(speed)
  const low = 10 ** Math.floor(Math.log10(Math.min(...values)))
  const high = Math.max(...values)
  const powers = Math.ceil(Math.log10(high / low))
  const ticks = Array.from({length: powers + 1}, (_, i) => low * 10 ** i)
  if (powers === 0) ticks.push(low * 10)
  if (powers < 3) {
    const last = ticks.pop(), unit = last/10
    if (unit * 2 > high) ticks.push(unit * 2)
    else if (unit * 5 > high) ticks.push(unit * 5)
    else ticks.push(last)
  }
  const yTick = 10, yMax = Math.ceil(Math.max(...op.steps.map(s => s.lines)) / yTick) * yTick
  const X = n => left + Math.log(n / low) / Math.log(ticks.at(-1) / low) * (right - left)
  const Y = n => bottom - n / yMax * (bottom - top)
  const ways = []
  const points = measuredSteps.map((s,i) => {
    const x = X(speed(s)), y = Y(s.lines), prev = measuredSteps[i-1]
    const from = prev ? X(speed(prev)) : left
    const top = prev ? Y(prev.lines) : bottom
    ways.push(`M${from} ${top}V${y}H${x}`)
    return {s, x, y, from, cx: x, cy: y, index: i}
  })
  // Float a number away from a crowded corner. The pin stays on the measurement.
  const diameter = small ? 26 : parseInt(getComputedStyle(plot).getPropertyValue('--diameter'))
  for (let i = points.length - 2; i >= 0; i--) {
    const a = points[i], b = points[i+1]
    if (Math.hypot(b.cx-a.cx,b.cy-a.cy) < diameter + 1) {
      a.cx = Math.min(a.x, b.cx - diameter - 9)
    }
  }
  const contour = `M${left} ${bottom}` + points.map(({x,y}) => `V${y}H${x}`).join('')
  const ticksY = Array.from({length: yMax/yTick+1}, (_,i) => i*yTick)
  const grid = ticksY.map(n => `<path d="M${left} ${Y(n)}H${right}"/><text text-anchor="end" x="${left-12}" y="${Y(n)+4}">${n}</text>`).join('') +
    ticks.map(n => `<path d="M${X(n)} ${top}V${bottom}"/><text text-anchor="middle" x="${X(n)}" y="${bottom+22}">${fmt(n)}</text>`).join('')
  const links = points.map(({s,x,y,cx,cy},i) => {
    const side = cx <= w * .41 ? 'east' : 'west'
    const label = small ? '' : `<span class="callout ${side}">${esc(s.title)}</span>`
    const title = `${name(s)}, ${s.lines} lines, ${fmt(speed(s))} MB/s`
    return `<a href="${path(s.number)}" class="stop" style="left:${cx}px; top:${cy}px" data-step="${s.number}"
      aria-label="${esc(title)}" ${s === step ? 'aria-current="page"' : ''}><span class="point">${s.number}</span>${label}</a>`
  }).join('')
  plot.innerHTML = `<svg class="drawing" aria-hidden="true" viewBox="0 0 ${w} ${h}">
    <defs><pattern id="dots" width="13" height="13" patternUnits="userSpaceOnUse"><circle cx="2" cy="2" r="0.8"/></pattern></defs>
    <g class="grid">${grid}</g>
    <path class="section" d="${contour}H${right}V${bottom}Z"/>
    <path class="vellum" fill="url(#dots)" d="${contour}H${right}V${bottom}Z"/>
    <path class="edge" d="${contour}"/>
    ${points.map(({s,x,y,cx,cy},i) => `<path class="trace ${s === step ? 'current' : ''}" data-ink="${s.number}" d="${ways[i]}"/>
      <a tabindex="-1" class="walk" data-walk="${s.number}" href="${path(s.number)}"><path class="trace-hit" d="${ways[i]}"/></a>
      ${cx !== x ? `<path class="pin" d="M${x} ${y}L${cx} ${cy}"/><circle class="pin-head" cx="${x}" cy="${y}" r="3"/>` : ''}`).join('')}
    </svg>${links}`
  $('#unmeasured').innerHTML = missing.length ? `Not measured: ${missing.map(s => `<a href="${path(s.number)}" data-step="${s.number}" ${step===s ? 'aria-current="page"' : ''}>Step ${s.number}</a>`).join('')}` : ''
  fitTitles()
  preview()
  connect()
}

// Keep the labels clear of the corners, including the rare turn to the left.
function fitTitles() {
  const plot = $('#plot')
  if (!plot) return
  const {left,right} = plot.getBoundingClientRect()
  const titles = $$('.callout')
  for (const el of titles) {
    const box = el.getBoundingClientRect()
    if (box.left < left + 18 || box.right > right + 5) {
      el.classList.toggle('west')
      el.classList.toggle('east')
    }
  }
  for (const side of ['west','east']) {
    const labels = titles.filter(el => el.classList.contains(side))
    if (side === 'east') labels.reverse()
    let prior = null
    for (const el of labels) {
      const pos = el.getBoundingClientRect()
      if (pos.left < left+15 || pos.right > right+8) {
        el.hidden = true
        continue
      }
      if (prior) {
        const nudge = side === 'west' ? Math.min(0,prior.top-pos.bottom-3) : Math.max(0,prior.bottom-pos.top+3)
        el.style.transform = `translateY(${nudge}px)`
      }
      prior = el.getBoundingClientRect()
    }
  }
}

// The selected landing extends to the code margin. Use viewport coordinates:
// the drawing stays put when readers scroll through a long program.
function connect() {
  const wire = $('#thread'), stop = $('.stop[aria-current]'), tabs = $('#tabs')
  wire.innerHTML = ''
  if (!stop || !tabs || compact.matches) return
  const a = stop.getBoundingClientRect(), b = tabs.getBoundingClientRect()
  if (b.bottom < 8 || b.bottom > innerHeight) return
  const x = a.right-1, y = a.top+a.height/2, end = b.left-8, target = b.bottom-1
  const elbow = $('#rail').getBoundingClientRect().right
  wire.innerHTML = `<path d="M${x} ${y}H${elbow}V${target}H${end}"/><circle cx="${end}" cy="${target}" r="3"/>`
}

function updateMeasurements() {
  $$('[data-size]').forEach(el => el.setAttribute('aria-pressed', el.dataset.size === size))
  if (step) $('#stats').innerHTML = stats(step)
  if (comparison) $('#compare').innerHTML = table()
  draw()
}

function highlight(el) {
  const key = el?.dataset.step ?? el?.dataset.walk
  for (const item of $$('[data-step],[data-ink]')) {
    item.classList.toggle('lit', !!key && key === (item.dataset.step || item.dataset.ink))
  }
  preview(op.steps.find(s => s.number === Number(key)))
}
for (const event of ['mouseover','focusin','mouseout','focusout']) {
  document.addEventListener(event, e => {
    const row = e.target.closest('[data-step],[data-walk]')
    if (row && !row.contains(e.relatedTarget)) highlight(event.endsWith('out') ? null : row)
  })
}
function route() {
  const [key, place] = location.hash.slice(1).split('/')
  op = operations.find(o => o.id === key) ?? operations[0]
  comparison = place === 'compare'
  step = op.steps.find(s => s.number === Number(place))
  if (!comparison) previousPlace = step?.number ?? 0
  sizes = Array.from(new Set(op.steps.flatMap(s => Object.keys(s.speed)))).sort((a,b) => +a - +b)
  if (!sizes.includes(size)) size = sizes.includes('1000000') ? '1000000' : sizes[0]
  pane = step ? 'code' : 'pairs'
  document.title = op.id + ': ' + (step ? name(step) : comparison ? 'Compare steps' : 'Statement') + ' | fvdep'
  header()
  $('#rail').innerHTML = rail()
  $('#reading').innerHTML = comparison ? comparisonView() : step ? stepView(step) : statement()
  if (!comparison) readPane()
  updateMeasurements()
  scrollTo(0, 0)
}
$('#skip').onclick = e => {
  e.preventDefault()
  $('#reading').focus({preventScroll:true})
  $('.lead').scrollIntoView()
}
document.addEventListener('click', e => {
  const control = e.target.closest('button')
  if (control?.dataset.pane) {
    pane = control.dataset.pane
    readPane()
  } else if (control?.dataset.size) {
    size = control.dataset.size
    updateMeasurements()
  }
})
history.scrollRestoration = 'manual'
window.addEventListener('hashchange', () => {
  const target = document.activeElement
  const selector = target.matches('.stop, .walk') ? '.stop[aria-current]' :
    target.closest('#top nav') && target.className ? '.' + target.className : ''
  route()
  const focus = selector && $(selector)
  if (focus) focus.focus({preventScroll: true})
  else $('#reading').focus({preventScroll: true})
  connect()
})
document.fonts.ready.then(draw)
window.addEventListener('resize', draw)
window.addEventListener('scroll', connect, {passive:true})
route()
