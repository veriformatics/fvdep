'use strict';

// One sheet: the table is the overview and the way in, and the open row is a fixed frame in which
// one program changes into the next. Model + stage = the line identities and the motion.
const { measured } = window.STEPS;
const operations = window.STEPS.operations.map(o => ({ ...o, steps: readSteps(o) }));
const still = matchMedia('(prefers-reduced-motion: reduce)');
const MOVE = 380; // ms
const mast = document.querySelector('#mast');
const sheet = document.querySelector('#sheet');
const opPicker = document.querySelector('#operation');
const esc = escapeHTML;
const dec = (n, digits) => n.toLocaleString('en-US', {
  minimumFractionDigits: digits, maximumFractionDigits: digits
});
const size = bytes => bytes % 1e6 === 0 ? bytes / 1e6 + ' MB' :
  bytes % 1e3 === 0 ? bytes / 1e3 + ' kB' : bytes + ' B';
const link = (op, number = 0) => '#' + op.id + '/' + number;
const mark = path => `<svg aria-hidden="true" width="16" height="16" viewBox="0 0 16 16"
  fill="none" stroke="currentColor" stroke-width="1.9"><path d="${path}"/></svg>`;
const check = mark('M2 8l4 4L14 3.5');
const less = mark('M10.5 2.5L5 8l5.5 5.5');
const more = mark('M5.5 2.5L11 8l-5.5 5.5');
const status = proof => proof.status === 'proven' ?
  `<span class="proven" title="A machine checked the proof.">${check} Proven</span>` :
  `<span>◇ ${esc(proof.status)}</span>`;

const lean = (source, label) =>
  `<pre tabindex="0" role="region" aria-label="${esc(label)}"><code>${codeHTML(source)}</code></pre>`;
function example({ example: ex }) {
  const description = `Example: ${esc(ex.input)} gives ${esc(ex.result)}.`;
  if (!ex.bytes || ex.bytes.length !== 3) {
    return `<div class="example-text"><small>Example</small><code>${esc(ex.input)} → ${esc(ex.result)}</code></div>`;
  }
  const bits = ex.bytes.map(b => b.toString(2).padStart(8, '0')).join('');
  const chars = s => Array.from(s, c => `<span>${esc(c)}</span>`).join('');
  return `<figure aria-label="${description}"><div aria-hidden="true" class="sample">
    <small><span class="example-label">Example </span>input</small><div class="letters">${chars(ex.input)}</div>
    <small>Bits</small><div class="bits">${chars(bits)}</div>
    <small>Output</small><div class="letters">${chars(ex.result)}</div>
  </div><figcaption class="sr">${description}</figcaption></figure>`;
}

let collapse = false;
let op, current, scale = 'log', panelShown = 'code', removed = false;
function heading() {
  const spec = op.statement;
  return `<section class="intro">
    <div><h1>${esc(op.title)}</h1><p>${esc(spec.short)}</p>
    <div class="source">${esc(op.standard)} <code>${esc(op.type)}</code></div></div>
    ${example(op)}
  </section>
  <section id="spec" aria-label="Specification">
    <div class="strip">
      <h2><button type="button" class="toggle" aria-controls="statement" aria-expanded="true">
        <span class="switch"></span>Statement</button></h2>
      <div class="modes" role="group" aria-label="Statement views">
        <button data-view="paired" aria-pressed="true">Clauses</button>
        <button data-view="source">Lean source</button>
        <button data-view="helpers">Helpers (${spec.helpers.length})</button>
        <button data-view="only">${spec.only.status === 'proven' ? check : ''}One correct result</button>
      </div>
    </div><div id="statement"></div>
  </section>`;
}
function statement(view) {
  const spec = op.statement;
  const target = sheet.querySelector('#statement');
  sheet.querySelector('#spec .toggle').setAttribute('aria-expanded', String(!!view));
  sheet.querySelectorAll('[data-view]').forEach(b => b.setAttribute('aria-pressed', b.dataset.view === view));
  target.hidden = !view;
  if (!view) return;
  if (view === 'paired') {
    target.innerHTML = spec.clauses.map(c => `<div class="pair">
      <p>${esc(c.plain)}</p><code>${codeHTML(c.lean, true)}</code></div>`).join('');
    return;
  }
  const proofText = (item, label) => `<h3>${status(item)}<span>${esc(label)}</span>
    <code>${esc(item.theorem)}</code></h3><p>${esc(item.plain)}</p>${lean(item.statement, label)}`;
  const contents = view === 'source' ? `<p>${esc(spec.says)}</p>
    ${lean(spec.lean + '\n\n' + spec.correctLean, 'Full Lean statement')}` :
    view === 'helpers' ? lean(spec.helpers.map(h => h.lean).join('\n\n'), 'Helper definitions') :
    proofText(spec.only, 'One correct result') + (spec.library ? proofText(spec.library, spec.library.id) : '');
  target.innerHTML = `<div class="reference">${contents}</div>`;
}

function metrics(steps) {
  const sizes = Object.keys(Object.assign({}, ...steps.map(s => s.speed))).sort((a, b) => a - b);
  if (!sizes.length) return { sizes };
  const speeds = steps.flatMap(s => Object.values(s.speed).map(v => v.megabytesPerSecond));
  const lo = Math.min(0, Math.floor(Math.log10(Math.min(...speeds))));
  const hi = Math.max(lo + 1, Math.ceil(Math.log10(Math.max(...speeds))));
  const fastest = sizes.map(n => Math.max(...steps.map(s => s.speed[n]?.megabytesPerSecond ?? 0)));
  return { sizes, lo, hi, fastest, max: Math.max(...speeds) };
}
function gauge(portion, divisions = 1) {
  const ticks = Array.from({length: divisions - 1}, (_, i) =>
    `<i style="left:${100 * (i + 1) / divisions}%"></i>`).join('');
  return `<span class="gauge" aria-hidden="true"><span style="width:${portion * 100}%"></span>${ticks}</span>`;
}
const missing = '<span class="missing" aria-label="Not measured">—</span>';
function fields(s, m) {
  if (!m.sizes.length) return '<td class="unmeasured">Speed and memory not measured</td>';
  const speeds = m.sizes.map((n, i) => {
    const v = s.speed[n]?.megabytesPerSecond;
    if (v == null) return `<td class="speed">${missing}</td>`;
    const length = scale === 'log' ? (Math.log10(v) - m.lo) / (m.hi - m.lo) : v / m.max;
    return `<td class="speed"><div class="reading ${v === m.fastest[i] ? 'best' : ''}">
      ${gauge(length, scale === 'log' ? m.hi - m.lo : 1)}<span>${dec(v,2)}</span></div></td>`;
  }).join('');
  return speeds + `<td class="mem">${s.speed[1e6] ? dec(s.speed[1e6].memoryMiB,1) : missing}</td>`;
}
function grid() {
  const m = metrics(op.steps);
  const sized = m.sizes.length > 0;
  const maxLines = Math.max(...op.steps.map(s => s.lines));
  const legend = !sized ? '' : scale === 'log' ? `Speed starts at ${10**m.lo} MB/s. Each division is 10×.` :
    `Speed runs from 0 to ${dec(m.max,2)} MB/s.`;
  const inputs = m.sizes.map(n => `<th scope="col" class="speed">
    <span title="${Number(n).toLocaleString('en-US')} bytes">${size(n)}</span></th>`).join('');
  const span = sized ? 2 : 1;
  const rows = op.steps.map(s => {
    const open = s === current;
    return `<tbody${open ? ' class="open"' : ''}><tr class="summary" data-step="${s.number}">
      <th scope="row"><a class="rowlink" data-key="${open ? 'row' : 'row' + s.number}" href="${link(op,open ? 0 : s.number)}" aria-expanded="${open}">
        <span class="switch"></span><span class="sr">Step </span><span class="number">${s.number}</span>
        <span>${esc(s.title)}</span></a></th>
      <td class="lines"><div class="reading">${gauge(s.lines / maxLines)}${s.lines}</div></td>
      ${fields(s,m)}<td class="proof">${status(s.proof)}</td></tr>
      ${open ? `<tr class="expanded"><td colspan="${sized ? m.sizes.length + 4 : 4}">${detail(s)}</td></tr>` : ''}</tbody>`;
  }).join('');
  return `<div id="steps" class="${sized ? 'measured' : 'unrated'}" tabindex="-1">
    <div class="strip">
      <h2>Implementations <span class="count">(${op.steps.length})</span></h2>
      ${op.steps.length > 1 ? '<p class="hint">Press <kbd>←</kbd> <kbd>→</kbd> to move between the steps.</p>' : ''}
      ${sized ? `<div class="modes" role="group" aria-label="Speed scale"><span>Speed scale</span>
        <button data-scale="log" aria-pressed="${scale === 'log'}">Logarithmic</button>
        <button data-scale="linear" aria-pressed="${scale === 'linear'}">Linear</button></div>` : ''}
    </div>
    ${op.note ? `<p class="note">${esc(op.note)}</p>` : ''}
    <table class="ledger" aria-label="${esc(op.id)} implementations">
      <thead><tr>
        <th scope="col" rowspan="${span}" class="idea">Step <span>Idea</span></th>
        <th scope="col" rowspan="${span}" class="lines">Lines</th>
        ${sized ? `<th scope="colgroup" colspan="${m.sizes.length}" class="group">Speed in MB/s by input size</th>
          <th scope="col" rowspan="2" class="mem">Memory <small>MiB at 1 MB</small></th>` :
          '<th scope="col" class="unmeasured">Measurements</th>'}
        <th scope="col" rowspan="${span}" class="proof">Proof</th>
      </tr>${sized ? `<tr>${inputs}</tr>` : ''}</thead>${rows}
    </table>
    <footer>
      ${sized ? `<div class="keys"><span class="sample-bar"></span><span>Lines exclude comments and blank lines.</span>
        <span class="sample-bar blue"></span><span>${legend}</span>
        <span><strong>Bold</strong> marks the fastest for each input.</span>
        <span>— Not measured</span></div>` : ''}
      <div class="foot"><span>Proven means a machine checked the proof.</span>
        ${sized ? `<span>${esc(measured.processor)} <time>${esc(measured.date)}</time></span>` : ''}</div>
    </footer></div>`;
}

const rowsOf = s => !s ? [] : removed ? s.rowsWithGone : s.rows;
function detail(s) {
  const index = op.steps.indexOf(s);
  const prev = op.steps[index - 1];
  const next = op.steps[index + 1];
  const turn = (to, key, text) => to ? `<a data-key="${key}" href="${link(op,to.number)}">${text}</a>` :
    `<a class="off" aria-disabled="true">${text}</a>`;
  return `<div class="inspector">
    <div class="toolbar">
      <div class="modes" role="group" aria-label="Step views">
        <button data-panel="code" data-key="code">Lean code</button>
        <button data-panel="proof" data-key="proof">Proof</button>
      </div>
      <nav class="move" aria-label="Browse steps">
        ${op.steps.length > 1 ? `${turn(prev, 'previous', less + '<span>Previous</span>')}
        <span class="rail">${op.steps.map(x => `<a data-key="${x === s ? 'here' : 'to' + x.number}" href="${link(op,x.number)}"
          title="${esc(x.title)}" ${x === s ? 'aria-current="step"' : ''}><span class="sr">Step </span>${x.number}</a>`).join('')}</span>
        ${turn(next, 'next', '<span>Next</span>' + more)}` : ''}
        <a data-key="all" class="all" href="${link(op)}">All steps</a>
      </nav>
    </div>
    <article>
      <div id="program"></div>
      <aside>
      <div class="lead"><h3>Idea</h3><p>${esc(s.idea)}</p></div>
      <div class="rationale">
        <h3>Why this step</h3><p>${esc(s.why)}</p>
        <h3>What to learn</h3><p>${esc(s.learn)}</p>
      </div>
      <div class="stats">
        ${Object.keys(s.speed).length ? `<table aria-label="Measurements for step ${s.number}">
          <thead><tr><th>Input</th><th>MB/s</th><th>ms</th><th>MiB</th></tr></thead>
          <tbody>${Object.entries(s.speed).map(([n,v]) => `<tr><th scope="row">${size(n)}</th>
            <td>${dec(v.megabytesPerSecond,2)}</td><td>${dec(v.milliseconds,3)}</td><td>${dec(v.memoryMiB,1)}</td></tr>`).join('')}</tbody>
        </table><small>Memory includes the whole process.</small>` : ''}
        ${prev && s.timesPrevious ? `<div class="factors"><span>Speed at 1 MB</span>
          <strong>${dec(s.timesPrevious,1)}×</strong> step ${prev.number}
          ${index > 1 ? `<strong>${dec(s.timesFirst,1)}×</strong> step ${op.steps[0].number}` : ''}</div>` : ''}
      </div>
      </aside>
    </article>
  </div>`;
}
function panel(which) {
  const s = current;
  const program = sheet.querySelector('#program');
  panelShown = which;
  program.dataset.show = which;
  sheet.querySelectorAll('[data-panel]').forEach(b => b.setAttribute('aria-pressed', b.dataset.panel === which));
  if (which === 'proof') {
    const p = s.proof;
    program.innerHTML = `<div class="reference"><h3>${status(p)}<code>${esc(p.theorem)}</code></h3>
      <p>${esc(op.statement.says)}</p>${lean(p.statement, 'Theorem statement')}
      <p>${p.lines} lines of proof.${p.status === 'proven' ? ' A machine checked the proof.' : ''}</p></div>`;
    return;
  }
  const { counts } = s;
  const first = s === op.steps[0];
  const key = (mark, n, text) => n ? `<span class="key ${mark}">${n} ${text}</span>` : '';
  program.innerHTML = `<div class="marks">
      ${op.steps.length === 1 ? '<span>The only program so far.</span>' :
        first ? '<span>The simplest program. Each later step marks the lines that it adds or changes.</span>' :
        `<span class="tally">${key('new', counts.new, 'new')}${key('edit', counts.edit, 'changed')}${key('gone', counts.gone, 'removed')}</span>
        <label><input type="checkbox" id="removed" data-key="removed" ${removed ? 'checked' : ''}><span>Show removed<span class="lines-word"> lines</span></span></label>`}
    </div>
    <div class="code"><div class="nums" aria-hidden="true"></div>
      <div class="pane"><div id="rest"></div><div id="stage" aria-hidden="true" hidden></div></div></div>
    <p class="metadata">${s.lines} code lines <span>${s.tokens} tokens</span> <span>${s.definitions.length} ${s.definitions.length === 1 ? 'definition' : 'definitions'}</span> <span>Data: ${esc(s.data)}</span></p>`;
  rest(rowsOf(s));
}
function rest(rows) {
  let n = 0;
  sheet.querySelector('.nums').innerHTML = rows.map(r => `<span>${r.mark === 'gone' ? '' : ++n}</span>`).join('');
  sheet.querySelector('#rest').innerHTML = programHTML(rows);
}

/* ---------- motion ---------- */

const type = { line: 21, char: 8.4 };
function measure() {
  const probe = document.createElement('pre');
  probe.className = 'program';
  probe.innerHTML = '<code><span class="line"><span class="ink">' + '0'.repeat(100) + '</span></span></code>';
  sheet.append(probe);
  type.char = probe.querySelector('.ink').getBoundingClientRect().width / 100;
  type.line = probe.querySelector('.line').getBoundingClientRect().height;
  probe.remove();
  sheet.style.setProperty('--char', type.char + 'px');
}

const pageTop = node => node.getBoundingClientRect().top + scrollY;
/** The scroll position at which the open row lies directly below the table head. */
const frameTop = () => pageTop(sheet.querySelector('tbody.open')) - mast.offsetHeight - sheet.querySelector('.ledger thead').offsetHeight;

/** How far below the frame's top the page scrolls, so that the first changed line is in view. */
function camera(rows) {
  const code = sheet.querySelector('.code');
  if (!code) return 0;
  const top = pageTop(code) - frameTop();
  const room = innerHeight - top;
  const first = rows.findIndex(r => r.mark !== 'kept' && r.tokens.length);
  if (first * type.line < room - 5 * type.line) return 0;
  return clamp((first - 3) * type.line, 0, Math.max(0, rows.length * type.line - room + 70));
}

let trip = null;
function finish() {
  if (!trip) return;
  cancelAnimationFrame(trip.frame);
  const { end } = trip;
  trip = null;
  end();
}
/** Runs the parts together: each part is a function of the time from 0 to 1. */
function play(parts, end, ms = MOVE) {
  finish();
  parts = parts.filter(Boolean);
  if (still.matches || !parts.length) return end();
  const start = performance.now();
  trip = { end };
  const frame = now => {
    const u = clamp((now - start) / ms, 0, 1);
    parts.forEach(part => part(u));
    if (u < 1) trip.frame = requestAnimationFrame(frame);
    else finish();
  };
  frame(start);
}
const scrollPart = (from, to) => u => scrollTo(0, mix(from, to, smooth(clamp((u - 0.1) / 0.8, 0, 1))));

/** The lines of one program become the lines of the next one, and the frame takes the new height. */
function change(from, to) {
  const pane = sheet.querySelector('.pane'), code = sheet.querySelector('.code');
  if (!pane) return null;
  const move = makeTransformation(from, to);
  const heights = [from.length * type.line, to.length * type.line];
  const longest = Math.max(0, ...from.concat(to).map(r => lineEnd(r.tokens)));
  const stage = pane.querySelector('#stage');
  move.root.style.height = Math.max(...heights) + 'px';
  move.root.style.minWidth = `calc(var(--gutter) + ${longest * type.char + 16}px)`;
  stage.replaceChildren(move.root);
  stage.hidden = false;
  pane.querySelector('#rest').hidden = true;
  return u => {
    code.style.height = `calc(${mix(...heights, smooth(u))}px + 2 * var(--air))`;
    move.set(u, type);
  };
}
function settle() {
  const code = sheet.querySelector('.code');
  if (!code) return;
  code.style.height = '';
  code.querySelector('#rest').hidden = false;
  code.querySelector('#stage').hidden = true;
  code.querySelector('#stage').replaceChildren();
}

const gauges = () => [...sheet.querySelectorAll('tbody.open .summary .gauge > span')];
/** The bars of the open row run from the old values to the new ones. */
function readings(old) {
  const now = gauges();
  if (!old.length || old.length !== now.length) return null;
  const to = now.map(n => parseFloat(n.style.width));
  return u => now.forEach((n, i) => { n.style.width = mix(old[i], to[i], smooth(u)) + '%'; });
}

/** Names and values that the reader can see now, with their place on the screen. */
function namesIn(selector) {
  return [...sheet.querySelectorAll(selector)].filter(n => n.textContent.length > 2).map(node => {
    const { left: x, top: y, bottom } = node.getBoundingClientRect();
    return { s: node.textContent, k: node.className, x, y, seen: y > mast.offsetHeight && bottom < innerHeight };
  });
}
const inStatement = () => namesIn('#statement .pair code .name, #statement .pair code .literal');
const inProgram = () => namesIn('#rest .name, #rest .literal');
/** The names that the statement and the program share fly from one to the other. */
function fly(from, to) {
  const layer = document.createElement('div');
  layer.id = 'flight';
  layer.setAttribute('aria-hidden', 'true');
  const pairs = commonTokens(from, to).map(([i, j]) => [from[i], to[j]]).filter(([a, b]) => a.seen && b.seen);
  if (!pairs.length) return null;
  const nodes = pairs.map(([a]) => {
    const node = document.createElement('span');
    node.className = a.k;
    node.textContent = a.s;
    layer.append(node);
    return node;
  });
  document.body.append(layer);
  return u => {
    const q = smooth(clamp((u - 0.05) / 0.7, 0, 1));
    pairs.forEach(([a, b], i) => put(nodes[i], mix(a.x, b.x, q), mix(a.y, b.y, q), 1 - clamp((u - 0.85) / 0.15, 0, 1)));
    if (u === 1) layer.remove();
  };
}

/* ---------- places ---------- */

function place() {
  const [id, step] = location.hash.slice(1).split('/');
  const found = operations.find(candidate => candidate.id === id) || operations[0];
  return { found, step: id === found.id && found.steps.find(s => s.number === Number(step)) || undefined };
}
function names() {
  document.title = (current ? `Step ${current.number} | ` : '') + op.id + ' | fvdep';
  mast.querySelector('.brand').href = link(op);
  mast.querySelectorAll('nav a').forEach(a => a.setAttribute('aria-current', a.hash === link(op) ? 'page' : 'false'));
  opPicker.value = op.id;
}
/** Room below the table, so that the last row can also reach the frame. */
function room(extra = 0) {
  sheet.style.minHeight = '';
  if (current) sheet.style.minHeight = frameTop() + extra + innerHeight - pageTop(sheet) + 'px';
}
function show(first = false) {
  const { found, step } = place();
  const returnToTable = collapse;
  collapse = false;
  if (!first && found === op && step === current) return;
  finish();
  const before = current, changed = found !== op;
  const key = document.activeElement?.dataset?.key;
  // What the reader sees now.
  const old = before && !changed ? { gauges: gauges().map(n => parseFloat(n.style.width)), at: scrollY - frameTop(), rows: rowsOf(before) } : null;
  const target = step || before;
  const rowTop = !changed && target && sheet.querySelector(`[data-step="${target.number}"]`)?.getBoundingClientRect().top;
  const said = !changed && !before ? inStatement() : [];
  const written = before && !step && !returnToTable ? inProgram() : [];
  op = found;
  current = step;
  names();
  if (changed) {
    sheet.innerHTML = heading();
    statement('paired');
    sheet.insertAdjacentHTML('beforeend', grid());
  } else sheet.querySelector('#steps').outerHTML = grid();

  if (current) {
    panel(panelShown);
    const rows = rowsOf(current), end = camera(rows);
    room(Math.max(end, old?.at || 0));
    const base = frameTop();
    if (first || changed) scrollTo(0, base + end);
    else {
      scrollTo(0, base + end);
      const flight = !still.matches && said.length ? fly(said, inProgram()) : null;
      const begin = before ? base + clamp(old.at, 0, Math.max(end, old.at)) : pageTop(sheet.querySelector('tbody.open')) - rowTop;
      play([change(before ? old.rows : [], rows), scrollPart(begin, base + end), readings(old?.gauges || []), flight],
        () => { settle(); document.querySelector('#flight')?.remove(); room(end); scrollTo(0, base + end); }, before ? MOVE : 460);
    }
    const v = current.speed[1e6]?.megabytesPerSecond;
    if (!first) document.querySelector('#said').textContent = `Step ${current.number} of ${op.steps.length}: ${current.title}${v ? ', ' + dec(v, 0) + ' megabytes per second' : ''}`;
  } else {
    room();
    if (!changed && returnToTable) {
      const steps = sheet.querySelector('#steps');
      const begin = pageTop(sheet.querySelector(`[data-step="${before.number}"]`)) - rowTop;
      const end = clamp(pageTop(steps) - mast.offsetHeight, 0, document.documentElement.scrollHeight - innerHeight);
      play([scrollPart(begin, end)], () => scrollTo(0, end), 300);
    } else {
      if (!changed) statement('paired');
      scrollTo(0, 0);
      const flight = !still.matches && written.length ? fly(written, inStatement()) : null;
      if (flight) play([flight], () => document.querySelector('#flight')?.remove(), 460);
    }
    document.querySelector('#said').textContent = '';
  }
  if (first) return;
  // Focus stays on the control that the reader used; the control moves with the step.
  if (key || (returnToTable && before)) {
    const same = sheet.querySelector(`[data-key="${key}"][href], button[data-key="${key}"]`);
    const row = current ? sheet.querySelector('[data-key=row]') : before && sheet.querySelector(`[data-key=row${before.number}]`);
    const node = (key?.startsWith('to') ? sheet.querySelector('[data-key=here]') : same) || row;
    node?.focus({ preventScroll: true });
  } else if (changed && document.activeElement !== opPicker) mast.querySelector('[aria-current=page]').focus({ preventScroll: true });
}
function go(number) {
  const hash = link(op, number);
  if (hash === location.hash) return;
  history.pushState(null, '', hash);
  show();
}
/** The table again, in the same place. */
function redraw() {
  finish();
  sheet.querySelector('#steps').outerHTML = grid();
  if (current) panel(panelShown);
}
mast.querySelector('nav').innerHTML = operations.map(item =>
  `<a href="${link(item)}">${esc(item.id)}</a>`).join('');
operations.forEach(item => opPicker.add(new Option(item.id, item.id)));
opPicker.addEventListener('change', () => { location.hash = '#' + opPicker.value + '/0'; });
document.querySelector('.skip').addEventListener('click', e => {
  e.preventDefault();
  const steps = sheet.querySelector('#steps');
  steps.focus({preventScroll:true});
  scrollTo(0, pageTop(steps) - mast.offsetHeight);
});
sheet.addEventListener('click', event => {
  const button = event.target.closest('button');
  if (!button) {
    const a = event.target.closest('a');
    if (a && current && a.hash === link(op)) collapse = true;
    const row = event.target.closest('.summary');
    if (row && !event.target.closest('a') && !getSelection().toString()) row.querySelector('a').click();
    return;
  }
  if (button.classList.contains('toggle')) statement(sheet.querySelector('#statement').hidden ? 'paired' : '');
  const selected = button.dataset;
  if (selected.view) statement(selected.view);
  if (selected.panel) {
    finish();
    panel(selected.panel);
    room();
    scrollTo(0, Math.min(scrollY, frameTop()));
  }
  if (selected.scale) {
    scale = selected.scale;
    redraw();
    sheet.querySelector(`[data-scale="${scale}"]`).focus({preventScroll:true});
  }
});
mast.addEventListener('click', event => {
  const a = event.target.closest('a');
  if (a && a.hash === location.hash) {
    event.preventDefault();
    statement('paired');
    scrollTo(0,0);
  }
});
sheet.addEventListener('change', event => {
  if (event.target.id !== 'removed') return;
  finish();
  const from = rowsOf(current);
  removed = event.target.checked;
  const to = rowsOf(current);
  rest(to);
  room();
  const at = scrollY;
  play([change(from, to)], () => { settle(); room(); scrollTo(0, at); }, 300);
});
addEventListener('keydown', event => {
  if (event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) return;
  if (event.key === 'Escape' && current) {
    event.preventDefault();
    collapse = true;
    return go(0);
  }
  const by = { ArrowRight: 1, ArrowLeft: -1 }[event.key];
  if (!by) return;
  const at = document.activeElement;
  // A wide code block keeps the arrow keys for itself while it has the focus.
  if (at.matches('select, textarea, input:not([type=checkbox])') || (at.matches('pre') && at.scrollWidth > at.clientWidth + 1)) return;
  const to = (current ? current.number : 0) + by;
  if (to < 0 || to > op.steps.length) return;
  event.preventDefault();
  go(to);
});
let waiting = 0;
function refit() {
  finish();
  measure();
  if (!current) return;
  const at = scrollY - frameTop();
  room();
  if (Math.abs(at) > 1) return;
  scrollTo(0, frameTop());
}
addEventListener('resize', () => { cancelAnimationFrame(waiting); waiting = requestAnimationFrame(refit); });
history.scrollRestoration = 'manual';
addEventListener('hashchange', () => show());
addEventListener('popstate', () => show());
show(true);
measure();
document.fonts.ready.then(() => { measure(); if (current) { const end = camera(rowsOf(current)); room(end); scrollTo(0, frameTop() + end); } });
