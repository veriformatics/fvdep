'use strict';

const { operations, measured } = window.STEPS;
const mast = document.querySelector('#mast');
const sheet = document.querySelector('#sheet');
const opPicker = document.querySelector('#operation');
const esc = text => String(text).replaceAll('&', '&amp;').replaceAll('<', '&lt;')
  .replaceAll('>', '&gt;').replaceAll('"', '&quot;');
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

// Tokenize the entire source before numbering lines: Lean doc comments span lines.
function ink(source) {
  const token = /(\/-[\s\S]*?-\/|--[^\n]*)|("(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)'|\b\d+\b)|\b(def|theorem|by|using|show|if|then|else|let|fun|match|with|do|termination_by|decreasing_by|where|have|return|true|false)\b|([∀∃↔∧∨])|[&<>]/g;
  return source.replace(token, (text, note, value, word, sign) => {
    const cls = note ? 'comment' : value ? 'literal' : word || sign ? 'word' : '';
    if (!cls) return esc(text);
    return esc(text).split('\n').map(s => `<span class="${cls}">${s}</span>`).join('\n');
  });
}
function lean(source, label, changes) {
  let html = ink(source);
  if (changes || label === 'Lean code') {
    let line = 0;
    html = html.split('\n').map((text, i) => {
      const kind = changes ? changes[i].kind : 'same';
      const num = kind === 'removed' ? '−' : (kind === 'added' ? '+ ' : '') + ++line;
      return `<span class="source-line ${kind}" data-line="${num}">${text}</span>`;
    }).join('\n');
  }
  return `<pre tabindex="0" role="region" aria-label="${esc(label)}"><code>${html}</code></pre>`;
}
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
let op, current, scale = 'log';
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
      <p>${esc(c.plain)}</p><code>${ink(c.lean)}</code></div>`).join('');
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
    return `<tbody><tr class="summary" data-step="${s.number}">
      <th scope="row"><a class="rowlink" href="${link(op,open ? 0 : s.number)}" aria-expanded="${open}">
        <span class="switch"></span><span class="sr">Step </span><span class="number">${s.number}</span>
        <span>${esc(s.title)}</span></a></th>
      <td class="lines"><div class="reading">${gauge(s.lines / maxLines)}${s.lines}</div></td>
      ${fields(s,m)}<td class="proof">${status(s.proof)}</td></tr>
      ${open ? `<tr class="expanded"><td colspan="${sized ? m.sizes.length + 4 : 4}">${detail(s)}</td></tr>` : ''}</tbody>`;
  }).join('');
  return `<div id="steps" class="${sized ? 'measured' : 'unrated'}" tabindex="-1">
    <div class="strip">
      <h2>Implementations <span class="count">(${op.steps.length})</span></h2>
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

function detail(s) {
  const index = op.steps.indexOf(s);
  const prev = op.steps[index - 1];
  const next = op.steps[index + 1];
  const counts = kind => s.change.filter(x => x.kind === kind).length;
  return `<div class="inspector">
    <div class="toolbar">
      <div class="modes" role="group" aria-label="Step views">
        <button data-panel="code" aria-pressed="true">Lean code</button>
        ${prev ? `<button data-panel="change" aria-pressed="false">Changes from step ${prev.number}
          <span class="edits">+${counts('added')} −${counts('removed')}</span></button>` : ''}
        <button data-panel="proof" aria-pressed="false">Proof</button>
      </div>
      <nav class="move" aria-label="Browse steps">
        ${prev ? `<a href="${link(op,prev.number)}">${less}Previous</a>` : ''}
        <a href="${link(op)}">All steps</a>
        ${next ? `<a href="${link(op,next.number)}">Next${more}</a>` : ''}
      </nav>
    </div>
    <article>
      <div id="program"></div>
      <div class="rationale">
        <h3>Idea</h3><p>${esc(s.idea)}</p>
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
    </article>
  </div>`;
}
function panel(which) {
  const s = current;
  const program = sheet.querySelector('#program');
  program.dataset.show = which;
  sheet.querySelectorAll('[data-panel]').forEach(b => b.setAttribute('aria-pressed', b.dataset.panel === which));
  if (which === 'proof') {
    const p = s.proof;
    program.innerHTML = `<div class="reference"><h3>${status(p)}<code>${esc(p.theorem)}</code></h3>
      <p>${esc(op.statement.says)}</p>${lean(p.statement, 'Theorem statement')}
      <p>${p.lines} lines of proof.${p.status === 'proven' ? ' A machine checked the proof.' : ''}</p></div>`;
    return;
  }
  if (which === 'change') {
    const rows = s.change;
    const firstEdit = rows.findIndex(r => r.kind !== 'same');
    program.innerHTML = lean(rows.map(c => c.text).join('\n'), 'Changes from the previous step', rows);
    if (firstEdit > 7) {
      const fold = firstEdit - 2;
      const lines = [...program.querySelectorAll('.source-line')].slice(0, fold);
      const earlier = new Range();
      earlier.setStartBefore(lines[0]);
      earlier.setEndAfter(lines.at(-1).nextSibling);
      const head = earlier.extractContents();
      const button = document.createElement('button');
      button.textContent = `Show ${fold} unchanged lines`;
      button.className = 'show-lines';
      button.onclick = () => {
        const code = program.querySelector('code');
        code.prepend(head);
        button.remove();
        code.parentElement.focus({preventScroll:true});
      };
      program.prepend(button);
    }
    return;
  }
  program.innerHTML = lean(s.code, 'Lean code') +
    `<p class="metadata">${s.lines} code lines <span>${s.tokens} tokens</span> <span>${s.definitions.length} ${s.definitions.length === 1 ? 'definition' : 'definitions'}</span> <span>Data: ${esc(s.data)}</span></p>`;
}

function align(target, sticky = false) {
  const offset = mast.offsetHeight + (sticky ? sheet.querySelector('.ledger thead').offsetHeight : 0);
  window.scrollBy(0, target.getBoundingClientRect().top - offset);
}
function draw(first = false) {
  const returnToTable = collapse;
  collapse = false;
  const [id, step] = location.hash.slice(1).split('/');
  const found = operations.find(candidate => candidate.id === id) || operations[0];
  const changed = found !== op;
  const previous = current;
  op = found;
  current = id === op.id && op.steps.find(s => s.number === Number(step));
  const title = current ? `Step ${current.number} | ` : '';
  document.title = title + op.id + ' | fvdep';
  mast.querySelector('.brand').href = link(op);
  mast.querySelectorAll('nav a').forEach(a => a.setAttribute('aria-current', a.hash === link(op) ? 'page' : 'false'));
  opPicker.value = op.id;
  if (changed) {
    sheet.innerHTML = heading();
    statement('paired');
    sheet.insertAdjacentHTML('beforeend', grid());
  } else {
    sheet.querySelector('#steps').outerHTML = grid();
  }
  if (current) {
    panel('code');
    const row = sheet.querySelector('.rowlink[aria-expanded=true]');
    align(row.closest('tbody'), true);
    if (!first) row.focus({preventScroll:true});
  } else if (!changed && previous && returnToTable) {
    align(sheet.querySelector('#steps'));
    sheet.querySelector(`[data-step="${previous.number}"] a`).focus({preventScroll:true});
  } else {
    if (!changed) statement('paired');
    scrollTo(0,0);
    if (!first) mast.querySelector('[aria-current=page]').focus({preventScroll:true});
  }
}
mast.querySelector('nav').innerHTML = operations.map(item =>
  `<a href="${link(item)}">${esc(item.id)}</a>`).join('');
operations.forEach(item => opPicker.add(new Option(item.id, item.id)));
opPicker.addEventListener('change', () => { location.hash = '#' + opPicker.value + '/0'; });
document.querySelector('.skip').addEventListener('click', e => {
  e.preventDefault();
  const steps = sheet.querySelector('#steps');
  steps.focus({preventScroll:true});
  align(steps);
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
    panel(selected.panel);
    align(button.closest('tbody'), true);
  }
  if (selected.scale) {
    scale = selected.scale;
    const active = sheet.querySelector('[data-panel][aria-pressed=true]')?.dataset.panel;
    sheet.querySelector('#steps').outerHTML = grid();
    if (active) panel(active);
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
window.addEventListener('keydown', event => {
  if (event.key === 'Escape' && current) {
    collapse = true;
    location.hash = link(op);
  }
});
history.scrollRestoration = 'manual';
window.addEventListener('hashchange', () => draw());
draw(true);
