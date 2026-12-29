'use strict';

const {operations, measured} = window.STEPS;
const main = document.querySelector('main');
const header = document.querySelector('header');
const esc = s => String(s).replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;').replaceAll('"', '&quot;');
const join = (arr, render) => arr.map(render).join('');
const fmt = n => n.toLocaleString('en-US');
const sizeLabel = n => n >= 1e6 ? `${fmt(n / 1e6)} MB` : `${fmt(+n)} bytes`;
let op, page, step, sizes, size = '1000000';
const url = n => `#${op.id}/${n}`;
const icon = shape => `<svg aria-hidden="true" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round">${shape}</svg>`;
const down = icon('<path d="m6 9 6 6 6-6"/>');
const prev = icon('<path d="m15 5-7 7 7 7"/>');
const next = icon('<path d="m9 5 7 7-7 7"/>');
const graph = icon('<path d="M4 4v16h16M8 14l4-5 3 2 5-7"/>');
const check = icon('<circle cx="12" cy="12" r="9.5"/><path d="m7.7 12 3 3.1 5.9-6.3"/>');
const book = `<svg viewBox="0 0 39 34" aria-hidden="true" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linejoin="round" stroke-linecap="round"><path d="M2 6q10-1 17 5 7-6 17-5v22q-10-1-17 4-7-5-17-4Z M19 11v21"/><path d="M7 11q4 0 7 2m-7 3q4 0 7 2m-7 3q4 0 7 2"/><path fill="var(--yellow)" stroke="none" d="m24 5 8-3v18l-4-2-4 5Z"/></svg>`;
const stroke = `<svg class="stroke" aria-hidden="true" viewBox="0 0 100 32" preserveAspectRatio="none"><path d="M5 7Q56 0 97 4l-1 5 4 1-3 16L4 30l-1-7-3-1Z"/></svg>`;
const tether = `<svg aria-hidden="true" class="tether" viewBox="0 0 50 15" fill="none" stroke="currentColor" stroke-width="1.6"><circle cx="4" cy="7" r="2.5" fill="currentColor"/><path d="M4 7q9 0 13 0c8 0 6 5 14 5h18"/></svg>`;

function nav() {
  const link = (where, title, label) => `<a href="${url(where)}" ${label ? `aria-label="${esc(label)}" title="${esc(label)}"` : ''} ${page === where ? 'aria-current="page"' : ''}>${page === where ? stroke : ''}${title}</a>`;
  header.innerHTML = `<div class="wrap top">
    <div class="brand">${book}fvdep</div>
    <label class="operation">${op.id}${down}<select aria-label="Operation" id="operation">
      ${join(operations, x => `<option ${x === op ? 'selected' : ''} value="${x.id}">${x.id}</option>`)}
    </select></label>
    <nav aria-label="Pages">
      ${link(0, 'Statement')}
      <span class="step-label">${op.steps.length === 1 ? 'Step' : 'Steps'}</span>
      ${join(op.steps, s => link(s.number, s.number, `Step ${s.number}: ${s.title}`))}
    </nav>
    <div class="compare">${link('compare', `${graph}Compare<span> steps</span>`)}</div>
  </div>`;
}

function turns(bottom = false) {
  const n = page === 'compare' ? op.steps.length + 1 : page;
  function turn(i, backwards) {
    if (i < 0 || i > op.steps.length + 1) return '';
    const target = op.steps[i - 1];
    const text = !i ? 'Statement' : !target ? 'Compare steps' : `Step ${i}`;
    const title = target ? `${text}: ${target.title}` : text;
    return `<a href="${url(target || !i ? i : 'compare')}" title="${esc(title)}" aria-label="${esc(title)}" class="${backwards ? 'prev' : 'next'}">${backwards ? prev : ''}<span>${esc(bottom ? title : text)}</span>${backwards ? '' : next}</a>`;
  }
  return `<nav aria-label="${bottom ? 'Continue reading' : 'Turn the page'}" class="turns${bottom ? ' foot' : ''}">${turn(n - 1, true)}${turn(n + 1, false)}</nav>`;
}

function heading(title, lead, margin, badge = '§') {
  return `<section class="heading spread">
    <div class="headline"><div class="folio" aria-hidden="true">${stroke}${badge}</div>
    <h1 tabindex="-1">${esc(title)}</h1></div>
    ${turns()}
    <div class="lead">${lead}</div>${margin}
  </section>`;
}

// Tokenize whole blocks: doc comments may cross line boundaries.
function lean(text) {
  const pattern = /\/-[\s\S]*?-\/|--[^\n]*|"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)'|\b\d+\b|\b(?:theorem|def|if|then|else|let|fun|match|with|termination_by|decreasing_by|by|do|using|simp|simpa|show|decide|omega|true|false|some|none|Type|Prop)\b|[∀∃↔∧∨]/g;
  let result = '', last = 0;
  for (const m of text.matchAll(pattern)) {
    const t = m[0];
    const style = /^[\/-]/.test(t) ? 'doc' : /^[\d"']/.test(t) ? 'lit' : 'keyword';
    result += esc(text.slice(last, m.index)) + t.split('\n').map(s => `<span class="${style}">${esc(s)}</span>`).join('\n');
    last = m.index + t.length;
  }
  return result + esc(text.slice(last));
}
const snippet = (s, label = 'Lean') => `<pre tabindex="0" aria-label="${label}"><code>${lean(s)}</code></pre>`;
const block = rows => `<div class="codeblock" tabindex="0" role="group" aria-label="Lean code"><code>${rows.join('\n')}</code></div>`;
function row(text, number, kind = '') {
  const sign = kind === 'added' ? '+' : kind === 'removed' ? '−' : '';
  return `<span class="line ${kind}" data-line="${number}" data-sign="${sign}"><span>${text}</span></span>`;
}
function pair(code, note = '', cls = '') {
  return `<div class="spread pair ${cls}${note ? ' marked' : ''}">${code}${note ? `<div class="note">${tether}${note}</div>` : ''}</div>`;
}
function proven(proof) {
  return proof.status === 'proven' ? `${check}Proven` : `${icon('<circle cx="12" cy="12" r="9"/><path d="M8 12h8"/>')}${esc(proof.status)}`;
}
function evidence(proof) {
  return `<div class="evidence">
    <p>${proof.status === 'proven' ? 'A machine checked the proof.' : ''} ${proof.lines ? `The proof has ${fmt(proof.lines)} lines.` : ''}</p>
    <strong>Theorem</strong> <code>${esc(proof.theorem)}</code>
    ${snippet(proof.statement, 'Theorem statement')}
  </div>`;
}
function proofDetails(proof, label) {
  return `<details ${label ? '' : 'id="proof"'}><summary><span class="seal">${proven(proof)}</span>${label || (proof.plain ? 'One correct result' : 'The proof for this step')}</summary>
    ${proof.plain ? `<p>${esc(proof.plain)}</p>` : ''}${evidence(proof)}</details>`;
}
function tabs(options) {
  return `<div class="tabs" role="group" aria-label="Code view">${join(options, ([value, label], i) => `<button type="button" data-mode="${value}" aria-pressed="${!i}">${label}</button>`)}</div>`;
}

function plate() {
  const {input, bytes, result} = op.example;
  if (!bytes || bytes.length !== 3) return `<div class="example spread"><p><b>Example</b> ${esc(input)}</p><div>Result: <b>${esc(result)}</b></div></div>`;
  const chars = bytes.map(c => String.fromCharCode(c)).join('');
  const reverse = chars === result;
  const bits = bytes.map(n => n.toString(2).padStart(8, '0')).join('');
  const tier = (word, digits, top) => `<div class="tier ${top ? 'upper' : 'lower'}">${join([...word], (ch, i) => {
    const group = bits.slice(i * digits, (i + 1) * digits);
    const number = parseInt(group, 2);
    return `<button data-range="${i * digits},${digits}" aria-pressed="false" aria-label="${esc(ch)}, ${number}, bits ${group.split('').join(' ')}"><b>${esc(ch)}</b><span>${number}</span>
      <svg viewBox="0 0 180 15" preserveAspectRatio="none" aria-hidden="true"><path d="M2 14Q2 7 12 7H77Q89 7 90 0Q91 7 103 7H168Q178 7 178 14"/></svg></button>`;
  })}</div>`;
  return `<figure class="plate spread">
    <div class="trace" role="group" aria-label="Select a letter to see its bits">
      ${tier(input, reverse ? 6 : 8, true)}
      <div class="digits" aria-hidden="true">${join([...bits], b => `<i>${b}</i>`)}</div>
      ${tier(result, reverse ? 8 : 6, false)}
    </div>
    <figcaption><b>Illustration</b><p><code>${esc(input)}</code> becomes <code>${esc(result)}</code>.</p>
      <span>Select a letter to trace its bits.</span>
    </figcaption>
  </figure>`;
}

// Find the clauses even if the source indents or joins them differently.
function clauses() {
  const st = op.statement;
  for (const text of [st.lean, st.correctLean]) {
    let cursor = 0;
    const found = st.clauses.map(({lean, plain}) => {
      const pattern = lean.trim().split(/\s+/).map(s => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')).join('\\s+');
      const match = new RegExp(pattern).exec(text.slice(cursor));
      if (!match) return null;
      const at = cursor + match.index;
      cursor = at + match[0].length;
      return {at, plain};
    });
    if (found.includes(null)) continue;
    const start = text.lastIndexOf('\n', found[0].at) + 1;
    const preamble = text.slice(0, start).trimEnd();
    const body = found.map(({at, plain}, i) => {
      const end = found[i+1]?.at ?? text.length;
      const indent = text.slice(text.lastIndexOf('\n', at) + 1, at);
      const prefix = indent.trim() && !i ? indent : indent.trim() ? '    ' : indent;
      return pair(block(lean(prefix + text.slice(at, end).trimEnd()).split('\n').map(t => row(t, ''))), esc(plain), 'clause');
    }).join('');
    return {text, paired: pair(block(lean(preamble).split('\n').map(t => row(t, '')))) + body};
  }
  return {text: st.lean, paired: join(st.clauses, c => pair(snippet(c.lean), esc(c.plain), 'clause'))};
}

function statement() {
  const st = op.statement;
  const {text, paired} = clauses();
  const showRelation = text !== st.lean;
  const helpers = st.helpers.filter(h => !showRelation || h.lean !== st.lean);
  return heading(op.title, esc(st.short), `<aside class="standard">${esc(op.standard)}</aside>`) + plate() + `
    <section aria-label="The statement">
      <div class="spread toolbar">${tabs([['read','Statement in Lean'], ['source','Source']])}<h2>In words</h2></div>
      <div class="listing" data-view="read">${paired}</div>
      <div data-view="source" hidden>${snippet(text)}</div>
      <div class="appendix">
        <details><summary>Helper definitions (${helpers.length})</summary>
          ${join(helpers, h => snippet(h.lean, esc(h.name)))}
        </details>
        <details open><summary>What makes a program correct?</summary><p>${esc(st.says)}</p>
          ${showRelation ? snippet(st.lean) : snippet(st.correctLean)}
        </details>
        ${proofDetails(st.only)}
        ${st.library ? proofDetails(st.library, esc(st.library.id)) : ''}
      </div>
    </section>${op.note ? `<p class="only">${esc(op.note)}</p>` : ''}${turns(true)}`;
}

function sections() {
  const source = step.code.split('\n');
  const current = step.change?.filter(c => c.kind !== 'removed');
  const groups = [];
  // Move the documentation comment, not the executable line, to the margin.
  for (const [index, line] of source.entries()) {
    const match = line.match(/^(def|theorem)\s+(\S+)/);
    if (!match || !step.definitions.includes(match[2])) continue;
    let begin = index;
    if (source[index-1]?.trimEnd().endsWith('-/')) {
      while (begin > 0 && !source[--begin].startsWith('/-')) {}
    }
    if (groups.length) groups.at(-1).end = begin;
    const note = source.slice(begin, index).join(' ').replace(/^\/-+\s*|\s*-\/$/g, '');
    groups.push({name: match[2], type: match[1], start: index, end: source.length, note});
  }
  if (!groups.length) return snippet(step.code);
  return join(groups, ({name, type, start, end, note}) => {
    const lines = source.slice(start, end);
    while (!lines.at(-1)?.trim() && lines.length) lines.pop();
    const changed = i => current?.[start+i]?.kind === 'added';
    const first = lines.findIndex((_, i) => changed(i));
    const prior = op.steps[step.number - 2];
    const change = !prior ? '' : !prior.definitions.includes(name) ? 'New' : first >= 0 ? 'Changed' : 'Unchanged';
    const code = lines.map((line, i) => row(lean(line), start + i + 1, changed(i) ? 'edit' : ''));
    const top = `<div class="def-name"><code>${esc(name)}</code><small>${change}${type === 'theorem' ? ' theorem' : ''}</small></div>`;
    const words = new Set(lines.join(' ').split(/[^\w']/));
    const uses = step.definitions.filter(n => n !== name && words.has(n));
    const references = uses.length ? `Uses ${uses.map(n => `<button data-def="${esc(n)}"><code>${esc(n)}</code></button>`).join(', ')}` : '';
    const helpers = references || note ? '' : join(op.statement.helpers.filter(h => words.has(h.name)),
      h => `<details class="helper"><summary>Uses <code>${esc(h.name)}</code></summary>${snippet(h.lean,esc(h.name))}</details>`);
    const content = note ? esc(note).replace(/\x60([^\x60]+)\x60/g, '<code>$1</code>') : references + helpers;
    const part = (body, note) => pair(block(body), note, 'definition');
    // A changed body can start well below an unchanged signature. Pin the note to that line.
    const html = first > 0 ? part(code.slice(0, first), '') + part(code.slice(first), top + content) : part(code, top + content);
    return `<div tabindex="-1" id="def-${esc(name)}" class="def">${html}</div>`;
  });
}
function changes() {
  const before = lean(op.steps[step.number - 2].code).split('\n');
  const after = lean(step.code).split('\n');
  let index = 0;
  let oldIndex = 0;
  return block(step.change.map(({kind}) => {
    if (kind !== 'removed') index++;
    if (kind !== 'added') oldIndex++;
    return kind === 'removed' ? row(before[oldIndex - 1], oldIndex, kind) : row(after[index - 1], index, kind);
  }));
}
function readings() {
  const prior = op.steps[step.number - 2];
  const learned = prior ? `<a href="${url(prior.number)}">${esc(prior.learn)} (step ${prior.number})</a>` : `<a href="${url(0)}">The statement for ${op.id}</a>`;
  return `<div class="background"><div><b>What to know first</b><p>${learned}</p></div><div><b>New in this step</b><p>${step.change ? `<button id="jump" title="Go to the first change">${esc(step.learn)}</button>` : esc(step.learn)}</p></div></div>`;
}
function speedLabel(s) {
  const rate = s.speed[size]?.megabytesPerSecond;
  return rate ? `${fmt(rate)} MB/s` : 'Speed not measured';
}
function facts() {
  const select = sizes.length ? ` at <label class="pick">${sizeLabel(size)} ${down}<select aria-label="Input size" id="bytes">${join(sizes, n => `<option value="${n}" ${n === size ? 'selected' : ''}>${sizeLabel(n)}</option>`)}</select></label>` : '';
  return `<div class="facts">
    <button type="button" class="seal" id="to-proof">${proven(step.proof)}</button>
    <span>${step.lines} lines of code</span>
    <span><a href="${url('compare')}">${speedLabel(step)}</a>${select}</span>
  </div>`;
}
function program() {
  const options = [['read', 'Annotated'], ['source', 'Source']];
  if (step.change) options.push(['diff', `Changes from step ${page-1}`]);
  return heading(step.title, esc(step.idea) + facts(), `<aside class="reason"><b>Why this step?</b><p>${esc(step.why)}</p></aside>`, page) + readings() + `
    <section aria-label="Program in Lean">
      <div class="spread toolbar">${tabs(options)}<h2>Notes</h2></div>
      <div class="listing" data-view="read">${sections()}</div>
      <div data-view="source" hidden>${snippet(step.code, 'Program in Lean')}</div>
      ${step.change ? `<div class="diff" data-view="diff" hidden><p><b>−</b> Removed from step ${page-1} <b>+</b> Added in step ${page}</p>${changes()}</div>` : ''}
      <div class="appendix">${proofDetails(step.proof)}</div>
    </section>
    ${op.note ? `<p class="only">${esc(op.note)}</p>` : ''}
    ${turns(true)}`;
}

function measures() {
  const list = op.steps;
  const rate = s => s?.speed[size]?.megabytesPerSecond;
  const ceiling = Math.ceil(Math.max(...list.map(s => s.lines)) / 10) * 10;
  const maxLog = Math.max(1, Math.ceil(Math.log10(Math.max(...list.map(s => rate(s) || 1)))));
  const pos = value => Math.log10(value) / maxLog * 100;
  const scale = (length, tick) => `<div aria-hidden="true" class="axis">${join(Array.from({length:length+1}), (_,i) => `<span>${tick(i)}</span>`)}</div>`;
  function track(s,i) {
    if (!rate(s)) return '<span class="absent">Not measured</span>';
    const x = pos(rate(s));
    const line = rate(list[i+1]) ? `<svg viewBox="0 0 100 100" preserveAspectRatio="none"><line vector-effect="non-scaling-stroke" x1="${x}" x2="${pos(rate(list[i+1]))}" y1="0" y2="100"/></svg>` : '';
    return `<div aria-hidden="true" class="track" style="--step:${100 / maxLog}%">${line}<i style="left:${x}%"></i></div><b>${fmt(rate(s))}</b>`;
  }
  return `<table class="chart">
  <caption class="sr">Program size and speed by step${sizes.length ? ` at ${sizeLabel(size)}` : ''}</caption>
  <thead><tr>
    <th scope="col">Step</th>
    <th scope="col">Lines<span class="long"> of code</span>${scale(2, n => n*ceiling/2)}</th>
    <th scope="col">Speed <span>(MB/s)</span>${sizes.length ? scale(maxLog, n => fmt(10**n)) : ''}</th>
  </tr></thead><tbody>${join(list, (s, i) => `<tr>
    <th scope="row"><a href="${url(s.number)}"><span>${s.number}</span>${esc(s.title)}</a></th>
    <td><div class="rating"><div class="bar" aria-hidden="true"><i style="width:${100*s.lines/ceiling}%"></i></div><b>${s.lines}</b></div></td>
    <td><div class="rating rate">${track(s,i)}</div></td>
  </tr>`)}</tbody></table>`;
}
function measurements() {
  return `<details class="timings"><summary>Time and memory for this input size</summary>
    <table><thead><tr><th scope="col">Step</th><th scope="col">Time (ms)</th><th scope="col">Process memory (MiB)</th></tr></thead>
    <tbody>${join(op.steps, s => {
      const v = s.speed[size];
      return `<tr><th scope="row">${s.number}</th>${v ? `<td>${fmt(v.milliseconds)}</td><td>${fmt(v.memoryMiB)}</td>` : '<td colspan="2">Not measured</td>'}</tr>`;
    })}</tbody></table></details>`;
}
function compare() {
  const lead = sizes.length ? 'How much code does each step take? How fast does it run?' : esc(op.note || 'Speed not measured.');
  const selector = `<div class="sizes" role="group" aria-label="Input size"><b>Input size</b>${join(sizes, n => `<button aria-pressed="${n === size}" data-size="${n}">${sizeLabel(n)}</button>`)}</div>`;
  return heading('Compare steps', lead, `<aside class="standard">${op.id}</aside>`, graph) + `
    <div class="overview">${sizes.length ? selector : ''}
      <div id="measures">${measures()}</div>
      ${sizes.length ? `<div class="caption"><p>Lines use a linear scale. Speed uses a log scale: each interval means ten times the speed.</p>
        <p>${esc(measured.processor)} on ${esc(measured.date)}</p></div>${measurements()}` : ''}
    </div>${turns(true)}`;
}

function render(focus = false) {
  const [id, n] = location.hash.slice(1).split('/');
  op = operations.find(x => x.id === id) || operations[0];
  step = op.steps.find(s => s.number === +n);
  page = n === 'compare' ? n : step?.number || 0;
  sizes = [...new Set(op.steps.flatMap(s => Object.keys(s.speed)))].sort((a,b) => a-b);
  if (sizes.length && !sizes.includes(size)) size = sizes[0];
  document.title = `${step?.title || (page === 'compare' ? 'Compare steps' : op.title)} | ${op.id} | fvdep`;
  nav();
  main.className = `wrap ${step ? 'program' : page === 'compare' ? 'growth' : 'statement'}`;
  main.innerHTML = step ? program() : page === 'compare' ? compare() : statement();
  if (focus) main.focus({preventScroll:true});
  window.scrollTo(0,0);
}

function trace(target) {
  const [start, length] = target.dataset.range.split(',').map(Number);
  const selected = target.getAttribute('aria-pressed') !== 'true';
  document.querySelectorAll('[data-range]').forEach(el => el.setAttribute('aria-pressed', selected && el === target));
  document.querySelectorAll('.digits i').forEach((el, i) => el.classList.toggle('chosen', selected && start <= i && i < start + length));
}

document.querySelector('.skip').onclick = e => { e.preventDefault(); main.focus(); };
document.addEventListener('change', e => {
  if (e.target.id === 'operation') location.hash = `${e.target.value}/0`;
  if (e.target.id === 'bytes') {
    size = e.target.value;
    main.querySelector('.facts').outerHTML = facts();
    document.querySelector('#bytes').focus({preventScroll:true});
  }
});
main.addEventListener('click', e => {
  const b = e.target.closest('button');
  if (!b) return;
  const {range, mode, size: bytes, def} = b.dataset;
  if (range) trace(b);
  if (mode) {
    main.querySelectorAll('[data-mode]').forEach(el => el.setAttribute('aria-pressed', el === b));
    main.querySelectorAll('[data-view]').forEach(el => { el.hidden = el.dataset.view !== mode; });
    main.querySelector('.toolbar h2').hidden = mode !== 'read';
  }
  if (bytes) {
    size = bytes;
    main.querySelectorAll('[data-size]').forEach(el => el.setAttribute('aria-pressed', el === b));
    document.querySelector('#measures').innerHTML = measures();
    const wasOpen = main.querySelector('.timings').open;
    main.querySelector('.timings').outerHTML = measurements();
    main.querySelector('.timings').open = wasOpen;
  }
  if (b.id === 'jump') {
    main.querySelector('[data-mode="read"]').click();
    const line = main.querySelector('.listing .edit');
    if (line) {
      line.tabIndex = -1;
      line.focus();
      line.scrollIntoView({block:'center'});
    }
  }
  if (def) {
    const el = document.getElementById('def-' + def);
    el.focus();
    el.scrollIntoView({block:'center'});
  }
  if (b.id === 'to-proof') {
    const proof = document.querySelector('#proof');
    proof.open = true;
    proof.querySelector('summary').focus();
    proof.scrollIntoView({block:'center'});
  }
});
window.addEventListener('hashchange', () => render(true));
render();
