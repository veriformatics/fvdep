'use strict';

const {operations, measured} = window.STEPS;
const byId = id => document.getElementById(id);
const [card, picker, story, views, detail, strip, prev, next, modal] =
  ['card','op','story','views','detail','strip','prev','next','modal'].map(byId);
const esc = str => String(str).replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;');
const num = n => n.toLocaleString('en-US', {maximumFractionDigits: 2});
const unit = n => n % 1e6 === 0 ? `${n/1e6} MB` : n % 1e3 === 0 ? `${n/1e3} kB` : `${num(+n)} bytes`;
const speed = (s, key = input) => s?.speed[key]?.megabytesPerSecond;
const action = (kind, label, tip = '') => `<button class="text-link" data-action="${kind}" ${tip ? `title="${esc(tip)}"` : ''}>${label}</button>`;
const target = i => `#${op.id}/${i === last ? 'overview' : i}`;
const label = i => !i ? 'Statement' : i === last ? 'Overview' : `Step ${i}`;
const tick = '<svg class="icon" aria-hidden="true" viewBox="0 0 24 24"><circle cx="12" cy="12" r="10"/><path d="m7 12 3 3 7-7"/></svg>';
const status = p => p.status === 'proven' ? `${tick}Proven` : `○ ${esc(p.status)}`;
let op, index, last, step, sizes, view, input = '1000000';

// Tokenize whole definitions first: a doc comment can span several source lines.
function lean(src) {
  const tokens = /\/-(?:[\s\S]*?)-\/|--[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])'|\b\d+\b|\b(?:def|theorem|if|then|else|fun|by|do|let|match|with|termination_by|decreasing_by|simp|simpa|only|show|using|decide|omega|Prop|Type|False|True|false|true)\b|[∀∃↔∧∨]/g;
  let out = '', from = 0;
  for (const hit of src.matchAll(tokens)) {
    const word = hit[0], kind = /^[/-]/.test(word) ? 'comment' : /^[0-9"']/.test(word) ? 'lit' : 'key';
    out += esc(src.slice(from,hit.index)) + word.split('\n').map(part => `<span class="${kind}">${esc(part)}</span>`).join('\n');
    from = hit.index + word.length;
  }
  return out + esc(src.slice(from));
}
const block = src => `<pre tabindex="0"><code>${lean(src)}</code></pre>`;

// Both sides of a diff keep their own comment context, even across deleted lines.
function listing() {
  const current = lean(step.code).split('\n');
  if (view === 'program') return current.map((code,i) => `<span class="line" data-n="${i+1}">${code}</span>`).join('\n');
  const before = lean(op.steps[index-2].code).split('\n');
  let a = 0, b = 0;
  return step.change.map(({kind}) => {
    const code = kind === 'removed' ? before[a] : current[b];
    const n = kind === 'added' ? '+' : kind === 'removed' ? '−' : b+1;
    if (kind !== 'added') a++;
    if (kind !== 'removed') b++;
    return `<span class="line ${kind}" data-n="${n}">${code}</span>`;
  }).join('\n');
}

// A single aligned bit row: bytes span eight columns, base64 symbols span six.
function example() {
  const {input: raw, bytes, result} = op.example;
  const start = `<figure><figcaption>Example</figcaption>`;
  if (!bytes || bytes.length !== 3 || ![raw,result].some(x => x.length === 4)) {
    return `${start}<div class="pair">${raw.split(' ').map(word => `<span>${esc(word)}</span>`).join(' ')}<br><small>Result</small> ${esc(result)}</div></figure>`;
  }
  const chars = word => `<div class="groups">${[...word].map(c => `<b>${esc(c)}</b>`).join('')}</div>`;
  const bits = bytes.map(b => b.toString(2).padStart(8,'0')).join('');
  return `${start}<div class="bits" role="img" aria-label="${esc(raw)} becomes ${esc(result)}. The bits are ${bits}.">
    ${chars(raw)}<div class="digits">${[...bits].map(b => `<span>${b}</span>`).join('')}</div>${chars(result)}
  </div></figure>`;
}

function proofLink(proof) {
  return action('proof', status(proof), 'What did the machine check?');
}
function statementFace() {
  const s = op.statement;
  return `<div class="lead">
    <div class="place">Statement <span>${esc(op.standard)}</span></div>
    <h1 id="message" class="${s.short.length > 68 ? 'long' : ''}">${esc(s.short)}</h1>
  </div>${example()}`;
}
function statementPage() {
  const s = op.statement;
  const reading = `<h2>${esc(op.title)}</h2>
    <ol class="clauses">${s.clauses.map(c => `<li><p>${esc(c.plain)}</p>${block(c.lean)}</li>`).join('')}</ol>`;
  const full = `${block(s.lean)}${block(s.correctLean)}${s.bytes ? block(s.bytes.lean) : ''}`;
  const helpers = s.helpers.map(h => block(h.lean)).join('');
  return `<div class="reading">${view === 'clauses' ? reading : view === 'lean' ? full : helpers}</div>
    <div class="note statement-note"><p>${esc(s.says)}</p>
      <span class="stamp">${action('proof', `${status(s.only)}${s.only.status === 'proven' ? ' unique' : ''}`, 'See the theorem about the result')}</span>
    </div>`;
}

function programPage() {
  return `<pre class="source" tabindex="0" aria-label="${view === 'diff' ? 'Changes from step '+(index-1) : 'Lean program'}"><code>${listing()}</code></pre>
    <div class="note"><p><strong>What to learn</strong> ${esc(step.learn)}</p></div>`;
}

function chooser() {
  return `<div class="inputs" role="group" aria-label="Input size"><span>Input</span>${sizes.map(k =>
    `<button data-size="${k}" title="${num(+k)} bytes" aria-label="${num(+k)} bytes" aria-pressed="${k === input}">${unit(k)}</button>`).join('')}</div>`;
}
function metric(value, units, comparison) {
  return `<div class="metric"><div class="big">${value}${units ? ` <span>${units}</span>` : ''}</div>
    <p>${comparison}</p>${chooser()}</div>`;
}
function performance() {
  if (!sizes.length) return `<div class="unmeasured"><strong>Speed not measured</strong><p>${esc(op.note || '')}</p></div>`;
  if (speed(step) == null) return metric('<small>Not measured</small>','','Choose another input size.');
  const prior = op.steps.slice(0,index-1).findLast(s => speed(s) != null);
  const relative = prior ? speed(step)/speed(prior) : null;
  const text = !prior ? 'First measured step' : relative < 1 ? `${Math.round(100*(1-relative))}% slower than step ${prior.number}`
     : relative === 1 ? `Same speed as step ${prior.number}` : `${num(relative)}× the speed of step ${prior.number}`;
  return metric(num(speed(step)),'MB/s',`${text} ${action('timing','Details')}`);
}
function stepFace() {
  return `<div class="lead">
    <div class="place">Step ${index} of ${op.steps.length} ${proofLink(step.proof)}</div>
    <h1 id="message">${esc(step.title)}</h1>
    <p class="idea">${esc(step.idea)}</p>
    <p class="why"><strong>Why?</strong> ${esc(step.why)}</p>
  </div>${performance()}`;
}

function overviewFace() {
  const results = op.steps.filter(s => speed(s) != null);
  const proven = op.steps.filter(s => s.proof.status === 'proven');
  const lead = `<div class="lead"><div class="place">Overview <span>${proven.length === op.steps.length ? tick : ''}${proven.length} ${proven.length === 1 ? 'step' : 'steps'} proven</span></div>
    <h1 id="message">Code size <br>and speed</h1>`;
  if (!results.length) return `${lead}<p class="idea">${esc(op.note || '')}</p></div><div class="unmeasured"><strong>Speed not measured</strong></div>`;
  const best = results.reduce((x,s) => speed(x) > speed(s) ? x : s);
  const first = results[0];
  const loss = sizes.flatMap(k => op.steps.flatMap((s,i) => speed(s,k) < speed(op.steps[i-1],k) ? [{k,i}] : []));
  const dip = loss.find(x => x.k === input) || loss[0];
  const notice = dip ? `<p class="why">At <button class="text-link" data-size="${dip.k}">${unit(dip.k)}</button>, step ${dip.i+1} is slower than step ${dip.i}.</p>` : '';
  const ratio = speed(best)/speed(first);
  return `${lead}<p class="idea">Step ${best.number} is fastest${results.length < op.steps.length ? ' among the measured steps' : ''} at ${unit(input)}. It has ${best.lines} lines of code.</p>${notice}</div>
    ${metric(num(Math.round(ratio*10)/10),'×',`Step ${best.number} compared with step ${first.number}`)}`;
}

function stepLink(s) {
  return `<a href="${target(s.number)}"><b>${s.number}</b><span>${esc(s.title)}</span></a>`;
}
function resultsTable() {
  return `<table><thead><tr><th>Step</th><th>Lines</th><th>MB/s</th></tr></thead>
    <tbody>${op.steps.map(s => `<tr><th scope="row">${stepLink(s)}</th><td>${s.lines}</td><td>${speed(s) == null ? 'Not measured' : num(speed(s))}</td></tr>`).join('')}</tbody></table>`;
}
function chart() {
  const n = op.steps.length;
  const max = Math.ceil(Math.max(...op.steps.map(s => s.lines))/10)*10;
  const speeds = op.steps.map(s => speed(s)).filter(x => x != null);
  const lo = Math.floor(Math.log10(Math.min(...speeds)));
  const hi = Math.max(lo+1, Math.ceil(Math.log10(Math.max(...speeds))));
  const pos = s => 100*(Math.log10(speed(s))-lo)/(hi-lo);
  const ticks = Array.from({length:hi-lo+1}, (_,i) => 10**(lo+i));
  const axis = ticks.map((v,i) => `<span style="left:${100*i/(hi-lo)}%">${num(v)}</span>`).join('');
  const lines = op.steps.map((s,i) => {
    if (!i || speed(s) == null || speed(op.steps[i-1]) == null) return '';
    return `<line x1="${pos(op.steps[i-1])}%" x2="${pos(s)}%" y1="${(i-.5)*100/n}%" y2="${(i+.5)*100/n}%"/>`;
  }).join('');
  const rows = op.steps.map(s => `<a href="${target(s.number)}" class="row" aria-label="Step ${s.number}: ${esc(s.title)}, ${s.lines} lines, ${speed(s) == null ? 'not measured' : num(speed(s))+' MB per second'}">
    <span class="row-text"><b>${s.number}</b><span>${esc(s.title)}</span></span>
    <span class="lines"><i style="width:${s.lines*100/max}%"></i></span><span>${s.lines}</span>
    <span class="rate">${speed(s) == null ? '' : `<i style="left:${pos(s)}%"></i>`}</span><span>${speed(s) == null ? 'n/a' : num(speed(s))}</span>
  </a>`).join('');
  return `<div class="plot" style="--n:${n}">
    <div class="chart-head"><b>Step</b><b>Code lines</b><b>Speed (MB/s)</b></div>
    <div class="chart-body">${rows}
      <div class="grid-lines" aria-hidden="true"><div class="scale linear"><span style="left:0">0</span><span style="left:100%">${max}</span></div>
      <div class="scale">${axis}<svg width="100%" height="100%">${lines}</svg></div></div>
    </div></div>
    <p class="explain">Lines use a linear scale. Speed uses a log scale. Each interval multiplies the speed by ten.${speeds.length < n ? ' A missing point means no measurement.' : ''}</p>`;
}
const machine = () => `<p class="machine">${esc(measured.processor)}<br>${esc(measured.date)}</p>`;
function overviewPage() {
  return `<div class="overview">${view === 'plot' ? chart() : resultsTable()}</div>
    ${sizes.length ? `<div class="note">${machine()}</div>` : ''}`;
}

function theorem(p) {
  return `<h3 class="stamp">${status(p)}${p.status === 'proven' ? '<small>A machine checked the proof.</small>' : ''}</h3>
    ${p.plain ? `<p>${esc(p.plain)}</p>` : ''}
    <p class="theorem">${esc(p.theorem)}</p>${block(p.statement)}
    ${p.lines ? `<p>${p.lines} lines of proof</p>` : ''}`;
}
function show(kind) {
  let html;
  if (kind === 'proof') {
    const s = op.statement;
    byId('subject').textContent = `${op.id} / ${label(index)}`;
    if (step) {
      const byteForm = s.bytes && step.proof.statement.includes(s.bytes.correct);
      const says = byteForm ? s.bytes.says : s.says;
      const predicate = byteForm ? s.bytes.lean : s.correctLean;
      html = '<p>'+esc(says)+'</p>'+block(predicate)+theorem(step.proof);
    } else {
      html = theorem(s.only)+(s.library ? '<h2>'+esc(s.library.id)+'</h2>'+theorem(s.library) : '');
    }
  } else {
    const values = step.speed[input];
    byId('subject').textContent = `Step ${index} at ${num(+input)} bytes`;
    html = `<dl><dt>Speed</dt><dd>${num(speed(step))} MB/s</dd>
      <dt>Time</dt><dd>${values.milliseconds} ms</dd>
      <dt>Memory for the whole process</dt><dd>${num(values.memoryMiB)} MiB</dd></dl>
      ${machine()}`;
  }
  byId('extra').innerHTML = html;
  modal.showModal();
  modal.scrollTop = 0;
}

function showView(value) {
  view = value;
  for (const button of views.children) button.setAttribute('aria-pressed', String(button.dataset.view === view));
  detail.innerHTML = step ? programPage() : index ? overviewPage() : statementPage();
  detail.scrollTop = 0;
}
function drawStory() {
  story.innerHTML = step ? stepFace() : index ? overviewFace() : statementFace();
}
function updateNav() {
  const book = '<svg aria-hidden="true" class="icon" viewBox="0 0 24 24"><path d="M5 3h14v18H5zM9 8h6m-6 4h6m-6 4h3"/></svg>';
  const chart = '<svg aria-hidden="true" class="icon" viewBox="0 0 24 24"><path d="M5 20v-6m7 6V4m7 16V9"/></svg>';
  strip.innerHTML = Array.from({length:last+1}, (_,i) => {
    const name = !i || i === last ? label(i) : `${label(i)}: ${esc(op.steps[i-1].title)}`;
    const content = !i || i === last ? `${i ? chart : book}<span>${name}</span>` : i;
    return `<a href="${target(i)}" title="${name}" aria-label="${name}" ${i === index ? 'aria-current="page"' : ''}>${content}</a>`;
  }).join('');
  prev.disabled = index === 0;
  next.disabled = index === last;
  prev.querySelector('span').textContent = prev.disabled ? 'Previous' : label(index-1);
  next.querySelector('span').textContent = next.disabled ? 'Next' : label(index+1);
}
function render() {
  const [id, page] = location.hash.slice(1).split('/');
  const selected = operations.find(x => x.id === id);
  const old = index, same = op && op === selected;
  const jump = strip.contains(document.activeElement);
  if (modal.open) modal.close();
  op = selected || operations[0];
  last = op.steps.length+1;
  index = !selected ? 0 : page === 'overview' ? last : /^\d+$/.test(page) && +page <= last ? +page : 0;
  step = op.steps[index-1];
  sizes = [...new Set(op.steps.flatMap(s => Object.keys(s.speed)))].sort((a,b) => a-b);
  if (!sizes.includes(input)) input = sizes.includes('1000000') ? '1000000' : sizes[0];
  const modes = step ? [['program','Program'], ...step.change ? [['diff','Changes']] : []]
    : !index ? [['clauses','English + Lean'],['lean','Full Lean'],['helpers','Helpers']]
    : sizes.length ? [['plot','Chart'],['table','Table']] : [['table','Table']];
  picker.value = op.id;
  byId('op-name').textContent = op.id;
  byId('size').title = step ? 'Excludes blank lines and comments' : '';
  card.className = step ? 'step' : index ? 'summary' : 'statement';
  views.innerHTML = modes.map(([k,name]) => `<button data-view="${k}">${name}</button>`).join('');
  byId('size').textContent = step ? `${step.lines} code lines` : '';
  drawStory();
  showView(modes[0][0]);
  updateNav();
  document.title = `${op.id} / ${label(index)} / fvdep`;
  byId('notice').textContent = `${op.id}. ${label(index)}. ${byId('message').innerText}`;
  card.scrollTop = 0;
  story.scrollTop = 0;
  if (jump) strip.children[index].focus({preventScroll:true});
  for (const el of [story,detail]) for (const a of el.getAnimations()) a.cancel();
  if (same && index !== old && matchMedia('(prefers-reduced-motion: no-preference)').matches) {
    const shift = `${Math.sign(index-old)*Math.min(24,innerWidth*.04)}px`;
    for (const el of [story,detail]) el.animate([{transform:`translateX(${shift})`},{transform:'none'}], {duration:180,easing:'ease-out'});
  }
}

const go = i => { if (i >= 0 && i <= last && i !== index) location.hash = target(i); };
function changeSize(k) {
  input = k;
  drawStory();
  if (!step) showView(view);
  story.querySelector('.inputs [aria-pressed=true]').focus({preventScroll:true});
  byId('notice').textContent = `${num(+input)} bytes. ${story.querySelector('.metric').innerText}`;
}
const project = byId('project');
function fullscreen() {
  if (!document.fullscreenEnabled) return;
  const task = document.fullscreenElement ? document.exitFullscreen() : document.documentElement.requestFullscreen();
  task.catch(() => { project.hidden = true; });
}
project.hidden = !document.fullscreenEnabled;
project.onclick = fullscreen;
document.onfullscreenchange = () => {
  const text = document.fullscreenElement ? 'Exit full screen' : 'Full screen';
  project.setAttribute('aria-label',text);
  project.title = `${text} (F)`;
};
modal.onclick = e => { if (e.target === modal) modal.close(); };
card.onclick = e => {
  const button = e.target.closest('button');
  if (!button) return;
  const {size, view, action} = button.dataset;
  if (size) changeSize(size);
  if (view) showView(view);
  if (action) show(action);
};
for (const o of operations) picker.add(new Option(o.id,o.id));
picker.onchange = () => { location.hash = `#${picker.value}/0`; picker.blur(); };
prev.onclick = () => go(index-1);
next.onclick = () => go(index+1);
window.onhashchange = render;
document.onkeydown = e => {
  if (modal.open || e.ctrlKey || e.altKey || e.metaKey || e.target === picker) return;
  if (e.target.matches('pre') && e.target.scrollWidth > e.target.clientWidth) return;
  if (e.key === 'f' || e.key === 'F') fullscreen();
  else if (e.key === 'ArrowLeft' || e.key === 'PageUp') go(index-1);
  else if (e.key === 'ArrowRight' || e.key === 'PageDown') go(index+1);
  else if (e.key === 'Home') go(0);
  else if (e.key === 'End') go(last);
  else if (e.key === ' ' && e.target === document.body) go(index+1);
  else return;
  e.preventDefault();
};

// Horizontal gestures belong to overflowing code. A vertical scroll never changes slides.
let touch;
card.addEventListener('touchstart', e => {
  const code = e.target.closest('pre');
  touch = !e.target.closest('button,a,select') && !(code && code.scrollWidth > code.clientWidth) &&
    e.touches.length === 1 && e.touches[0];
}, {passive:true});
card.addEventListener('touchend',e => {
  if (!touch || e.touches.length) return;
  const end = e.changedTouches[0];
  const dx = end.clientX-touch.clientX, dy = end.clientY-touch.clientY;
  touch = null;
  if (Math.abs(dx) > Math.max(50,Math.abs(dy)*1.7)) go(index-Math.sign(dx));
}, {passive:true});
card.addEventListener('touchcancel', () => { touch = null; });
render();
