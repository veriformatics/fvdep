/* The wall: every program of an operation in one row. Up from the rail = speed, down = the text itself.
   Opening a sheet animates one number, the scale of its text, so the miniature and the readable code
   are the same element. Everything shown comes from window.STEPS. */
(() => {
'use strict';
const DATA = window.STEPS;
const root = document.documentElement;
const $ = id => document.getElementById(id);
const esc = s => String(s).replace(/[&<>"]/g, c => ({'&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;'}[c]));
if (!DATA) {
  $('wall').outerHTML = '<p class="fail">The file data.js did not load. Put it in the directory above this page, then load the page again.</p>';
  return;
}

/* ---- words and numbers ---- */
const int = n => Number(n).toLocaleString('en-US');
const count = (n, one, many = one + 's') => int(n) + ' ' + (n === 1 ? one : many);
const fast = v => v >= 10 ? int(Math.round(v)) : v.toFixed(1);
const times = r => r >= 10 ? int(Math.round(r)) : r.toFixed(1);
const lower = s => s.charAt(0).toLowerCase() + s.slice(1);
const OPS = DATA.operations;
const SIZES = [...new Set(OPS.flatMap(o => o.steps.flatMap(s => Object.keys(s.speed))))].sort((a, b) => a - b);
const speedOf = (step, size) => step && step.speed[size] ? step.speed[size].megabytesPerSecond : null;
const measured = op => op.steps.some(s => Object.keys(s.speed).length);

/* One logarithmic scale for all operations and all input sizes, so that a mark never moves for another reason. */
const ALL = OPS.flatMap(o => o.steps.flatMap(s => Object.values(s.speed).map(v => v.megabytesPerSecond)));
const LO = Math.floor(Math.log10(Math.min(...ALL)));
const HI = Math.log10(Math.max(...ALL)) + 0.03;
const frac = v => (Math.log10(v) - LO) / (HI - LO);
const RULES = []; for (let d = LO; d <= HI; d++) RULES.push(10 ** d);

const TICK = '<svg class="tick" viewBox="0 0 16 16" aria-hidden="true"><path d="M2 8.6 6.2 13 14 3.4" fill="none" stroke="currentColor" stroke-width="2.6"/></svg>';
const OPEN_RING = '<svg class="tick" viewBox="0 0 16 16" aria-hidden="true"><circle cx="8" cy="8" r="5.6" fill="none" stroke="currentColor" stroke-width="2"/></svg>';
const proven = p => p.status === 'proven';
const status = p => proven(p) ? TICK + 'Proven' : OPEN_RING + 'Not proven';

/* ---- Lean, lightly colored ---- */
const KEYWORDS = new Set(('def theorem abbrev structure inductive instance where by let have if then else do match with fun ' +
  'termination_by decreasing_by simp simpa omega decide using only show from at return Prop Type').split(' '));
const TOKEN = /(\/-)|(--.*)|("(?:[^"\\]|\\.)*")|('(?:[^'\\]|\\.)')|(\d+)|([\p{L}_][\p{L}\p{N}_.!?']*)|([\s\S])/uy;
function paint(line, inComment, refs) {
  let out = '', i = 0;
  while (i < line.length) {
    if (inComment) {
      const end = line.indexOf('-/', i), stop = end < 0 ? line.length : end + 2;
      out += '<span class="cm">' + esc(line.slice(i, stop)) + '</span>';
      inComment = end < 0; i = stop; continue;
    }
    TOKEN.lastIndex = i;
    const m = TOKEN.exec(line), t = m[0];
    if (m[1]) { inComment = true; continue; }
    if (m[2]) out += '<span class="cm">' + esc(t) + '</span>';
    else if (m[3] || m[4] || m[5]) out += '<span class="lit">' + esc(t) + '</span>';
    else if (m[6] && KEYWORDS.has(t)) out += '<span class="kw">' + t + '</span>';
    else if (m[6] && refs && refs.has(t)) out += '<button type="button" class="ref" data-ref="' + esc(t) + '">' + esc(t) + '</button>';
    else out += esc(t);
    i += t.length;
  }
  return [out, inComment];
}
function leanBlock(text, refs) {
  let c = false;
  return text.split('\n').map(l => { const [h, n] = paint(l, c, refs); c = n; return h; }).join('\n');
}
/* A line keeps its indent outside the inner span: the miniature paints that span, so indents stay visible. */
function lines(rows) {
  let now = false, old = false;
  return rows.map(r => {
    const indent = /^\s*/.exec(r.text)[0];
    const start = r.kind === 'removed' ? old : now;
    const [html, end] = paint(r.text.slice(indent.length), start);
    if (r.kind !== 'added') old = r.kind === 'removed' ? end : paint(r.text, old)[1];
    if (r.kind !== 'removed') now = end;
    const comment = r.text.trim() && (start || /^\s*(--|\/-)/.test(r.text));
    const cls = ['ln', r.kind !== 'same' && r.text.trim() ? r.kind : '', comment ? 'com' : ''].filter(Boolean).join(' ');
    return '<span class="' + cls + '"' + (r.n ? ' data-n="' + r.n + '"' : '') + '>' + indent +
      (html ? '<span>' + html + '</span>' : '') + '\n</span>';
  }).join('');
}
function rowsOf(step, withRemoved) {
  let n = 0;
  const rows = step.change || step.code.split('\n').map(text => ({kind: 'same', text}));
  return rows.filter(r => withRemoved || r.kind !== 'removed')
    .map(r => ({kind: r.kind, text: r.text, n: r.kind === 'removed' ? 0 : ++n}));
}
const statementText = st => st.lean + '\n\n' + st.correctLean;
const plainRows = text => text.split('\n').map((t, i) => ({kind: 'same', text: t, n: i + 1}));

/* ---- the statement with its plain sentences set into the Lean text ---- */
function segments(text, clauses) {
  const at = []; let bare = '';
  [...text].reduce((i, c) => { if (/\S/.test(c)) { for (let k = 0; k < c.length; k++) at.push(i + k); bare += c; } return i + c.length; }, 0);
  const found = []; let from = 0;
  for (const c of clauses) {
    const want = c.lean.replace(/\s+/g, ''), i = bare.indexOf(want, from);
    if (i < 0) return null;
    from = i + want.length;
    found.push({plain: c.plain, start: at[i], end: at[from - 1] + 1});
  }
  const out = []; let pos = 0;
  for (const f of found) {
    const gap = text.slice(pos, f.start);
    if (gap.trim()) {
      const last = out[out.length - 1];
      if (last && last.plain && !/[\p{L}\p{N}]/u.test(gap)) last.end = pos + gap.trimEnd().length;
      else out.push({start: pos, end: f.start});
    }
    out.push({...f}); pos = f.end;
  }
  if (text.slice(pos).trim()) out.push({start: pos, end: text.length});
  return out.map(s => {
    const lead = /^[ ]*/.exec(text.slice(text.lastIndexOf('\n', s.start - 1) + 1, s.start))[0];
    return {plain: s.plain, lean: (lead + text.slice(s.start, s.end)).replace(/^(\s*\n)+/, '').trimEnd()};
  });
}
function pairs(op) {
  const st = op.statement, refs = new Set(st.helpers.map(h => h.name));
  const isHelper = t => st.helpers.some(h => h.lean === t);
  const texts = [st.lean, st.correctLean].map(t => ({t, seg: segments(t, st.clauses)}));
  const lean = t => '<pre class="lean">' + leanBlock(t, refs) + '</pre>';
  let out = '';
  if (!texts.some(x => x.seg)) out += st.clauses.map(c => '<div class="pair"><p class="plain">' + esc(c.plain) + '</p>' + lean(c.lean) + '</div>').join('');
  for (const {t, seg} of texts.sort((a, b) => !!b.seg - !!a.seg)) {
    if (seg) out += seg.map(s => s.plain ? '<div class="pair"><p class="plain">' + esc(s.plain) + '</p>' + lean(s.lean) + '</div>' : lean(s.lean)).join('');
    else if (!isHelper(t)) out += '<p class="plain head">What “correct” means for a program</p>' + lean(t);
  }
  return '<div class="pairs">' + out + '</div>';
}

/* ---- the example, bit by bit: computed here, and shown only when it agrees with the data ---- */
function example(op) {
  const e = op.example, table = /"([^"]{64})"/.exec((op.statement.helpers.find(h => h.name === 'alphabet') || {}).lean || '');
  if (e.bytes && table) {
    const bits = e.bytes.map(b => b.toString(2).padStart(8, '0')).join('');
    if (bits.length % 24 === 0 && bits.length <= 24) {
      const groups = bits.match(/.{6}/g).map(g => parseInt(g, 2)), text = groups.map(g => table[1][g]).join('');
      const word = String.fromCharCode(...e.bytes), encodes = e.result === text && e.input === word;
      if (encodes || (e.input === text && e.result === word)) {
        const byte = '<tr class="g byte"><th scope="row">Bytes</th>' + e.bytes.map((b, i) => '<td colspan="8"><span>' + esc(word[i]) + ' = ' + b + '</span></td>').join('') + '</tr>';
        const bit = '<tr class="b"><th scope="row">Bits</th>' + [...bits].map((b, i) => '<td' + (i % 6 === 0 && i ? ' class="cut"' : '') + '>' + b + '</td>').join('') + '</tr>';
        const sym = '<tr class="g sym"><th scope="row">Text</th>' + groups.map((g, i) => '<td colspan="6"><span>' + g + ' = ' + esc(text[i]) + '</span></td>').join('') + '</tr>';
        return '<div class="bits"><table>' + (encodes ? byte + bit + sym : sym + bit + byte) + '</table><p>Illustration: “' +
          esc(e.input) + '” gives “' + esc(e.result) + '”. The violet cuts show the groups of six bits.</p></div>';
      }
    }
  }
  const meaning = {lt: 'the first is lower', gt: 'the first is higher', eq: 'they are equal'}[e.result];
  return '<p class="example">Example: for <code>' + esc(e.input) + '</code> the result is <code>' + esc(e.result) + '</code>' +
    (meaning ? ' (' + meaning + ')' : '') + '.</p>';
}

/* ---- the parts of an open sheet ---- */
const sayStatement = op => '<h2 tabindex="-1">' + esc(op.statement.short) + '</h2><p class="says">' + esc(op.statement.says) + '</p>';
const sayStep = step => '<h2 tabindex="-1">' + esc(step.title) + '</h2><p class="idea">' + esc(step.idea) + '</p>' +
  '<dl class="two"><div><dt>Why</dt><dd>' + esc(step.why) + '</dd></div><div><dt>New to learn</dt><dd>' + esc(step.learn) + '</dd></div></dl>';

function against(op, step) {
  const prev = op.steps.find(s => s.number === step.number - 1), a = speedOf(step, state.size), b = speedOf(prev, state.size);
  const at = 'with ' + int(state.size) + ' bytes';
  if (a == null) return measured(op) && Object.keys(step.speed).length ? at : 'Nobody has measured this program yet';
  if (b == null) return at;
  const r = state.size === '1000000' && step.timesPrevious ? step.timesPrevious : a / b;
  return (r < 0.95 ? 'slower than step ' + prev.number + ': ' + times(r) + ' times its speed'
    : r < 1.05 ? 'about as fast as step ' + prev.number : times(r) + ' times as fast as step ' + prev.number) + ', ' + at;
}
function facts(op, step) {
  const prev = op.steps.find(s => s.number === step.number - 1), v = speedOf(step, state.size);
  const more = prev ? step.lines - prev.lines : 0;
  const size = !prev ? 'without comments and blank lines' : more === 0 ? 'as many as step ' + prev.number
    : count(Math.abs(more), more > 0 ? 'more' : 'fewer', more > 0 ? 'more' : 'fewer') + ' than step ' + prev.number;
  return '<div class="facts"><div class="n"><b>' + step.number + '</b><span>of ' + op.steps.length + '</span></div>' +
    '<div><b>' + count(step.lines, 'line') + '</b><span>' + size + '</span></div>' +
    '<div class="v' + (v == null ? ' none' : '') + '"><b>' + (v == null ? 'Not measured' : fast(v) + ' MB/s') + '</b><span>' + against(op, step) + '</span></div>' +
    '<div><b>' + status(step.proof) + '</b><span>' + (proven(step.proof) ? 'A machine checked the proof: ' + count(step.proof.lines, 'line') : esc(step.proof.status)) + '</span></div></div>' +
    delta(op, step);
}
function delta(op, step) {
  if (!step.change) return '<div class="delta quiet">' + (op.steps.length > 1 ? 'This is the simplest program. The next steps start from it.' : 'This is the simplest program.') + '</div>';
  const n = kind => step.change.filter(c => c.kind === kind && c.text.trim()).length;
  return '<div class="delta"><span class="key"><i>+</i>' + count(n('added'), 'new line') + '</span>' +
    (n('removed') ? '<label><input type="checkbox" data-removed' + (state.removed ? ' checked' : '') + '>Show the ' + count(n('removed'), 'line') + ' it removes from step ' + (step.number - 1) + '</label>' : '') + '</div>';
}
function pager(op, at) {
  const link = (n, word) => {
    const s = op.steps.find(x => x.number === n);
    return n === 0 ? '<a href="' + href(op, 0) + '"><small>' + word + '</small>The statement</a>'
      : s ? '<a href="' + href(op, n) + '"><small>' + word + ': step ' + n + '</small>' + esc(s.title) + '</a>' : '';
  };
  return '<nav class="pager" aria-label="Previous and next">' + (at ? link(at - 1, 'Previous') : '') + link(at + 1, 'Next') + '</nav>';
}
function sizeTable(step) {
  const rows = SIZES.map(s => {
    const v = step.speed[s];
    return '<tr' + (s === state.size ? ' class="now"' : '') + '><th scope="row">' + int(s) + '</th>' + (v ?
      '<td>' + v.megabytesPerSecond + '</td><td>' + v.milliseconds + '</td><td>' + v.memoryMiB + '</td>' : '<td colspan="3">not measured</td>') + '</tr>';
  }).join('');
  return '<div class="scroll"><table class="grid"><thead><tr><th scope="col">Input, bytes</th><th scope="col">MB/s</th><th scope="col">Time, ms</th><th scope="col">Memory, MiB</th></tr></thead><tbody>' + rows + '</tbody></table></div>';
}
const moreStep = (op, step) => '<div class="more">' + noteInside + '<section>' + pager(op, step.number) + '</section>' +
  (Object.keys(step.speed).length ? '<section><h3>Speed by input size</h3>' + sizeTable(step) + '</section>' : '') +
  '<section><h3>' + status(step.proof) + '</h3><p>' + (proven(step.proof) ? 'A machine checked that step ' + step.number + ' always gives a correct result.' : esc(step.proof.status)) + '</p>' +
  '<code class="stmt">' + leanBlock('theorem ' + step.proof.theorem + ' :\n  ' + step.proof.statement) + '</code></section></div>';
function moreStatement(op) {
  const st = op.statement, claim = c => '<p>' + esc(c.plain) + '</p><code class="stmt">' + leanBlock('theorem ' + c.theorem + ' :\n  ' + c.statement) + '</code>';
  return '<div class="more">' + noteInside + '<section class="helpers"><h3>Names used in the statement</h3>' +
    st.helpers.map(h => '<details data-helper="' + esc(h.name) + '"><summary>' + esc(h.name) + '</summary><pre>' + leanBlock(h.lean) + '</pre></details>').join('') + '</section>' +
    '<section><h3>' + status(st.only) + ': only one result is correct</h3>' + claim(st.only) + '</section>' +
    (st.library ? '<section><h3>' + status(st.library) + ': the same as ' + esc(st.library.id) + '</h3>' + claim(st.library) + '</section>' : '') +
    '<section>' + pager(op, 0) + '</section></div>';
}

/* ---- state = the address + two controls ---- */
const state = {op: null, open: 0, size: SIZES.includes('1000000') ? '1000000' : SIZES[0], removed: false};
let drawn = null, look = null, lastOpen = 0, noteInside = '';
const href = (op, step) => '#' + op.id + '/' + step;
function read() {
  let hash = location.hash.slice(1);
  try { hash = decodeURIComponent(hash); } catch { /* a malformed address opens the first statement */ }
  const [id, step] = hash.split('/');
  state.op = OPS.find(o => o.id === id) || OPS[0];
  state.open = step === 'all' ? 'all' : state.op.steps.some(s => String(s.number) === step) ? Number(step) : 0;
}

/* ---- measures ---- */
const wall = $('wall'), sizer = $('sizer');
let CH = 0.5;
function measureChar() {
  sizer.innerHTML = '<code style="font-size:100px;position:absolute">0000000000</code>';
  CH = sizer.firstChild.getBoundingClientRect().width / 1000 || 0.5;
}
const width = rows => Math.max(...rows.map(r => [...r.text].length));
const GUTTER = 70;                      // line number + sign + right margin of an open sheet
const FIRST = 66;                       // the column of the statement in that strip
const SMALLEST = 40;                    // a miniature narrower than this moves to the strip at the lower edge
function plan() {
  const vw = root.clientWidth, op = state.op, n = op.steps.length + 1;
  const sheets = [plainRows(statementText(op.statement)), ...op.steps.map(s => rowsOf(s, false))];
  const widest = Math.max(...sheets.map(width)), tallest = Math.max(...sheets.map(s => s.length));
  const fsRead = vw >= 1360 ? 14 : vw >= 1160 ? 13 : 12;
  const code = Math.max(...sheets.slice(1).map(width));
  const narrow = vw - 56 - (code * CH * 12 + GUTTER) < SMALLEST * (n - 1);
  const edge = narrow ? 16 : 28, room = vw - 2 * edge, all = state.open === 'all' || narrow;
  const fs = fsRead, opened = all ? 0 : Math.max(state.open === 0 ? 640 : 0, width(sheets[state.open]) * CH * fs + GUTTER);
  const each = narrow ? (room - FIRST) / (n - 1) : (room - opened) / (all ? n : n - 1);
  const gap = narrow ? 5 : each < 70 ? 7 : 13, post = narrow ? 5 : 9;               // free space right + left of a text
  const docked = narrow && state.open !== 'all';
  const k = Math.min(docked ? 84 / (2 * tallest * fs) : 0.42, (each - gap - post) / (widest * CH * fs));
  const col = docked ? each : Math.min(each, k * widest * CH * fs + gap + post), first = narrow ? FIRST : 0;
  const foot = docked ? 6 : state.open === 'all' ? (narrow ? 40 : 0) : 48;
  const p = {vw, tallest, foot, op, n, narrow, edge, all, fs, opened, col, gap, k, lane: Math.min(col, 104), tight: col < 88,
    tracks: [edge, ...Array.from({length: n}, (_, i) => !all && i === state.open ? opened : i ? col : first || col)],
    bay: room - opened - col * (all ? n : n - 1), flush: room - opened - col * (n - 1) < 1};
  if (state.open === 'all' && !narrow) {     // under each program: two lines, then what is new to learn
    const learn = Math.max(...op.steps.map(s => s.learn.length)) + 14;
    p.foot = 64 + 19 * Math.ceil(learn * 7.5 / (col - gap - post));
  }
  stretch(p, 0);
  return p;
}
/* The letters are as small as the width asks; the lines get as much room as the height gives. */
function stretch(p, room) {
  p.lead = Math.min(2.7, Math.max(2, (room - p.foot) / (p.tallest * p.fs * p.k)));
  const five = 5 * p.fs * p.lead * p.k;
  p.strip = Math.ceil((p.tallest * five / 5 + p.foot) / five) * five;
}

/* ---- drawing ---- */
const lane = (op, step) => {
  const v = step && speedOf(step, state.size), rules = measured(op) ? RULES : [];
  const grid = rules.map(r => '<i class="gl" style="--f:' + frac(r) + '"></i>').join('');
  if (!step) return grid;
  return grid + '<i class="post"></i><span class="mark"><b></b></span>';
};
function setMark(col, op, step, wide) {
  const v = speedOf(step, state.size), mark = col.querySelector('.mark'), prev = op.steps.find(s => s.number === step.number - 1);
  mark.classList.toggle('none', v == null);
  col.style.setProperty('--f', v == null ? 0 : frac(v));
  mark.firstChild.innerHTML = v == null ? (measured(op) ? 'not measured' : 'Speed not measured yet') : fast(v) + (wide ? ' <small>MB/s</small>' : '');
}
function buildWall(op) {
  const sheet = (rows, foot) => '<div class="sheet"><div class="scaler" style="--rows:' + rows.length + '"><pre class="text">' + lines(rows) + '</pre></div>' + foot + '</div>';
  const col = (n, label, name, rows, foot, step) => '<div class="col mini' + (n ? '' : ' first') + '" data-n="' + n + '"><a class="go" href="' + href(op, n) + '" aria-label="' + esc(name) + '"></a>' +
    '<div class="above"><div class="lane" aria-hidden="true">' + lane(op, step) + (n ? '' : (measured(op) ? RULES.map((r, i) => '<span class="ax' + (i ? '' : ' low') + '" style="--f:' + frac(r) + '">' + int(r) + '</span>').join('') : '')) + '</div></div><div class="hang"><div class="stick"><div class="label"></div>' + sheet(rows, foot) + '</div></div></div>';
  wall.innerHTML = '<div class="side"><div class="above"></div><div class="hang"><div class="stick"><div class="label"></div><div class="sheet"></div></div></div></div>' +
    col(0, '', 'The statement: ' + op.statement.short, plainRows(statementText(op.statement)), '<p class="foot"></p>') +
    op.steps.map(s => col(s.number, '', 'Step ' + s.number + ': ' + s.title + '. ' + count(s.lines, 'line') + ', ' + (proven(s.proof) ? 'proven' : 'not proven') + '.',
      rowsOf(s, false), '<p class="foot">' + count(s.lines, 'line').replace(' ', ' <span class="w">') + '</span><span class="p">' + (proven(s.proof) ? TICK + '<span class="w">Proven</span><span class="sr">proven</span>' : OPEN_RING + '<span class="w">Not proven</span>') +
      '</span><span class="l" hidden></span></p>', s)).join('') +
    '<div class="side"><div class="above"></div><div class="hang"><div class="stick"><div class="label"></div><div class="sheet">' + (op.note ? '<p class="note" hidden>' + esc(op.note) + '</p>' : '') + '</div></div></div></div>';
}
const miniLabel = (n, title) => n ? '<div class="num">' + n + '</div><div class="ttl">' + esc(title) + '</div>' : '<div class="num">' + title + '</div>';

function heights(p) {
  const op = state.op, box = (cls, w, inner) => '<div class="' + cls + '" style="position:relative;width:' + w + 'px;--open-w:' + p.opened + 'px;--lane:' + p.lane + 'px;--label:0px">' + inner + '</div>';
  const all = state.open === 'all';
  sizer.className = 'sizer' + (all ? ' all' : '') + (p.tight ? ' tight' : '');
  sizer.innerHTML = '<div>' + op.steps.map(s => box('label', p.col, miniLabel(s.number, s.title))).join('') +
    (all ? '' : op.steps.map(s => box('label', p.opened, facts(op, s))).join('') + box('label', p.opened, example(op))) + '</div><div>' +
    (all ? '' : op.steps.map(s => box('say', p.opened - p.lane, sayStep(s))).join('') + '<div class="col first" style="display:block">' + box('say', p.opened - 62, sayStatement(op)) + '</div>') + '</div>';
  const most = el => Math.max(0, ...[...el.querySelectorAll('.label,.say')].map(e => { e.style.minHeight = '0'; e.style.display = 'flow-root'; return e.offsetHeight; }));
  const [labels, says] = [...sizer.children].map(most);
  sizer.innerHTML = '';
  return {labels, says};
}

function draw(moved) {
  read();
  const helpers = moved ? [] : [...document.querySelectorAll('[data-helper][open]')].map(d => d.dataset.helper);
  const p = plan(), op = state.op, all = state.open === 'all';
  const rebuilt = drawn !== op.id + p.narrow;
  document.body.classList.toggle('dock', p.narrow);
  document.body.classList.toggle('whole', all);
  document.body.classList.toggle('all', all);
  if (rebuilt) { root.classList.add('still'); buildWall(op); drawn = op.id + p.narrow; }
  chrome(op, p);
  const set = vars => { for (const [k, v] of Object.entries(vars)) root.style.setProperty(k, v); };
  set({'--gap': p.gap + 'px', '--fs': p.fs + 'px', '--edge': p.edge + 'px'});
  const h = p.narrow ? {labels: 0, says: 0} : heights(p);
  const top = $('wallbox').offsetTop;
  noteInside = op.note && (p.narrow || p.bay < 220) ? '<section><p class="says">' + esc(op.note) + '</p></section>' : '';
  if (!p.narrow) stretch(p, innerHeight - top - h.labels - (all ? 230 : Math.max(210, h.says)) - 20);
  const band = p.narrow ? (!measured(op) ? 24 : all ? 220 : 46) : all && !measured(op) ? 60 : all ? Math.min(440, Math.max(230, innerHeight - top - h.labels - p.strip - 34)) : Math.max(210, h.says);
  set({'--mini': p.k, '--mini-lead': p.lead, '--lane': p.lane + 'px', '--open-w': p.opened + 'px', '--strip': p.strip + 'px',
    '--band': band + 'px', '--label': h.labels + 'px'});
  wall.classList.toggle('tight', p.tight);
  wall.classList.toggle('flush', p.flush);
  const note = wall.querySelector('.note');
  if (note) note.hidden = !!noteInside;
  wall.style.gridTemplateColumns = p.tracks.map(t => t + 'px').join(' ') + ' minmax(0,1fr)';
  for (const col of wall.querySelectorAll('.col')) {
    const n = Number(col.dataset.n), step = op.steps.find(s => s.number === n), current = state.open === n, open = current && !p.narrow;
    if (step) setMark(col, op, step, all && !p.narrow);
    const was = col.classList.contains('open');
    col.classList.toggle('open', open); col.classList.toggle('mini', !open);
    current ? col.setAttribute('aria-current', 'true') : col.removeAttribute('aria-current');
    col.querySelector('.go').hidden = open;
    const label = col.querySelector('.label'), sheet = col.querySelector('.sheet'), above = col.querySelector('.above');
    if (step) { const l = col.querySelector('.foot .l'); l.hidden = !all || p.narrow || /^nothing/i.test(step.learn); l.textContent = 'New to learn: ' + lower(step.learn); }
    if (was || open) { above.querySelector('.say')?.remove(); col.querySelectorAll('.pairs,.more').forEach(e => e.remove()); }
    if (open) {
      above.insertAdjacentHTML('beforeend', '<div class="say' + (moved ? ' arrive' : '') + '">' + (step ? sayStep(step) : sayStatement(op)) + '</div>');
      label.innerHTML = step ? facts(op, step) : example(op);
      col.querySelector('.foot').hidden = true;
      if (step) sheet.insertAdjacentHTML('afterend', moreStep(op, step));
      else { sheet.hidden = true; sheet.insertAdjacentHTML('afterend', pairs(op) + moreStatement(op)); }
      setText(col, step);
    } else if (was || rebuilt || label.dataset.for !== String(all)) {
      label.innerHTML = miniLabel(n, step ? step.title : 'Statement'); label.dataset.for = String(all);
      col.querySelector('.foot').hidden = false; sheet.hidden = false;
      if (was) setText(col, step, true);
    }
  }
  if (p.narrow) drawReader(op, all); else $('reader').innerHTML = '';
  drawNumbers(op, all);
  document.querySelectorAll('[data-helper]').forEach(d => { d.open = helpers.includes(d.dataset.helper); });
  document.title = op.id + (all ? ', the whole wall' : state.open ? ', step ' + state.open + ': ' + op.steps[state.open - 1].title : ', the statement') + ' | fvdep';
  if (rebuilt) requestAnimationFrame(() => requestAnimationFrame(() => root.classList.remove('still')));
  if (moved) {
    const start = $('strip').offsetTop;
    if (scrollY > start || p.narrow) scrollTo(0, p.narrow && !all ? 0 : Math.min(scrollY, start));
    (document.querySelector('.open h2, .reader h2') || wall.querySelector('.col[data-n="' + lastOpen + '"] .go'))?.focus({preventScroll: true});
  }
  if (!all) lastOpen = state.open;
}
function setText(col, step, mini) {
  if (!step) return;
  const rows = rowsOf(step, !mini && state.removed), text = col.querySelector('.text');
  text.innerHTML = lines(rows); text.classList.toggle('read', !mini);
  text.parentElement.style.setProperty('--rows', rows.length);
}
function chrome(op, p) {
  $('ops').innerHTML = OPS.map(o => '<a href="' + href(o, 0) + '"' + (o === op ? ' aria-current="page"' : '') + '>' + esc(o.id) + ' <small>' + count(o.steps.length, 'program') + '</small></a>').join('');
  $('op').innerHTML = '<h1>' + esc(op.title) + '</h1><p>' + esc(op.standard) + '</p>';
  const at = state.open, link = (n, word) => at !== 'all' && (n === 0 || op.steps.some(s => s.number === n)) ? '<a href="' + href(op, n) + '">' + word + '</a>' : '<span class="off">' + word + '</span>';
  const focused = document.activeElement && $('turn').contains(document.activeElement) ? document.activeElement.textContent : null;
  $('turn').innerHTML = at === 'all' ? '<a href="' + href(op, 0) + '">Open the statement</a>' : link(at - 1, 'Previous') + link(at + 1, 'Next') + '<a href="' + href(op, 'all') + '">Whole wall</a>';
  if (focused) [...$('turn').querySelectorAll('a')].find(a => a.textContent === focused)?.focus();
  if ($('turn').parentElement !== $(p.narrow ? 'bar' : 'strip')) p.narrow ? $('ops').before($('turn')) : $('strip').append($('turn'), ...(look ? [look] : []));
  let size = document.querySelector('.size');
  if (!size) {
    size = document.createElement('fieldset'); size.className = 'size';
    size.innerHTML = '<legend class="sr">Input size in bytes</legend><div class="row"><span class="name-of" aria-hidden="true">Input, bytes</span><div class="set">' +
      SIZES.map(s => '<label><input type="radio" name="size" value="' + s + '"' + (s === state.size ? ' checked' : '') + '><span>' + int(s) + '</span></label>').join('') +
      '</div></div>';
    size.addEventListener('change', e => { state.size = e.target.value; draw(false); });
    look = document.createElement('div'); look.className = 'look'; look.append(size, document.createElement('p')); look.lastChild.className = 'how';
  }
  size.hidden = !measured(op);
  look.lastChild.innerHTML = (size.hidden ? '' : 'Up: speed. Each rule is ten times the one below (a logarithmic scale).<br>') +
    (op.steps.length > 1 ? 'Down: the text of each program.<i></i>Violet lines are new in that step.' : '');
  look.hidden = size.hidden && op.steps.length < 2;
  const home = p.narrow ? $('wallbox') : $('strip');
  if (look.parentElement !== home) p.narrow ? home.prepend(look) : home.append(look);
}
function drawReader(op, all) {
  const r = $('reader'), step = op.steps.find(s => s.number === state.open);
  r.classList.toggle('statement', !step);
  r.innerHTML = all ? noteInside : step ? sayStep(step) + facts(op, step) +
    '<div class="codebox" tabindex="0" role="region" aria-label="Code of step ' + step.number + '"><div class="sheet"><pre class="text read">' + lines(rowsOf(step, state.removed)) + '</pre></div></div>' + moreStep(op, step)
    : sayStatement(op) + example(op) + pairs(op) + moreStatement(op);
}
function drawNumbers(op, all) {
  const box = $('numbers'), was = box.querySelector('details'), open = was && was.dataset.op === op.id && was.dataset.all === String(all) ? was.open : all;
  const speeds = measured(op) ? SIZES : [];
  box.innerHTML = '<details data-op="' + op.id + '" data-all="' + all + '"' + (open ? ' open' : '') + '><summary>All numbers in a table</summary><div class="scroll"><table class="grid"><thead><tr>' +
    '<th scope="col">Step</th><th scope="col" class="t">Works on</th><th scope="col">Lines</th><th scope="col">Tokens</th><th scope="col">Lines<br>of proof</th><th scope="col" class="t">Status</th>' +
    speeds.map(s => '<th scope="col">MB/s with<br>' + int(s) + ' bytes</th>').join('') + (speeds.length ? '<th scope="col">Times as fast<br>as step 1</th>' : '') + '</tr></thead><tbody>' +
    op.steps.map(s => '<tr' + (s.number === state.open ? ' class="now"' : '') + '><th scope="row"><a href="' + href(op, s.number) + '">' + s.number + '. ' + esc(s.title) + '</a></th><td class="t">' + esc(s.data) + '</td><td>' + s.lines + '</td><td>' + s.tokens + '</td><td>' + s.proof.lines + '</td><td class="t">' + status(s.proof) + '</td>' +
      speeds.map(z => '<td>' + (speedOf(s, z) ?? 'not measured') + '</td>').join('') + (speeds.length ? '<td>' + (s.timesFirst ?? '') + '</td>' : '') + '</tr>').join('') +
    '</tbody></table></div><p class="quiet">Lines and tokens do not count comments and blank lines.' + (speeds.length ? ' The last column is with 1,000,000 bytes.' : ' Nobody has measured the speed of this operation yet.') + '</p></details>';
  $('end').innerHTML = (measured(op) ? '<p>Speed measured on ' + esc(DATA.measured.processor) + ', ' + esc(DATA.measured.date) + '.</p>' : '') +
    (document.body.classList.contains('dock') ? '' : '<p>Keys: left and right arrow for the previous and next sheet, Escape for the whole wall.</p>');
}

/* ---- actions ---- */
addEventListener('hashchange', () => draw(true));
document.addEventListener('change', e => { if (e.target.matches('[data-removed]')) { state.removed = e.target.checked; draw(false); document.querySelector('[data-removed]')?.focus({preventScroll: true}); } });
document.addEventListener('click', e => {
  const ref = e.target.closest('.ref');
  if (ref) { const d = [...document.querySelectorAll('[data-helper]')].find(x => x.dataset.helper === ref.dataset.ref); if (d) { d.open = true; d.querySelector('summary').focus({preventScroll: true}); d.scrollIntoView({block: 'nearest'}); } }
  if (e.target.id === 'skip') { e.preventDefault(); (document.querySelector('.open h2, .reader h2') || document.querySelector('.go'))?.focus(); }
});
document.addEventListener('keydown', e => {
  if (e.altKey || e.ctrlKey || e.metaKey || e.shiftKey || e.target.closest('input[type=radio],.codebox,.scroll')) return;
  const n = state.op.steps.length, at = state.open;
  const to = e.key === 'Escape' ? 'all' : at === 'all' ? null : e.key === 'ArrowRight' ? at + 1 : e.key === 'ArrowLeft' ? at - 1 : null;
  if (to === null || to < 0 || to > n || to === at) return;
  e.preventDefault(); location.hash = href(state.op, to);
});
let lastWidth = 0, lastHeight = 0;
addEventListener('resize', () => {
  if (root.clientWidth === lastWidth && (state.open !== 'all' || innerHeight === lastHeight)) return;
  lastWidth = root.clientWidth; lastHeight = innerHeight;
  root.classList.add('still'); draw(false); requestAnimationFrame(() => requestAnimationFrame(() => root.classList.remove('still')));
});
if ('scrollRestoration' in history) history.scrollRestoration = 'manual';
Promise.all(['400 14px "Iosevka Wall"', '700 14px "Iosevka Wall"', '400 14px Besley'].map(f => document.fonts.load(f))).finally(() => { measureChar(); lastWidth = root.clientWidth; lastHeight = innerHeight; draw(false); });
})();
