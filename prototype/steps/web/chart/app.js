'use strict';

const {operations, measured} = window.STEPS;
const $ = id => document.getElementById(id);
const esc = value => String(value).replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;').replaceAll('"', '&quot;');
const num = n => n.toLocaleString('en-US', { maximumFractionDigits: 3 });
const iconPaths = {
  book: 'M10 5Q6 2 2 4V16Q6 14 10 17Q14 14 18 16V4Q14 2 10 5V17',
  back: 'M12 5 7 10l5 5', next: 'm8 5 5 5-5 5',
  table: 'M2 3H18V17H2ZM2 8H18M2 12.5H18M8 8V17',
  chart: 'M2 3V17H18M5 13 9 8 12 9 18 3',
  expand: 'M3 8V3H8M12 3H17V8M17 12V17H12M8 17H3V12',
  shrink: 'M3 8H8V3M12 3V8H17M3 12H8V17M12 17V12H17',
  info: 'M18 10A8 8 0 1 1 2 10A8 8 0 1 1 18 10M10 10V14M10 6V6.2',
  check: 'M18 10A8 8 0 1 1 2 10A8 8 0 1 1 18 10M6.5 10l2.3 2.4 4.8-5',
  cross: 'M5 5 15 15M5 15 15 5',
};
const icon = name => '<svg class="icon" viewBox="0 0 20 20" aria-hidden="true"><path d="' + iconPaths[name] + '"/></svg>';
let op, steps, current, sizes, size = '1000000', table = false, wide = false, tab = 'program';
const route = n => '#' + op.id + '/' + n;
const speed = step => step?.speed[size]?.megabytesPerSecond;
const sizeName = n => n >= 1e6 ? num(n / 1e6) + ' MB' : num(+n) + ' B';
const sign = n => (n > 0 ? '+' : '') + num(n);
const stepLink = s => 'href="' + route(s.number) + '" data-step="' + s.number + '"' + (s === current ? ' aria-current="step"' : '');
const stepName = s => 'Step ' + s.number + ': ' + esc(s.title);
const pairs = rows => rows.map(([name, value]) => '<div><dt>' + name + '</dt><dd>' + value + '</dd></div>').join('');
const status = p => p.status === 'proven'
  ? '<span class="verified" title="A machine checked the proof.">' + icon('check') + 'Proven</span>'
  : '<span>' + icon('info') + esc(p.status) + '</span>';

// The Lean source stays selectable. Line numbers and diff marks come from CSS.
function syntax(code) {
  const tokens = /\/-[\s\S]*?-\/|--[^\n]*|"(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)'|\b(?:def|theorem|let|by|do|simp|simpa|termination_by|decreasing_by|if|then|else|match|with|fun|using|show|decide|true|false|some|none|omega|only)\b|\b\d+\b|[∀∃↔→←]/g;
  let result = '', end = 0;
  for (const part of code.matchAll(tokens)) {
    const text = part[0], kind = /^[\/-]/.test(text) ? 'comment' : /^["'0-9]/.test(text) ? 'literal' : 'keyword';
    result += esc(code.slice(end, part.index)) + esc(text).split('\n').map(line => '<span class="' + kind + '">' + line + '</span>').join('\n');
    end = part.index + text.length;
  }
  return result + esc(code.slice(end));
}
const fragment = code => '<pre class="fragment"><code>' + syntax(code) + '</code></pre>';
function source(s, diff) {
  const rows = diff ? s.change : s.code.split('\n').map(text => ({text, kind:'same'}));
  const lines = syntax(rows.map(r => r.text).join('\n')).split('\n');
  let n = 0;
  return '<pre class="source" tabindex="0" aria-label="' + (diff ? 'Lean changes' : 'Lean program') + '"><code>' + rows.map((r, i) => {
    const mark = diff ? {added: '+', removed: '−', same: ''}[r.kind] : ++n;
    return '<span class="line ' + r.kind + '" data-mark="' + mark + '">' + lines[i] + '</span>';
  }).join('\n') + '</code></pre>';
}
function theorem(p) {
  return '<div class="proof">' + status(p) + (p.status === 'proven' ? ' A machine checked this proof.' : '') +
    (p.plain ? '<p>' + esc(p.plain) + '</p>' : '') + '<code class="name">' + esc(p.theorem) + '</code>' + fragment(p.statement) + '</div>';
}
function disclosure(label, html) {
  return '<details><summary>' + label + icon('next') + '</summary>' + html + '</details>';
}

// Align the 8-bit and 6-bit spans over the same digits, with no inserted padding.
function example() {
  const {input, result, bytes} = op.example;
  const caption = '<figcaption>Example: <code>' + esc(input) + '</code> gives <code>' + esc(result) + '</code></figcaption>';
  if (!bytes?.length || bytes.length % 3 || bytes.length > 6) return '<figure>' + caption + '</figure>';
  const row = text => '<div class="groups">' + Array.from(text).map(c => '<span>' + esc(c) + '</span>').join('') + '</div>';
  const bits = bytes.flatMap(v => [...v.toString(2).padStart(8, '0')]);
  return '<figure>' + caption + row(input) + '<div class="digits">' + bits.map(bit => '<span>' + bit + '</span>').join('') + '</div>' + row(result) + '</figure>';
}
function byteStatement() {
  const bytes = op.statement.bytes;
  return bytes ? '<p>' + esc(bytes.says) + '</p>' + fragment(bytes.lean) : '';
}
function statementPage() {
  const s = op.statement;
  const proven = steps.every(step => step.proof.status === 'proven')
    ? '<span class="verified" title="A machine checked every proof.">' + icon('check') + steps.length + (steps.length === 1 ? ' proven program' : ' proven programs') + '</span>' : '';
  return '<article><h2>' + esc(op.title) + '</h2><p class="standard">' + esc(op.standard) + proven + '</p><p>' + esc(s.says) + '</p>' + example() +
    '<h3>The statement in Lean</h3>' + s.clauses.map(c => '<div class="clause">' + esc(c.plain) + fragment(c.lean) + '</div>').join('') +
    disclosure('Full statement', fragment(s.lean) + fragment(s.correctLean) + byteStatement()) +
    disclosure('Helper definitions (' + s.helpers.length + ')', s.helpers.map(h => fragment(h.lean)).join('')) +
    disclosure('Why the result is unique', theorem(s.only)) +
    (s.library ? disclosure('Agreement with ' + esc(s.library.id), theorem(s.library)) : '') +
    '<a class="start" href="' + route(1) + '">Open step 1' + icon('next') + '</a></article>';
}
function stats() {
  const s = current, rate = speed(s);
  $('stats').innerHTML = pairs([
    ['Lines of Lean', s.lines], ['Speed', rate ? num(rate) + ' MB/s' : 'Not measured'], ['Data', esc(s.data)]
  ]);
}
function pane() {
  const s = current;
  const tabs = [['program', 'Program'], ...(s.change ? [['diff', 'Changes from step ' + (s.number - 1)]] : []), ['proof', 'Proof']];
  $('tabs').innerHTML = tabs.map(([id, title]) => '<button data-tab="' + id + '" aria-pressed="' + (tab === id) + '">' + title + '</button>').join('');
  if (tab !== 'proof' || document.body.classList.contains('source-wide')) {
    const open = document.body.classList.contains('source-wide');
    const action = open ? 'Restore chart width' : 'Widen program';
    $('tabs').innerHTML += '<button id="stretch" aria-label="' + action + '" title="' + action + '">' + icon(open ? 'shrink' : 'expand') + '</button>';
  }
  const bytes = op.statement.bytes;
  const context = bytes && s.proof.statement.includes(bytes.correct) ? byteStatement() : '';
  $('contents').innerHTML = tab === 'proof' ? theorem(s.proof) + '<p>' + num(s.proof.lines) + ' lines of proof.</p>' +
    (context ? '<div class="proof">' + context + '</div>' : '') :
    (tab === 'diff' ? '<div class="key"><span>+ Added</span><span>− Removed</span></div>' : '') + source(s, tab === 'diff');
}
function reader() {
  const n = current?.number || 0;
  const prev = n > 1 ? 'Step ' + (n - 1) : 'Statement';
  $('nav').innerHTML = '<a class="book" href="' + route(0) + '"' + (!current ? ' aria-current="page"' : '') + '>' + icon('book') + 'Statement</a>' +
    (current ? '<a class="arrow" data-nav="back" href="' + route(n - 1) + '" aria-label="Previous: ' + prev + '">' + icon('back') + '</a><span>Step ' + n + ' of ' + steps.length + '</span>' : '') +
    (n < steps.length ? '<a class="' + (current ? 'arrow' : 'next') + '" data-nav="next" href="' + route(n + 1) + '" aria-label="Next: step ' + (n+1) + '">' + (current ? '' : 'Open step 1') + icon('next') + '</a>'
    : '<span class="disabled arrow">' + icon('next') + '</span>');
  const page = $('page');
  if (current) {
    const s = current;
    page.innerHTML = '<article><div class="title"><h2>' + esc(s.title) + '</h2><button id="proven" aria-label="Show the proof: ' + esc(s.proof.status) + '">' + status(s.proof) + '</button></div>' +
      '<dl id="stats"></dl><p>' + esc(s.idea) + '</p><p><b>Why:</b> ' + esc(s.why) + '</p><p><b>What to learn:</b> ' + esc(s.learn) + '</p></article>' +
      '<div id="tabs" role="group" aria-label="Step details"></div><div id="contents"></div>';
    stats();
    pane();
  } else page.innerHTML = statementPage();
  page.scrollTop = 0;
}

function toolbar() {
  $('statement').textContent = op.statement.short;
  $('chosen').textContent = op.id;
  $('operations').value = op.id;
  $('view').hidden = $('expand').hidden = $('toolbar').hidden = sizes.length === 0;
  $('view').innerHTML = table ? icon('chart') + 'Chart' : icon('table') + 'Table';
  $('expand').innerHTML = wide ? icon('shrink') + 'Close' : icon('expand') + 'Expand';
  $('inputs').innerHTML = '<span>Input size</span>' + sizes.map(n => '<button data-size="' + n + '" aria-pressed="' + (n === size) + '" title="' + num(+n) + ' bytes">' + sizeName(n) + '</button>').join('');
  $('scale').hidden = table;
}
function comparison() {
  const all = steps.filter(speed);
  const missing = steps.filter(s => !speed(s));
  $('unmeasured').innerHTML = all.length && missing.length && !table ? 'No measurement: ' + missing.map(s => '<a ' + stepLink(s) + '>Step ' + s.number + '</a>').join(' ') : '';
  if (!all.length) { $('comparison').innerHTML = ''; return; }
  const first = all[0], last = all.at(-1);
  // When a run goes backwards, surface that pair instead of hiding it in a net gain.
  const drop = all.find((s,i) => i && speed(s) < speed(all[i-1]));
  const b = speed(current) && current !== first ? current : drop || last;
  const a = b === current || drop ? all[all.indexOf(b)-1] : first;
  let note = '';
  if (a && b && b !== a) {
    const ratio = speed(b) / speed(a);
    const factor = ratio < 1 ? num(+(100 - ratio * 100).toFixed(1)) + '% slower' : num(+ratio.toFixed(ratio > 10 ? 1 : 2)) + '× the speed';
    note = '<span>Step ' + a.number + ' to ' + b.number + '</span><b>' + factor + '</b><b>' + sign(b.lines - a.lines) + ' lines</b>';
  }
  $('comparison').innerHTML = note + '<button id="info" aria-label="About these measurements">' + icon('info') + '<span>Measurements</span></button>';
}
function showNotes() {
  $('method').innerHTML = '<h2>Measurements</h2><p>Input: ' + num(+size) + ' bytes.</p><p>' + esc(measured.processor) + '<br>' + esc(measured.date) + '</p>' +
    '<p>Equal distances up the log scale show equal speed ratios. The horizontal scale counts lines of Lean, not blank lines or comments.</p>' +
    '<p>Memory includes the whole process. A proof checks the result, not the speed or memory use.</p>';
  $('notes').showModal();
}
function asTable() {
  const headings = ['Step', 'Lines', 'MB/s', 'ms', 'MiB'];
  return '<table><thead><tr>' + headings.map(h => '<th scope="col">' + h + '</th>').join('') + '</tr></thead><tbody>' + steps.map(s => {
    const m = s.speed[size];
    return '<tr' + (current === s ? ' class="chosen"' : '') + '><th scope="row"><a ' + stepLink(s) + '>' + s.number + '. ' + esc(s.title) + '</a></th><td>' + s.lines + '</td>' +
     (m ? [speed(s), m.milliseconds, m.memoryMiB].map(v => '<td>' + num(v) + '</td>').join('') : '<td colspan="3">Not measured</td>') + '</tr>';
  }).join('') + '</tbody></table>';
}

// Direct labels are part of the navigation. Try placements on each side of
// the point, keeping the letters off the polyline and neighboring labels.
const pen = document.createElement('canvas').getContext('2d');
function positions(points, bounds, radius, fontSize, narrow) {
  pen.font = '600 ' + fontSize + 'px Plot, Arial, sans-serif';
  const width = text => Math.ceil(pen.measureText(text).width);
  const samples = [];
  for (let i = 1; i < points.length; ++i) {
    const a = points[i-1], b = points[i];
    if (a.s.number + 1 !== b.s.number) continue;
    const n = Math.ceil(Math.hypot(b.x - a.x, b.y - a.y) / 4);
    for (let j = 1; j < n; ++j) samples.push({ x:a.x + (b.x-a.x)*j/n, y:a.y + (b.y-a.y)*j/n });
  }
  const apart = (a, b) => Math.hypot(Math.max(a.left - b.right, b.left - a.right, 0), Math.max(a.top - b.bottom, b.top - a.bottom, 0));
  const gap = (box, p) => apart(box, {left:p.x, right:p.x, top:p.y, bottom:p.y});
  const candidates = points.map(({s,x,y}) => {
    const words = s.title.split(' '), titles = [[s.title]];
    if (words.length > 1) {
      const splits = words.slice(1).map((_,i) => [words.slice(0,i+1).join(' '),words.slice(i+1).join(' ')]);
      titles.push(splits.sort((a,b) => Math.max(...a.map(width))-Math.max(...b.map(width)))[0]);
    }
    const result = [];
    for (const lines of titles) {
      const w = Math.max(...lines.map(width), narrow ? 0 : width(num(speed(s)) + ' MB/s'));
      const h = (lines.length + !narrow) * (fontSize + 3);
      const pad = radius + (narrow ? 8 : 11);
      for (const [dx,dy] of [[1,0],[-1,0],[0,-1],[0,1],[1,1],[-1,1],[-1,-1],[1,-1]]) {
        for (const shift of [0, -.1, .1, -.18, .18, -.22, .22, -.32, .32, -.6, .6]) {
          const left = x + dx * (pad + w/2) - w/2 + (!dx ? shift*w : 0);
          const top = y + dy * (pad + h/2) - h/2 + (!dy ? shift*h : 0);
          const box = {left, top, right:left+w, bottom:top+h};
          if ((dx && dy && shift) || left < bounds.left || left+w > bounds.right || top < bounds.top || top+h > bounds.bottom) continue;
          const pointCost = points.some(p => gap(box,p) < radius+4) ? 500 : 0;
          const lineCost = samples.some(p => gap(box,p) < (narrow ? 3 : 7)) ? 250 : 0;
          const center = left + w/2;
          const distance = p => Math.hypot(center - p.x, top + h/2 - p.y);
          const nearer = points.some(p => p.s !== s && distance(p) < distance({x,y}));
          const cost = (nearer ? 190 : 0) + pointCost + lineCost + (lines.length-1)*8 + (dy ? 2 : 0) + (dx && dy ? 7 : 0) + Math.abs(shift)*12;
          result.push({...box,cost,lines,anchor:dx>0?'start':dx<0?'end':'middle',x:left+w*(1-dx)/2});
        }
      }
    }
    return result.sort((a,b) => a.cost - b.cost);
  });
  // Branch first on the points with the least room.
  const order = points.map((_,i) => i).sort((a,b) => candidates[a].filter(c=>c.cost<100).length - candidates[b].filter(c=>c.cost<100).length);
  const chosen = [];
  for (const i of order) {
    let best = Infinity, pick;
    for (const c of candidates[i]) {
      const score = c.cost + chosen.reduce((sum,b) => sum + Math.max(0,(narrow ? 5 : 7)-apart(c,b))*100,0);
      if (score < best) { best = score; pick = c; }
      if (best === c.cost) break;
    }
    if (pick) chosen[i] = pick;
  }
  return chosen;
}
function plot() {
  const stage = $('stage'), w = stage.clientWidth, h = stage.clientHeight;
  if (table || !sizes.length || w < 200 || h < 160) return;
  const small = w < 480, tight = w < 630;
  const font = small ? 11 : tight ? 12 : 14;
  const left = small ? 38 : 54, right = w - (small ? 6 : 15), top = small ? 4 : 10, bottom = h - (small ? 42 : 60);
  // Hold both scales still between input sizes; missing measurements stay off-axis.
  const lines = steps.map(s => s.lines), minX = Math.max(0,Math.min(...lines)-3), maxX = Math.max(...lines)+3;
  const rates = steps.flatMap(s => Object.values(s.speed).map(m => m.megabytesPerSecond));
  const minRate = Math.log10(Math.min(...rates));
  const firstTick = Math.floor(minRate), minLog = Math.min(firstTick, minRate - .35);
  const maxLog = Math.log10(Math.max(...rates)) + .41;
  const X = v => left+(v-minX)*(right-left)/(maxX-minX);
  const Y = v => bottom-(Math.log10(v)-minLog)*(bottom-top)/(maxLog-minLog);
  const points = steps.filter(speed).map(s => ({x:X(s.lines),y:Y(speed(s)),s}));
  const selected = points.find(p => p.s === current);
  const separation = Math.min(...points.slice(1).map((p,i) => Math.hypot(p.x-points[i].x,p.y-points[i].y)));
  const radius = Math.max(6, Math.min(small ? 9 : tight ? 11 : 14, separation/2 - 2));
  const labels = positions(points, {left:left+3,right:w-2,top:0,bottom:bottom-3},radius,font,small);
  const line = (x,y,X,Y,kind) => '<path class="' + kind + '" d="M' + x + ' ' + y + 'L' + X + ' ' + Y + '"/>';
  const text = (x,y,str,anchor='middle',cls='tick') => '<text x="' + x + '" y="' + y + '" class="' + cls + '" text-anchor="' + anchor + '">' + esc(str) + '</text>';
  const dot = (x,y,r,cls) => '<circle class="' + cls + '" cx="' + x + '" cy="' + y + '" r="' + r + '"/>';
  let grid = '', path = '', guides = '', marks = '';
  for (let pow = firstTick; pow < maxLog; ++pow) {
    for (const multiple of [1, 2, 3, 4, 5, 6, 7, 8, 9]) {
      const rate = multiple * 10**pow, y = Y(rate);
      if (y < top) continue;
      grid += line(left,y,right,y,multiple === 1 ? 'major' : 'minor');
      if (multiple === 1 && (!selected || Math.abs(selected.y-y) > 20)) grid += text(left-9,y+4,num(rate),'end');
    }
  }
  for (let v = minX; v <= maxX; ++v) {
    const x = X(v), major = v % 5 === 0;
    if (major || !small) grid += line(x,top,x,bottom,major ? 'major' : 'minor');
    if (major && (!selected || Math.abs(selected.x-x) > 27)) grid += text(x,bottom+19,v);
  }
  grid += line(left,top,left,bottom,'axis-line') + line(left,bottom,right,bottom,'axis-line');
  grid += text((left+right)/2,h-4,'Program size in lines of Lean','middle','xlabel');
  if (selected) {
    const {x,y,s} = selected;
    guides = line(left,y,x,y,'measured') + line(x,y,x,bottom,'measured') + text(left-7,y+4,num(+speed(s).toPrecision(small?3:5)),'end','readout') + text(x,bottom+19,s.lines,'middle','readout');
  }
  points.forEach(({x,y,s},i) => {
    const prev = points[i-1], label = labels[i];
    if (prev && prev.s.number + 1 === s.number) path += line(prev.x,prev.y,x,y,'trace');
    marks += '<a ' + stepLink(s) + ' aria-label="' + stepName(s) + ', ' + s.lines + ' lines, ' + num(speed(s)) + ' MB/s">';
    if (label) {
      marks += line(x, y, (label.left+label.right)/2, (label.top+label.bottom)/2, 'bridge');
      marks += '<g style="font-size:' + font + 'px"><rect class="field" x="' + (label.left-2) + '" y="' + (label.top-2) + '" width="' + (label.right-label.left+4) + '" height="' + (label.bottom-label.top+4) + '"/>';
      label.lines.forEach((str,j) => { marks += text(label.x,label.top+font+j*(font+3),str,label.anchor,'label'); });
      if (!small) marks += text(label.x,label.bottom-2,num(speed(s)) + ' MB/s',label.anchor,'value');
      marks += '</g>';
    }
    marks += dot(x,y,Math.min(radius+7,separation/2),'hit') + dot(x,y,radius+(separation < 22 ? 1.5 : 4),'ring') + dot(x,y,radius,'spot') + text(x,y+font*.36,s.number,'middle','number') + '</a>';
  });
  stage.innerHTML = '<svg class="plot' + (separation < 22 ? ' close' : '') + '" role="group" aria-label="Program size and speed. Choose a step." viewBox="0 0 ' + w + ' ' + h + '">' + grid + guides + path + marks + '</svg>';
}
function chart() {
  toolbar();
  comparison();
  $('stage').className = !sizes.length ? 'empty' : table ? 'table' : 'graph';
  if (!sizes.length) {
    $('stage').innerHTML = '<p>' + esc(op.note) + '</p>' + steps.map(s => '<a ' + stepLink(s) + '>' + stepName(s) + icon('next') + '</a><p>' + s.lines + ' lines of Lean. Speed not measured.</p>').join('') +
      '<div class="formal">' + fragment(op.statement.lean) + fragment(op.statement.correctLean) + '</div>';
  } else if (table) $('stage').innerHTML = asTable();
  else plot();
}

const phone = matchMedia('(max-width: 840px)');
function showWide(on) {
  wide = on;
  document.body.classList.toggle('wide', wide);
}
function navigate() {
  const [id, no] = location.hash.slice(1).split('/');
  const nextOp = operations.find(o => o.id === id) || operations[0];
  const focus = document.activeElement?.dataset || {};
  const changed = op !== nextOp;
  op = nextOp;
  steps = op.steps;
  current = steps.find(s => s.number === Number(no));
  sizes = [...new Set(steps.flatMap(s => Object.keys(s.speed)))].sort((a,b) => a-b);
  if (sizes.length && !sizes.includes(size)) size = sizes[0];
  if (changed) table = false;
  if (changed || !current) document.body.classList.remove('source-wide');
  showWide(false);
  if (changed || !current || tab === 'diff' && !current?.change) tab = 'program';
  document.title = op.id + ' | ' + (current ? current.title : 'Statement') + ' | fvdep';
  chart();
  reader();
  if (phone.matches) {
    const top = $('nav').parentElement.offsetTop;
    window.scrollTo(0, !changed && window.scrollY >= top - 12 ? top : 0);
  }
  if (focus.nav) (document.querySelector('[data-nav="' + focus.nav + '"]') || $('page')).focus({preventScroll:true});
  if (focus.step) document.querySelector('[data-step="' + focus.step + '"]')?.focus({preventScroll:true});
}
$('operations').innerHTML = operations.map(o => '<option value="' + esc(o.id) + '">' + esc(o.id) + '</option>').join('');
$('home').href = '#' + operations[0].id + '/0';
$('operations').onchange = e => { location.hash = '#' + e.target.value + '/0'; };
$('close').innerHTML = icon('cross');
$('view').onclick = () => { table = !table; chart(); };
$('expand').onclick = () => { showWide(!wide); chart(); };
$('skip').onclick = () => { if (wide) { showWide(false); chart(); } $('page').focus(); };
$('comparison').onclick = e => { if (e.target.closest('#info')) showNotes(); };
$('inputs').onclick = e => {
  const key = e.target.closest('button')?.dataset.size;
  if (!key) return;
  size = key;
  chart();
  if (current) stats();
  document.querySelector('[data-size="' + key + '"]').focus({preventScroll:true});
};
$('page').onclick = e => {
  const button = e.target.closest('button');
  if (!button) return;
  if (button.id === 'stretch') {
    document.body.classList.toggle('source-wide');
    pane();
    $('stretch').focus({preventScroll:true});
    return;
  }
  const proof = button.id === 'proven';
  tab = proof ? 'proof' : button.dataset.tab;
  pane();
  const active = $('tabs').querySelector('[aria-pressed="true"]');
  active.focus({preventScroll:!proof});
  if (proof) active.scrollIntoView({block:'center'});
};
document.addEventListener('click', e => {
  const a = e.target.closest('a');
  if (a?.getAttribute('href') === location.hash) navigate();
});
document.addEventListener('keydown', e => {
  if (e.key === 'Escape' && wide) { showWide(false); chart(); $('expand').focus(); }
  if ($('notes').open || e.target.closest('select,pre') || e.altKey || e.metaKey || e.ctrlKey || e.shiftKey) return;
  if (['ArrowLeft','ArrowRight'].includes(e.key)) {
    const n = (current?.number || 0) + (e.key === 'ArrowLeft' ? -1 : 1);
    if (n >= 0 && n <= steps.length) { e.preventDefault(); location.hash = route(n); }
  }
});
window.addEventListener('hashchange', navigate);
new ResizeObserver(plot).observe($('stage'));
phone.addEventListener('change', () => { showWide(false); chart(); });
navigate();
document.fonts.ready.then(plot);
