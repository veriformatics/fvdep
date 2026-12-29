(() => {
'use strict';
const {operations, measured} = window.STEPS;
const workbench = document.getElementById('workbench');
const dialog = document.getElementById('detail');
const compact = matchMedia('(max-width: 819px)');
const esc = text => String(text).replaceAll('&', '&amp;').replaceAll('<', '&lt;').replaceAll('>', '&gt;').replaceAll('"', '&quot;');
const fmt = n => n.toLocaleString('en-US', {maximumFractionDigits: 4});
const label = n => n === 0 ? 'Statement' : 'Step ' + n;
const paths = {
  left: 'm14 6-6 6 6 6', right:'m10 6 6 6-6 6', down:'m6 9 6 6 6-6',
  up:'m6 15 6-6 6 6', close:'m6 6 12 12M6 18 18 6',
  paired:'M3 4h7v16H3zM14 4h7v16h-7z',
  graph:'M3 20h18M5 16V8m5 8V4m5 12v-5m5 5V6',
  statement:'M5 3h14v18H5zM8 8h8M8 12h8M8 16h5',
  code:'m8 6-6 6 6 6m8-12 6 6-6 6m-3-15-2 18',
  english:'M3 5h18M3 12h18M3 19h12',
  proof:'M12 2 3.5 5.5v5c0 5.6 4.1 9.2 8.5 11.5 4.4-2.3 8.5-5.9 8.5-11.5v-5L12 2ZM8 11.6l2.5 2.6 5.5-5.6',
  question:'M12 21a9 9 0 1 0 0-18 9 9 0 0 0 0 18Zm-3-12a3 3 0 1 1 5 2c-1.6 1-2 1.2-2 2.6M12 17h.1',
  swap:'M3 8h17l-4-4M21 16H4l4 4',
  table:'M3 4h18v16H3zM3 9h18M3 14h18M10 9v11',
  wrap:'M3 6h18M3 11h14a3.5 3.5 0 0 1 0 7h-5m3-3-3 3 3 3M3 17h4',
  arrow:'M3 12h18m-6-6 6 6-6 6',
  pin:'m16 3 5 5M6 12l6 6M5 13l4-4 3 1 5-5 2 2-5 5 1 3-4 4M3 21l6-6',
  nextChange:'M6 7h12M6 12l6 6 6-6', prevChange:'M6 17h12M6 12l6-6 6 6'
};
function icon(name, size = 18) {
  return '<svg aria-hidden="true" width="' + size + '" height="' + size + '" viewBox="0 0 24 24" stroke="currentColor" stroke-width="1.85" fill="none" stroke-linecap="round" stroke-linejoin="round"><path d="' + paths[name] + '"/></svg>';
}
const logo = '<svg aria-hidden="true" width="35" height="32" viewBox="0 0 35 32"><path d="M1 2h7c12 0 7 19 19 19h7v8h-7C11 29 15 10 8 10H1Z" fill="#ffae75"/><path d="M1 21h7C18 21 15 2 27 2h7v8h-7C20 10 23 29 8 29H1Z" fill="#8abaff"/><path d="M1 2h7c7 0 10 6 12 12l-5 6C12 14 12 10 8 10H1Z" fill="#ffae75"/></svg>';
const status = p => '<span class="status ' + (p.status === 'proven' ? 'good' : '') + '">' + icon(p.status === 'proven' ? 'proof' : 'question') + esc(p.status[0].toUpperCase() + p.status.slice(1)) + '</span>';
const action = (key, body, extra = '') => '<button type="button" data-action="' + key + '" ' + extra + '>' + body + '</button>';
function codeLines(src) {
  const lines = [''];
  // Keep multi-line doc comments intact across both panes and the unified diff.
  const tokens = /\/-[\s\S]*?-\/|--[^\n]*|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])'|[\p{L}_][\p{L}\d_!?']*|\d+|\n|./gu;
  for (const [str] of src.matchAll(tokens)) {
    const cls = str.startsWith('/-') || str.startsWith('--') ? 'comment' :
      /^(?:def|theorem|match|with|by|do|let|if|then|else|fun|termination_by|decreasing_by|show|using|only|∀|∃)$/.test(str) ? 'keyword' :
      /^(?:false|true|none|some)$|^["'\d]/.test(str) ? 'literal' : /^[A-Z]/.test(str) ? 'type' : '';
    str.split('\n').forEach((part,i) => {
      if (i) lines.push('');
      if (part) lines[lines.length-1] += cls ? '<span class="' + cls + '">' + esc(part) + '</span>' : esc(part);
    });
  }
  return lines;
}
const lean = (src, cls = '') => '<pre class="lean ' + cls + '" tabindex="0"><code>' + codeLines(src).join('\n') + '</code></pre>';
let op, current, left, right, pinned, overview, size, sizes, table, mobileTab, diff, wrap = true, activeChange = -1;
const step = n => op.steps[n-1];
const speed = s => s?.speed?.[size]?.megabytesPerSecond;
const sizeName = key => Number(key) >= 1e6 ? fmt(Number(key)/1e6) + ' MB' : fmt(Number(key)) + ' bytes';
function parse() {
  const [locationPart, query] = location.hash.slice(1).split('?');
  const [id, num] = locationPart.split('/');
  const params = new URLSearchParams(query);
  op = operations.find(item => item.id === id) || operations[0];
  const valid = n => Number.isInteger(n) && n >= 0 && n <= op.steps.length;
  current = valid(Number(num)) ? Number(num) : 0;
  const against = Number(params.get('left'));
  pinned = params.has('left') && valid(against) && against !== current;
  left = pinned ? against : Math.max(0, current-1);
  right = current;
  overview = params.get('view') === 'growth';
  table = params.get('table') === '1';
  sizes = [...new Set(op.steps.flatMap(s => Object.keys(s.speed)))].sort((a,b) => a-b);
  size = sizes.includes(params.get('bytes')) ? params.get('bytes') : sizes.includes('1000000') ? '1000000' : sizes[0];
  mobileTab = left && right ? 'both' : right ? 'right' : 'left';
  activeChange = -1;
}
function link(n, opts = {}) {
  const search = new URLSearchParams();
  const a = opts.left;
  if (a != null && a !== n) search.set('left', a);
  if (opts.growth) search.set('view','growth');
  if (opts.table) search.set('table','1');
  const b = opts.size ?? size;
  if (b && b !== '1000000') search.set('bytes', b);
  return '#' + op.id + '/' + n + (search.size ? '?' + search : '');
}
const choice = (value, text, chosen, dis = false) => '<option value="' + esc(value) + '"' + (chosen ? ' selected' : '') + (dis ? ' disabled' : '') + '>' + esc(text) + '</option>';
function header() {
  const changing = !!(left || right);
  const pair = link(current,{left:pinned?left:null});
  const growth = link(current,{left:pinned?left:null, growth:true});
  const opChoices = operations.map(item => choice(item.id,item.id,item === op)).join('');
  const targets = [0,...op.steps.map(s => s.number)].map(n => {
    const desc = n ? label(n) + ': ' + step(n).title : 'Statement';
    const active = !overview && (n === current || (!n && !changing));
    const secondary = !overview && n === left && changing;
    return '<a class="node ' + (!n ? 'statement' : '') + (secondary ? ' secondary' : '') + '" data-key="node-' + n + '" aria-label="' + esc(desc) + '" title="' + esc(desc) + '" href="' + link(n, {left:n && pinned ? left : null}) + '"' + (active ? ' aria-current="step"' : '') + '>' + (n || icon('statement',16) + 'Statement') + '</a>';
  }).join('');
  function nav(n, text, body, key) {
    return n >= 0 && n <= op.steps.length ? '<a href="' + link(n,{left:n && pinned?left:null}) + '" data-key="' + key + '" aria-label="' + text + '" title="' + text + '">' + body + '</a>' : '<button title="' + text + '" aria-label="' + text + '" disabled>' + body + '</button>';
  }
  return '<header><div class="shell brandrow"><div class="brand">' + logo + 'fvdep</div><span class="divider">/</span>' +
    '<label class="op picker"><span>' + esc(op.id) + '</span>' + icon('down',16) + '<select data-key="op" aria-label="Choose operation">' + opChoices + '</select></label>' +
    '<nav class="views" aria-label="View"><a href="' + pair + '" data-key="compare"' + (!overview ? ' aria-current="page"' : '') + '>' + icon('paired') + '<span>Compare</span></a><a href="' + growth + '" data-key="growth"' + (overview ? ' aria-current="page"' : '') + '>' + icon('graph') + '<span>Size and speed</span></a></nav></div></header>' +
    '<div class="browser"><div class="shell browsebar"><nav class="steps" style="--count:' + op.steps.length + '" aria-label="Choose a step">' + targets + '</nav>' +
      '<nav class="paging" aria-label="Adjacent steps">' + nav(current-1,'Previous step',icon('left') + '<span>Previous</span>', 'prev') + nav(current+1,'Next step','<span>' + (!changing && !overview ? 'Step 1' : 'Next') + '</span>' + icon('right'),'next') + '</nav></div></div>';
}
function sizesControl() {
  if (!sizes.length) return '<span class="muted">No speed measurements</span>';
  return '<div class="input"><span>Input</span><div class="segments" role="group" aria-label="Input size">' + sizes.map(key => action('size:' + key,sizeName(key),'aria-pressed="' + (size === key) + '" title="' + fmt(Number(key)) + ' bytes"')).join('') + '</div></div>';
}
function example() {
  return '<div class="example"><div><span>Input</span><code>' + esc(op.example.input) + '</code></div><svg aria-hidden="true" width="60" height="26" viewBox="0 0 60 26"><path d="M0 5C21 5 20 13 39 13H57M0 21C21 21 20 13 39 13H57M0 13H57M51 7l6 6-6 6" stroke="currentColor" stroke-width="1.6" fill="none"/></svg><div><span>Result</span><code>' + esc(op.example.result) + '</code></div></div>';
}
function pairedRows() {
  const st = op.statement;
  const pairs = [...st.clauses];
  if (st.lean !== st.correctLean) pairs.push({plain: st.says, lean: st.correctLean.replace(/^\/-[\s\S]*?-\/\s*/,''), full:true});
  return pairs.map(({plain, lean: text, full}, i) =>
    '<div class="pair' + (full ? ' definition' : '') + '">' +
    action('trace:'+i,esc(plain),'class="words" aria-pressed="' + (i === 0) + '"') +
    '<div class="bridge" aria-hidden="true"><svg preserveAspectRatio="none" viewBox="0 0 100 60"><path d="M0 2C45 2 55 14 100 14V46C55 46 45 58 0 58Z"/><path d="M0 30H100"/></svg></div>' +
    '<div class="phrase" data-trace="' + i + '">' + lean(text) + '</div></div>').join('');
}
function opening() {
  const st = op.statement;
  return '<section class="hero"><div><h1>' + esc(st.short) + '</h1><div class="caption"><span>' + esc(op.title) + '</span><span class="sep"></span><span>' + esc(op.standard) + '</span></div></div>' + example() + '</section>' +
    (op.note ? '<p class="note">' + esc(op.note) + '</p>' : '') +
    '<section class="translation" aria-label="The statement in words and in Lean"><div class="pairhead"><h2>' + icon('english',19) + 'In words</h2><div><h2>' + icon('code',20) + 'In Lean</h2>' + action('full','Full statement','class="tool"') + action('helpers','Helpers (' + st.helpers.length + ')','class="tool"') + '</div></div>' + pairedRows() + '</section>' +
    '<section class="evidence">' + action('unique',status(st.only) + icon('right',16),'class="badge" aria-label="' + esc(st.only.status) + ': Show proof of uniqueness"') + '<p>' + esc(st.only.plain) + '</p><a class="primary" href="' + link(1) + '">Compare with step 1' + icon('right',18) + '</a></section>';
}

// Adjacent revisions use the supplied diff. For other pairs, keep a longest
// common subsequence of whole lines, so links always point at identical text.
function editScript(a,b) {
  if (a + 1 === b && step(b).change) return step(b).change;
  const x = step(a).code.split('\n'), y = step(b).code.split('\n');
  const score = Array.from({length:x.length+1}, () => new Uint32Array(y.length+1));
  for (let i=x.length-1; i>=0; i--) {
    for (let j=y.length-1; j>=0; j--) {
      score[i][j] = x[i] === y[j] ? 1 + score[i+1][j+1] : Math.max(score[i+1][j], score[i][j+1]);
    }
  }
  const script = [];
  let i=0, j=0;
  while (i < x.length || j < y.length) {
    if (x[i] === y[j]) { script.push({kind:'same',text:x[i++]}); j++; }
    else if (j === y.length || (i < x.length && score[i+1][j] >= score[i][j+1])) script.push({kind:'removed',text:x[i++]});
    else script.push({kind:'added',text:y[j++]});
  }
  return script;
}
function hunks() {
  const chunks = [];
  if (left && right) {
    let a = 0, b = 0;
    for (const {kind} of editScript(left,right)) {
      const same = kind === 'same';
      if (chunks.at(-1)?.same !== same) chunks.push({same,rows:[]});
      chunks.at(-1).rows.push({a:kind === 'added'?0:++a, b:kind === 'removed'?0:++b, kind});
    }
  }
  return chunks;
}
function stepPicker(n, opposite, side) {
  const choices = [0,...op.steps.map(s => s.number)].map(k => choice(k, label(k) + (k ? ': ' + step(k).title : ''), n === k, opposite === k));
  return '<label class="picker step-select ' + side + '" title="Choose and pin the ' + side + ' side"><span>' + label(n) + '</span>' + icon('down',15) + '<select data-key="' + side + '" aria-label="Choose ' + side + ' side">' + choices.join('') + '</select></label>';
}
function metricBar(s) {
  let v = speed(s);
  return '<div class="metrics"><span><strong>' + s.lines + '</strong> lines</span><span>' + (v == null ? 'Speed not measured' : '<strong>' + fmt(v) + '</strong> MB/s') + '</span>' + action('why:' + s.number, 'Why this step?' + icon('right',15),'class="explain"') + '</div>';
}
function sidePanel(n, side) {
  const s = step(n), p = s ? s.proof : op.statement.only;
  return '<section class="side ' + side + '"><div class="sidehead">' + stepPicker(n,side === 'left' ? right : left,side) +
    '<h2>' + esc(s ? s.title : op.statement.correct) + '</h2>' + action(s ? 'proof:' + n : 'unique', status(p),'class="badge" aria-label="' + esc(p.status) + ': Show proof for ' + label(n) + '"') + '</div>' +
    '<p>' + esc(s ? s.idea : op.statement.short) + '</p>' + (s ? metricBar(s) : '<div class="metrics">' + action('full','Full statement','class="explain"') + action('helpers','Helpers (' + op.statement.helpers.length + ')','class="explain"') + '</div>') + '</section>';
}
function delta() {
  if (!left || !right) return '';
  const a = step(left), b = step(right);
  const lines = b.lines-a.lines;
  let performance = '';
  if (speed(a) && speed(b)) {
    const change = 100 * (speed(b) / speed(a) - 1);
    const multiple = speed(b)/speed(a);
    performance = multiple > 2 ? fmt(Number(multiple.toFixed(2))) + '× as fast' : fmt(Number(Math.abs(change).toFixed(1))) + '%' + (change < 0 ? ' slower' : ' faster');
    if (change === 0) performance = 'Same speed';
  }
  return '<span class="delta"><strong>' + (lines > 0 ? '+' : lines < 0 ? '−' : '') + Math.abs(lines) + ' ' + (Math.abs(lines) === 1 ? 'line' : 'lines') + '</strong>' + (performance ? '<strong>' + performance + '</strong>' : '') + '</span>';
}
function controls() {
  const totals = diff.flatMap(h => h.rows);
  const added = totals.filter(line => line.kind==='added').length;
  const removed = totals.filter(line => line.kind==='removed').length;
  const changed = diff.filter(h => !h.same).length;
  const buttons = changed ? '<div class="jump">' + action('backChange',icon('up'),'title="Previous change" aria-label="Previous change"') + '<span id="change-num">' + changed + (changed === 1 ? ' change' : ' changes') + '</span>' + action('nextChange',icon('down'),'title="Next change" aria-label="Next change"') + '</div>' : '';
  return '<div class="review"><div class="review-stats">' + (totals.length ? '<span class="del">−' + removed + ' removed</span><span class="ins">+' + added + ' added</span>' : '<span>Lean source</span>') + '</div>' + (compact.matches && mobileTab !== 'both' ? '' : buttons) +
    (compact.matches ? '' : action('wrap',icon('wrap') + 'Wrap lines','aria-pressed="' + wrap + '" class="wrap"')) + '</div>';
}
function codeText(n) {
  if (n) return step(n).code;
  const {lean,correctLean} = op.statement;
  const statements = [lean,correctLean];
  if (step(left || right)?.data === 'byte arrays' && op.statement.bytes) statements.push(op.statement.bytes.lean);
  return [...new Set(statements)].join('\n\n');
}
function row(text,kind,a,b) {
  const mark = kind === 'removed' ? '−' : kind === 'added' ? '+' : '';
  return '<div class="row ' + kind + '"><span class="linenos" aria-hidden="true">' + (a != null ? '<span>' + (a || '') + '</span>' : '') + (b != null ? '<span>' + (b || '') + '</span>' : '') + '<strong>' + mark + '</strong></span><code>' + text + '</code></div>';
}
function source(side) {
  const unified = side === 'both';
  const isLeft = side === 'left';
  const n = isLeft ? left : right;
  const a = codeLines(codeText(left)), b = codeLines(codeText(right));
  const src = isLeft ? a : b;
  let content;
  if (diff.length && (unified || !compact.matches)) {
    content = diff.map(({same,rows},index) => {
      const lines = rows.map(line => {
        if (unified) return row(line.a ? a[line.a-1] : b[line.b-1],line.kind,line.a,line.b);
        const number = isLeft ? line.a : line.b;
        return number ? row(src[number-1],line.kind,number) : '';
      });
      return '<div class="hunk ' + (same ? 'match' : 'change') + '" data-hunk="' + index + '">' + lines.join('') + '</div>';
    }).join('');
  } else content = src.map((t,i) => row(t,'same',i+1)).join('');
  return '<div class="source ' + side + '" role="region" aria-label="' + (unified ? 'Unified diff' : label(n) + ' source') + '" tabindex="0">' + content + '</div>';
}
function mobilePins() {
  return '<div class="mobile-pair">' + stepPicker(left,right,'left') + action('swap',icon('swap',20),'class="swap" title="Swap sides" aria-label="Swap sides"') + stepPicker(right,left,'right') + '</div>';
}
function phoneDetails() {
  const n = mobileTab === 'left' ? left : right;
  const s = step(n);
  return '<div class="p-details"><div class="p-title"><h2>' + esc(s ? s.title : op.statement.correct) + '</h2>' + action(s ? 'proof:'+n : 'unique',status(s ? s.proof : op.statement.only),'class="badge"') + '</div><p>' + esc(s ? s.idea : op.statement.short) + '</p>' +
    (s ? metricBar(s) : action('full','Full statement') + action('helpers','Helpers')) + '</div>';
}
function mobileCompare() {
  return mobilePins() + (pinned ? '<div class="pinreset">' + action('reset','Compare with the previous step') + '</div>' : '') + phoneDetails() +
    '<div class="mobile-metrics">' + sizesControl() + (mobileTab === 'both' ? delta() : '') + '</div><div class="segments mobile-tabs" role="group" aria-label="Show code">' +
    (diff.length ? action('mobile:both','Changes','aria-pressed="' + (mobileTab === 'both') + '"') : '') +
    action('mobile:left',label(left),'aria-pressed="' + (mobileTab === 'left') + '"') + action('mobile:right',label(right),'aria-pressed="' + (mobileTab === 'right') + '"') + '</div>' + (mobileTab === 'both' ? controls() : '') + '<div class="difference mobile">' + source(mobileTab) + '</div>';
}
function compare() {
  diff = hunks();
  const dir = (left && right) ? label(left) + ' to ' + label(right).toLowerCase() : esc(op.title);
  return '<h1 class="sr">Compare ' + label(left) + ' and ' + label(right) + '</h1>' + (op.note ? '<p class="note">' + esc(op.note) + '</p>' : '') +
    (compact.matches ? mobileCompare() :
    '<div class="ruler"><div class="comparison">' + (pinned ? action('reset',icon('pin',16) + 'Use previous step','class="reset"') : '') + '<span>' + dir + '</span>' + delta() + '</div>' + sizesControl() + '</div>' +
    '<div class="sides">' + sidePanel(left,'left') + action('swap',icon('swap',21),'class="swap" aria-label="Swap sides" title="Swap sides"') + sidePanel(right,'right') + '</div>' +
    controls() + '<div class="difference ' + (wrap ? 'wrap' : '') + '">' + source('left') + '<div class="gap" aria-hidden="true"></div>' + source('right') + '</div>') +
    '<footer><span>Line counts exclude comments and blank lines. Changes include both.</span>' + action('measurement','About the measurements','class="explain"') + '</footer>';
}
function paintLinks() {
  const gap = document.querySelector('.gap');
  if (!gap || !diff.length) return;
  const top = gap.getBoundingClientRect().top, width = gap.clientWidth;
  const position = node => {
    const r = node.getBoundingClientRect();
    return [r.top-top,r.bottom-top];
  };
  const curve = (start,end,reverse = false) => reverse ? 'C' + width*.55 + ' ' + end + ',' + width*.45 + ' ' + start + ',0 ' + start : 'C' + width*.45 + ' ' + start + ',' + width*.55 + ' ' + end + ',' + width + ' ' + end;
  const band = (x,y,u,v) => 'M0 ' + x + curve(x,u) + 'V' + v + curve(y,v,true) + 'Z';
  let svg = '<svg width="100%" height="100%" xmlns="http://www.w3.org/2000/svg"><defs><linearGradient id="edit"><stop stop-color="var(--cut)"/><stop offset="1" stop-color="var(--paste)"/></linearGradient></defs>';
  diff.forEach(({same},i) => {
    const [a,b] = document.querySelectorAll('.source [data-hunk="' + i + '"]');
    const [x,y] = position(a), [u,v] = position(b);
    svg += '<g data-hunk="' + i + '" class="' + (same?'match':'change') + '"><path d="' + band(x,y,u,v) + '"/>';
    if (same) {
      [...a.children].forEach((line,j) => {
        const [start, end] = position(line), [to, bottom] = position(b.children[j]);
        const tie = i + '-' + j;
        line.dataset.tie = tie;
        b.children[j].dataset.tie = tie;
        svg += '<path class="tie" data-tie="' + tie + '" d="M0 ' + ((start+end)/2) + curve((start+end)/2, (to+bottom)/2) + '"/>';
      });
    }
    svg += '</g>';
  });
  gap.innerHTML = svg + '</svg>';
}

// One domain across input sizes: switching the sample cannot move the axis.
function scale(data, log = false) {
  const metric = log ? Math.log10 : n => n;
  const values = data.map(metric);
  const lo = Math.min(0, Math.floor(Math.min(...values)));
  const range = Math.max(1, Math.max(...values) - lo);
  const stride = log ? 1 : Math.ceil(range/20)*5;
  const span = log ? Math.ceil(range*4)/4 : Math.ceil(range/stride)*stride;
  const ticks = Array.from({length:Math.floor(span/stride)+1}, (_,i) => lo + i*stride);
  return {ticks, intervals:span/stride, pct:n => ((metric(n)-lo)/span*100).toFixed(3) + '%'};
}
function tickMarks(axis, values, reverse = false) {
  return values.map((v,i) => '<span class="tick ' + (i===0?'start':i===values.length-1?'end':'') + '" style="' + (reverse?'right':'left') + ':' + axis.pct(v) + '">' + fmt(v) + '</span>').join('');
}
function plot() {
  const code = scale(op.steps.map(s => s.lines));
  const allSpeeds = op.steps.flatMap(s => Object.values(s.speed).map(m => m.megabytesPerSecond));
  const velocity = scale(allSpeeds,true);
  const vTicks = velocity.ticks.map(n => Math.pow(10,n));
  const rows = op.steps.map(s => {
    const val = speed(s);
    return '<a class="chartrow' + (current === s.number ? ' chosen' : '') + '" href="' + link(s.number) + '" aria-label="' + label(s.number) + ': ' + esc(s.title) + ', ' + s.lines + ' lines, ' + (val == null ? 'speed not measured' : fmt(val) + ' MB/s') + '" data-target="node-' + s.number + '">' +
    '<div class="program"><span>' + s.number + '</span><strong>' + esc(s.title) + '</strong></div>' +
    '<div class="track size"><b>' + s.lines + '</b><div class="scale"><span class="bar" style="width:' + code.pct(s.lines) + '"></span></div></div>' +
    '<div class="track speed"><div class="scale">' + (val == null ? '' : '<span class="stem" style="width:' + velocity.pct(val) + '"></span>') + '</div><b>' + (val == null ? 'No data' : fmt(val)) + '</b></div></a>';
  }).join('');
  const barDesc = 'Lines of code';
  const speedDesc = 'Speed in MB/s';
  return '<div class="chart" style="--line-ticks:' + code.intervals + '; --speed-ticks:' + velocity.intervals + '">' +
    '<div class="chartrow charthead"><div class="program">Program</div><div class="track size"><span class="bar-key"></span><span>' + barDesc + '</span><small>Linear</small></div><div class="track speed"><span class="dot-key"></span><span>' + speedDesc + '</span><small>Logarithmic</small></div></div>' +
    '<div class="chartrow axes"><div class="track size"><div class="scale">' + tickMarks(code,code.ticks,true) + '</div></div><div class="track speed"><div class="scale">' + tickMarks(velocity,vTicks) + '</div></div></div>' + rows + '</div>';
}
function resultsTable() {
  const head = ['Step','Lines','Tokens','Proof lines','MB/s','Time (ms)','Memory (MiB)'];
  return '<div class="table-wrap" tabindex="0" role="region" aria-label="All measurements"><table><thead><tr>' + head.map(item=>'<th scope="col">' + item + '</th>').join('') + '</tr></thead><tbody>' + op.steps.map(s=>{
    const p = s.speed[size];
    return '<tr><th scope="row"><a href="' + link(s.number) + '">' + s.number + '. ' + esc(s.title) + '</a></th>' + [s.lines, s.tokens,s.proof.lines, p?.megabytesPerSecond, p?.milliseconds, p?.memoryMiB].map(x=>'<td>' + (x == null?'No data':fmt(x)) + '</td>').join('') + '</tr>';
  }).join('') + '</tbody></table></div>';
}
function machine() {
  return '<p>Measured on ' + esc(measured.date) + '.<br>' + esc(measured.processor) + '</p>';
}
function growth() {
  const noSpeed = !sizes.length;
  return '<section class="hero growth"><div><h1>Size and speed</h1><div class="caption">' + esc(op.title) + '</div></div>' + sizesControl() + '</section>' +
    (op.note ? '<p class="note">' + esc(op.note) + '</p>' : '') +
    '<div class="chartbar"><span>' + (noSpeed?'Choose the step to see the program.':'Choose a step to compare it with the previous one.') + '</span>' +
    (noSpeed ? '' : '<div class="segments" role="group" aria-label="Measurement view">' + action('plot',icon('graph',16) + 'Chart','aria-pressed="' + !table + '"') + action('table',icon('table',16) + 'Table','aria-pressed="' + table + '"') + '</div>') + '</div>' +
    (noSpeed || table ? resultsTable() : plot()) +
    '<footer><span>Lines exclude comments and blank lines.' + (noSpeed ? '' : table ? ' Memory covers the whole process.' : ' Each interval on the speed scale is a tenfold increase.') + '</span>' + (noSpeed?'':action('measurement','About the measurements','class="explain"')) + '</footer>';
}
function proofMarkup(p) {
  return '<div class="proof-title">' + status(p) + '<span>' + (p.status==='proven' ? 'A machine checked this proof.' : '') + '</span></div>' +
    (p.plain ? '<p>' + esc(p.plain) + '</p>' : '') + '<h3>Theorem</h3>' + lean(p.theorem) + '<h3>What it proves</h3>' + lean(p.statement) + (p.lines != null ? '<p>' + p.lines + ' lines of proof</p>' : '');
}
function details(key,n) {
  const s = step(n), st = op.statement;
  let title, content;
  if (key === 'unique') {
    title = 'One correct result';
    content = proofMarkup(st.only);
    if (st.library) content += '<h3 class="linked">' + esc(st.library.id) + '</h3>' + proofMarkup(st.library);
  } else if (key === 'proof') {
    title = label(n) + ' proof';
    const bytes = s.data === 'byte arrays' && st.bytes;
    content = '<p>' + esc(bytes ? bytes.says : st.says) + '</p>' + proofMarkup(s.proof);
    if (bytes) content += '<h3>Statement for byte arrays</h3>' + lean(bytes.lean);
  } else if (key === 'helpers') {
    title = 'Helper definitions';
    content = st.helpers.map(h => '<h3>' + esc(h.name) + '</h3>' + lean(h.lean)).join('');
  } else if (key === 'full') {
    title = 'Full statement';
    content = '<p>' + esc(st.short) + '</p>' + lean(st.lean) + '<p>' + esc(st.says) + '</p>' + (st.lean===st.correctLean?'':lean(st.correctLean));
    if (st.bytes) content += '<h3>Byte arrays</h3><p>' + esc(st.bytes.says) + '</p>' + lean(st.bytes.lean);
  } else if (key === 'why') {
    title = label(n) + ': ' + s.title;
    content = '<p>' + esc(s.idea) + '</p><h3>Why this step?</h3><p>' + esc(s.why) + '</p><h3>What to learn</h3><p>' + esc(s.learn) + '</p><h3>Program</h3><p>' + s.lines + ' lines, ' + s.tokens + ' tokens. Data: ' + esc(s.data) + '.</p>';
    if (n > 1 && (left !== n-1 || right !== n)) content += '<a class="primary" href="' + link(n) + '">Compare with step ' + (n-1) + icon('right') + '</a>';
  } else if (key === 'measurement') {
    title = 'About the measurements';
    content = sizes.length ? '<p>Speed is the input size in megabytes divided by the time in seconds. One MB is 1,000,000 bytes.</p><p>Time is in milliseconds. Memory in MiB covers the whole process.</p>' + machine() + '<a class="primary" href="' + link(current,{left:pinned?left:null,growth:true,table:true}) + '">See measurements' + icon('right') + '</a>' : '<p>Speed has not been measured for this operation.</p>';
  }
  dialog.innerHTML = '<div class="d-head"><h2 id="detail-title">' + esc(title) + '</h2>' + action('close',icon('close',21),'aria-label="Close" autofocus') + '</div><div class="d-body">' + content + '</div>';
  dialog.showModal();
  dialog.scrollTop = 0;
}
function markPair(i) {
  for (const node of document.querySelectorAll('.words')) {
    node.setAttribute('aria-pressed',String(node.dataset.action === 'trace:' + i));
  }
}
function moveChange(direction) {
  const indices = diff.map((h,i) => h.same ? null : i).filter(i=>i!=null);
  activeChange = activeChange < 0 ? (direction===1 ? 0 : indices.length-1) : (activeChange+indices.length+direction)%indices.length;
  document.getElementById('change-num').textContent = (activeChange+1) + ' of ' + indices.length;
  document.querySelectorAll('[data-hunk]').forEach(node=>node.classList.toggle('selected',Number(node.dataset.hunk) === indices[activeChange]));
  const target = [...document.querySelectorAll('.hunk.selected')].filter(c => c.offsetHeight > 0).sort((a,b)=>a.getBoundingClientRect().top-b.getBoundingClientRect().top)[0];
  if (target) target.scrollIntoView({block:'start'});
}
function render({scroll=false, focus}={}) {
  if (dialog.open) dialog.close();
  const view = overview ? growth() : left || right ? compare() : opening();
  workbench.innerHTML = header() + '<main class="shell" id="view" tabindex="-1">' + view + '</main>';
  document.title = op.id + ' | ' + (overview ? 'Size and speed' : label(current)) + ' | fvdep';
  for (const button of workbench.querySelectorAll('.badge:has(.good)')) button.title = 'A machine checked this proof. Show the theorem.';
  paintLinks();
  if (scroll) scrollTo(0,0);
  if (focus) document.querySelector(focus)?.focus({preventScroll:true});
}
function go(url, focus, scroll=true) {
  if (url !== location.hash) history.pushState(null, '', url);
  parse();
  render({scroll,focus});
}
function act(key,param) {
  const n = Number(param);
  const keep = {left:pinned?left:null, growth:overview,table};
  const origin = '[data-action="' + key + (param == null ? '' : ':' + param) + '"]';
  switch (key) {
    case 'trace': markPair(n); break;
    case 'plot': case 'table': go(link(current,{...keep,table:key==='table'}),origin,false); break;
    case 'size': {
      if (size === param) break;
      const tab = mobileTab;
      history.pushState(null, '', link(current,{...keep,size:param})); parse(); mobileTab=tab;
      render({focus:origin}); break;
    }
    case 'close': dialog.close(); break;
    case 'reset': go(link(current || left),'[data-key="left"]'); break;
    case 'swap': go(link(left,{left:right}),origin); break;
    case 'wrap': {
      wrap = !wrap;
      document.querySelector('.difference').classList.toggle('wrap',wrap);
      document.querySelector(origin).setAttribute('aria-pressed',String(wrap));
      paintLinks(); break;
    }
    case 'mobile': mobileTab=param; activeChange=-1; render({focus:origin}); break;
    case 'nextChange': moveChange(1); break;
    case 'backChange': moveChange(-1); break;
    default: details(key,n);
  }
}
document.addEventListener('click',event=>{
  const trigger = event.target.closest('[data-action]');
  if (trigger) { act(...trigger.dataset.action.split(':')); return; }
  const phrase = event.target.closest('[data-trace]');
  if (phrase) { markPair(phrase.dataset.trace); return; }
  const a = event.target.closest('a');
  if (a && !event.altKey && !event.ctrlKey && !event.metaKey && !event.shiftKey) {
    event.preventDefault();
    if (a.hash === '#view') { document.getElementById('view').focus(); return; }
    const key = a.dataset.target || a.dataset.key;
    go(a.hash,key ? '[data-key="' + key + '"]' : '#view');
  }
  if (event.target === dialog) {
    const r = dialog.getBoundingClientRect();
    if (event.clientX < r.left || event.clientX > r.right || event.clientY < r.top || event.clientY > r.bottom) dialog.close();
  }
});
function traceLine(key) {
  workbench.querySelectorAll('[data-tie].traced').forEach(node => node.classList.remove('traced'));
  if (key) workbench.querySelectorAll('[data-tie="' + key + '"]').forEach(node => node.classList.add('traced'));
}
workbench.addEventListener('pointerover',({target})=>{
  const line = target.closest('[data-tie]');
  if (line || workbench.querySelector('.traced')) traceLine(line?.dataset.tie);
});
workbench.addEventListener('pointerleave',()=>traceLine());
workbench.addEventListener('keydown',event=>{
  if (!event.target.matches('.source') || !['ArrowUp','ArrowDown'].includes(event.key)) return;
  const lines = [...event.target.querySelectorAll('[data-tie]')];
  if (!lines.length) return;
  event.preventDefault();
  const ix = lines.findIndex(node => node.classList.contains('traced'));
  const direction = event.key === 'ArrowDown' ? 1 : -1;
  const target = lines[(ix < 0 ? direction === 1 ? 0 : lines.length-1 : ix+direction+lines.length) % lines.length];
  traceLine(target.dataset.tie);
  target.scrollIntoView({block:'nearest',inline:'nearest'});
});
workbench.addEventListener('change',({target})=>{
  const value = target.value, key = target.dataset.key;
  const focus = '[data-key="' + key + '"]';
  if (key === 'op') go('#' + value + '/0',focus);
  if (key === 'left') go(link(right,{left:Number(value)}),focus);
  if (key === 'right') go(link(Number(value),{left}),focus);
});
window.addEventListener('hashchange',()=>{parse();render({scroll:true});});
compact.addEventListener('change',()=>{parse();render();});
window.addEventListener('resize',paintLinks);
document.fonts.ready.then(paintLinks);
parse();
render();
})();
