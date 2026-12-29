// Views: the log (the threads + the list of steps), the page of a step or of the statement, the whole history.
(() => {
  const { esc, lines } = Lean;
  const { operations, measured } = window.STEPS;
  const log = document.getElementById('log');
  const page = document.getElementById('page');
  const definition = document.getElementById('definition');
  const histories = new Map(operations.map(o => [o.id, Threads.follow(o)]));

  const CHECK = '<svg class="icon" viewBox="0 0 12 12" aria-hidden="true"><path d="M2.4 6.4 5 9l4.8-6"/></svg>';
  const OPEN = '<svg class="icon" viewBox="0 0 12 12" aria-hidden="true"><circle cx="6" cy="6" r="3.6"/></svg>';

  let place = null;                  // {op, step}: step = 0 for the statement, a number, or 'all'
  let size = '1000000';              // the input size whose speed the log shows
  let view = 'program';              // 'program' | 'difference'

  // ---- numbers + words

  const number = x => x >= 1000 ? Math.round(x).toLocaleString('en-US') : x >= 100 ? String(Math.round(x))
    : x >= 10 ? String(+x.toFixed(1)) : String(+x.toPrecision(3));
  const plural = (n, one, many = one + 's') => n + ' ' + (n === 1 ? one : many);
  const bytes = n => Number(n).toLocaleString('en-US') + ' bytes';
  const sizeName = n => n >= 1e6 ? n / 1e6 + ' MB' : n >= 1e3 ? n / 1e3 + ' kB' : bytes(n);
  const speedAt = (step, n) => step.speed[n] ? step.speed[n].megabytesPerSecond : null;
  const sizesOf = op => [...new Set(op.steps.flatMap(s => Object.keys(s.speed)))].sort((a, b) => a - b);
  const shownSize = op => { const all = sizesOf(op); return all.includes(size) ? size : all[0]; };
  const link = (op, step) => '#' + op.id + '/' + step;
  const isProven = p => p && p.status === 'proven';

  function against(now, then) {
    if (!now || !then) return '';
    const ratio = now / then;
    if (ratio >= 1.05) return number(+ratio.toFixed(1)) + ' times as fast';
    if (ratio > 0.95) return 'about the same';
    return '<span class="slower">▼ ' + (then / now).toFixed(1) + ' times slower</span>';
  }

  // Speeds share one logarithmic scale per operation, from a power of ten below the slowest.
  function scale(op) {
    const all = op.steps.flatMap(s => Object.values(s.speed).map(v => v.megabytesPerSecond));
    if (!all.length) return null;
    const low = Math.floor(Math.log10(Math.min(...all)));
    const high = Math.log10(Math.max(...all) * 1.25);
    const marks = [];
    for (let d = low; d <= high; d++) marks.push(10 ** d);
    return { marks, at: v => (Math.log10(v) - low) / (high - low) };
  }

  // ---- the log

  const mark = (op, n) => n === 0 ? '<span class="mark root"></span>'
    : isProven(op.steps[n - 1].proof) ? '<span class="mark">' + CHECK + '<span class="sr">proven</span></span>'
    : '<span class="mark open">' + OPEN + '<span class="sr">not proven</span></span>';

  function row(op, history, n, wide) {
    if (n === 0) {
      return '<li class="row" data-step="0"><a href="' + link(op, 0) + '">' + mark(op, 0) +
        '<span class="words"><span class="num" aria-hidden="true">0</span><span class="title">The statement</span>' +
        '<span class="idea">' + esc(op.statement.short) + '</span></span></a></li>';
    }
    const { step, added, removed } = history.steps[n - 1];
    return '<li class="row" data-step="' + n + '" style="--lines:' + step.lines + '"><a href="' + link(op, n) + '">' + mark(op, n) +
      '<span class="words"><span class="num" aria-hidden="true">' + n + '</span><span class="title">' + n + '. ' + esc(step.title) + '</span>' +
      '<span class="stat"><span class="lines">' + plural(step.lines, 'line') + '</span>' +
      (n > 1 ? '<span class="add">+' + added + '</span><span class="del">−' + removed + '</span>' : '') + '</span></span>' +
      '<span class="speed"><span class="value"></span><span class="track"></span></span></a></li>';
  }

  function sizePicker(op) {
    const all = sizesOf(op);
    if (!all.length) return '';
    return '<fieldset class="sizes"><legend>Speed for an input of</legend>' + all.map(n =>
      '<label title="' + bytes(n) + '"><input type="radio" name="size" value="' + n + '"' + (n === shownSize(op) ? ' checked' : '') + '><span>' +
      sizeName(n) + '</span></label>').join('') + '</fieldset>';
  }

  function growth(op) {
    const first = op.steps[0], last = op.steps[op.steps.length - 1], n = shownSize(op);
    if (op.steps.length === 1) return 'One program of ' + plural(first.lines, 'line') + ' satisfies the statement.';
    const [slow, fast] = [speedAt(first, n), speedAt(last, n)];
    return 'The program grows from ' + first.lines + ' to ' + last.lines + ' lines.' + (slow && fast
      ? ' For an input of ' + sizeName(n) + ', the speed goes from ' + number(slow) + ' to ' + number(fast) + ' megabytes per second.' : '') + ' Select a step to read its program.';
  }

  function drawLog(op, wide) {
    const history = histories.get(op.id);
    const ghost = op.steps.length === 1 && op.note;
    log.innerHTML =
      '<div class="top"><a class="brand" href="' + link(operations[0], 0) + '">fvdep</a><nav aria-label="Operations">' +
      operations.map(o => '<a href="' + link(o, wide ? 'all' : 0) + '"' + (o === op ? ' aria-current="true"' : '') + '>' + esc(o.id) + '</a>').join('') +
      '</nav></div>' +
      (wide
        ? '<div class="head"><h1>' + esc(op.title) + ', step by step</h1><p class="growth"></p>' +
          '<ul class="legend"><li><i class="key statement"></i>The statement, the same for every step</li><li><i class="key"></i>One line of a program</li>' +
          '<li><i class="key in"></i>+ A step writes the line</li><li><i class="key out"></i>− A step removes the line</li></ul>' + sizePicker(op) + '</div>'
        : '<div class="head"><p class="what">' + esc(op.title) + '</p><a class="whole" href="' + link(op, 'all') + '">Whole history</a>' + sizePicker(op) + '</div>') +
      '<div class="weave" style="--count:' + (op.steps.length + 1 + (ghost ? 1 : 0)) + '"><svg class="threads" aria-hidden="true"></svg><svg class="plot" aria-hidden="true"></svg>' +
      '<ol class="rows" aria-label="Steps of ' + esc(op.id) + '">' + [0, ...op.steps.map(s => s.number)].map(n => row(op, history, n, wide)).join('') +
      (ghost ? '<li class="row ghost"><span class="mark open"></span><span class="words">' + esc(op.note) + '</span></li>' : '') +
      '</ol><p class="thread" hidden></p></div>' +
      (wide ? '' : '<p class="keys">Keys: <kbd>→</kbd> next step, <kbd>←</kbd> previous step</p>');
    drawSpeeds(op);
    weave();
  }

  function drawSpeeds(op) {
    const n = shownSize(op), s = scale(op);
    for (const li of log.querySelectorAll('.row[data-step]')) {
      const step = op.steps[li.dataset.step - 1];
      if (!step) continue;
      const v = speedAt(step, n);
      li.querySelector('.value').innerHTML = v ? '<b>' + number(v) + '</b> MB/s' : Object.keys(step.speed).length ? 'not measured' : 'no speed measured';
      li.querySelector('.track').innerHTML = s ? s.marks.map(m => '<i class="tick" style="left:' + s.at(m) * 100 + '%"></i>').join('') +
        (v ? '<i class="dot" style="left:' + s.at(v) * 100 + '%"></i>' : '') : '';
    }
    const sentence = log.querySelector('.growth');
    if (sentence) sentence.textContent = growth(op);
  }

  // ---- the threads

  function weave(fresh = true) {
    const { op } = place, { threads } = histories.get(op.id);
    const box = log.querySelector('.weave'), svg = log.querySelector('.threads');
    const css = getComputedStyle(box), set = name => parseFloat(css.getPropertyValue(name));
    const across = set('--across') === 1, area = box.getBoundingClientRect();
    const at = [...box.querySelectorAll('.row')].map(li => {
      const r = li.getBoundingClientRect();
      return across ? r.left - area.left + r.width / 2 : r.top - area.top + r.height / 2;
    });
    const count = op.steps.length, edge = set('--edge'), start = set('--start');
    const pitch = Math.min(set('--pitch'), set('--room') / Math.max(...op.steps.map(s => s.lines)));
    box.style.setProperty('--now', pitch);
    const f = x => Math.round(x * 10) / 10;
    const p = (t, x) => across ? f(t) + ' ' + f(x) : f(x) + ' ' + f(t);
    const x = k => start + (k + 0.5) * pitch;
    const gap = n => Math.abs((at[n + 1] ?? at[n] + (at[n] - at[n - 1])) - at[n]);
    const flat = n => Math.min(gap(n), n ? gap(n - 1) : Infinity) * 0.2, stub = n => gap(n) * 0.2;
    const curve = (t0, x0, t1, x1) => 'M' + p(t0, x0) + 'C' + p((t0 + t1) / 2, x0) + ' ' + p((t0 + t1) / 2, x1) + ' ' + p(t1, x1);

    let out = '<path class="statement" d="M' + p(at[0], edge) + 'L' + p(at[count] + gap(count) * 0.5, edge) + '"/>';
    if (at.length > count + 1) out += '<path class="statement later" d="M' + p(at[count] + gap(count) * 0.5, edge) + 'L' + p(at[count + 1], edge) + '"/>';
    op.steps.forEach((s, i) => { out += '<path class="tie" d="M' + p(at[i + 1], edge) + 'L' + p(at[i + 1], x(s.lines - 0.5)) + '"/>'; });
    for (const t of threads) {
      if (!t.code) continue;
      const last = t.died ? t.died - 1 : count, b = t.born;
      const enter = b === 1 ? curve(at[0] + 10, edge, at[1] - flat(1), x(t.at[1]))
        : 'M' + p(at[b] - flat(b) - stub(b - 1), x(t.at[b])) + 'L' + p(at[b] - flat(b), x(t.at[b]));
      let body = 'M' + p(at[b] - flat(b), x(t.at[b]));
      for (let n = b; n < last; n++) {
        const [t0, t1] = [at[n] + flat(n), at[n + 1] - flat(n + 1)], m = (t0 + t1) / 2;
        body += 'L' + p(t0, x(t.at[n])) + 'C' + p(m, x(t.at[n])) + ' ' + p(m, x(t.at[n + 1])) + ' ' + p(t1, x(t.at[n + 1]));
      }
      body += 'L' + p(at[last] + (t.died ? flat(last) : gap(last) * 0.5), x(t.at[last]));
      const leave = t.died ? '<path class="out" d="M' + p(at[last] + flat(last), x(t.at[last])) + 'L' + p(at[last] + flat(last) + stub(last), x(t.at[last])) + '"/>' : '';
      out += '<g data-thread="' + t.id + '"><path class="body" d="' + body + '"/><path class="in" d="' + enter + '"/>' + leave + '</g>';
    }
    svg.style.setProperty('--stroke', f(pitch * 0.62) + 'px');
    svg.innerHTML = out;
    if (fresh) {                                   // the threads run down once; the class goes, so that a moved thread stays still
      svg.classList.add('arrive');
      svg.addEventListener('animationend', () => svg.classList.remove('arrive'), { once: true });
    }
    plot(op, box, area, at, set('--plot') === 1);
    light(place.step === 'all' ? null : place.step || null);
    log.style.setProperty('--lift', -box.offsetTop + log.offsetTop + 'px');
  }

  function plot(op, box, area, at, shown) {
    const svg = box.querySelector('.plot'), s = scale(op);
    svg.innerHTML = '';
    if (!shown || !s || place.step !== 'all') return;
    const track = box.querySelector('.row[data-step="1"] .track').getBoundingClientRect();
    const x = v => track.left - area.left + s.at(v) * track.width;
    const bottom = at[op.steps.length] + 30, now = shownSize(op);
    let out = '<text x="' + x(s.marks[0]) + '" y="' + (at[1] - 96) + '" class="scale">Megabytes per second. Each mark is ten times the mark before it.</text>';
    for (const m of s.marks) {
      out += '<path class="grid" d="M' + x(m) + ' ' + (at[1] - 62) + 'V' + bottom + '"/>' +
        '<text x="' + x(m) + '" y="' + (at[1] - 70) + '" text-anchor="' + (m === s.marks[0] ? 'start' : 'middle') + '">' + number(m) + '</text>';
    }
    const ends = sizesOf(op).map(n => x(speedAt(op.steps.findLast(t => speedAt(t, n)), n)));
    for (const n of [...sizesOf(op).filter(n => n !== now), now]) {
      const points = op.steps.filter(t => speedAt(t, n)).map(t => [x(speedAt(t, n)), at[t.number]]);
      const [lx, ly] = points[points.length - 1];
      const near = ends.filter(e => e !== lx && Math.abs(e - lx) < 48), side = near.length ? (near[0] > lx ? 1 : -1) : 0;
      out += '<g class="series' + (n === now ? ' now' : '') + '"><path d="M' + points.map(q => q.map(Math.round).join(' ')).join('L') + '"/>' +
        points.map(([a, b]) => '<circle cx="' + a + '" cy="' + b + '" r="' + (n === now ? 6 : 3.5) + '"/>').join('') +
        '<text x="' + (lx - side * 2) + '" y="' + (ly + 26) + '" text-anchor="' + ['start', 'middle', 'end'][side + 1] + '">' + sizeName(n) + '</text></g>';
    }
    svg.innerHTML = out;
  }

  // The lines that step n writes + removes.
  function light(n) {
    const { threads } = histories.get(place.op.id), svg = log.querySelector('.threads');
    svg.classList.toggle('one', n !== null);
    for (const g of svg.querySelectorAll('g')) {
      const t = threads[g.dataset.thread];
      g.classList.toggle('new', n !== null && t.born === n);
      g.classList.toggle('gone', n !== null && t.died === n);
    }
  }

  function follow(id) {
    for (const g of log.querySelectorAll('.threads .hot')) g.classList.remove('hot');
    const g = id === null ? null : log.querySelector('[data-thread="' + id + '"]');
    if (g) { g.classList.add('hot'); g.parentNode.append(g); }
    return g;
  }

  // ---- the page

  const code = (list, attributes = '') => '<pre class="code"' + attributes + ' tabindex="0"><code>' +
    list.map(l => '<span class="l">' + (l.html || ' ') + '</span>').join('') + '</code></pre>';
  const lean = (op, text, without) => code(lines(text, new Set(op.statement.helpers.map(h => h.name).filter(n => n !== without))));
  const badge = proof => isProven(proof) ? '<span class="badge">' + CHECK + 'Proven</span>'
    : '<span class="badge open">' + OPEN + 'Not proven yet</span>';
  // The theorem of a step names what "correct" means: for lists, or for byte arrays.
  const meaning = (op, p) => {
    const s = op.statement, bytes = s.bytes && p.statement.includes(s.bytes.correct + ' ');
    if (!bytes && !p.statement.includes(s.correct + ' ')) return '';
    return (bytes ? '<p>' + esc(s.bytes.says) + '</p>' : '') + lean(op, bytes ? s.bytes.lean : s.correctLean);
  };
  const proof = (op, p) => '<details><summary>Show the proven theorem</summary>' + lean(op, p.statement) + meaning(op, p) +
    (p.theorem ? '<p class="small">Its name in the library: <code>' + esc(p.theorem) + '</code></p>' : '') + '</details>';

  function steer(op, n) {
    const to = (m, word) => m < 0 || m > op.steps.length ? ''
      : '<a class="' + word.toLowerCase() + '" href="' + link(op, m) + '" rel="' + (word === 'Next' ? 'next' : 'prev') + '"><span>' + word + '</span><b>' +
        (m === 0 ? 'The statement' : m + '. ' + esc(op.steps[m - 1].title)) + '</b></a>';
    return '<nav class="steer" aria-label="Next and previous step">' + to(n - 1, 'Previous') + to(n + 1, 'Next') + (n === op.steps.length && op.note ? '<p class="next">' + esc(op.note) + '</p>' : '') + '</nav>';
  }

  // Splits a Lean text at its clauses, so that each clause can stand beside its sentence.
  function split(text, clauses) {
    let from = 0;
    const found = [];
    for (const c of clauses) {
      const m = new RegExp(c.lean.trim().split(/\s+/).map(w => w.replace(/[.*+?^$()|[\]{}\\]/g, '\\$&')).join('\\s+')).exec(text.slice(from));
      if (!m) return null;
      const begin = from + m.index, line = text.lastIndexOf('\n', begin - 1) + 1;
      found.push(line >= from ? line : begin);
      from = begin + m[0].length;
    }
    return [{ text: text.slice(0, found[0]) }, ...clauses.map((c, i) => {
      const line = text.lastIndexOf('\n', found[i] - 1) + 1;
      return { plain: c.plain, indent: found[i] - line, text: text.slice(found[i], found[i + 1]) };
    })];
  }

  // How to read the signs that a statement uses.
  const SIGNS = [['∀', 'for every'], ['∃', 'there are'], ['∧', 'and'], ['∨', 'or'], ['↔', 'exactly when'], ['≠', 'is not'], ['∣', 'divides'], ['++', 'joined with']];
  const signs = text => SIGNS.filter(([s]) => text.includes(s)).map(([s, w]) => '<span class="sign"><code>' + s + '</code> ' + w + '</span>').join(' ');

  function paired(op, text) {
    const parts = split(text, op.statement.clauses), names = new Set(op.statement.helpers.map(h => h.name));
    if (!parts) return null;
    return '<div class="paired">' + parts.filter(q => q.text.trim()).map(q =>
      '<div class="pair' + (q.plain ? '' : ' opening') + '"><p>' + (q.plain ? esc(q.plain) : signs(text)) + '</p><pre><code>' +
      '<span class="indent">' + ' '.repeat(q.indent || 0) + '</span>' + lines(q.text.replace(/\s+$/, ''), names).map(l => l.html).join('\n') + '</code></pre></div>').join('') + '</div>';
  }

  function bitPicture(op) {
    const { bytes: input } = op.example, decode = op.id.endsWith('decode');
    const letters = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
    const bits = input.flatMap(b => [...b.toString(2).padStart(8, '0')]), zeros = (6 - bits.length % 6) % 6;
    const row = [...bits, ...Array(zeros).fill('0')], groups = [];
    for (let i = 0; i < row.length; i += 6) groups.push(parseInt(row.slice(i, i + 6).join(''), 2));
    const cells = (name, list, span) => '<b class="name">' + name + '</b>' + list.map((c, i) =>
      '<span class="' + (span === 1 ? 'bit g' + Math.floor(i / 6) % 2 + (i % 8 === 0 && i ? ' byte' : '') : span === 6 ? 'six g' + i % 2 : 'eight') +
      '" style="grid-column:span ' + span + '">' + c + '</span>').join('');
    const parts = [
      cells('Bytes', input.map(b => '<b>' + esc(String.fromCharCode(b)) + '</b> ' + b), 8),
      cells('Bits', row, 1),
      cells('Six at a time', groups.map(g => '<b>' + letters[g] + '</b> ' + g), 6)];
    if (decode) parts.reverse();
    return '<figure class="picture"><div class="bits" style="--n:' + row.length + '">' + parts.join('') + '</div><figcaption>Illustration: ' +
      (decode ? 'from the text ' + esc(op.example.input) + ' back to the bytes of ' + esc(op.example.result)
        : 'from the bytes of ' + esc(op.example.input) + ' to the text ' + esc(op.example.result)) + '. The bits are the same row. Only the grouping changes.</figcaption></figure>';
  }

  function versionPicture(op) {
    const pair = op.example.input.split(' and ');
    const parts = pair.map(v => v.split('+')[0].match(/[^.-]+/g)), at = parts[0].findIndex((c, i) => c !== parts[1][i]);
    const answer = { lt: 'lower than', gt: 'higher than', eq: 'equal to' }[op.example.result];
    if (pair.length !== 2 || at < 0 || !answer) return '';
    const names = ['major', 'minor', 'patch'], width = Math.max(...parts.map(q => q.length));
    const head = Array.from({ length: width }, (_, i) => '<th scope="col">' + (names[i] || 'pre-release') + '</th>').join('');
    return '<figure class="picture"><table class="versions"><thead><tr><td></td>' + head + '</tr></thead><tbody>' + parts.map((q, r) =>
      '<tr><th scope="row">' + esc(pair[r]) + '</th>' + Array.from({ length: width }, (_, i) =>
        '<td class="' + (i < at ? 'same' : i === at ? 'first' : '') + '">' + esc(q[i] ?? '') + '</td>').join('') + '</tr>').join('') +
      '</tbody></table><figcaption>Illustration: ' + esc(parts[0][at]) + ' and ' + esc(parts[1][at] ?? 'nothing') + ' are the first difference, so ' + esc(pair[0]) + ' is ' + answer + ' ' + esc(pair[1]) + '.</figcaption></figure>';
  }

  function statementPage(op) {
    const s = op.statement, proven = op.steps.filter(t => isProven(t.proof)).length;
    const texts = [s.lean, s.correctLean], first = texts.find(t => split(t, s.clauses));
    const rest = texts.filter(t => t !== first && !s.helpers.some(h => h.lean === t));
    return '<article class="root"><p class="where">The statement of ' + esc(op.id) + ', from ' + esc(op.standard) + '</p><h1>' + esc(s.short) + '</h1>' +
      '<p class="says">' + esc(s.says) + '</p><p class="intro">' + (proven > 1
        ? proven + ' programs satisfy this statement. The first is the simplest, and each next one adds an idea for more speed. <a href="' + link(op, 1) + '">Read step 1</a> or <a href="' + link(op, 'all') + '">see the whole history</a>.'
        : 'One program satisfies this statement so far. <a href="' + link(op, 1) + '">Read step 1</a>.') + '</p>' + (op.example.bytes ? bitPicture(op) : versionPicture(op)) +
      '<h2>The statement in Lean, clause by clause</h2>' + (first ? paired(op, first) : lean(op, s.lean)) +
      rest.map(t => '<h3>' + (t === s.correctLean ? 'What “correct” means for a program' : 'The relation it uses') + '</h3>' + lean(op, t)).join('') +
      (s.bytes ? '<h3>What “correct” means for a program on byte arrays</h3><p>' + esc(s.bytes.says) + '</p>' + lean(op, s.bytes.lean) : '') +
      '<p class="small">Select an underlined name to see its definition.</p>' +
      '<h2>What is proven</h2><dl class="facts"><div><dt>' + badge(s.only) + '</dt><dd><p>' + esc(s.only.plain) + '</p>' + proof(op, s.only) + '</dd></div>' +
      (s.library ? '<div><dt>' + badge(s.library) + '</dt><dd><p>' + esc(s.library.plain) + ' The published specification is <code>' + esc(s.library.id) + '</code>.</p>' + proof(op, s.library) + '</dd></div>' : '') +
      '</dl>' +
      '<h2 id="names">Names in the statement</h2><dl class="names">' + s.helpers.map(h =>
        '<div><dt><code>' + esc(h.name) + '</code></dt><dd>' + lean(op, h.lean, h.name) + '</dd></div>').join('') + '</dl></article>' + steer(op, 0);
  }

  function speedTable(op, step) {
    const all = sizesOf(op), before = op.steps[step.number - 2];
    if (!Object.keys(step.speed).length) return '<h2>Speed</h2><p>Nobody has measured the speed of this program yet.</p>';
    return '<h2>Speed</h2><table><thead><tr><th scope="col">Input</th><th scope="col">MB/s</th>' +
      (before ? '<th scope="col">Against step ' + before.number + '</th>' : '') + '<th scope="col">Memory</th></tr></thead><tbody>' + all.map(n => {
        const v = step.speed[n];
        return '<tr><th scope="row">' + sizeName(n) + '</th>' + (v ? '<td><b>' + number(v.megabytesPerSecond) + '</b></td>' +
          (before ? '<td>' + (against(v.megabytesPerSecond, speedAt(before, n)) || 'step ' + before.number + ' not measured') + '</td>' : '') + '<td>' + number(v.memoryMiB) + ' MiB</td>'
          : '<td class="none" colspan="' + (before ? 3 : 2) + '">not measured</td>') + '</tr>';
      }).join('') + '</tbody></table>' +
      (step.number > 1 && step.timesFirst ? '<p>' + number(step.timesFirst) + ' times as fast as step 1 for 1 MB.</p>' : '') +
      '<p class="small">The memory is that of the whole process.</p>';
  }

  function programBlock(op, history, n) {
    const { step, rows } = history.steps[n - 1], difference = view === 'difference' && n > 1;
    const list = difference ? rows : rows.filter(r => r.kind !== 'removed');
    let author = null;
    const isFresh = r => r && history.threads[r.id].born === n && r.kind !== 'removed';
    const body = list.map((r, i) => {
      const t = history.threads[r.id];
      const fresh = isFresh(r) || (!difference && !r.line.text && isFresh(list[i - 1]) && isFresh(list[i + 1]));
      const show = !difference && t.born !== author && r.line.text;
      if (r.line.text) author = t.born;
      return '<span class="l' + (r.kind === 'removed' ? ' removed' : fresh && n > 1 ? ' added' : '') + '" data-thread="' + r.id + '">' +
        '<span class="gutter">' + (difference ? (r.kind === 'removed' ? '−' : fresh ? '+' : ' ')
          : show ? '<a href="' + link(op, t.born) + '" aria-label="Step ' + t.born + ' wrote the next lines">' + t.born + '</a>' : ' ') + '</span>' + (r.line.html || ' ') + '</span>';
    }).join('');
    const option = (value, label) => '<label><input type="radio" name="view" value="' + value + '"' + (view === value ? ' checked' : '') + '><span>' + label + '</span></label>';
    return '<section class="program"><div class="bar"><h2>' + (n > 1 ? 'The program after this step' : 'The program') + '</h2>' +
      (n > 1 ? '<fieldset class="switch"><legend class="sr">Show</legend>' + option('program', 'Whole program') + option('difference', 'Difference from step ' + (n - 1)) + '</fieldset>' : '') +
      '<p class="small">' + (difference ? '+ marks a line that this step writes, − a line that it removes.' : n > 1 ? 'The number beside a line is the step that wrote it. Green lines are from this step.' : 'Select an underlined name to see its definition.') + '</p></div>' +
      '<pre class="code" tabindex="0" aria-label="Lean code of step ' + n + '"><code>' + body + '</code></pre></section>';
  }

  function stepPage(op, n) {
    const history = histories.get(op.id), { step, added, removed } = history.steps[n - 1];
    return '<article class="step"><div class="message"><p class="where">Step ' + n + ' of ' + op.steps.length + ' in ' + esc(op.id) + '</p><h1>' + esc(step.title) + '</h1>' +
      '<p>' + esc(step.idea) + '</p><p>' + esc(step.why) + '</p>' +
      '<dl class="trailers"><div><dt>New to learn</dt><dd>' + esc(step.learn) + '</dd></div>' +
      '<div><dt>Proof</dt><dd>' + badge(step.proof) + ' ' + (isProven(step.proof) ? 'A machine checked that this program satisfies the statement for every input. The proof has ' + plural(step.proof.lines, 'line') + '.' : '') +
      (step.proof.statement ? proof(op, step.proof) : '') + '</dd></div></dl></div><section class="measure"><h2>Size</h2><p>' + plural(step.lines, 'line') + ' in ' + plural(step.definitions.length, 'definition') + ', data in ' + esc(step.data) + '</p>' +
      (n > 1 ? '<p class="signs" aria-hidden="true"><span class="add">' + '+'.repeat(added) + '</span><span class="del">' + '−'.repeat(removed) + '</span></p>' +
        '<p>' + plural(added, 'line') + ' written, ' + removed + ' removed</p>' : '') + '<p class="small">Comments and blank lines are not counted.</p>' + speedTable(op, step) + '</section>' + programBlock(op, history, n) + '</article>' + steer(op, n);
  }

  function allPage(op) {
    const all = sizesOf(op);
    const cell = v => v ? '<td><b>' + number(v.megabytesPerSecond) + '</b> MB/s</td><td>' + number(v.milliseconds) + ' ms</td><td>' + number(v.memoryMiB) + ' MiB</td>' : '<td class="none" colspan="3">not measured</td>';
    return '<section class="all"><h2>All measurements</h2><div class="scroll" tabindex="0" role="region" aria-label="All measurements"><table><thead><tr><th rowspan="2" scope="col">Step</th><th rowspan="2" scope="col">Lines</th><th rowspan="2" scope="col">Proof</th>' +
      all.map(n => '<th colspan="3" scope="colgroup">' + bytes(n) + '</th>').join('') + '</tr><tr>' + all.map(() => '<th scope="col">Speed</th><th scope="col">Time</th><th scope="col">Memory</th>').join('') + '</tr></thead><tbody>' +
      op.steps.map(s => '<tr><th scope="row"><a href="' + link(op, s.number) + '">' + s.number + '. ' + esc(s.title) + '</a></th><td>' + s.lines + '</td><td>' + badge(s.proof) + '</td>' + all.map(n => cell(s.speed[n])).join('') + '</tr>').join('') +
      '</tbody></table></div><p class="small">' + (all.length ? 'Measured on ' + esc(measured.processor) + ', ' + esc(measured.date) + '. The memory is that of the whole process.' : 'Nobody has measured the speed of this operation yet.') + '</p></section>';
  }

  // ---- the address

  function read() {
    const [id, step] = decodeURIComponent(location.hash.slice(1)).split('/');
    const op = operations.find(o => o.id === id) || operations[0];
    const n = Number(step);
    return { op, step: step === 'all' ? 'all' : Number.isInteger(n) && n > 0 && n <= op.steps.length ? n : 0 };
  }

  function show() {
    const old = place, active = document.activeElement, inRows = active && active.closest && active.closest('.rows');
    place = read();
    const { op, step } = place, wide = step === 'all';
    document.body.classList.toggle('wide', wide);
    page.innerHTML = wide ? allPage(op) : step === 0 ? statementPage(op) : stepPage(op, step);
    if (!old || old.op !== op || (old.step === 'all') !== wide) drawLog(op, wide);
    for (const a of log.querySelectorAll('.row a')) {
      if (Number(a.parentNode.dataset.step) === step) a.setAttribute('aria-current', 'step'); else a.removeAttribute('aria-current');
    }
    light(wide ? null : step || null);
    document.title = (wide ? 'Whole history' : step ? step + '. ' + op.steps[step - 1].title : op.statement.short) + ' – ' + op.id + ' – fvdep';
    if (old) {
      scrollTo(0, 0);
      const row = log.querySelector('.row a[aria-current]');
      if (inRows && row) row.focus({ preventScroll: true }); else if (!log.contains(document.activeElement)) page.focus({ preventScroll: true });
    }
  }

  function go(by) {
    const { op, step } = read(), n = step + by;                 // the address: the page may still show the place before
    if (step !== 'all' && n >= 0 && n <= op.steps.length) location.hash = link(op, n);
  }

  function define(button) {
    const helper = place.op.statement.helpers.find(h => h.name === button.dataset.ref);
    definition.innerHTML = '<p>Definition of <code>' + esc(helper.name) + '</code></p>' + lean(place.op, helper.lean, helper.name) +
      '<button type="button" popovertarget="definition" popovertargetaction="hide">Close</button>';
    const r = button.getBoundingClientRect();
    if (!definition.matches(':popover-open')) definition.showPopover({ source: button });
    const w = definition.offsetWidth, h = definition.offsetHeight;
    definition.style.left = Math.max(12, Math.min(r.left, innerWidth - w - 12)) + 'px';
    definition.style.top = (r.bottom + h + 16 > innerHeight && r.top > h + 16 ? r.top - h - 8 : Math.min(r.bottom + 8, innerHeight - h - 8)) + 'px';
  }

  addEventListener('hashchange', show);
  addEventListener('resize', () => weave(false));
  document.fonts.ready.then(() => weave(false));

  addEventListener('keydown', e => {
    if (e.altKey || e.ctrlKey || e.metaKey || e.shiftKey || e.target.closest('input, pre, .scroll, [popover]')) return;
    if (e.key === 'ArrowRight') go(1); else if (e.key === 'ArrowLeft') go(-1);
  });
  addEventListener('change', e => {
    if (e.target.name === 'size') { size = e.target.value; drawSpeeds(place.op); weave(false); }
    if (e.target.name === 'view') {
      view = e.target.value;
      page.querySelector('.program').outerHTML = programBlock(place.op, histories.get(place.op.id), place.step);
      page.querySelector('[name="view"]:checked').focus({ preventScroll: true });
    }
  });
  addEventListener('click', e => {
    const button = e.target.closest('.ref');
    if (button) define(button);
    const thread = e.target.closest('.threads g');
    if (thread) location.hash = link(place.op, histories.get(place.op.id).threads[thread.dataset.thread].born);
  });

  // Follow one line: from the code to its thread, and from the thread to its code.
  page.addEventListener('pointerover', e => { const l = e.target.closest('[data-thread]'); follow(l ? l.dataset.thread : null); });
  page.addEventListener('pointerleave', () => follow(null));
  log.addEventListener('pointerover', e => {
    if (place.step !== 'all') return;
    const g = e.target.closest('.threads g'), note = log.querySelector('.thread'), step = e.target.closest('.row[data-step]');
    const t = g && histories.get(place.op.id).threads[g.dataset.thread];
    if (!g || !g.classList.contains('hot')) follow(g ? g.dataset.thread : null);
    light(t ? t.born : step && step.dataset.step !== '0' ? Number(step.dataset.step) : null);
    note.hidden = !g;
    if (!g) return;
    note.innerHTML = '<code>' + (lines(t.text.trim())[0].html) + '</code><span>Step ' + t.born + ' writes this line. ' + (t.died ? 'Step ' + t.died + ' removes it.' : 'It is still in the last step.') + '</span>';
    const area = note.parentNode.getBoundingClientRect();
    note.style.left = Math.min(e.clientX - area.left + 16, area.width - note.offsetWidth - 16) + 'px';
    note.style.top = e.clientY - area.top + 18 + 'px';
  });
  log.addEventListener('pointerleave', () => {
    if (place.step !== 'all') return;
    follow(null); light(null); log.querySelector('.thread').hidden = true;
  });
  log.addEventListener('focusin', e => {
    const step = place.step === 'all' && e.target.closest('.row[data-step]');
    if (step) light(Number(step.dataset.step) || null);
  });

  show();
})();
