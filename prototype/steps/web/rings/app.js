(function () {
  const esc = Lean.escape, fmt = Dial.format;
  const OPS = STEPS.operations;
  const $ = (id) => document.getElementById(id);
  const bar = $('bar'), stage = $('stage'), dial = $('dial'), reading = $('reading');
  const still = matchMedia('(prefers-reduced-motion: reduce)');

  const state = { op: OPS[0], at: 0, input: null, scale: 'log', hot: null, changes: false, angles: {} };

  const sizesOf = (op) => [...new Set(op.steps.flatMap((s) => Object.keys(s.speed || {})))].sort((a, b) => a - b);
  const bytes = (n) => Number(n).toLocaleString('en-US') + ' bytes';
  const count = (n, one, many) => n.toLocaleString('en-US') + ' ' + (n === 1 ? one : many || one + 's');
  const link = (op, at) => '#' + op.id + '/' + at;
  const stepOf = (op, n) => op.steps.find((s) => s.number === n);
  const last = (op) => op.steps[op.steps.length - 1].number;
  const ratio = (a, b) => (a != null && b ? a / b : null);

  function times(x) {
    if (x == null) return null;
    return x < 0.95 ? +x.toFixed(1) || +x.toFixed(2) : x < 10 ? +x.toFixed(1) : Math.round(x);
  }

  /* ---- address ---- */
  function read() {
    const [id, place] = decodeURIComponent(location.hash.slice(1)).split('/');
    const op = OPS.find((o) => o.id === id) || OPS[0];
    const n = place === 'all' ? 'all' : parseInt(place, 10);
    return { op, at: n === 'all' || stepOf(op, n) ? n : 0 };
  }

  function places(op) { return [0, ...op.steps.map((s) => s.number), 'all']; }
  function neighbour(delta) {
    const all = places(state.op), i = all.indexOf(state.at) + delta;
    return i >= 0 && i < all.length ? all[i] : null;
  }
  const nameOf = (at) => (at === 0 ? 'Statement' : at === 'all' ? 'All steps' : 'Step ' + at);

  /* ---- top bar ---- */
  function drawBar() {
    const { op, at } = state;
    const item = (href, label, on, cls, title) => '<a class="' + cls + (on ? ' on' : '') + '" href="' + href + '"' + (on ? ' aria-current="page"' : '') + (title ? ' title="' + esc(title) + '" aria-label="' + esc(title) + '"' : '') + '>' + esc(label) + '</a>';
    bar.innerHTML =
      '<span class="brand">fvdep</span>' +
      '<nav class="operations" aria-label="Operations">' + OPS.map((o) => item(link(o, 0), o.id, o === op, 'operation', '')).join('') + '</nav>' +
      '<nav class="places" aria-label="Places in ' + esc(op.id) + '">' +
      item(link(op, 0), 'Statement', at === 0, 'place', '') +
      op.steps.map((s) => item(link(op, s.number), s.number, at === s.number, 'place place-step', 'Step ' + s.number + ': ' + s.title)).join('') +
      item(link(op, 'all'), 'All steps', at === 'all', 'place', '') + '</nav>';
    for (const nav of bar.querySelectorAll('nav')) {
      const on = nav.querySelector('.on');
      if (on && nav.scrollWidth > nav.clientWidth) nav.scrollLeft = on.offsetLeft - nav.clientWidth / 2;
    }
  }

  /* ---- reading column ---- */
  const seal = '<svg class="icon" viewBox="0 0 16 16" aria-hidden="true"><circle cx="8" cy="8" r="7.5"/><path d="M4.4 8.3l2.5 2.7 4.7-5.6"/></svg>';
  const unsealed = '<svg class="icon icon-open" viewBox="0 0 16 16" aria-hidden="true"><circle cx="8" cy="8" r="6.8"/><path d="M8 4v5M8 11.2v.6"/></svg>';
  const proofMark = (status) => '<span class="proof ' + (status === 'proven' ? 'proven' : 'unproven') + '">' + (status === 'proven' ? seal + 'Proven' : unsealed + 'Not proven') + '</span>';
  const code = (text, marks) => '<pre class="lean" tabindex="0"><code>' + Lean.block(text, marks) + '</code></pre>';

  function exampleText(op) {
    const ex = op.example;
    if (!ex) return '';
    const word = { lt: 'the first version is lower', gt: 'the first version is higher', eq: 'both versions are equal' }[ex.result];
    return '<p class="example-text">' +
      (word ? 'Example: in <code>' + esc(ex.input) + '</code>, ' + word + '.<span class="band-only"> The band round the statement compares them part by part.</span>'
        : 'Example: <code>' + esc(ex.input) + '</code> gives <code>' + esc(ex.result) + '</code>.<span class="band-only"> The band round the statement shows the bits.</span>') + '</p>';
  }

  function statementView(op) {
    const st = op.statement, marks = st.clauses.map((c) => c.lean);
    const n = op.steps.length;
    return '<h1>' + esc(op.title) + '</h1>' +
      '<p class="lead">' + esc(st.says) + '</p>' +
      '<ul class="clauses">' + st.clauses.map((c, i) =>
        '<li data-clause="' + i + '"><p>' + esc(c.plain) + '</p><pre class="lean"><code>' + Lean.block(c.lean) + '</code></pre></li>').join('') + '</ul>' +
      '<h2>The whole statement in Lean</h2>' + code(st.lean + '\n\n' + st.correctLean, marks) +
      '<h2>Any number of programs, one result</h2>' +
      '<p>' + esc(st.only.plain) + '</p><p>' + proofMark(st.only.status) + '</p>' +
      '<details><summary>Show the theorem</summary>' + code('theorem ' + st.only.theorem + ' :\n    ' + st.only.statement.replace(/\n/g, '\n    ')) + '</details>' +
      '<h2>Words the statement uses</h2><div class="helpers">' + st.helpers.map((h) => '<details><summary><code>' + esc(h.name) + '</code></summary>' + code(h.lean) + '</details>').join('') + '</div>' +
      exampleText(op) +
      '<p class="source">The statement follows ' + esc(op.standard) + '. Its type is <code>' + esc(op.type) + '</code>.</p>' +
      turnPage(null, 1, 'Go to the simplest program' + (n > 1 ? ', step 1' : ''));
  }

  function speedCells(op, step) {
    const sizes = sizesOf(op);
    if (!sizes.length || !Object.keys(step.speed || {}).length) return '<p class="none">Not measured.</p>' ;
    const before = stepOf(op, step.number - 1);
    return '<div class="speeds" role="radiogroup" aria-label="Input size for the dial">' + sizes.map((size) => {
      const v = Dial.speedAt(step, size), b = before && Dial.speedAt(before, size), x = times(ratio(v, b));
      const compare = v != null && before ? (b == null ? 'Step ' + before.number + ' not measured' : x === 1 ? 'the same as step ' + before.number : x + ' times step ' + before.number) : '';
      return radio('speed-size', size, size === state.input,
        '<span class="size">' + bytes(size) + '</span><strong>' + (v == null ? 'Not measured' : fmt(v) + ' MB/s') + '</strong>' +
        '<span class="compare' + (x != null && x < 1 ? ' slower' : '') + '">' + compare + '</span>');
    }).join('') + '</div>';
  }

  function memory(step) {
    const m = step.speed && step.speed[state.input];
    return m ? '<p class="memory">On ' + bytes(state.input) + ', it takes ' + (m.milliseconds < 10 ? +m.milliseconds.toPrecision(2) : fmt(m.milliseconds)) + ' ms, and the whole process uses ' + fmt(m.memoryMiB) + ' MiB of memory.</p>' : '';
  }

  function radio(name, value, on, html) {
    return '<label class="choice"><input type="radio" name="' + name + '" value="' + value + '"' + (on ? ' checked' : '') + '><span class="face">' + html + '</span></label>';
  }

  /* Lines of the open program; removed lines keep the coloring of their own program. */
  function programLines(op, step) {
    const now = Lean.lines(step.code), before = stepOf(op, step.number - 1);
    /* The tape counts as the data does: comments and blank lines have no number. */
    const holds = Lean.counted(step.code), plain = holds.filter(Boolean).length !== step.lines;
    let tally = 0;
    const numbers = now.map((_, i) => (plain || holds[i] ? ++tally : 0));
    if (!step.change || !before) return now.map((html, i) => ({ kind: 'same', html, n: numbers[i] }));
    const old = Lean.lines(before.code);
    let i = 0, j = 0;
    return step.change.map((c) => {
      if (c.kind === 'removed') return { kind: 'removed', html: old[j++] ?? esc(c.text) };
      if (c.kind === 'same') j++;
      i++;
      return { kind: c.kind, html: now[i - 1] ?? esc(c.text), n: numbers[i - 1] };
    });
  }

  function program(op, step) {
    const rows = programLines(op, step);
    const added = rows.filter((r) => r.kind === 'added').length, removed = rows.filter((r) => r.kind === 'removed').length;
    const show = state.changes && step.change;
    const list = show ? rows : rows.filter((r) => r.kind !== 'removed');
    const head = step.change
      ? '<div class="switch" role="radiogroup" aria-label="Program view">' +
        radio('view', 'program', !show, 'Program') + radio('view', 'changes', show, 'Changes from step ' + (step.number - 1)) + '</div>' +
        '<p class="legend">' + (show ? count(removed, 'line') + ' out, ' + count(added, 'line') + ' in' : '<span class="swatch"></span>' + (added === 1 ? '1 line is new' : count(added, 'line') + ' are new') + ' in this step') + '</p>'
      : '';
    return (head ? '<div class="program-head">' + head + '</div>' : '') +
      '<pre class="lean program' + (show ? ' with-changes' : '') + '" tabindex="0" aria-label="Program of step ' + step.number + '"><code>' +
      list.map((r) => '<span class="line ' + r.kind + (r.n ? (r.n % 5 === 0 ? ' counted fifth' : ' counted') : '') + '"' + (r.n ? ' data-n="' + r.n + '"' : '') + '>' +
        (r.kind === 'added' ? '<span class="sign">+</span>' : r.kind === 'removed' ? '<span class="sign">−</span>' : '<span class="sign"> </span>') + (r.html || ' ') + '</span>').join('') +
      '</code></pre>';
  }

  function stepView(op, step) {
    const before = stepOf(op, step.number - 1);
    const more = before ? step.lines - before.lines : 0;
    const length = count(step.lines, 'line') + ' of code without comments' + (before ? (more === 0 ? ', the same as step ' : ', ' + Math.abs(more) + (more > 0 ? ' more than step ' : ' fewer than step ')) + before.number : '');
    const p = step.proof;
    return '<h1><span class="number">' + step.number + '</span>' + esc(step.title) + '</h1>' +
      '<p class="lead">' + esc(step.idea) + '</p>' +
      (op.note && op.steps.length === 1 ? '<p class="note">' + esc(op.note) + '</p>' : '') +
      '<dl class="facts">' +
      '<div><dt>Why</dt><dd>' + esc(step.why) + '</dd></div>' +
      '<div><dt>New to learn</dt><dd>' + esc(step.learn) + '</dd></div>' +
      '<div><dt>Length</dt><dd>' + length + '</dd></div>' +
      '<div class="speed-row"><dt>Speed</dt><dd>' + speedCells(op, step) + memory(step) + '</dd></div>' +
      '<div><dt>Proof</dt><dd><details class="inline"><summary>' + proofMark(p.status) + '<span class="more">' + (p.status === 'proven' ? 'A machine checked ' + count(p.lines, 'line') + ' of proof.' : 'No machine has checked this program.') + '</span><span class="open-word">Theorem</span></summary>' +
      code('theorem ' + p.theorem + ' :\n    ' + p.statement) + '</details></dd></div>' +
      '</dl>' + program(op, step) +
      turnPage(neighbour(-1), neighbour(1));
  }

  function turnPage(prev, next, label) {
    const a = (at, cls, text) => (at == null ? '<span></span>' : '<a class="turn ' + cls + '" href="' + link(state.op, at) + '">' + esc(text) + '</a>');
    const name = (at) => nameOf(at) + (typeof at === 'number' && at > 0 ? ': ' + stepOf(state.op, at).title : '');
    return '<nav class="turns" aria-label="Previous and next">' + a(prev, 'prev', prev == null ? '' : name(prev)) + a(next, 'next', label || (next == null ? '' : name(next))) + '</nav>';
  }

  function allView(op) {
    const size = state.input, sizes = sizesOf(op), first = op.steps.find((s) => Dial.speedAt(s, size) != null), end = op.steps[op.steps.length - 1];
    const v0 = first && Dial.speedAt(first, size), v1 = Dial.speedAt(end, size);
    const grown = first && end !== first
      ? 'From step ' + first.number + ' to step ' + end.number + ', the program becomes ' + times(end.lines / first.lines) + ' times as long and ' + (times(v1 / v0) === 1 ? 'keeps about the same speed' : times(v1 / v0) + ' times as fast') + ' on an input of ' + bytes(size) + '.'
      : '';
    return '<h1>' + (op.steps.length === 1 ? 'One step so far' : 'Farther out, farther round') + '</h1>' +
      (op.note ? '<p class="lead">' + esc(op.note) + '</p>' : '') +
      (grown ? '<p class="lead">' + grown + '</p>' : '') +
      '<div class="table"><table><thead>' +
      (sizes.length ? '<tr class="over"><td colspan="2"></td><th scope="colgroup" colspan="' + sizes.length + '" class="group">MB/s, by input size in bytes</th><td></td></tr>' : '') +
      '<tr><th scope="col">Step</th><th scope="col">Lines</th>' + sizes.map((z) => '<th scope="col"' + ' class="size' + (z === size ? ' chosen' : '') + '"><span class="unit">MB/s on </span>' + Number(z).toLocaleString('en-US') + '<span class="unit"> bytes</span></th>').join('') + '<th scope="col">Proof</th></tr></thead><tbody>' +
      op.steps.map((s) => {
        const before = stepOf(op, s.number - 1);
        return '<tr data-step="' + s.number + '"><th scope="row"><a href="' + link(op, s.number) + '"><span class="number">' + s.number + '</span>' + esc(s.title) + '</a></th>' +
          '<td>' + s.lines + '</td>' +
          sizes.map((z) => {
            const v = Dial.speedAt(s, z), slower = v != null && before && Dial.speedAt(before, z) > v;
            return '<td class="size' + (z === size ? ' chosen' : '') + (v == null ? ' none' : '') + '">' + (v == null ? 'not measured' : fmt(v)) + (slower ? '<span class="slower">below step ' + before.number + '</span>' : '') + '</td>';
          }).join('') +
          '<td>' + proofMark(s.proof.status) + '</td></tr>';
      }).join('') + '</tbody></table></div>' +
      (size ? '<p class="source">Measured on ' + esc(STEPS.measured.date) + ', on ' + esc(STEPS.measured.processor) + '.</p>' : '') +
      turnPage(neighbour(-1), null);
  }

  function drawReading() {
    const { op, at } = state;
    reading.className = at === 0 ? 'on-statement' : at === 'all' ? 'on-all' : 'on-step';
    reading.innerHTML = at === 0 ? statementView(op) : at === 'all' ? allView(op) : stepView(op, stepOf(op, at));
  }

  /* ---- dial ---- */
  const wide = () => innerWidth >= 980; /* as in rings.css */
  function dialSize() {
    const w = document.documentElement.clientWidth, h = innerHeight - bar.offsetHeight;
    if (!wide()) return Math.min(w - 32, typeof state.at === 'number' && state.at > 0 ? 340 : 400);
    const step = typeof state.at === 'number' && state.at > 0;
    const size = Math.max(step ? 350 : 410, w - 96 - (step ? 724 : 600));
    const room = size < 560 ? 130 : 28;
    return Math.round(Math.max(320, Math.min(size, h - room)));
  }

  function targets() {
    const scale = Dial.scaleOf(state.op, state.scale), out = {};
    for (const s of state.op.steps) {
      const v = Dial.speedAt(s, state.input);
      out[s.number] = v == null ? 0 : Math.max(0, scale.angle(v));
    }
    return out;
  }

  let frame = 0, size = 0;
  function paint() {
    const svg = dial.querySelector('svg');
    if (!svg) return;
    svg.innerHTML = Dial.draw({ op: state.op, size, input: state.input, scale: state.scale, here: state.at === 0 ? 'statement' : state.at, hot: state.hot, angles: state.angles });
    layTape();
  }

  function turnArcs() {
    const from = { ...state.angles }, to = targets();
    cancelAnimationFrame(frame);
    if (still.matches) { state.angles = to; paint(); return; }
    const start = performance.now(), length = 620;
    const tick = (now) => {
      const t = Math.min(1, (now - start) / length), e = 1 - (1 - t) ** 3;
      for (const k in to) state.angles[k] = (from[k] ?? 0) + (to[k] - (from[k] ?? 0)) * e;
      paint();
      if (t < 1) frame = requestAnimationFrame(tick);
    };
    frame = requestAnimationFrame(tick);
  }

  /* The open ring runs on as a line to the reading column and becomes its left edge. */
  function tapePath() {
    const step = stepOf(state.op, state.at);
    if (!step) return '';
    const g = Dial.geometry(size), r = g.radius(step.lines), c = g.c;
    const a = dial.querySelector('svg').getBoundingClientRect(), b = reading.getBoundingClientRect();
    if (wide()) {
      const top = c - r;
      return 'M' + c + ' ' + top + 'A' + r + ' ' + r + ' 0 1 1 ' + (c - 0.01) + ' ' + top + 'H' + (b.left - a.left + 1);
    }
    return 'M' + (c - r) + ' ' + c + 'A' + r + ' ' + r + ' 0 1 1 ' + (c - r) + ' ' + (c + 0.01) + 'V' + (size + 8) + 'H' + (b.left - a.left + 1) + 'V' + (b.top - a.top);
  }
  function layTape() {
    const tape = dial.querySelector('.tape');
    if (tape) tape.setAttribute('d', tapePath());
  }

  function unroll() {
    if (still.matches || !dial.querySelector('.tape')) return;
    const tape = dial.querySelector('.tape');
    const g = Dial.geometry(size), ring = 2 * Math.PI * g.radius(stepOf(state.op, state.at).lines);
    const total = tape.getTotalLength();
    tape.style.strokeDasharray = total + ' ' + total;
    tape.animate([{ strokeDashoffset: total - ring }, { strokeDashoffset: 0 }], { duration: 260, easing: 'ease-in' }).onfinish = () => { tape.style.strokeDasharray = ''; };
    const sheet = reading.querySelector('.program');
    if (sheet) sheet.animate([{ clipPath: 'inset(0 0 100% 0)' }, { clipPath: 'inset(0 0 0 0)' }], { duration: 520, delay: 200, easing: 'cubic-bezier(.3,0,.2,1)', fill: 'backwards' });
  }

  function choices() {
    const op = state.op, sizes = sizesOf(op);
    if (!sizes.length) return '<div class="dial-note corner bl">No speed is measured <br>for this operation.</div>';
    const quarter = Math.round(10 ** (Dial.turnDecades / 4)), even = Dial.evenTurn(op) / 4;
    return '<div class="corner bl" role="radiogroup" aria-labelledby="lab-size"><span class="label" id="lab-size">Input size</span>' +
      sizes.map((s) => radio('dial-size', s, s === state.input, bytes(s))).join('') + '</div>' +
      '<div class="corner br" role="radiogroup" aria-labelledby="lab-scale"><span class="label" id="lab-scale">A quarter turn is</span>' +
      radio('dial-scale', 'log', state.scale === 'log', quarter + ' times the speed') + radio('dial-scale', 'even', state.scale === 'even', fmt(even) + ' MB/s more') + '</div>';
  }

  function describe() {
    const op = state.op;
    return 'Dial of ' + op.id + '. In the centre: ' + op.statement.short + ' Round it, one ring for each program. ' +
      op.steps.map((s) => { const v = Dial.speedAt(s, state.input); return 'Step ' + s.number + ': ' + count(s.lines, 'line') + ', ' + (v == null ? 'speed not measured' : fmt(v) + ' MB/s'); }).join('. ') + '.';
  }

  function drawDial() {
    size = dialSize();
    const g = Dial.geometry(size);
    dial.className = (g.compact ? 'compact' : 'full') + (typeof state.at === 'number' && state.at > 0 ? ' for-step' : '');
    document.body.classList.toggle('small-dial', g.compact);
    dial.style.setProperty('--size', size + 'px');
    dial.innerHTML = '<div class="plate-box"><svg width="' + size + '" height="' + size + '" viewBox="0 0 ' + size + ' ' + size + '" role="img" aria-label="' + esc(describe()) + '"></svg><div class="tip" hidden></div></div>' +
      '<figcaption><div class="corner tl"><p>' + (state.op.steps.every((s) => s.proof.status === 'proven')
        ? seal + 'Each ring is a program, <br>proven to do what <br>the centre says.' : 'Each ring is a program. <br>' + seal + 'is proven to do <br>what the centre says.') + '</p></div>' +
      '<div class="corner tr"><p>Farther out is longer.</p><p>Farther round is faster.</p></div>' + choices() + '</figcaption>';
    paint();
  }

  /* ---- everything ---- */
  function show(first) {
    const next = read();
    const changed = next.op !== state.op, kind = (at) => (at === 0 ? 's' : at === 'all' ? 'a' : 'p');
    const sameKind = !changed && kind(next.at) === kind(state.at);
    const old = dial.querySelector('svg') && dial.querySelector('svg').getBoundingClientRect();
    cancelAnimationFrame(frame);
    state.op = next.op; state.at = next.at; state.hot = null;
    const sizes = sizesOf(state.op);
    if (!sizes.includes(state.input)) state.input = sizes.includes('1000000') ? '1000000' : sizes[sizes.length - 1] || null;
    state.angles = targets();
    document.title = state.op.id + ', ' + nameOf(state.at).toLowerCase();
    const focus = document.activeElement, inBar = bar.contains(focus), inReading = reading.contains(focus) && focus !== reading;
    drawBar(); drawReading(); drawDial();
    const again = inBar ? bar.querySelector('.places .on') : inReading ? reading : null;
    if (again) again.focus({ preventScroll: true });
    if (!first && (!sameKind || !wide())) scrollTo(0, 0);
    if (!first && old && !sameKind && !changed && !still.matches && wide()) {
      const svg = dial.querySelector('svg'), now = svg.getBoundingClientRect();
      if (now.width !== old.width) svg.animate([{ transform: 'translate(' + (old.left - now.left) + 'px,' + (old.top - now.top) + 'px) scale(' + old.width / now.width + ')' }, { transform: 'none' }], { duration: 260, easing: 'ease-out' });
    }
    if (!first) unroll();
    layTape();
  }

  function setInput(value) {
    state.input = value;
    keepFocus(() => { drawReadingInPlace(); drawChoices(); });
    turnArcs();
  }
  function drawReadingInPlace() {
    const y = scrollY, open = [...reading.querySelectorAll('details')].map((d) => d.open);
    drawReading();
    reading.querySelectorAll('details').forEach((d, i) => { d.open = !!open[i]; });
    scrollTo(0, y);
  }
  function drawChoices() {
    for (const c of dial.querySelectorAll('input')) c.checked = c.name === 'dial-size' ? c.value === state.input : c.value === state.scale;
    dial.querySelector('svg').setAttribute('aria-label', describe());
  }
  function keepFocus(work) {
    const f = document.activeElement, key = f && f.name ? 'input[name="' + f.name + '"][value="' + f.value + '"]' : null;
    work();
    const again = key && document.querySelector(key);
    if (again) again.focus({ preventScroll: true });
  }

  document.addEventListener('change', (e) => {
    const { name, value } = e.target;
    if (name === 'dial-size' || name === 'speed-size') setInput(value);
    if (name === 'dial-scale') { state.scale = value; turnArcs(); }
    if (name === 'view') { state.changes = value === 'changes'; keepFocus(drawReadingInPlace); }
  });

  document.addEventListener('keydown', (e) => {
    if (e.altKey || e.ctrlKey || e.metaKey || e.shiftKey || (e.key !== 'ArrowLeft' && e.key !== 'ArrowRight')) return;
    const f = document.activeElement;
    if (f && (f.type === 'radio' || (f.scrollWidth > f.clientWidth + 1 && f.matches('pre')))) return;
    const to = neighbour(e.key === 'ArrowRight' ? 1 : -1);
    if (to != null) { e.preventDefault(); location.hash = link(state.op, to); }
  });

  /* pointer on the dial */
  function where(e) {
    const box = dial.querySelector('svg').getBoundingClientRect();
    return { x: e.clientX - box.left, y: e.clientY - box.top };
  }
  function setHot(hot, point) {
    const tip = dial.querySelector('.tip');
    const step = typeof hot === 'number' ? stepOf(state.op, hot) : null;
    if (hot !== state.hot) { state.hot = hot; paint(); }
    dial.classList.toggle('pointing', hot != null);
    if (!tip) return;
    tip.hidden = !step || !point;
    if (step && point) {
      const v = Dial.speedAt(step, state.input);
      tip.innerHTML = '<strong>' + step.number + ' ' + esc(step.title) + '</strong><span>' + count(step.lines, 'line') + ', ' + (v == null ? 'speed not measured' : fmt(v) + ' MB/s') + '</span>';
      const w = tip.offsetWidth, h = tip.offsetHeight;
      tip.style.left = Math.max(0, Math.min(size - w, point.x + 14)) + 'px';
      tip.style.top = (point.y + 18 + h > size ? point.y - h - 12 : point.y + 18) + 'px';
    }
  }
  dial.addEventListener('pointermove', (e) => {
    if (e.pointerType === 'touch' || !e.target.closest('.plate-box')) return;
    const p = where(e); setHot(Dial.hit(state.op, size, p.x, p.y), p);
  });
  dial.addEventListener('pointerleave', () => setHot(null));
  dial.addEventListener('click', (e) => {
    if (!e.target.closest('.plate-box')) return;
    const p = where(e), hit = Dial.hit(state.op, size, p.x, p.y);
    if (hit != null) location.hash = link(state.op, hit === 'statement' ? 0 : hit);
  });

  /* table rows and clauses point at their other half */
  reading.addEventListener('pointerover', (e) => {
    const row = e.target.closest('tr[data-step]'), clause = e.target.closest('[data-clause]');
    if (state.at === 'all') setHot(row ? +row.dataset.step : null);
    for (const m of reading.querySelectorAll('[data-clause]')) m.classList.toggle('lit', !!clause && m.dataset.clause === clause.dataset.clause);
  });
  reading.addEventListener('pointerleave', () => { if (state.at === 'all') setHot(null); for (const m of reading.querySelectorAll('.lit')) m.classList.remove('lit'); });
  reading.addEventListener('focusin', (e) => { const row = e.target.closest('tr[data-step]'); if (row) setHot(+row.dataset.step); });
  reading.addEventListener('focusout', (e) => { if (e.target.closest('tr[data-step]')) setHot(null); });

  addEventListener('hashchange', () => show(false));
  let wait = 0;
  addEventListener('resize', () => { clearTimeout(wait); wait = setTimeout(() => { drawDial(); }, 60); });

  show(true);
  if (document.fonts) document.fonts.load('16px "Rings Engraved"').then(() => { drawDial(); });
})();
