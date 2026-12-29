/* Places, controls and text. The address names the place: #<operation>/<step>, step 0 = the statement, all = every step. */
(function () {
  const { escape: e } = Lean;
  const { num, speedText } = Ground;
  const data = window.STEPS;
  const $ = (id) => document.getElementById(id);
  const main = $('main'), ground = $('ground'), place = $('place'), tip = $('tip'), news = $('news');
  const models = new Map(data.operations.map((op) => [op.id, Layers.read(op)]));
  const sizesOf = (op) => [...new Set(op.steps.flatMap((s) => Object.keys(s.speed)))].sort((a, b) => a - b);
  const state = { op: data.operations[0].id, step: 0, age: null, size: '1000000', view: 'program', back: {} };

  const style = document.createElement('style');
  style.textContent = Rock.styles(Array.from({ length: Math.max(...data.operations.map((o) => o.steps.length)) }, (_, i) => i + 1));
  document.head.append(style);

  const richest = data.operations.reduce((a, b) => (b.steps.length > a.steps.length ? b : a));
  const plural = (n, word) => num(n) + ' ' + word + (n === 1 ? '' : 's');
  const hash = (op, step) => '#' + op + (step === undefined ? '' : '/' + step);
  const icon = {
    proven: '<svg class="icon" viewBox="0 0 16 16" aria-hidden="true"><circle cx="8" cy="8" r="7.5"/><path d="M4.4 8.3l2.5 2.5 4.8-5.4"/></svg>',
    open: '<svg class="icon" viewBox="0 0 16 16" aria-hidden="true"><circle class="ring" cx="8" cy="8" r="6.5"/></svg>',
    back: '<svg class="arrow" viewBox="0 0 10 16" aria-hidden="true"><path d="M8 2L2 8l6 6"/></svg>',
    next: '<svg class="arrow" viewBox="0 0 10 16" aria-hidden="true"><path d="M2 2l6 6-6 6"/></svg>',
  };
  const status = (s) => '<span class="status" data-status="' + e(s) + '">' + (s === 'proven' ? icon.proven : icon.open) + (s === 'proven' ? 'Proven' : 'Not proven: ' + e(s)) + '</span>';
  const rock = (age, body = age) => '<span class="rock" data-age="' + age + '"><b>' + body + '</b></span>';
  const lean = (code, links) => '<pre class="lean" tabindex="0"><code>' + Lean.highlight(code, links).join('\n') + '</code></pre>';

  /* ---- Ground ---- */

  function sizeControl(op) {
    const sizes = sizesOf(op);
    if (!sizes.length) return '<div class="no-speed"><p>Nobody has measured the speed of this program.</p>' + (op.note ? '<p class="note">' + e(op.note) + '</p>' : '') +
      (richest !== op ? '<p><a href="' + hash(richest.id, 'all') + '">See an operation with ' + richest.steps.length + ' steps</a></p>' : '') + '</div>';
    return '<fieldset class="sizes"><legend>Input</legend>' + sizes.map((s) =>
      '<label><input type="radio" name="size" value="' + s + '" data-focus="size-' + s + '"' + (s === state.size ? ' checked' : '') + '><span>' + num(+s) + '</span></label>').join('') + '<span class="unit">bytes</span></fieldset>';
  }

  function growth(model) {
    const first = model.op.steps[0], last = model.op.steps.at(-1);
    if (first === last) return 'One step so far: ' + plural(first.lines, 'line');
    const lines = (last.lines / first.lines).toFixed(1);
    const a = first.speed[state.size], b = last.speed[state.size];
    return 'From step ' + first.number + ' to step ' + last.number + ': ' + lines + ' times the lines' + (a && b ? ', ' + num(Math.round(b.megabytesPerSecond / a.megabytesPerSecond)) + ' times the speed' : '');
  }

  function drawGround(model) {
    const op = model.op;
    const all = state.step === 'all';
    const sizes = sizesOf(op);
    const wideHead = all
      ? '<div class="ground-head"><h1 tabindex="-1">' + growth(model) + '</h1>' + (sizes.length ? '<p class="basis">' + (op.steps[0].speed[state.size] ? 'Speed for' : 'Step ' + op.steps[0].number + ' was not measured with') + ' an input of ' + num(+state.size) + ' bytes.</p>' : '') + '</div>'
      : '';
    const title = all ? '' : '<h2>Speed and size</h2>';
    const link = all
      ? '<a class="switch" data-focus="switch" href="' + hash(op.id, state.back[op.id] || 0) + '">Back to ' + (state.back[op.id] ? 'step ' + state.back[op.id] : 'the statement') + '</a>'
      : '<a class="switch" data-focus="switch" href="' + hash(op.id, 'all') + '">All steps</a>';
    ground.innerHTML = wideHead + '<div class="ground-bar">' + title + (all ? sizeControl(op) + (op.steps.length > 1 ? '<p class="chosen">' + (state.age ? Layers.story(model, state.age) + ' <button type="button" data-choose-age="' + state.age + '">Show all layers</button>' : 'Choose a layer to follow its lines.') + '</p>' : '') + link : link + sizeControl(op)) + '</div><div class="plot"></div>' +
      '<a class="bedrock" data-focus="bedrock" href="' + hash(op.id, 0) + '"' + (state.step === 0 ? ' aria-current="page"' : '') + '><b>Statement</b> <span>' + e(op.statement.short) + '</span></a>';
    const plot = ground.querySelector('.plot');
    const box = plot.getBoundingClientRect();
    const wide = all && box.width > 900;
    const chart = Ground.draw({ model, width: Math.round(box.width), height: Math.round(box.height), wide, current: state.step, age: state.age, size: state.size, sizes });
    plot.innerHTML = chart.svg + chart.steps.map(({ step, x, surface, lines }) => {
      const v = step.speed[state.size]?.megabytesPerSecond;
      const label = 'Step ' + step.number + ': ' + step.title + '. ' + plural(step.lines, 'line') + (v ? ', ' + speedText(v) + ' megabytes per second' : '') + '.';
      const w = wide ? Math.min(chart.spacing - 10, 190) : Math.min(chart.spacing, 60);
      return '<a class="step' + (wide ? ' wide' : '') + '" data-focus="core-' + step.number + '" href="' + hash(op.id, step.number) + '" aria-label="' + e(label) + '" data-tip="' + e(label) + '"' + (state.step === step.number ? ' aria-current="page"' : '') +
        ' style="left:' + (x - w / 2).toFixed(1) + 'px;width:' + w.toFixed(1) + 'px;--surface:' + (box.height - surface).toFixed(1) + 'px;--core:' + chart.core.toFixed(1) + 'px"><span class="flag"><b>' + step.number + '</b>' + (wide ? '<span>' + e(step.title) + '</span>' : '') + '</span></a>';
    }).join('');
  }

  /* ---- Layers ---- */

  function layerList(model, index, tell = true) {
    const shown = model.ages.slice(0, index + 1).reverse();
    const chosen = state.age && model.ages.find((a) => a.number === state.age);
    return '<ul class="layers">' + shown.map((a) => {
      const left = a.left[index];
      return '<li><button type="button" data-choose-age="' + a.number + '" data-focus="age-' + a.number + '" aria-pressed="' + (state.age === a.number) + '"' + (left ? '' : ' class="gone"') + '>' +
        rock(a.number) + '<span class="layer-name">' + e(a.title) + '</span><span class="left">' + (left ? left + (left < a.wrote ? ' of ' + a.wrote : '') : 'none left') + '</span></button></li>';
    }).join('') + '</ul>' + (!tell || model.ages.length === 1 ? '' : chosen ? '<p class="story">' + Layers.story(model, chosen.number) + '</p>' : '<p class="story">Choose a layer to follow its lines through all steps.</p>');
  }

  function rowsHtml(rows, last) {
    return rows.map((r, i) => {
      const prev = rows[i - 1], next = rows[i + 1];
      const blank = r.kind === 'blank' && r.state !== 'removed';
      const joins = (o) => o && o.kind !== 'blank' && (o.state === 'removed') === (r.state === 'removed');
      const starts = !joins(prev) || prev.age !== r.age;
      const seam = starts && joins(prev) && r.kind !== 'blank';
      const cls = ['row', r.state, blank ? 'blank' : '', !joins(prev) ? 'cap' : '', !joins(next) ? 'foot' : '', seam ? 'contact' : '',
        state.age && state.age !== r.age ? 'off' : '', r.age === last && r.state !== 'removed' ? 'new' : ''].filter(Boolean).join(' ');
      const sign = r.kind === 'blank' ? '<i class="sign"></i>' : r.state === 'added' ? '<i class="sign">+</i>' : r.state === 'removed' ? '<i class="sign">−</i>' : '<i class="sign"></i>';
      const indent = r.text.length - r.text.trimStart().length;
      return '<div class="' + cls + '" data-age="' + r.age + '"><span class="seg" data-choose-age="' + r.age + '">' + (starts && !blank && r.kind !== 'blank' ? '<b title="Written in step ' + r.age + '">' + r.age + '</b>' : '') + '</span>' + sign +
        '<code style="--indent:' + indent + '">' + (r.html || ' ') + '</code></div>';
    }).join('');
  }

  /* ---- Pages ---- */

  function pager(model) {
    const steps = model.op.steps;
    const at = steps.findIndex((s) => s.number === state.step);
    const link = (step, text, dir, title) => '<a data-focus="' + dir + '" href="' + hash(model.op.id, step) + '"' + ' title="' + e((title ? title + ', ' : '') + (dir === 'next' ? 'right' : 'left') + ' arrow key') + '" aria-keyshortcuts="' + (dir === 'next' ? 'ArrowRight' : 'ArrowLeft') + '">' + (dir === 'back' ? icon.back : '') + '<span>' + text + '</span>' + (dir === 'next' ? icon.next : '') + '</a>';
    if (state.step === 0) return '<nav class="pager" aria-label="Steps">' + link(steps[0].number, 'Start with step ' + steps[0].number, 'next') + '</nav>';
    const back = at === 0 ? link(0, 'Statement', 'back') : link(steps[at - 1].number, 'Step ' + steps[at - 1].number, 'back', steps[at - 1].title);
    const after = steps[at + 1];
    const next = after ? link(after.number, 'Step ' + after.number, 'next', after.title) : steps.length > 1 ? link('all', 'All steps', 'next') : '';
    return '<nav class="pager" aria-label="Steps">' + back + next + '</nav>';
  }

  function compareText(ratio, step) {
    const r = ratio < 10 ? ratio.toFixed(1) : num(Math.round(ratio));
    if (ratio < 0.95) return '<strong class="slower">Slower than step ' + step + ': ' + r + ' times its speed</strong>';
    return r + ' times step ' + step;
  }

  function facts(model, at) {
    const step = model.op.steps[at], prev = model.op.steps[at - 1], first = model.op.steps[0];
    const out = [];
    const more = prev ? step.lines - prev.lines : 0;
    out.push(['Size', '<b class="big">' + plural(step.lines, 'line') + '</b>' + (prev ? '<span>' + (more === 0 ? 'the same as step ' : Math.abs(more) + (more > 0 ? ' more than step ' : ' fewer than step ')) + prev.number + '</span>' : '')]);
    const s = step.speed[state.size];
    if (s) {
      const v = s.megabytesPerSecond;
      const lines = [];
      if (at > 0 && prev.speed[state.size]) lines.push(compareText(v / prev.speed[state.size].megabytesPerSecond, prev.number));
      if (at > 1 && first.speed[state.size]) lines.push(compareText(v / first.speed[state.size].megabytesPerSecond, first.number));
      out.push(['Speed', '<b class="big">' + speedText(v) + ' MB per second</b><span>for ' + num(+state.size) + ' bytes</span>' + lines.map((l) => '<span>' + l + '</span>').join('')]);
      out.push(['Cost', '<span>' + s.milliseconds + ' ms, ' + s.memoryMiB + ' MiB of memory for the whole process</span>']);
    } else out.push(['Speed', '<span>' + (Object.keys(step.speed).length ? 'Not measured for an input of ' + num(+state.size) + ' bytes.' : 'Nobody has measured it.') + '</span>']);
    out.push(['Data', '<span>' + e(step.data[0].toUpperCase() + step.data.slice(1)) + '</span>']);
    return '<dl class="facts">' + out.map(([k, v]) => '<div><dt>' + k + '</dt><dd>' + v + '</dd></div>').join('') + '</dl>';
  }

  function stepPage(model) {
    const at = model.op.steps.findIndex((s) => s.number === state.step);
    const { step, rows, change, added, removed } = model.programs[at];
    const prev = model.op.steps[at - 1];
    const view = prev ? state.view : 'program';
    const missing = state.age && !(model.ages.find((a) => a.number === state.age)?.left[at]);
    const views = prev ? '<fieldset class="views"><legend class="hidden">Show</legend>' +
      [['program', 'Whole program'], ['change', 'Change from step ' + prev.number]].map(([v, t]) => '<label><input type="radio" name="view" value="' + v + '" data-focus="view-' + v + '"' + (view === v ? ' checked' : '') + '><span>' + t + '</span></label>').join('') + '</fieldset>' +
      '<p class="count"><span>+' + added + '</span> <span>−' + removed + '</span> ' + (added + removed === 1 ? 'line' : 'lines') + '</p>' : '';
    return '<header class="step-head"><h1 tabindex="-1">' + rock(step.number) + '<span><span class="hidden">Step ' + step.number + ': </span>' + e(step.title) + '</span></h1>' + pager(model) + '</header>' +
      '<div class="step-body"><section class="notes" aria-label="About this step"><p class="idea">' + e(step.idea) + '</p><p>' + e(step.why) + '</p>' +
      '<p class="learn"><b>New to learn</b> ' + e(step.learn) + '</p></section>' +
      '<section class="face" aria-label="Program"><div class="face-bar">' + views + '</div>' +
      (missing ? '<p class="missing">' + (state.age > step.number ? 'Step ' + state.age + ' comes later. It has no line in this program.' : 'No line of step ' + state.age + ' is left in this program.') + ' <button type="button" data-choose-age="' + state.age + '">Show all layers</button></p>' : '') +
      '<div class="rows ' + view + '" tabindex="0" role="region" aria-label="Lean code of step ' + step.number + '"><div class="rows-in">' + rowsHtml(view === 'change' ? change : rows, step.number) + '</div></div>' +
      '<details class="rest" data-status="' + e(step.proof.status) + '"><summary data-focus="proof">' + status(step.proof.status) + '<span>' + (step.proof.status === 'proven' ? 'A machine checked that this program meets the statement. The proof has ' + plural(step.proof.lines, 'line') + '.' : 'The proof of this program is not complete.') + '</span></summary>' +
      '<p>Theorem <code>' + e(step.proof.theorem) + '</code></p>' + lean(step.proof.statement) + '</details>' + borrowed(model.op, step) + '</section>' +
      '<section class="side" aria-label="Layers, size and speed">' + '<h2>Layers in this program <span>lines</span></h2>' + layerList(model, at) + facts(model, at) + '</section></div>' + measured(model.op);
  }

  const measured = (op) => (sizesOf(op).length ? '<p class="measured">Speed measured on ' + e(data.measured.processor) + ', on ' + e(data.measured.date) + '. The number of lines leaves out blank lines and comments.</p>' : '<p class="measured">The number of lines leaves out blank lines and comments.</p>');

  /* Signs of the clauses, in words, for a reader who does not know Lean. */
  const SIGNS = [['∃', 'there is'], ['∀', 'for every'], ['∧', 'and'], ['∨', 'or'], ['↔', 'exactly when'], ['∣', 'divides'], ['++', 'joined to'], ['≠', 'is not'], ['[]', 'an empty list']];

  function bitsFigure(op) {
    const { bytes, input, result } = op.example;
    if (!bytes) return '';
    const text = op.type.startsWith('List UInt8') ? result : input;
    const word = op.type.startsWith('List UInt8') ? input : result;
    const bits = bytes.map((b) => b.toString(2).padStart(8, '0')).join('');
    const groups = bits.match(/.{1,6}/g).map((g) => parseInt(g.padEnd(6, '0'), 2));
    const alphabet = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
    if (groups.map((g) => alphabet[g]).join('') !== text || bits.length % 6) return '';
    return '<figure class="bits"><figcaption>Example: the bytes of “' + e(word) + '” and the text “' + e(text) + '” are the same bits.</figcaption><div class="bits-scroll"><div class="bits-grid" style="--n:' + bits.length + '">' +
      bytes.map((b, i) => '<span class="byte">' + e(word[i]) + ' <small>byte ' + b + '</small></span>').join('') +
      [...bits].map((b, i) => '<span class="bit' + (Math.floor(i / 8) % 2 ? ' odd' : '') + (i % 6 === 0 ? ' cut' : '') + '">' + b + '</span>').join('') +
      groups.map((g) => '<span class="six">' + alphabet[g] + ' <small>number ' + g + '</small></span>').join('') + '</div></div></figure>';
  }

  function versionsFigure(op) {
    const [a, b] = (op.example.input || '').split(' and ');
    const words = { lt: 'lower than', gt: 'higher than', eq: 'equal to' };
    if (op.example.bytes || !b || !words[op.example.result]) return '';
    const parts = [a, b].map((v) => v.split(/[.-]/));
    const first = parts[0].findIndex((p, i) => p !== parts[1][i]);
    return '<figure class="versions"><figcaption>Example: ' + e(a) + ' is ' + words[op.example.result] + ' ' + e(b) + '.</figcaption><div>' +
      parts.map((v) => '<p>' + v.map((p, i) => '<span class="part' + (i === first ? ' first' : '') + '">' + e(p) + '</span>').join('') + '</p>').join('') + '</div><p class="point" style="--at:' + first + '">The first difference</p></figure>';
  }

  const helperBox = (h, links) => '<details class="helper" id="helper-' + e(h.name) + '"><summary>' + e(h.name) + '</summary>' + lean(h.lean, links) + '</details>';

  /* A program can use definitions of the statement: they stand below it. */
  function borrowed(op, step) {
    const code = step.code.replace(/\/-[\s\S]*?-\//g, '');
    const own = new Set(step.definitions);
    const used = op.statement.helpers.filter((h) => !own.has(h.name) && new RegExp('(^|[^\\w.])' + h.name + '(?![\\w])').test(code));
    return used.length ? '<section class="borrowed"><h2>' + (used.length === 1 ? 'A name' : 'Names') + ' from the statement</h2>' + used.map((h) => helperBox(h)).join('') + '</section>' : '';
  }

  function statementPage(model) {
    const op = model.op, st = op.statement;
    const links = new Set(st.helpers.map((h) => h.name));
    const clauses = st.clauses.map((c) => c.lean).join('\n');
    const signs = SIGNS.filter(([s]) => clauses.includes(s) && !st.clauses.some((c) => c.lean.trim() === s));
    const helper = (h) => helperBox(h, new Set([...links].filter((n) => n !== h.name)));
    return '<header class="statement-head"><p class="subject">' + e(op.title) + '. Standard: ' + e(op.standard) + '.</p>' + pager(model) + '</header>' +
      '<h1 tabindex="-1">' + e(st.short) + '</h1><p class="says">' + e(st.says) + '</p>' + (bitsFigure(op) || versionsFigure(op)) +
      '<section class="clauses" aria-label="The statement in words and in Lean"><div class="clause heads"><h2>In words</h2><h2>In Lean</h2></div>' +
      st.clauses.map((c) => '<div class="clause"><p>' + e(c.plain) + '</p>' + lean(c.lean, links) + '</div>').join('') +
      (signs.length ? '<p class="signs">' + signs.map(([s, w]) => '<span><code>' + e(s) + '</code> ' + w + '</span>').join('') + '</p>' : '') + '</section>' +
      '<section class="only"><p>' + status(st.only.status) + '</p><div><p>' + e(st.only.plain) + '</p><details><summary>Show the theorem</summary><p><code>' + e(st.only.theorem) + '</code></p>' + lean(st.only.statement) + '</details></div>' +
      (st.library ? '<p>' + status(st.library.status) + '</p><div><p>' + e(st.library.plain) + '</p><details><summary>Show the theorem</summary><p>Published specification <code>' + e(st.library.id) + '</code></p><p><code>' + e(st.library.theorem) + '</code></p>' + lean(st.library.statement) + '</details></div>' : '') + '</section>' +
      '<section class="full"><h2>The full text in Lean</h2>' + lean(st.lean, links) + lean(st.correctLean, new Set([...links, st.relation])) + '</section>' +
      '<section class="helpers"><h2>Names in the statement</h2><p>Each name has a short definition.</p>' + st.helpers.map(helper).join('') + '</section>';
  }

  function allPage(model) {
    const op = model.op;
    const last = model.programs.length - 1;
    const cell = (step, size) => (step.speed[size] ? speedText(step.speed[size].megabytesPerSecond) : '<span class="none">not measured</span>');
    const sizes = sizesOf(op);
    const tray = (p) => '<a class="tray" data-focus="tray-' + p.step.number + '" href="' + hash(op.id, p.step.number) + '" aria-label="Step ' + p.step.number + ': ' + e(p.step.title) + '"><span class="lines">' +
      p.rows.map((r) => {
        const indent = r.text.length - r.text.trimStart().length;
        return '<i data-age="' + r.age + '" class="' + (r.kind === 'blank' ? 'blank' : '') + (state.age && state.age !== r.age ? ' off' : '') + '" style="margin-left:' + indent + '%;width:' + Math.max(0, r.text.length - indent) + '%"></i>';
      }).join('') + '</span><span class="tray-name">Step ' + p.step.number + '</span></a>';
    return '<div class="all-body"><section><h2>Layers in ' + (last ? 'step ' + op.steps[last].number : 'this program') + ' <span>lines</span></h2>' + layerList(model, last, false) + '</section>' +
      '<section><h2>Every program from its first line to its last <span>one bar for each line</span></h2><div class="trays">' + model.programs.map(tray).join('') + '</div></section></div>' +
      '<section class="table"><h2>The numbers</h2><div class="table-scroll" tabindex="0" role="region" aria-label="Numbers of all steps"><table><thead><tr><th scope="col">Step</th><th scope="col">Lines</th>' +
      sizes.map((s) => '<th scope="col">MB per second<br>' + num(+s) + ' bytes</th>').join('') + (sizes.length ? '<th scope="col">Times the speed<br>of step 1</th>' : '') + '<th scope="col">Lines of proof</th><th scope="col">Proof</th></tr></thead><tbody>' +
      op.steps.map((s) => '<tr><th scope="row"><a href="' + hash(op.id, s.number) + '">' + rock(s.number) + '<span>' + e(s.title) + '</span></a></th><td>' + s.lines + '</td>' + sizes.map((z) => '<td>' + cell(s, z) + '</td>').join('') + (sizes.length ? '<td>' + (s.timesFirst ?? '') + '</td>' : '') + '<td>' + s.proof.lines + '</td><td>' + status(s.proof.status) + '</td></tr>').join('') +
      '</tbody></table></div></section>' + measured(op);
  }

  /* ---- Navigation ---- */

  function readAddress() {
    const [id, step] = decodeURIComponent(location.hash.slice(1)).split('/');
    const model = models.get(id) || models.get(data.operations[0].id);
    state.op = model.op.id;
    const n = Number(step);
    state.step = step === 'all' ? 'all' : model.op.steps.some((s) => s.number === n) ? n : 0;
    if (state.age > model.op.steps.length) state.age = null;
    if (state.step !== 'all') state.back[state.op] = state.step;
    return model;
  }

  function render() {
    const model = models.get(state.op);
    const key = document.activeElement?.dataset?.focus;
    tip.hidden = true;
    main.dataset.view = state.step === 0 ? 'statement' : state.step === 'all' ? 'all' : 'step';
    $('operations').innerHTML = data.operations.map((op) => '<a href="' + hash(op.id) + '" data-focus="op-' + op.id + '"' + (op.id === state.op ? ' aria-current="true"' : '') + '><b>' + e(op.id) + '</b><span>' + e(op.title) + '</span></a>').join('');
    place.innerHTML = state.step === 0 ? statementPage(model) : state.step === 'all' ? allPage(model) : stepPage(model);
    if (model.op.note && sizesOf(model.op).length) place.insertAdjacentHTML('beforeend', '<p class="note">' + e(model.op.note) + '</p>');
    drawGround(model);
    if (key) (document.querySelector('[data-focus="' + CSS.escape(key) + '"]') || main.querySelector('h1'))?.focus({ preventScroll: true });
  }

  let shown = '';
  let address = null;
  function go() {
    if (address === location.hash) return;
    address = location.hash;
    const before = shown;
    const model = readAddress();
    shown = state.op + ' ' + (state.step === 0 || state.step === 'all' ? state.step : 'step');
    const forward = main.dataset.view === 'step' && before === shown;
    render();
    if (before !== shown) scrollTo(0, 0);
    main.classList.toggle('settle', forward);
    const step = model.op.steps.find((s) => s.number === state.step);
    const name = step ? 'Step ' + step.number + ': ' + step.title : state.step === 'all' ? 'All steps' : 'Statement';
    document.title = name + ' (' + state.op + ')';
    if (before) news.textContent = name;
  }

  function chooseAge(age) {
    state.age = state.age === age ? null : age;
    main.classList.remove('settle');
    render();
  }

  addEventListener('hashchange', go);
  document.addEventListener('click', (ev) => {
    const age = ev.target.closest('[data-choose-age]');
    if (age) return chooseAge(Number(age.dataset.chooseAge));
    const helper = ev.target.closest('[data-helper]');
    if (helper) {
      const box = $('helper-' + helper.dataset.helper);
      if (box) { box.open = true; box.scrollIntoView({ block: 'center' }); box.querySelector('summary').focus({ preventScroll: true }); }
      else document.querySelector('.full').scrollIntoView();
      return;
    }
    if (ev.target.closest('.skip')) place.querySelector('h1, h2').focus();
  });
  document.addEventListener('change', (ev) => {
    if (ev.target.name === 'size') state.size = ev.target.value;
    else if (ev.target.name === 'view') state.view = ev.target.value;
    else return;
    main.classList.remove('settle');
    render();
  });
  document.addEventListener('keydown', (ev) => {
    if (ev.altKey || ev.ctrlKey || ev.metaKey || ev.shiftKey || !['ArrowLeft', 'ArrowRight'].includes(ev.key)) return;
    if (ev.target.closest('input, .table-scroll, .bits-scroll')) return;
    const code = ev.target.closest('.rows, pre');
    if (code && code.scrollWidth > code.clientWidth) return;
    const steps = models.get(state.op).op.steps;
    const places = [0, ...steps.map((s) => s.number), ...(steps.length > 1 ? ['all'] : [])];
    const to = places[places.indexOf(state.step) + (ev.key === 'ArrowRight' ? 1 : -1)];
    if (to === undefined) return;
    location.hash = hash(state.op, to);
    go();
  });

  /* The name of a core under the pointer or the focus. */
  const showTip = (ev) => {
    const a = ev.target.closest?.('[data-tip]');
    tip.hidden = !a || main.dataset.view === 'all';
    if (tip.hidden) return;
    tip.textContent = a.dataset.tip;
    const box = a.getBoundingClientRect();
    tip.style.left = Math.max(8, Math.min(innerWidth - tip.offsetWidth - 8, box.left + box.width / 2 - tip.offsetWidth / 2)) + 'px';
    tip.style.top = Math.max(8, a.querySelector('.flag').getBoundingClientRect().top - tip.offsetHeight - 6) + 'px';
  };
  document.addEventListener('pointerover', showTip);
  document.addEventListener('focusin', (ev) => { if (ev.target.matches(':focus-visible')) showTip(ev); else tip.hidden = true; });

  let timer;
  let width = innerWidth, height = innerHeight;
  addEventListener('resize', () => {
    clearTimeout(timer);
    timer = setTimeout(() => {
      if (innerWidth === width && Math.abs(innerHeight - height) < 120) return;
      width = innerWidth; height = innerHeight;
      drawGround(models.get(state.op));
    }, 80);
  });

  go();
  document.fonts?.ready.then(() => drawGround(models.get(state.op)));
})();
