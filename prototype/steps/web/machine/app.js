// Routing, panels, the stage that keeps each piece of data alive between steps, and the race.
(function () {
  'use strict';
  const DATA = window.STEPS, OPS = DATA.operations, esc = Lean.esc;
  const $ = (sel, root) => (root || document).querySelector(sel);
  const el = (tag, cls, html) => { const e = document.createElement(tag); if (cls) e.className = cls; if (html !== undefined) e.innerHTML = html; return e; };
  const kindOf = op => ['encode', 'decode', 'compare'].find(k => op.id.endsWith('.' + k)) || null;
  const nf = new Intl.NumberFormat('en-US');
  const round = x => (x >= 100 ? nf.format(Math.round(x)) : x >= 10 ? x.toFixed(1).replace(/\.0$/, '') : x.toFixed(2).replace(/\.?0+$/, ''));
  const threads = Number((/(\d+) threads/.exec(DATA.measured.processor) || [])[1]) || 0;
  const plural = (n, one) => nf.format(n) + ' ' + one + (n === 1 ? '' : 's');
  const calm = matchMedia('(prefers-reduced-motion: reduce)');

  const state = { op: OPS[0], step: 0, size: '1000000', group: 0, removed: false, scale: 'linear', inputs: {}, race: null };
  let view = null; // the open view: {key, update()}

  // ---------------------------------------------------------------- speeds

  const rate = (step, size) => (step.speed && step.speed[size] ? step.speed[size].megabytesPerSecond : null);
  const millis = (step, size) => Number(size) / rate(step, size) / 1000;
  const sizesOf = op => [...new Set(op.steps.flatMap(s => Object.keys(s.speed || {})))].sort((a, b) => a - b);
  function sizeOf(op) { const all = sizesOf(op); return all.includes(state.size) ? state.size : all[all.length - 1] || null; }
  function duration(ms) {
    if (ms < 1) return round(ms * 1000) + ' µs';
    if (ms < 1000) return round(ms) + ' ms';
    return round(ms / 1000) + ' s';
  }
  function clock(ms) {
    const s = Math.ceil(ms / 1000);
    return s < 60 ? s + ' s' : Math.floor(s / 60) + ' min ' + (s % 60) + ' s';
  }
  function ratioText(op, i, size) {
    const cur = rate(op.steps[i], size), before = i > 0 ? rate(op.steps[i - 1], size) : null;
    if (cur === null) return 'Nobody measured this step at this size.';
    if (i === 0) return 'The first step.';
    if (before === null) return 'Step ' + op.steps[i - 1].number + ' has no measurement at this size.';
    const r = cur / before, name = 'step ' + op.steps[i - 1].number;
    if (r >= 1.03) return round(Number(r.toPrecision(2))) + ' times the speed of ' + name + '.';
    if (r > 0.97) return 'The same speed as ' + name + '.';
    return 'Slower. S' + name.slice(1) + ' is ' + round(Number((1 / r).toPrecision(2))) + ' times faster here.';
  }

  // ---------------------------------------------------------------- the reader's input

  const encoder = new TextEncoder();
  function inputOf(op) {
    if (!(op.id in state.inputs)) reset(op);
    return state.inputs[op.id];
  }
  function reset(op) {
    const k = kindOf(op), e = op.example;
    state.inputs[op.id] = k === 'encode' ? Uint8Array.from(e.bytes) : k === 'compare' ? e.input.split(' and ') : e.input;
  }
  function textOf(bytes) {
    try {
      const t = new TextDecoder('utf-8', { fatal: true }).decode(bytes);
      return /[\u0000-\u001f\u007f]/.test(t) ? null : t;
    } catch { return null; }
  }
  const LIMIT = { encode: 12, decode: 16 };
  function groupsOf(op) {
    const k = kindOf(op), v = inputOf(op);
    if (k === 'encode') return Array.from({ length: Math.ceil(v.length / 3) }, (_, g) => { const p = v.slice(3 * g, 3 * g + 3); const t = textOf(p); return t ? t.replace(/ /g, '␣') : [...p].join(' '); });
    if (k === 'decode') return Array.from({ length: Math.ceil(v.length / 4) }, (_, g) => v.slice(4 * g, 4 * g + 4).replace(/ /g, '␣'));
    return [];
  }

  function inputBar(op, changed) {
    const k = kindOf(op), bar = el('form', 'inputbar');
    bar.addEventListener('submit', e => e.preventDefault());
    const field = (label, value, size, set) => {
      const l = el('label', 'field', '<span>' + label + '</span>'), i = el('input');
      Object.assign(i, { type: 'text', value, spellcheck: false, autocomplete: 'off' });
      i.setAttribute('autocapitalize', 'off');
      i.style.setProperty('--ch', size);
      i.addEventListener('input', () => { set(i.value, i); state.group = 0; sync(); changed(); });
      l.append(i);
      bar.append(l);
      return i;
    };
    let inputs = [];
    if (k === 'encode') inputs = [field('Your bytes', '', 14, (t, i) => {
      let b = encoder.encode(t);
      while (b.length > LIMIT.encode) { t = [...t].slice(0, -1).join(''); b = encoder.encode(t); i.value = t; }
      state.inputs[op.id] = b;
    })];
    if (k === 'decode') inputs = [field('Your text', '', 18, (t, i) => {
      const clean = t.replace(/[^\x20-\x7e]/g, '').slice(0, LIMIT.decode);
      if (clean !== t) i.value = clean;
      state.inputs[op.id] = clean;
    })];
    if (k === 'compare') inputs = [0, 1].map(j => field(j ? 'and' : 'Your versions', '', 15, t => { const v = inputOf(op).slice(); v[j] = t; state.inputs[op.id] = v; }));
    const hint = el('p', 'hint'), back = el('button', 'plain', 'Back to the example');
    back.type = 'button';
    back.addEventListener('click', () => { reset(op); state.group = 0; fill(); changed(); inputs[0].focus(); });
    bar.append(hint, back);
    const same = () => JSON.stringify([...inputOf(op)]) === JSON.stringify(k === 'encode' ? op.example.bytes : k === 'compare' ? op.example.input.split(' and ') : [...op.example.input]);
    function sync() {
      back.hidden = same();
      hint.textContent = k === 'compare' ? '' : same() ? (k === 'encode' ? 'Change it, or press a bit to flip it.' : 'Change it, or press a bit. Try a wrong text too.')
        : k === 'encode' ? inputOf(op).length + ' of ' + LIMIT.encode + ' bytes' : inputOf(op).length + ' of ' + LIMIT.decode + ' characters';
    }
    function fill() {
      const v = inputOf(op);
      if (k === 'encode') { const t = textOf(v); inputs[0].value = t || ''; inputs[0].placeholder = t === null ? [...v].join(' ') : ''; }
      if (k === 'decode') inputs[0].value = v;
      if (k === 'compare') inputs.forEach((i, j) => { i.value = v[j]; });
      sync();
    }
    fill();
    bar.fill = fill;
    return bar;
  }

  function flip(op, index) {
    if (kindOf(op) === 'encode') {
      const v = Uint8Array.from(inputOf(op));
      v[index >> 3] ^= 128 >> (index & 7);
      state.inputs[op.id] = v;
    } else {
      const t = inputOf(op), i = Math.floor(index / 6), n = Scenes.ALPHABET.indexOf(t[i]) ^ (32 >> (index % 6));
      state.inputs[op.id] = t.slice(0, i) + Scenes.ALPHABET[n] + t.slice(i + 1);
    }
  }

  // ---------------------------------------------------------------- the stage

  // Boxes and wires have keys. A box that exists in the old and the new picture moves; the reader sees where it goes.
  class Stage {
    constructor(host, onFlip) {
      this.host = host;
      this.boxes = new Map();
      this.wires = new Map();
      this.svg = document.createElementNS('http://www.w3.org/2000/svg', 'svg');
      this.svg.setAttribute('aria-hidden', 'true');
      this.ruler = el('p', 'cap ruler');
      this.ruler.setAttribute('aria-hidden', 'true');
      host.append(this.svg, this.ruler);
      host.addEventListener('click', e => { const b = e.target.closest('button[data-flip]'); if (b) onFlip(Number(b.dataset.flip)); });
      host.addEventListener('keydown', e => {
        const b = e.target.closest('button[data-flip]'), d = { ArrowRight: 1, ArrowLeft: -1 }[e.key];
        if (!b || !d) return;
        const all = [...host.querySelectorAll('button[data-flip]:not(.gone)')].sort((x, y) => x.dataset.flip - y.dataset.flip);
        const next = all[all.indexOf(b) + d];
        e.preventDefault();
        e.stopPropagation();
        if (next) { b.tabIndex = -1; next.tabIndex = 0; next.focus(); }
      });
    }
    draw(build, still) {
      const W = this.host.clientWidth;
      if (!W) return null;
      this.host.classList.toggle('still', !!still || !this.boxes.size);
      const s = Scenes.scene(W, html => { this.ruler.innerHTML = html; return Math.ceil(this.ruler.getBoundingClientRect().height); });
      build(s);
      this.host.style.height = s.h + 'px';
      this.svg.setAttribute('width', W);
      this.svg.setAttribute('height', s.h);
      const seen = new Set();
      let first = !this.host.contains(document.activeElement);
      for (const n of s.nodes) {
        const tag = n.flip === undefined ? 'DIV' : 'BUTTON';
        let b = this.boxes.get(n.k);
        if (b && b.tagName !== tag) { b.remove(); b = null; }
        if (!b) {
          b = document.createElement(tag);
          b.dataset.new = '';
          this.boxes.set(n.k, b);
          this.host.append(b);
        } else delete b.dataset.new;
        const html = n.html;
        if (b.shown !== html) { b.innerHTML = html; b.shown = html; }
        b.className = 'n ' + n.cls;
        b.style.cssText = (n.vars ? n.vars + ';' : '') + 'width:' + n.w + 'px;height:' + n.h + 'px;transform:translate(' + n.x + 'px,' + n.y + 'px)';
        if (tag === 'BUTTON') {
          b.type = 'button';
          b.dataset.flip = n.flip;
          b.setAttribute('aria-label', n.label);
          if (first) { b.tabIndex = 0; first = false; } else if (b !== document.activeElement) b.tabIndex = -1;
        } else if (!/^cap|verdict/.test(n.cls)) b.setAttribute('aria-hidden', 'true');
        seen.add(n.k);
      }
      for (const [k, b] of this.boxes) if (!seen.has(k)) { b.remove(); this.boxes.delete(k); }
      const paths = new Set();
      for (const p of s.paths) {
        let w = this.wires.get(p.k);
        if (!w) { w = document.createElementNS('http://www.w3.org/2000/svg', 'path'); this.wires.set(p.k, w); this.svg.append(w); }
        if (w.getAttribute('d') !== p.d) {
          w.setAttribute('d', p.d);
          if (!this.host.classList.contains('still')) { w.style.animation = 'none'; w.getBoundingClientRect(); w.style.animation = ''; }
        }
        w.setAttribute('class', p.cls);
        paths.add(p.k);
      }
      for (const [k, w] of this.wires) if (!paths.has(k)) { w.remove(); this.wires.delete(k); }
      return s;
    }
  }

  // ---------------------------------------------------------------- frame: operations, rail

  const href = (op, step) => '#' + op.id + '/' + step;

  function drawFrame() {
    $('#ops').innerHTML = OPS.map(o => '<a href="' + href(o, 0) + '"' + (o === state.op ? ' aria-current="true"' : '') + '>' + esc(o.id) + '</a>').join('');
    const rail = $('#rail'), op = state.op;
    if (rail.dataset.op !== op.id) {
      rail.dataset.op = op.id;
      const empty = op.steps.length < 2 ? '<li class="slots"><span>No faster step yet</span></li>' : '';
      rail.innerHTML = '<ul><li class="end"><a href="' + href(op, 0) + '" data-step="0"><b>Statement</b></a></li>'
        + op.steps.map(s => '<li class="pin"><a href="' + href(op, s.number) + '" data-step="' + s.number + '"><b>' + s.number + '</b><span>' + esc(s.title) + '</span></a></li>').join('')
        + empty + '<li class="end"><a href="' + href(op, 'all') + '" data-step="all"><b>All steps</b></a></li></ul>';
    }
    for (const a of rail.querySelectorAll('a')) {
      if (a.dataset.step === String(state.step)) a.setAttribute('aria-current', 'page');
      else a.removeAttribute('aria-current');
    }
  }

  const PROOF = p => p.status === 'proven'
    ? '<span class="proof yes"><svg viewBox="0 0 16 16" aria-hidden="true"><path d="M2.5 8.5l3.5 4 7.5-9"/></svg>' + esc(p.status) + '</span>'
    : '<span class="proof no"><svg viewBox="0 0 16 16" aria-hidden="true"><path d="M8 3v6M8 12v1"/></svg>' + esc(p.status) + '</span>';
  const NOTE = 'The picture is an illustration that this page computes from your input. The program itself does not run here.';

  // ---------------------------------------------------------------- statement

  function statementView(op) {
    const main = $('#main'), S = op.statement, kind = kindOf(op);
    main.innerHTML = '<div class="statement"><div class="lead"><p class="what">' + esc(op.title) + ' <span class="std">(' + esc(op.standard) + ')</span></p><h1>' + esc(S.short) + '</h1><p class="says">' + esc(S.says) + '</p></div>'
      + '<section class="picture" aria-label="The statement on your input"></section>'
      + '<table class="clauses"><thead><tr><th scope="col">In words</th><th scope="col">In Lean</th><th scope="col">On your input</th></tr></thead><tbody>'
      + S.clauses.map((c, i) => '<tr data-i="' + i + '"><td>' + esc(c.plain) + '</td><td><code>' + Lean.block(c.lean) + '</code></td><td class="fact"></td></tr>').join('') + '</tbody></table>'
      + '<section class="whole"><div class="wholetext"><h2>The whole statement in Lean</h2><div class="chip"><pre tabindex="0" aria-label="The statement in Lean">'
      + [S.lean, S.correctLean].map(t => Lean.lines(t).map(l => '<span class="ln">' + l.html + '</span>').join('')).join('<span class="ln"> </span>') + '</pre></div></div>'
      + '<div class="aside"><h2>Only one result is correct</h2><p>' + PROOF(S.only) + ' ' + esc(S.only.plain) + '</p><details><summary>The theorem</summary><pre class="small" tabindex="0">' + esc(S.only.theorem) + '\n' + Lean.block(S.only.statement) + '</pre></details>'
      + '<h2>Words that the statement uses</h2>' + S.helpers.map(h => '<details><summary><code>' + esc(h.name) + '</code></summary><pre class="small" tabindex="0">' + Lean.block(h.lean) + '</pre></details>').join('')
      + '<p class="onward"><a class="go" href="' + href(op, 1) + '">Open the simplest program</a></p></div></section></div>';
    const facts = [...main.querySelectorAll('.fact')];
    const lines = [...main.querySelectorAll('.whole .ln')], flat = t => t.replace(/\s+/g, ' ').trim();
    for (const tr of main.querySelectorAll('.clauses tbody tr')) {
      const parts = S.clauses[tr.dataset.i].lean.split('\n').map(flat);
      const mine = lines.filter(l => parts.some(p => p.length > 1 && flat(l.textContent).includes(p)));
      tr.addEventListener('pointerenter', () => mine.forEach(l => l.classList.add('lit')));
      tr.addEventListener('pointerleave', () => mine.forEach(l => l.classList.remove('lit')));
    }
    let stage = null;
    const update = still => {
      const input = inputOf(op);
      if (kind) facts.forEach((f, i) => { f.textContent = Scenes.clauseFact(kind, S.clauses[i].lean, input); });
      if (stage) stage.draw(s => Scenes.statement(kind, s, input), still);
    };
    if (kind) {
      const bar = inputBar(op, () => update()), host = el('div', 'stage wide');
      $('.picture', main).append(bar, host, el('p', 'note', NOTE));
      stage = new Stage(host, i => { flip(op, i); bar.fill(); update(); });
    } else $('.picture', main).remove();
    return { update };
  }

  // ---------------------------------------------------------------- one step

  function sizeSwitch(op, name, changed) {
    const box = el('fieldset', 'switch', '<legend>Input bytes</legend>');
    for (const s of sizesOf(op)) {
      const l = el('label', '', '<input type="radio" name="' + name + '" value="' + s + '"' + (s === sizeOf(op) ? ' checked' : '') + '><span>' + nf.format(s) + '</span>');
      l.firstChild.addEventListener('change', () => { state.size = s; changed(); });
      box.append(l);
    }
    return box;
  }

  function logScale(op) {
    const all = op.steps.flatMap(s => Object.values(s.speed || {}).map(v => v.megabytesPerSecond));
    if (!all.length) return null;
    const lo = 10 ** Math.floor(Math.log10(Math.min(...all))), top = Math.max(...all), ten = 10 ** Math.floor(Math.log10(top));
    const hi = [1, 2, 5, 10].map(k => k * ten).find(v => v >= top * 1.02), marks = [];
    for (let v = lo; v <= hi; v *= 10) marks.push(v);
    return { lo, hi, marks, at: v => (100 * Math.log(v / lo)) / Math.log(hi / lo) };
  }

  function programRows(op, step) {
    const kind = kindOf(op), hue = kind && Scenes.hues(kind, step.code), full = Lean.lines(step.code, hue), texts = step.code.split('\n');
    const change = step.change && step.change.filter(c => c.kind !== 'removed').map(c => c.text).join('\n') === step.code ? step.change : null;
    if (!change) return { rows: full.map((l, i) => ({ ...l, kind: 'same', text: texts[i] })), added: 0, removed: 0, known: !step.change };
    const old = Lean.lines(change.filter(c => c.kind !== 'added').map(c => c.text).join('\n'), null);
    const rows = [];
    let i = 0, j = 0;
    for (const c of change) {
      if (c.kind === 'removed') rows.push({ ...old[j++], kind: 'removed', text: c.text });
      else { if (c.kind === 'same') j++; rows.push({ ...full[i++], kind: c.kind, text: c.text }); }
    }
    const count = k => rows.filter(r => r.kind === k && !r.comment).length;
    return { rows, added: count('added'), removed: count('removed'), known: true };
  }

  function stepView(op) {
    const main = $('#main'), kind = kindOf(op), many = op.steps.length;
    main.innerHTML = '<div class="step"><div class="left"><section class="intro"><p class="place"><span class="which"></span><a class="prev">Previous</a><a class="next">Next</a></p><h1></h1><p class="idea"></p></section><section class="picture" aria-label="What the computer handles"></section></div>'
      + '<div class="right"><dl class="know"><dt>Why</dt><dd class="why"></dd><dt>New to learn</dt><dd class="learn"></dd></dl>'
      + '<section class="speed" aria-label="Speed"></section>'
      + '<section class="program" aria-label="Program"><div class="chip"><div class="marking"><p class="count"></p><details class="proofbox"></details><label class="old"><input type="checkbox"><span>Show removed lines</span></label></div><pre tabindex="0" aria-label="Program in Lean"></pre></div><p class="footprint"></p></section></div></div>';
    const q = s => $(s, main), pre = q('.program pre'), old = q('.old input');
    old.checked = state.removed;
    old.addEventListener('change', () => { state.removed = old.checked; code(); });

    let bar = null, stage = null, groups = null, zones = [], cur = null;
    if (kind) {
      groups = el('div', 'groups');
      const host = el('div', 'stage');
      bar = inputBar(op, () => { picture(); });
      q('.picture').append(bar, groups, host, el('p', 'note', NOTE));
      stage = new Stage(host, i => { flip(op, i); bar.fill(); picture(); });
      host.addEventListener('pointermove', e => {
        const y = e.clientY - host.getBoundingClientRect().top, z = zones.find(t => y >= t.y0 && y <= t.y1);
        light(z);
      });
      host.addEventListener('pointerleave', () => light(null));
    } else q('.picture').innerHTML = '<p class="empty">This operation has no picture yet. The program is here, and its proof.</p>';

    let lit = null;
    function light(z) {
      if (z === lit) return;
      lit = z;
      for (const l of pre.children) l.classList.toggle('lit', !!(z && z.lines && l.dataset.kind !== 'removed' && z.lines.test(l.dataset.text)));
    }

    function picture(still) {
      if (!stage) return;
      const step = op.steps[state.step - 1], names = groupsOf(op);
      state.group = Math.min(state.group, Math.max(0, names.length - 1));
      groups.hidden = names.length < 2;
      groups.innerHTML = '<span>The picture shows the group</span>' + names.map((t, i) => '<button type="button" aria-pressed="' + (i === state.group) + '">' + esc(t) + '</button>').join('');
      groups.querySelectorAll('button').forEach((b, i) => b.addEventListener('click', () => { state.group = i; picture(); groups.querySelectorAll('button')[i].focus(); }));
      const ctx = { size: Number(sizeOf(op)), threads, name: bytes => (textOf(Uint8Array.from(bytes)) !== null ? '“' + esc(textOf(Uint8Array.from(bytes))) + '”' : bytes.join(', ')) };
      const s = stage.draw(t => Scenes.step(kind, t, inputOf(op), state.group, step.code, ctx), still);
      if (s) zones = s.zones;
      tags();
    }

    // The names of the stages stand at the pins of the lines that do them.
    function tags() {
      const rows = [...pre.children], free = new Set(rows.filter(r => r.dataset.kind !== 'removed'));
      rows.forEach(r => { r.firstChild.textContent = ''; });
      for (const z of zones) {
        if (!z.tag || !z.lines) continue;
        const r = rows.find(x => free.has(x) && x.classList.contains('pin') && z.at.test(x.dataset.text));
        if (r) { r.firstChild.textContent = z.tag; free.delete(r); }
      }
    }

    function code() {
      const step = op.steps[state.step - 1], P = programRows(op, step);
      const MARK = { same: '', added: '+', removed: '−' };
      pre.innerHTML = P.rows.filter(r => state.removed || r.kind !== 'removed').map(r =>
        '<span class="ln ' + r.kind + (r.comment ? '' : ' pin') + '" data-kind="' + r.kind + '" data-text="' + esc(r.text) + '"><span class="tag"></span><span class="mark">' + MARK[r.kind] + '</span><span class="src">' + (r.html || ' ') + '</span></span>').join('');
      // The outline of the longest program: the part that this one leaves empty.
      const longest = op.steps.reduce((x, s) => (s.code.split('\n').length > x.code.split('\n').length ? s : x)), left = longest.code.split('\n').length - pre.children.length;
      q('.footprint').hidden = left < 2 || longest === step;
      q('.footprint').style.height = left * 19 + 'px';
      q('.footprint').textContent = 'The outline shows the length of step ' + longest.number + '.';
      const before = op.steps[state.step - 2];
      q('.count').innerHTML = '<b>' + plural(step.lines, 'line') + '</b>' + (before ? ' <span>+' + P.added + ' −' + P.removed + ' since step ' + before.number + '</span>' : ' <span>of code</span>');
      q('.old').hidden = !P.removed;
      const pr = step.proof, open = q('.proofbox').open;
      q('.proofbox').innerHTML = '<summary>' + PROOF(pr) + '<u>What was proven</u></summary><p>' + (pr.status === 'proven' ? 'A machine checked the proof that this program always gives the correct result. The proof has ' + plural(pr.lines, 'line') + '.' : 'No machine has accepted a proof of this program yet.')
        + '</p><pre class="small" tabindex="0">' + esc(pr.theorem) + '\n' + esc(pr.statement) + '</pre>';
      q('.proofbox').open = open;
      lit = null;
      tags();
    }

    const L = logScale(op), speed = q('.speed');
    if (L) {
      speed.append(el('p', 'rate'), el('div', 'meter', L.marks.map(v => '<i class="grid" style="left:' + L.at(v) + '%"><span>' + nf.format(v) + '</span></i>').join('')
        + op.steps.map(s => '<i class="tick" data-n="' + s.number + '"></i>').join('')), el('p', 'fine', 'MB/s on a log scale: each mark is 10 times the one before.'), sizeSwitch(op, 'size', () => { speeds(); if (stage && Scenes.parallel(op.steps[state.step - 1].code)) picture(); }));
    } else speed.append(el('p', 'rate', '<b>Not measured</b>'), el('p', 'fine', esc(op.note || '')));

    function speeds() {
      if (!L) return;
      const size = sizeOf(op), i = state.step - 1, v = rate(op.steps[i], size), m = op.steps[i].speed[size];
      $('.rate', speed).innerHTML = (v === null ? '<b>Not measured</b> <span>at this size.</span>' : '<b>' + round(v) + '</b> MB/s <span class="ratio">' + ratioText(op, i, size) + '</span>') + '<span class="mem">' + (m ? 'The whole process used ' + round(m.memoryMiB) + ' MiB of memory.' : '') + '</span>';
      op.steps.forEach((s, j) => {
        const t = $('.tick[data-n="' + s.number + '"]', speed), r = rate(s, size);
        t.hidden = r === null;
        if (r !== null) t.style.left = L.at(r) + '%';
        t.classList.toggle('now', j === i);
        t.innerHTML = j === i ? '<b>' + s.number + '</b>' : '';
      });
    }

    function update(still) {
      const step = op.steps[state.step - 1];
      if (cur !== step) {
        q('.which').textContent = 'Step ' + step.number + ' of ' + many;
        q('h1').textContent = step.title;
        q('.idea').textContent = step.idea;
        q('.why').textContent = step.why;
        q('.learn').textContent = step.learn;
        const p = q('.prev'), n = q('.next');
        p.href = href(op, state.step - 1);
        p.textContent = state.step > 1 ? 'Previous step' : 'Statement';
        n.href = state.step < many ? href(op, state.step + 1) : href(op, 'all');
        n.textContent = state.step < many ? 'Next step' : 'All steps';
        code();
      }
      cur = step;
      speeds();
      picture(still);
    }
    return { update };
  }

  // ---------------------------------------------------------------- all steps: the race

  function allView(op) {
    const main = $('#main'), sizes = sizesOf(op), L = logScale(op), first = op.steps[0], end = op.steps[op.steps.length - 1];
    const most = Math.max(...op.steps.map(s => s.lines));
    const bigger = sizes.length && end !== first;
    main.innerHTML = '<div class="all"><div class="lead"><h1>' + (bigger ? 'From ' + first.lines + ' lines to ' + end.lines + ', and ' + round(end.timesFirst) + ' times faster' : 'One step so far') + '</h1>'
      + '<p class="says">' + (bigger ? 'Every program below gives the same correct result. Each one stays in the library with its own proof.' + ' <span class="std">The factor is for 1,000,000 bytes.</span>' : esc(op.note || '')) + '</p></div>'
      + (sizes.length ? '<div class="controls"></div><p class="story" aria-live="off"></p>' : '')
      + '<div class="scroll"><table class="race"><thead><tr><th scope="col">Step</th><th scope="col">Program: one pin for each line of code</th>' + (sizes.length ? '<th scope="col" class="way-head"></th><th scope="col" class="r">Speed</th><th scope="col" class="r">Real time</th>' : '<th scope="col">Speed</th>') + '<th scope="col">Proof</th></tr></thead><tbody></tbody></table></div>'
      + '<p class="note">' + (sizes.length ? 'Measured on ' + esc(DATA.measured.processor) + ', ' + esc(DATA.measured.date) + '. MB/s = million bytes for each second.' : '') + '</p></div>';
    const body = $('tbody', main), pinW = 100 / (most + 1);
    for (const s of op.steps) {
      const P = programRows(op, s), pins = P.rows.filter(r => r.kind !== 'removed' && !r.comment).slice(0, s.lines);
      const tr = el('tr', '', '<th scope="row"><a href="' + href(op, s.number) + '"><b>' + s.number + '</b><span>' + esc(s.title) + '</span></a></th>'
        + '<td class="body"><div class="mini" style="width:' + (100 * s.lines) / most + '%"><b>' + s.lines + '</b><span class="pins">' + Array.from({ length: s.lines }, (_, i) => '<i' + (pins[i] && pins[i].kind === 'added' ? ' class="new"' : '') + '></i>').join('') + '</span></div></td>'
        + (sizes.length ? '<td class="way"></td><td class="r rate2"></td><td class="r time"></td>' : '<td>not measured</td>') + '<td>' + PROOF(s.proof) + '</td>');
      body.append(tr);
    }
    const lanes = [...main.querySelectorAll('td.way')], story = $('.story', main);
    if (!sizes.length) return { update() {} };

    const controls = $('.controls', main), go = el('button', 'go');
    go.type = 'button';
    go.addEventListener('click', () => { if (state.race) state.race = null; else { state.scale = 'linear'; state.race = { op: op.id, size: sizeOf(op), t0: performance.now() }; } update(); });
    const scale = el('fieldset', 'switch', '<legend>Show</legend><label><input type="radio" name="scale" value="linear"><span>Work done (linear)</span></label><label><input type="radio" name="scale" value="log"><span>Speed (log scale)</span></label>');
    scale.addEventListener('change', e => { state.scale = e.target.value; if (state.scale === 'log') state.race = null; update(); });
    controls.append(sizeSwitch(op, 'size2', () => { state.race = null; update(); }), scale, go);

    let frame = 0, beat = 0;
    function draw() {
      const size = sizeOf(op), times = op.steps.map(s => (rate(s, size) === null ? null : millis(s, size))), known = times.filter(t => t !== null), best = Math.min(...known);
      const slow = 10 ** Math.ceil(Math.log10(1000 / best)), race = state.race, sim = race ? (performance.now() - race.t0) / slow : best;
      let open = 0, slowest = 0;
      times.forEach((t, i) => {
        if (t === null) return;
        const share = Math.min(1, sim / t), bar = $('.done', lanes[i]), txt = $('.share', lanes[i]);
        bar.style.transform = 'scaleX(' + share + ')';
        const label = share >= 1 ? 'finished' : share * 100 < 10 ? (share * 100).toFixed(1) + ' percent' : Math.floor(share * 100) + ' percent';
        if (txt.textContent !== label) txt.textContent = label;
        txt.classList.toggle('in', share > 0.5);
        txt.style.left = share > 0.5 ? '' : 'calc(' + 100 * share + '% + 9px)';
        if (share < 1) { open++; if (t > times[slowest] || times[slowest] === null) slowest = i; }
      });
      const line = size => nf.format(size) + ' bytes';
      const text = !race ? 'The moment when step ' + op.steps[times.indexOf(best)].number + ' finishes ' + line(size) + '. Each bar shows how much of the input a step has handled. The scale is linear.'
        : open ? 'Time runs ' + nf.format(slow) + ' times slower here. ' + clock(performance.now() - race.t0) + ' so far. Step ' + op.steps[slowest].number + ' needs ' + clock(times[slowest] * slow - (performance.now() - race.t0)) + ' more.'
          : 'All steps have finished. Time ran ' + nf.format(slow) + ' times slower here.';
      if (story.textContent !== text) story.textContent = text;
      go.textContent = race ? (open ? 'Stop the race' : 'Clear the race') : 'Start the race';
      return race && open;
    }
    function loop(t) {
      if (view !== me) return;
      if (!calm.matches || t - beat > 1000) { beat = t; if (!draw()) return; }
      frame = requestAnimationFrame(loop);
    }
    function update() {
      const size = sizeOf(op), log = state.scale === 'log';
      if (state.race && (state.race.op !== op.id || state.race.size !== size)) state.race = null;
      for (const r of scale.querySelectorAll('input')) r.checked = r.value === state.scale;
      for (const r of controls.querySelectorAll('input[name=size2]')) r.checked = r.value === size;
      $('.way-head', main).innerHTML = log ? '<span class="axis">' + L.marks.map(v => '<i style="left:' + L.at(v) + '%">' + nf.format(v) + (v === L.marks[L.marks.length - 1] ? ' MB/s' : '') + '</i>').join('') + '</span>' : 'Input handled: ' + nf.format(size) + ' bytes';
      const xs = op.steps.map(s => (rate(s, size) === null ? null : L.at(rate(s, size))));
      op.steps.forEach((s, i) => {
        const v = rate(s, size), row = lanes[i].parentElement;
        $('.rate2', row).textContent = v === null ? '–' : round(v) + ' MB/s';
        $('.time', row).textContent = v === null ? '–' : duration(millis(s, size));
        if (v === null) lanes[i].innerHTML = '<p class="none">Nobody measured this step at this size.</p>';
        else if (log) {
          const seg = (a, b, up) => (a === null || a === undefined ? '' : '<line x1="' + (a + b) / 2 + '" y1="' + (up ? 0 : 100) + '" x2="' + b + '" y2="50"/>');
          lanes[i].innerHTML = '<div class="plot">' + L.marks.map(m => '<i class="grid" style="left:' + L.at(m) + '%"></i>').join('')
            + '<svg viewBox="0 0 100 100" preserveAspectRatio="none" aria-hidden="true">' + seg(xs[i - 1], xs[i], true) + seg(xs[i + 1], xs[i], false) + '</svg><b class="dot" style="left:' + xs[i] + '%"></b></div>';
        } else lanes[i].innerHTML = '<div class="track"><span class="done"></span><span class="share"></span></div>';
      });
      cancelAnimationFrame(frame);
      if (log) { story.textContent = 'Speed at ' + nf.format(size) + ' bytes. From one mark to the next the speed grows 10 times (log scale).'; go.textContent = 'Start the race'; return; }
      if (draw()) frame = requestAnimationFrame(loop);
    }
    const me = { update };
    return me;
  }

  // ---------------------------------------------------------------- routing

  function route() {
    const [id, rest] = decodeURIComponent(location.hash.slice(1)).split('/');
    const op = OPS.find(o => o.id === id) || OPS[0];
    const n = Number(rest);
    const step = rest === 'all' ? 'all' : Number.isInteger(n) && n >= 1 && n <= op.steps.length ? n : 0;
    if (op !== state.op) state.group = 0;
    Object.assign(state, { op, step });
    const key = op.id + (step === 'all' ? '/all' : step ? '/step' : '/statement');
    drawFrame();
    const fresh = !view || view.key !== key;
    if (fresh) {
      view = (step === 'all' ? allView : step ? stepView : statementView)(op);
      view.key = key;
      document.body.dataset.view = key.split('/')[1];
      scrollTo(0, 0);
    }
    document.title = op.id + (step === 'all' ? ', all steps' : step ? ', step ' + step + ': ' + op.steps[step - 1].title : ': the statement');
    view.update(fresh);
  }
  addEventListener('hashchange', route);
  addEventListener('keydown', e => {
    if (e.altKey || e.ctrlKey || e.metaKey || e.shiftKey || !['ArrowLeft', 'ArrowRight'].includes(e.key)) return;
    if (e.target.closest('input, pre, button, summary, .scroll')) return;
    const order = [0, ...state.op.steps.map(s => s.number), 'all'], next = order[order.indexOf(state.step) + (e.key === 'ArrowRight' ? 1 : -1)];
    if (next !== undefined) location.hash = href(state.op, next);
  });
  let wide = innerWidth;
  addEventListener('resize', () => { if (innerWidth !== wide) { wide = innerWidth; if (view) view.update(true); } });
  document.fonts.ready.then(() => view && view.update(true));
  route();
})();
