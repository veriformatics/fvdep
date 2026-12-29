'use strict';
/* Small helpers shared by every part, and the Lean coloring. */

const h = (name, props, ...children) => {
  const tag = name.replace('svg:', '');
  const svg = h.svg.has(tag) || tag !== name;
  const el = svg ? document.createElementNS('http://www.w3.org/2000/svg', tag) : document.createElement(tag);
  for (const [key, value] of Object.entries(props || {})) {
    if (value === null || value === undefined || value === false) continue;
    if (key.startsWith('on')) el.addEventListener(key.slice(2), value);
    else if (key === 'text') el.textContent = value;
    else el.setAttribute(key, value === true ? '' : value);
  }
  el.append(...children.flat(Infinity).filter((c) => c !== null && c !== undefined && c !== false));
  return el;
};
h.svg = new Set(['svg', 'g', 'path', 'rect', 'line', 'text', 'circle', 'polyline', 'tspan']);

const Lean = (() => {
  const keywords = new Set(('def theorem let if then else do match with fun by termination_by decreasing_by ' +
    'example instance structure inductive where show have from in return').split(' '));
  const token = /(\/-[\s\S]*?-\/|--[^\n]*)|("(?:[^"\\]|\\.)*"|'(?:[^'\\]|\\.)')|(\b\d+\b)|([A-Za-z_α-ω][\w.!?']*)|(\.[A-Za-z_][\w!?']*|\s+|[\s\S])/gu;

  /* Whole text in, one array of nodes for each line out: a comment can cover several lines. */
  const lines = (source, refs) => {
    const out = [[]];
    const put = (text, make) => text.split('\n').forEach((part, i) => {
      if (i) out.push([]);
      if (part) out[out.length - 1].push(make(part));
    });
    for (const [, comment, literal, number, word, other] of source.matchAll(token)) {
      if (comment) put(comment, (t) => h('span', { class: 'c' }, t));
      else if (literal || number) put(literal || number, (t) => h('span', { class: 'l' }, t));
      else if (word && keywords.has(word)) put(word, (t) => h('span', { class: 'k' }, t));
      else if (word && refs && refs.has(word)) {
        put(word, (t) => h('button', {
          type: 'button', class: 'ref', title: 'Show the definition of ' + t,
          onclick: (event) => showDefinition(event.currentTarget, t, refs.get(t)),
        }, t));
      } else put(word || other, (t) => document.createTextNode(t));
    }
    return out;
  };

  const block = (source, refs) => h('code', { class: 'lean' },
    lines(source, refs).map((nodes) => h('span', { class: 'line' }, nodes, '\n')));

  /* The lines that count as code: no blank line, no comment. The data counts in the same way. */
  const counts = (texts) => {
    let inside = false;
    return texts.map((line) => {
      const t = line.trim();
      if (inside) { if (t.includes('-/')) inside = false; return false; }
      if (t.startsWith('/-')) { inside = !t.includes('-/'); return false; }
      return t !== '' && !t.startsWith('--');
    });
  };

  return { lines, block, counts };
})();

const showDefinition = (button, name, source) => {
  const box = document.getElementById('definition');
  box.replaceChildren(
    h('div', { class: 'definition-head' }, h('strong', {}, name),
      h('button', { type: 'button', class: 'quiet', onclick: () => { box.hidePopover(); button.focus(); } }, 'Close')),
    h('pre', { tabindex: 0, 'aria-label': 'Definition of ' + name }, Lean.block(source)));
  if (!box.matches(':popover-open')) box.showPopover();
  const at = button.getBoundingClientRect();
  const size = box.getBoundingClientRect();
  const below = at.bottom + 8 + size.height < innerHeight;
  box.style.left = Math.max(12, Math.min(at.left, innerWidth - size.width - 12)) + 'px';
  box.style.top = (below ? at.bottom + 8 : Math.max(12, at.top - size.height - 8)) + 'px';
  box.querySelector('button').focus();
};

const Format = {
  count: (n) => Math.round(n).toLocaleString('en-US'),
  bytes: (n) => Math.round(n).toLocaleString('en-US') + ' bytes',
  /* 2.785 is stored a little below 2.785: the small addition rounds it as written. */
  three: (x) => (x >= 100 ? Format.count(x) : (x * (1 + 1e-9)).toFixed(x >= 10 ? 1 : 2)),
  /* Times below one thousandth of a second read better in millionths. */
  time: (ms) => (ms < 0.5 ? Format.three(ms * 1000) + ' µs' : Format.three(ms) + ' ms'),
  ratio: (x) => (x >= 10 ? Format.count(x) : x.toFixed(1)),
  ordinal: (n) => n + (['th', 'st', 'nd', 'rd'][n % 100 > 10 && n % 100 < 14 ? 0 : n % 10] || 'th'),
  list: (items) => items.length < 2 ? items.join('') : items.slice(0, -1).join(', ') + ' and ' + items[items.length - 1],
  lines: (n) => n + (n === 1 ? ' line' : ' lines'),
};

/* A short time is rounded hard in milliseconds and a high speed is not (and the other way round):
   take the one of the two measured values that lost less to rounding. */
const milliseconds = (step, size) => {
  const m = step.speed[size];
  if (!m) return null;
  return 0.0005 / m.milliseconds <= 0.005 / m.megabytesPerSecond
    ? m.milliseconds : Number(size) / m.megabytesPerSecond / 1000;
};

/* One entry for each counted line of code, in order: whether this step added it. */
const seats = (step) => {
  const kept = step.change
    ? step.change.filter((c) => c.kind !== 'removed')
    : step.code.replace(/\n$/, '').split('\n').map((text) => ({ kind: 'same', text }));
  const counted = Lean.counts(kept.map((c) => c.text));
  return kept.filter((_, i) => counted[i]).map((c) => ({ added: c.kind === 'added' }));
};
