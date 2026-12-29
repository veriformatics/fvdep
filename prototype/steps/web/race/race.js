'use strict';
/* The boats and the race: a replay of the measured times. */

/* A program seen from above: one pair of oars for each line of code. */
const boat = (step, unit, half, mark) => {
  const all = seats(step);
  const tip = Math.max(5, unit * 1.6);
  const small = half < 13;
  const hull = half > 20 ? 4.5 : small ? 2.2 : 3;
  const reach = half - hull - (small ? 3 : 3.5);
  const length = all.length * unit + tip * 2.4;
  const c = half;
  const paths = { up: ['', '', '', ''], down: ['', '', '', ''] };
  all.forEach((seat, i) => {
    const x = (tip + (i + 0.5) * unit).toFixed(1);
    const kind = mark && seat.added ? 2 : 0;
    for (const [side, sign] of [['up', -1], ['down', 1]]) {
      const end = c + sign * (hull + reach);
      paths[side][kind] += 'M' + x + ' ' + c + 'V' + end.toFixed(1);
      if (!small) paths[side][kind + 1] += 'M' + x + ' ' + (end - sign * reach * 0.38).toFixed(1) + 'V' + end.toFixed(1);
    }
  });
  /* Close oars need thin lines, or they run together. */
  const thin = 'stroke-width:' + Math.min(1, unit * 0.42).toFixed(2), wide = 'stroke-width:' + Math.min(2, unit * 0.5).toFixed(2);
  const oars = (side) => h('g', { class: 'oars ' + side },
    h('path', { class: 'shaft', style: thin, d: paths[side][0] }), h('path', { class: 'blade', style: wide, d: paths[side][1] }),
    paths[side][2] && h('path', { class: 'shaft added', style: thin, d: paths[side][2] }),
    paths[side][3] && h('path', { class: 'blade added', style: wide, d: paths[side][3] }));
  const L = length;
  const bow = tip * 2;
  const svg = h('svg', { class: 'boat', width: L + 3, height: half * 2, viewBox: '0 0 ' + (L + 3) + ' ' + half * 2, 'aria-hidden': 'true' },
    oars('up'), oars('down'),
    h('path', { class: 'hull', d: 'M0 ' + c + 'Q' + tip * 0.7 + ' ' + (c - hull) + ' ' + tip * 1.4 + ' ' + (c - hull) +
      'H' + (L - bow) + 'Q' + (L - bow * 0.4) + ' ' + (c - hull * 0.8) + ' ' + L + ' ' + c +
      'Q' + (L - bow * 0.4) + ' ' + (c + hull * 0.8) + ' ' + (L - bow) + ' ' + (c + hull) + 'H' + tip * 1.4 +
      'Q' + tip * 0.7 + ' ' + (c + hull) + ' 0 ' + c + 'Z' }),
    h('circle', { class: 'ball', cx: L, cy: c, r: small ? 1.6 : 2.2 }));
  svg.boatLength = L;
  svg.sweep = (degrees) => {
    const [up, down] = svg.querySelectorAll('.oars');
    up.setAttribute('transform', 'translate(0 ' + c + ') skewX(' + degrees + ') translate(0 ' + -c + ')');
    down.setAttribute('transform', 'translate(0 ' + c + ') skewX(' + -degrees + ') translate(0 ' + -c + ')');
  };
  svg.sweep(14);
  return svg;
};

const card = (number, extra) => h('span', { class: 'card' + (extra ? ' ' + extra : '') }, String(number));

const sizesOf = (operation) =>
  [...new Set(operation.steps.flatMap((s) => Object.keys(s.speed)))].sort((a, b) => a - b);

const Race = (() => {
  const still = matchMedia('(prefers-reduced-motion: reduce)');
  const places = {};          /* view → { t, started }: the full race and the small one keep their own clock */
  let operation = null, view = 'full', size = null, factor = 1, selected = null;
  let runners = [], ui = {}, running = false, last = 0, stopAt = Infinity, seen = [], raced = new Set();
  let onSize = () => {};

  const state = () => places[view];
  const timed = () => runners.filter((r) => r.ms !== null);
  const order = () => timed().sort((a, b) => a.ms - b.ms);
  const first = () => order()[0].ms;
  const total = () => order().at(-1).ms;

  const factors = () => {
    const out = [1];
    for (let f = 10; ; f *= 10) {
      if (total() * f >= 1000) out.push(f);
      if (first() * f >= 1000) return out;
    }
  };

  const setSize = (next) => {
    size = next;
    runners = operation.steps.map((step) => ({ step, ms: size ? milliseconds(step, size) : null }));
    order().forEach((r, i) => { r.place = i + 1; });
    places.full = { t: 0 };
    places.small = { t: size ? first() : 0 };
    running = false;
    seen = runners.map(() => 0);
    if (size) factor = total() >= 50 ? 1 : factors().at(-1);
  };

  const open = (nextOperation, nextView, step) => {
    running = false;
    view = nextView;
    selected = step;
    if (operation !== nextOperation) {
      operation = nextOperation;
      raced = new Set();
      const all = sizesOf(operation);
      setSize(all.includes('1000000') ? '1000000' : all.at(-1) || null);
    }
    if (view === 'small') places.small = { t: size ? first() : 0 };
    return build();
  };

  /* ---- running ---- */

  const frame = (now) => {
    if (!running) return;
    if (!ui.root.isConnected) { running = false; return; }
    const s = state();
    s.t += Math.max(0, now - last) / factor;
    last = now;
    runners.forEach((r, i) => { if (r.ms !== null && s.t > 0 && s.t < r.ms) seen[i]++; });
    if (s.t >= stopAt) { s.t = stopAt; running = false; }
    draw();
    if (running) requestAnimationFrame(frame);
  };

  const run = (until) => {
    const s = state();
    stopAt = until;
    if (s.t >= until) s.t = 0;
    if (s.t === 0) seen = runners.map(() => 0);
    ui.root.classList.remove('glide');
    if (view === 'full') raced.add(size);
    running = true;
    last = performance.now();
    draw();
    requestAnimationFrame(frame);
  };
  const pause = () => { running = false; draw(); };
  const jump = (t) => {
    running = false;
    ui.root.classList.toggle('glide', !still.matches);
    state().t = t;
    raced.add(size);
    draw();
  };
  const nextFinish = () => order().find((r) => r.ms > state().t * (1 + 1e-9));

  /* ---- what the replay says ---- */

  const clock = (t) => (total() < 1 ? (t * 1000).toFixed(1) + ' µs' : t.toFixed(2) + ' ms');
  const stepList = (rs) => (rs.length === 1 ? 'step ' : 'steps ') + Format.list(rs.map((r) => r.step.number).sort((a, b) => a - b));
  const capital = (text) => text[0].toUpperCase() + text.slice(1);

  /* The winner of an earlier race, when another program wins this one. */
  const dethroned = () => {
    const winner = order()[0].step;
    for (const other of [...raced].filter((s) => s !== size)) {
      const best = runners.filter((r) => r.step.speed[other] && r.ms !== null)
        .reduce((a, b) => (milliseconds(b.step, other) < milliseconds(a.step, other) ? b : a));
      if (best.step !== winner) return { runner: best, other };
    }
    return null;
  };

  const say = () => {
    const t = state().t;
    const done = order().filter((r) => r.ms <= t * (1 + 1e-9));
    const slowest = order().at(-1);
    if (!done.length) {
      return t === 0 ? 'Every program gets the same ' + Format.bytes(size) + '. A lane opens its program.'
        : 'The race is on.';
    }
    const now = done.at(-1);
    if (now === slowest) {
      const unseen = timed().filter((r) => seen[runners.indexOf(r)] === 0);
      if (factor === 1 && !still.matches && unseen.length && unseen.length < timed().length && raced.has(size)) {
        return 'It is over after ' + Format.time(slowest.ms) + '. ' + capital(stepList(unseen)) +
          ' finished before your screen could draw one picture of the race.';
      }
      return 'Step ' + now.step.number + ' finishes last, after ' + Format.time(now.ms) + '. Step ' + order()[0].step.number +
        ' was ' + Format.ratio(now.ms / first()) + ' times faster.';
    }
    const old = now.place === 1 && dethroned();
    if (old) {
      return 'Step ' + now.step.number + ' finishes first, after ' + Format.time(now.ms) + '. Step ' + old.runner.step.number +
        ', the winner with ' + Format.bytes(old.other) + ', has done ' + Format.count(size * t / old.runner.ms) + ' of ' + Format.bytes(size) + '.';
    }
    return 'Step ' + now.step.number + ' finishes ' + (now.place === 1 ? 'first' : Format.ordinal(now.place)) + ', after ' + Format.time(now.ms) +
      '. Step ' + slowest.step.number + ' has done ' + Format.count(size * t / slowest.ms) + ' of ' + Format.bytes(size) + '.';
  };

  /* The one next thing worth doing, or nothing. */
  const suggest = () => {
    const t = state().t;
    if (view === 'small' || (running && factor === 1)) return null;
    const next = nextFinish();
    if (next && still.matches) return null;
    if (next && t > 0 && (!running || (next.ms - t) * factor > 6000)) {
      return ['Go to the finish of step ' + next.step.number, () => jump(next.ms)];
    }
    if (next) return null;
    const slow = factors().at(-1);
    if (factor === 1 && !still.matches && seen.some((n, i) => n === 0 && runners[i].ms !== null)) {
      return ['Watch it ' + Format.count(slow) + ' times slower', () => { factor = slow; ui.sync(); jump(0); run(total()); }];
    }
    const other = sizesOf(operation).find((s) => !raced.has(s));
    if (other) {
      return ['Race again with ' + Format.bytes(other), () => {
        setSize(other); factor = factors().at(-1); onSize(size); rebuild();
        if (still.matches) jump(first()); else run(total());
      }];
    }
    return null;
  };

  /* ---- drawing ---- */

  const draw = () => {
    const { t } = state();
    const W = ui.width, Z = ui.dock;
    runners.forEach((r, i) => {
      const lane = ui.lanes[i];
      const p = r.ms === null ? 0 : Math.min(1, t / r.ms);
      const bow = Z + p * (W - Z);
      lane.boat.style.transform = 'translateX(' + (bow - lane.length).toFixed(2) + 'px)';
      lane.wake.style.transform = 'scaleX(' + p.toFixed(5) + ')';
      /* Forty strokes from the start to the finish, for every boat. */
      lane.svg.sweep(running && !still.matches ? 14 - 26 * Math.sin(p * 40 * 2 * Math.PI) : 14);
      const done = r.ms !== null && t >= r.ms * (1 - 1e-9);
      lane.root.classList.toggle('done', done);
      lane.root.classList.toggle('moving', !done && t > 0 && r.ms !== null && view === 'full');
      const show = done || view === 'small';
      lane.place.textContent = r.ms === null ? '' : show ? Format.ordinal(r.place) : '';
      lane.time.textContent = r.ms === null ? 'Not measured' : show ? Format.time(r.ms)
        : t > 0 ? (p * 100).toFixed(1) + '%' : '';
    });
    if (!size) return;
    ui.clock.textContent = clock(t);
    if (view === 'small') {
      const winner = order()[0];
      ui.call.textContent = running ? '' : 'As step ' + winner.step.number + ' finishes, after ' + Format.time(winner.ms) + '.';
      ui.go.textContent = running ? 'Pause' : 'Replay';
      return;
    }
    const mark = order().filter((r) => r.ms <= t).length + '/' + running + '/' + (t > 0) + '/' + factor;
    const advice = suggest();
    if (ui.mark !== mark + (advice ? advice[0] : '')) {
      ui.mark = mark + (advice ? advice[0] : '');
      ui.call.textContent = say();
      ui.advice.hidden = !advice;
      if (advice) { ui.advice.textContent = advice[0]; ui.advice.onclick = advice[1]; }
    }
    const over = t >= total();
    ui.go.textContent = still.matches ? (over ? 'Back to the start' : 'Next finish')
      : running ? 'Pause' : t === 0 ? 'Start the race' : over ? 'Race again' : 'Continue';
    ui.next.disabled = !nextFinish();
  };

  const measure = () => {
    if (!ui.root) return;
    const style = getComputedStyle(ui.root);
    const unit = parseFloat(style.getPropertyValue('--seat'));
    const half = parseFloat(style.getPropertyValue('--half'));
    if (ui.unit !== unit || ui.half !== half) {
      ui.unit = unit; ui.half = half;
      runners.forEach((r, i) => {
        const lane = ui.lanes[i];
        lane.svg = boat(r.step, unit, half);
        lane.length = lane.svg.boatLength;
        lane.boat.replaceChildren(lane.svg);
      });
      ui.dock = Math.max(...ui.lanes.map((l) => l.length)) + 8;
      ui.root.style.setProperty('--dock', ui.dock + 'px');
    }
    ui.width = ui.lanes[0].track.clientWidth;
    draw();
  };
  const watcher = new ResizeObserver(measure);

  const choice = (name, legend, options, value, pick) => h('fieldset', { class: 'choice' }, h('legend', {}, legend),
    options.map(([v, label]) => h('label', {},
      h('input', { type: 'radio', name, value: v, checked: String(v) === String(value), onchange: () => pick(v) }), h('span', {}, label))));

  const rebuild = () => {
    const old = ui.root;
    const id = document.activeElement && old.contains(document.activeElement) ? document.activeElement : null;
    const again = id && (id.type === 'radio' ? 'input[name="' + id.name + '"]:checked' : id.id ? '#' + CSS.escape(id.id) : null);
    old.replaceWith(build());
    measure();
    if (again) { const el = ui.root.querySelector(again) || ui.go; if (el) el.focus({ preventScroll: true }); }
  };

  /* The boats slide from where they were to where the other input size puts them. */
  const changeSize = (v) => {
    const before = ui.lanes.map((l) => [l.boat.style.transform, l.wake.style.transform]);
    setSize(v); onSize(size); rebuild();
    if (still.matches) return;
    ui.lanes.forEach((l, i) => { [l.boat.style.transform, l.wake.style.transform] = before[i]; });
    ui.root.getBoundingClientRect();
    ui.root.classList.add('glide');
    draw();
  };

  const build = () => {
    watcher.disconnect();
    ui = { lanes: [] };
    const small = view === 'small';
    const n = operation.steps.length;
    const proven = operation.steps.every((s) => s.proof.status === 'proven');
    const list = h('ol', { class: 'lanes' }, runners.map((r) => {
      const { step } = r;
      const lane = { boat: h('span', { class: 'boat-holder' }), wake: h('span', { class: 'wake' }),
        place: h('span', { class: 'place' }), time: h('span', { class: 'time' }) };
      lane.track = h('span', { class: 'track' }, lane.wake, lane.boat);
      lane.root = h('a', { class: 'lane' + (r.ms === null ? ' unmeasured' : ''), id: 'lane-' + step.number,
        href: '#' + operation.id + '/' + step.number, 'aria-current': step.number === selected ? 'page' : null },
        card(step.number), h('span', { class: 'name' }, step.title), h('span', { class: 'length' }, Format.lines(step.lines)),
        lane.track, lane.place, lane.time);
      ui.lanes.push(lane);
      return h('li', {}, lane.root);
    }));
    const sizes = sizesOf(operation);
    const sizeChoice = sizes.length > 0 && choice('size', 'Input', sizes.map((s) => [s, Format.bytes(s)]), size, (v) => { changeSize(v); });
    const marks = size && h('div', { class: 'axis', 'aria-hidden': 'true' }, h('span', { class: 'oar-key' }, 'One pair of oars is one line of code.'), h('span', { class: 'marks' },
      [0, 0.25, 0.5, 0.75, 1].map((p) => h('span', { style: '--p:' + p },
        p === 0 ? 'Start' : p === 1 ? 'Finish' : [Format.count(size * p), !small && h('i', {}, ' bytes')]))), h('span', { class: 'time-key' }, 'Time'));
    ui.call = h('p', { class: 'call', role: 'status' });
    ui.clock = h('output', { class: 'clock', 'aria-label': 'Race time', 'aria-live': 'off' });

    if (!size) {
      ui.root = h('section', { class: 'course alone ' + view, id: 'race', 'aria-label': 'Programs' }, h('div', { class: 'inner' },
        h('div', { class: 'course-head' }, h('div', {}, h('h2', {}, 'One program, no race yet'),
          h('p', {}, operation.note || 'No speed is measured for this operation.'))),
        list));
    } else if (small) {
      ui.go = h('button', { type: 'button', id: 'go', class: 'plain', onclick: () => {
        if (running) return pause();
        factor = factors().at(-1); state().t = 0; run(first());
      } });
      ui.root = h('section', { class: 'course small', id: 'race', 'aria-label': 'The race, and all programs' }, h('div', { class: 'inner' },
        h('div', { class: 'course-head' }, sizeChoice, ui.call, !still.matches && ui.go,
          h('a', { class: 'growth-link', href: '#' + operation.id + '/growth' }, 'Size and speed')),
        marks, list));
    } else {
      ui.go = h('button', { type: 'button', class: 'go', id: 'go', onclick: () => {
        if (still.matches) { const next = nextFinish(); return jump(next ? next.ms : 0); }
        if (running) pause(); else run(total());
      } });
      ui.next = h('button', { type: 'button', class: 'plain', id: 'next-finish', hidden: still.matches, onclick: () => jump(nextFinish().ms) }, 'Next finish');
      ui.advice = h('button', { type: 'button', class: 'advice', id: 'advice', hidden: true });
      const speed = !still.matches && choice('factor', 'Replay speed',
        factors().map((f) => [f, f === 1 ? 'Real time' : '1/' + Format.count(f)]), factor, (v) => { factor = v; ui.mark = ''; draw(); });
      ui.root = h('section', { class: 'course full', id: 'race', 'aria-labelledby': 'race-title' }, h('div', { class: 'inner' },
        h('div', { class: 'course-head' },
          h('div', {}, h('h2', { id: 'race-title' }, 'Race the ' + n + ' programs'),
            h('p', {}, 'A replay of measured times.' + (proven ? ' A machine checked that every program always gives the one correct result, so the programs differ in speed and memory, not in the result.' : ''))),
          sizeChoice),
        marks, list,
        h('div', { class: 'controls' }, ui.go, ui.next, speed, ui.clock),
        h('div', { class: 'say' }, ui.call, ui.advice),
        h('p', { class: 'source' }, 'The finish times are measured: ' + STEPS.measured.processor + ', ' + STEPS.measured.date +
          '. Between the start and the finish, the replay moves each boat at an even pace.')));
      /* A choice made by the replay itself must show in the controls. */
      ui.sync = () => ui.root.querySelectorAll('input[name=factor]').forEach((i) => { i.checked = i.value === String(factor); });
    }
    const drawn = ui;
    requestAnimationFrame(() => { if (ui === drawn) { watcher.observe(ui.root); measure(); } });
    return ui.root;
  };

  still.addEventListener('change', () => { if (ui.root && ui.root.isConnected) rebuild(); });

  return {
    open, get size() { return size; }, set onSize(f) { onSize = f; },
    get first() { return size ? order()[0] : null; },
    pickSize(v) { if (v !== size) changeSize(v); },
  };
})();
