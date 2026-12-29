'use strict';
/* Lines of code against speed, over all steps at once. */

const Growth = (() => {
  const still = matchMedia('(prefers-reduced-motion: reduce)');
  let scale = 'tens';
  let watcher = null;

  const niceStep = (max, parts) => {
    const raw = max / parts, base = 10 ** Math.floor(Math.log10(raw));
    return [1, 2, 5, 10].map((m) => m * base).find((s) => s >= raw);
  };

  const sentences = (operation, size) => {
    const pairs = operation.steps.slice(1).map((s, i) => ({ s, before: operation.steps[i] }));
    const speed = (s) => (s.speed[size] ? s.speed[size].megabytesPerSecond : null);
    const timed = pairs.filter(({ s, before }) => speed(s) && speed(before))
      .map((p) => ({ ...p, gain: speed(p.s) / speed(p.before) }));
    const out = [];
    const measured = operation.steps.filter(speed);
    if (measured.length > 1) {
      const a = measured[0], z = measured.at(-1), r = speed(z) / speed(a);
      out.push('From step ' + a.number + ' to step ' + z.number + ', the program grows from ' + a.lines + ' to ' + z.lines + ' lines and becomes ' +
        Format.ratio(r > 1 ? r : 1 / r) + ' times ' + (r > 1 ? 'faster.' : 'slower.'));
    }
    if (timed.length) {
      const best = timed.reduce((a, b) => (b.gain > a.gain ? b : a));
      out.push('The largest gain is step ' + best.s.number + ': ' + Format.ratio(best.gain) + ' times faster than step ' +
        best.before.number + ', with ' + (best.s.lines - best.before.lines) + ' more lines.');
    }
    const long = pairs.reduce((a, b) => (b.s.lines - b.before.lines > a.s.lines - a.before.lines ? b : a));
    if (!timed.length || long.s !== timed.reduce((a, b) => (b.gain > a.gain ? b : a)).s) out.push('The program grows most in step ' + long.s.number + ': ' + (long.s.lines - long.before.lines) + ' more lines.');
    const slower = timed.filter((p) => p.gain < 1);
    out.push(...slower.map((p) => 'With ' + Format.bytes(size) + ', step ' + p.s.number + ' is ' + Format.ratio(1 / p.gain) +
      ' times slower than step ' + p.before.number + '.'));
    const missing = operation.steps.filter((s) => !speed(s)).map((s) => s.number);
    if (missing.length) {
      out.push((missing.length === 1 ? 'Step ' : 'Steps ') + Format.list(missing) + (missing.length === 1 ? ' is' : ' are') +
        ' not measured with ' + Format.bytes(size) + '.');
    }
    return out;
  };

  const chart = (operation) => {
    const holder = h('div', { class: 'chart' });
    const all = operation.steps.map((step) => ({ step, seats: seats(step) }));
    const top = Math.max(...operation.steps.flatMap((s) => Object.values(s.speed).map((m) => m.megabytesPerSecond)));
    const tall = Math.max(...operation.steps.map((s) => s.lines));
    let shown = null, frame = 0;

    const target = (width) => {
      const phone = width < 560;
      const box = { left: 36, right: phone ? 14 : 40, top: 34, bottom: 30, width, height: phone ? 300 : 400 };
      const pad = 12;
      const inner = width - box.left - pad - box.right;
      const max = top * 1.12;
      const x = scale === 'tens'
        ? (v) => box.left + pad + inner * Math.log10(v) / Math.log10(max)
        : (v) => box.left + pad + inner * v / max;
      const y = (n) => box.height - box.bottom - (box.height - box.bottom - box.top) * n / tall;
      const ticks = [];
      if (scale === 'tens') for (let v = 1; v <= max; v *= 10) ticks.push(v);
      else for (let v = 0, s = niceStep(max, phone ? 3 : 6); v <= max; v += s) ticks.push(v);
      const at = all.map(({ step }) => { const m = step.speed[Race.size]; return m ? x(m.megabytesPerSecond) : null; });
      const sorted = at.filter((v) => v !== null).sort((a, b) => a - b);
      const gap = Math.min(...sorted.slice(1).map((v, i) => v - sorted[i]));
      return { box, x, y, ticks, at, wide: Math.max(3, Math.min(14, gap - 2.5)), plate: phone ? 16 : 20, phone };
    };

    /* A title goes to the right of its number, else to the left, else above, else nowhere: the table has it. */
    const placeTitles = (g) => {
      const taken = [];
      all.forEach(({ step }, i) => {
        if (g.at[i] === null) return;
        const t = g.y(step.lines);
        taken.push([g.at[i] - g.wide / 2 - 2, t, g.at[i] + g.wide / 2 + 2, g.box.height], [g.at[i] - 10, t - 24, g.at[i] + 10, t - 3]);
      });
      return all.map(({ step }, i) => {
        if (g.at[i] === null || g.phone) return null;
        const t = g.y(step.lines), wide = step.title.length * 7.1 + 6;
        for (const side of [1, -1, 0]) {
          const a = side === 1 ? g.at[i] + 14 : side === -1 ? g.at[i] - 14 - wide : g.at[i] - wide / 2;
          const box = side ? [a, t - 22, a + wide, t - 5] : [a, t - 44, a + wide, t - 27];
          if (box[0] < g.box.left || box[2] > g.box.width) continue;
          if (taken.some((o) => box[0] < o[2] && box[2] > o[0] && box[1] < o[3] && box[3] > o[1])) continue;
          taken.push(box);
          return side;
        }
        return null;
      });
    };

    /* The table holds the same links for the keyboard. */
    const link = (step, x, ...marks) => h('svg:a', { href: '#' + operation.id + '/' + step.number, class: 'column', tabindex: -1,
      transform: 'translate(' + x.toFixed(1) + ' 0)' }, ...marks);

    const paint = (g, at, titles) => {
      const { box, y } = g;
      const base = y(0);
      const lines = [];
      for (let n = 10; n <= tall; n += 10) lines.push(n);
      const present = all.map((s, i) => i).filter((i) => at[i] !== null);
      const unit = y(0) - y(1);
      holder.replaceChildren(h('svg', { width: box.width, height: box.height, viewBox: '0 0 ' + box.width + ' ' + box.height, role: 'img',
        'aria-label': 'Lines of code against speed for every step. The table below has the same numbers.' },
        lines.map((n) => [h('line', { class: 'grid', x1: box.left, x2: box.width - 4, y1: y(n), y2: y(n) }),
          h('text', { class: 'tick', x: box.left - 8, y: y(n) + 4, 'text-anchor': 'end' }, String(n))]),
        g.ticks.map((v) => [h('line', { class: 'mark', x1: g.x(v), x2: g.x(v), y1: base, y2: base + 6 }),
          h('text', { class: 'tick', x: g.x(v), y: base + 21, 'text-anchor': 'middle' }, Format.count(v))]),
        h('line', { class: 'base', x1: box.left, x2: box.width - 4, y1: base, y2: base }),
        h('polyline', { class: 'path', points: present.map((i) => at[i].toFixed(1) + ',' + (y(all[i].step.lines) - 13).toFixed(1)).join(' ') }),
        present.map((i) => {
          const t = y(all[i].step.lines);
          return link(all[i].step, at[i],
            h('rect', { class: 'touch', x: -Math.max(g.wide / 2 + 1, 6), y: t, width: Math.max(g.wide + 2, 12), height: base - t }),
            all[i].seats.map((seat, k) => h('rect', { class: seat.added ? 'seat added' : 'seat', x: -g.wide / 2, y: t + k * unit + 0.6, width: g.wide, height: Math.max(1, unit - 1.2) })));
        }),
        present.map((i) => {
          const { step } = all[i], t = y(step.lines);
          return link(step, at[i],
            h('rect', { class: 'plate', x: -g.plate / 2, y: t - 4 - g.plate, width: g.plate, height: g.plate, rx: 1 }),
            h('text', { class: g.phone ? 'number tight' : 'number', y: t - (g.phone ? 8 : 9), 'text-anchor': 'middle' }, String(step.number)),
            titles && titles[i] !== null && h('text', { class: 'title', x: 16 * titles[i], y: titles[i] ? t - 9 : t - 31,
              'text-anchor': ['end', 'middle', 'start'][titles[i] + 1] }, step.title));
        })));
    };

    const update = (animate) => {
      const width = holder.clientWidth;
      if (!width) return;
      const g = target(width);
      const titles = placeTitles(g);
      cancelAnimationFrame(frame);
      const from = shown;
      shown = g.at;
      if (!animate || still.matches || !from) return paint(g, g.at, titles);
      const begin = performance.now();
      const step = (now) => {
        const p = Math.min(1, (now - begin) / 500), e = 1 - (1 - p) ** 3;
        if (p === 1) return paint(g, g.at, titles);
        paint(g, g.at.map((v, i) => (v === null || from[i] === null ? v : from[i] + (v - from[i]) * e)), null);
        frame = requestAnimationFrame(step);
      };
      frame = requestAnimationFrame(step);
    };
    if (watcher) watcher.disconnect();
    watcher = new ResizeObserver(() => update(false));
    watcher.observe(holder);
    return { holder, update };
  };

  const table = (operation) => {
    const sizes = sizesOf(operation);
    const memory = sizes.includes('1000000') ? '1000000' : sizes.at(-1);
    return [h('p', { class: 'table-name', id: 'table-name' }, sizes.length ? 'All steps in numbers. Speed is in megabytes each second, for each size of input.' : 'All steps in numbers'),
      h('div', { class: 'table-holder', tabindex: 0, role: 'region', 'aria-labelledby': 'table-name' }, h('table', { 'aria-labelledby': 'table-name' },
      h('thead', {}, h('tr', {}, h('th', { scope: 'col' }, 'Step'), h('th', { scope: 'col', class: 'n' }, 'Lines of code'),
        h('th', { scope: 'col', class: 'n' }, 'Lines of proof'),
        sizes.length ? sizes.map((s) => h('th', { scope: 'col', class: 'n' }, Format.bytes(s))) : h('th', { scope: 'col' }, 'Speed'),
        memory && h('th', { scope: 'col', class: 'n' }, 'Memory with ' + Format.bytes(memory)), h('th', { scope: 'col' }, 'Proof'))),
      h('tbody', {}, operation.steps.map((s) => h('tr', {},
        h('th', { scope: 'row' }, h('a', { href: '#' + operation.id + '/' + s.number }, card(s.number), h('span', {}, s.title))),
        h('td', { class: 'n' }, String(s.lines)), h('td', { class: 'n' }, String(s.proof.lines)),
        sizes.length ? sizes.map((z) => h('td', { class: 'n' + (s.speed[z] ? '' : ' none') }, s.speed[z] ? Format.three(s.speed[z].megabytesPerSecond) : 'Not measured'))
          : h('td', { class: 'none' }, 'Not measured'),
        memory && h('td', { class: 'n' }, s.speed[memory] ? s.speed[memory].memoryMiB.toFixed(1) + ' MiB' : 'Not measured'),
        h('td', {}, proofMark(s.proof.status)))))))]; 
  };

  const build = (operation) => {
    const sizes = sizesOf(operation);
    if (operation.steps.length < 2 || !sizes.length) {
      return [h('section', { class: 'land', id: 'growth', 'aria-labelledby': 'growth-title' }, h('div', { class: 'inner' },
        h('h2', { id: 'growth-title', tabindex: -1 }, 'Size and speed'),
        h('p', {}, 'There is ' + (operation.steps.length === 1 ? 'one step' : 'no measured step') + ', so there is no growth to show yet.'),
        table(operation)))];
    }
    const c = chart(operation);
    const facts = h('ul', { class: 'facts', role: 'status' });
    const axis = h('p', { class: 'axis-name' });
    const choices = h('div', { class: 'choices' });
    const radio = (name, legend, options, value, pick) => h('fieldset', { class: 'choice' }, h('legend', {}, legend),
      options.map(([v, label]) => h('label', {}, h('input', { type: 'radio', name, value: v, checked: v === value, onchange: () => pick(v) }), h('span', {}, label))));
    const words = () => {
      facts.replaceChildren(...sentences(operation, Race.size).map((t) => h('li', {}, t)));
      axis.textContent = 'Speed with ' + Format.bytes(Race.size) + ', in megabytes each second. ' +
        (scale === 'tens' ? 'Each mark is ten times the mark before it.' : 'The marks are equal steps from zero.');
      const input = choices.querySelector('input[name=growth-size][value="' + Race.size + '"]');
      if (input) input.checked = true;
    };
    choices.append(
      radio('growth-size', 'Input', sizes.map((s) => [s, Format.bytes(s)]), Race.size, (v) => Race.pickSize(v)),
      radio('scale', 'Speed scale', [['tens', 'Ten times each mark'], ['equal', 'Equal steps']], scale, (v) => { scale = v; words(); c.update(true); }));
    words();
    Race.onSize = () => { words(); c.update(true); };
    return [
      h('section', { class: 'growth', id: 'growth', 'aria-labelledby': 'growth-title' }, h('div', { class: 'inner' },
        h('div', { class: 'course-head' }, h('div', {}, h('h2', { id: 'growth-title', tabindex: -1 }, 'Size and speed'),
          h('p', {}, 'Each column is a program, one block for each line. Higher is longer. Further right is faster.')), choices),
        h('p', { class: 'axis-name keys' }, h('span', {}, 'Lines of code'),
          h('span', {}, h('span', { class: 'key-new' }), 'New in this step'), h('span', {}, h('span', { class: 'key-old' }), 'From the step before')), c.holder, axis, facts)),
      h('section', { class: 'land numbers' }, h('div', { class: 'inner' }, table(operation)))];
  };

  return { build };
})();
