/* The ground: speed above, layers of code below, one core for each step. Both plots share the steps' positions. */
(function () {
  const num = (n) => n.toLocaleString('en-US');
  const speedText = (v) => (v < 10 ? v.toFixed(1) : num(Math.round(v)));
  const f = (n) => n.toFixed(1);

  function draw({ model, width, height, wide, current, age, size, sizes }) {
    const left = wide ? 72 : 44;
    const right = wide ? (sizes.length ? 132 : 24) : 12;
    const n = model.programs.length;
    const spacing = (width - left - right) / n;
    const x = (i) => left + spacing * (i + 0.5);
    const core = Math.min(wide ? 92 : 44, Math.max(20, spacing * 0.52));
    const speedTop = wide ? 34 : 30;
    const speedBottom = sizes.length ? Math.round(height * (wide ? 0.36 : height < 300 ? 0.42 : 0.34)) : 0;
    const head = wide ? 84 : 40;
    const groundTop = speedBottom + head;
    const most = Math.max(...model.lines);
    /* A short program stays low: the ground never fills the sky with one tall layer. */
    const unit = Math.min(wide ? 13 : 11, (height - groundTop) / most);
    const yLine = (lines) => height - lines * unit;
    let svg = '<defs>' + Rock.patterns(model.ages.map((a) => a.number)) +
      '<linearGradient id="round"><stop offset="0" stop-color="#000" stop-opacity=".34"/><stop offset=".22" stop-color="#000" stop-opacity=".04"/><stop offset=".38" stop-color="#fff" stop-opacity=".26"/><stop offset=".6" stop-color="#fff" stop-opacity="0"/><stop offset="1" stop-color="#000" stop-opacity=".38"/></linearGradient></defs>';

    /* Speed */
    const values = sizes.flatMap((s) => model.programs.map((p) => p.step.speed[s]?.megabytesPerSecond).filter(Boolean));
    let ySpeed = null;
    if (values.length) {
      const low = Math.floor(Math.log10(Math.min(...values)));
      const high = Math.log10(Math.max(...values) * 1.15);
      ySpeed = (v) => speedBottom - ((Math.log10(v) - low) / (high - low)) * (speedBottom - speedTop);
      for (let d = low; d <= high; d++) {
        const y = f(ySpeed(10 ** d));
        svg += '<path class="grid" d="M' + left + ' ' + y + 'H' + (width - (wide ? right : 0)) + '"/><text class="tick" x="' + (left - 7) + '" y="' + y + '" dy=".33em" text-anchor="end">' + num(10 ** d) + '</text>';
      }
      svg += '<text class="axis" x="' + (wide ? 24 : 12) + '" y="14">MB per second. Each line is 10 times the one below.</text>';
    }

    /* Layers: each age is one body from the step before it to the step that removed it. */
    const base = model.programs.map(() => 0);
    const bodies = [];
    const blocks = [];
    for (const a of model.ages) {
      const birth = model.ages.indexOf(a);
      let end = birth;
      a.left.forEach((c, i) => { if (c) end = i; });
      const from = Math.max(0, birth - 1);
      const to = Math.min(n - 1, end + 1);
      const low = base.slice();
      const high = base.map((b, i) => b + a.left[i]);
      const edge = (h, i0, i1, back) => {
        const s = back ? -1 : 1;
        let d = '';
        for (let i = i0; back ? i >= i1 : i <= i1; i += s) {
          const inX = i === 0 && !back ? left : i === n - 1 && back ? width : x(i) - (s * core) / 2;
          const outX = i === n - 1 && !back ? width : i === 0 && back ? left : x(i) + (s * core) / 2;
          const y = f(yLine(h[i]));
          if (d) { const p = x(i - s) + (s * core) / 2; const m = (p + inX) / 2; d += 'C' + f(m) + ' ' + f(yLine(h[i - s])) + ' ' + f(m) + ' ' + y + ' ' + f(inX) + ' ' + y; } else d = f(inX) + ' ' + y;
          d += 'H' + f(outX);
        }
        return d;
      };
      const d = 'M' + edge(high, from, to, false) + 'L' + edge(low, to, from, true) + 'Z';
      const off = age && age !== a.number;
      const r = Rock.rock(a.number);
      bodies.push('<g class="body' + (off ? ' off' : '') + '" data-choose-age="' + a.number + '"><path d="' + d + '" fill="' + r.tint + '"/><path d="' + d + '" fill="url(#rock-' + a.number + ')" opacity="' + (age === a.number ? 0.8 : 0.38) + '"/><title>Layer of step ' + a.number + ': ' + Lean.escape(a.title) + '</title></g>');
      a.left.forEach((c, i) => {
        if (!c) return;
        const y = yLine(high[i]);
        const h = c * unit;
        blocks.push('<g class="block' + (off ? ' off' : '') + '"><rect x="' + f(x(i) - core / 2) + '" y="' + f(y) + '" width="' + f(core) + '" height="' + f(h) + '" fill="url(#rock-' + a.number + ')"/>' +
          (h > 15 ? '<rect class="chip" x="' + f(x(i) - 9) + '" y="' + f(y + h / 2 - 8) + '" width="18" height="16" rx="2"/><text class="chip-text" x="' + f(x(i)) + '" y="' + f(y + h / 2) + '" dy=".35em" text-anchor="middle">' + a.number + '</text>' : '') + '</g>');
      });
      high.forEach((h, i) => { base[i] = h; });
    }
    svg += '<g>' + bodies.join('') + '</g>';

    /* The surface: the size of each program. */
    const top = 'M' + left + ' ' + f(yLine(model.lines[0])) + model.lines.map((l, i) => {
      const y = f(yLine(l));
      if (!i) return 'H' + f(i === n - 1 ? width : x(0) + core / 2);
      const p = x(i - 1) + core / 2, q = x(i) - core / 2, m = f((p + q) / 2);
      return 'C' + m + ' ' + f(yLine(model.lines[i - 1])) + ' ' + m + ' ' + y + ' ' + f(q) + ' ' + y + 'H' + f(i === n - 1 ? width : x(i) + core / 2);
    }).join('');
    svg += '<path class="surface" d="' + top + '"/>';
    const stepLines = most > 25 ? 10 : 5;
    for (let l = stepLines; l <= most; l += stepLines) {
      svg += '<path class="tick-mark" d="M' + (left - 5) + ' ' + f(yLine(l)) + 'H' + left + '"/><text class="tick" x="' + (left - 7) + '" y="' + f(yLine(l)) + '" dy=".33em" text-anchor="end">' + l + '</text>';
    }
    svg += '<text class="axis" x="' + (wide ? 24 : 12) + '" y="' + (speedBottom + (wide ? 34 : 26)) + '">Lines of code</text>';

    /* Cores */
    model.programs.forEach((p, i) => {
      const y = yLine(model.lines[i]);
      const point = ySpeed && p.step.speed[size] ? ySpeed(p.step.speed[size].megabytesPerSecond) : speedBottom;
      if (ySpeed) svg += '<path class="rod" d="M' + f(x(i)) + ' ' + f(y) + 'V' + f(point) + '"/>';
    });
    svg += blocks.join('');
    model.programs.forEach((p, i) => {
      const y = yLine(model.lines[i]);
      svg += '<rect class="core' + (current === p.step.number ? ' here' : '') + '" x="' + f(x(i) - core / 2) + '" y="' + f(y) + '" width="' + f(core) + '" height="' + f(height - y) + '" fill="url(#round)"/>';
    });

    /* Speed lines on top */
    if (ySpeed) {
      const names = [];
      for (const s of [...sizes].sort((a, b) => (a === size) - (b === size))) {
        const on = s === size;
        let d = '';
        let lastPoint = null;
        const dots = [];
        model.programs.forEach((p, i) => {
          const v = p.step.speed[s]?.megabytesPerSecond;
          if (!v) { lastPoint = null; return; }
          const y = ySpeed(v);
          d += (lastPoint ? 'L' : 'M') + f(x(i)) + ' ' + f(y);
          lastPoint = { y, i };
          if (on) {
            const here = current === p.step.number;
            dots.push('<circle class="dot' + (here ? ' here' : '') + '" cx="' + f(x(i)) + '" cy="' + f(y) + '" r="' + (here ? 6 : 4) + '"/>');
            if (wide || here) {
              const under = y < speedTop + 16;
              dots.push('<text class="value" x="' + f(x(i)) + '" y="' + f(under ? y + 22 : y - 11) + '" text-anchor="middle">' + speedText(v) + '</text>');
            }
          }
        });
        svg += '<path class="speed' + (on ? ' on' : '') + '" d="' + d + '"/>' + dots.join('');
        if (wide && lastPoint) names.push({ x: x(lastPoint.i) + 24, y: lastPoint.y, text: num(+s) + ' bytes', on });
      }
      /* Names of the lines, moved apart where two lines end close together. */
      names.sort((a, b) => a.y - b.y);
      names.forEach((l, i) => { if (i) l.y = Math.max(l.y, names[i - 1].y + 16); });
      svg += names.map((l) => '<text class="line-name' + (l.on ? ' on' : '') + '" x="' + f(l.x) + '" y="' + f(l.y) + '" dy=".33em">' + l.text + '</text>').join('');
      const missing = model.programs.map((p, i) => (p.step.speed[size] ? -1 : i)).filter((i) => i >= 0);
      if (missing.length) svg += '<text class="axis" x="' + f((x(missing[0]) + x(missing.at(-1))) / 2) + '" y="' + (speedBottom - 10) + '" text-anchor="middle">not measured</text>';
    }

    return {
      svg: '<svg width="' + width + '" height="' + height + '" viewBox="0 0 ' + width + ' ' + height + '" aria-hidden="true">' + svg + '</svg>',
      steps: model.programs.map((p, i) => ({ step: p.step, x: x(i), surface: yLine(model.lines[i]), lines: model.lines[i] })),
      spacing, core,
    };
  }

  window.Ground = { draw, speedText, num };
})();
