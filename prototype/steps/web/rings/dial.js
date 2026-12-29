/* The dial: the statement in the centre, one ring for each program.
   Distance from the centre = lines of code (even scale). Angle = speed (log or even scale). */
(function () {
  const esc = Lean.escape;
  const TAU = Math.PI / 180;
  const measureContext = document.createElement('canvas').getContext('2d');
  const FACE = '"Rings Engraved", "Trebuchet MS", sans-serif';

  /* ---- scales, shared by all operations so that the dials compare ---- */
  const steps = STEPS.operations.flatMap((o) => o.steps);
  const maxLines = Math.ceil(Math.max(...steps.map((s) => s.lines), 10) / 10) * 10;
  const speeds = steps.flatMap((s) => Object.values(s.speed || {}).map((v) => v.megabytesPerSecond));
  const lowDecade = speeds.length ? Math.floor(Math.log10(Math.min(...speeds))) : 0;
  const highDecade = speeds.length ? Math.log10(Math.max(...speeds)) : 3;
  const turnDecades = Math.max(4, Math.ceil(highDecade - lowDecade + 0.4));

  function evenTurn(op) {
    const top = Math.max(1, ...op.steps.flatMap((s) => Object.values(s.speed || {}).map((v) => v.megabytesPerSecond)));
    const nice = [1, 2, 4, 10, 20, 40, 100, 200, 400, 1000, 2000, 4000, 10000, 20000, 40000];
    return nice.find((n) => n >= top * 1.05) || top * 1.1;
  }

  const Scale = {
    log: {
      angle: (v) => (Math.log10(v) - lowDecade) / turnDecades * 360,
      marks() {
        const out = [];
        for (let d = 0; d < turnDecades; d++) {
          for (let m = 10; m < 100; m += m < 20 ? 1 : m < 50 ? 2 : 5) {
            const v = m / 10 * 10 ** (lowDecade + d);
            out.push({ v, size: m === 10 ? 3 : m % 10 === 0 ? 2 : 1, label: m === 10 || m === 20 || m === 50 });
          }
        }
        return out;
      },
    },
    even(op) {
      const turn = evenTurn(op);
      return {
        turn,
        angle: (v) => v / turn * 360,
        marks() {
          const out = [];
          for (let i = 0; i < 40; i++) out.push({ v: turn * i / 40, size: i % 10 === 0 ? 3 : i % 5 === 0 ? 2 : 1, label: i % 5 === 0 });
          return out;
        },
      };
    },
  };
  const scaleOf = (op, kind) => (kind === 'even' ? Scale.even(op) : Scale.log);

  const speedAt = (step, size) => (step.speed && step.speed[size] ? step.speed[size].megabytesPerSecond : null);

  /* ---- drawing helpers ---- */
  const r2 = (n) => Math.round(n * 100) / 100;
  function drawer(c) {
    const at = (r, a) => [r2(c + r * Math.sin(a * TAU)), r2(c - r * Math.cos(a * TAU))];
    return {
      at,
      arc(r, a, b) {
        const span = Math.min(b - a, 359.9);
        const [x0, y0] = at(r, a), [x1, y1] = at(r, a + span);
        return 'M' + x0 + ' ' + y0 + 'A' + r2(r) + ' ' + r2(r) + ' 0 ' + (span > 180 ? 1 : 0) + ' 1 ' + x1 + ' ' + y1;
      },
      sector(r0, r1, a, b) {
        const [x0, y0] = at(r0, a), [x1, y1] = at(r1, a), [x2, y2] = at(r1, b), [x3, y3] = at(r0, b);
        const big = b - a > 180 ? 1 : 0;
        return 'M' + x0 + ' ' + y0 + 'L' + x1 + ' ' + y1 + 'A' + r2(r1) + ' ' + r2(r1) + ' 0 ' + big + ' 1 ' + x2 + ' ' + y2 +
          'L' + x3 + ' ' + y3 + 'A' + r2(r0) + ' ' + r2(r0) + ' 0 ' + big + ' 0 ' + x0 + ' ' + y0 + 'Z';
      },
      ray(r0, r1, a, cls) {
        const [x0, y0] = at(r0, a), [x1, y1] = at(r1, a);
        return '<line class="' + cls + '" x1="' + x0 + '" y1="' + y0 + '" x2="' + x1 + '" y2="' + y1 + '"/>';
      },
      text(r, a, s, cls, size) {
        const [x, y] = at(r, a);
        return '<text class="' + cls + '" x="' + x + '" y="' + r2(y + size * 0.35) + '" font-size="' + r2(size) + '">' + esc(s) + '</text>';
      },
    };
  }

  /* The largest type at which the sentence fits into the circle, with the most even line ends. */
  function fitCircle(sentence, radius) {
    const words = sentence.split(/\s+/);
    let best = null, top = 0;
    for (let size = Math.floor(radius / 3); size > 7 && !(top && size < top * 0.86); size -= 0.5) {
      const leading = size * 1.2;
      measureContext.font = size + 'px ' + FACE;
      const widths = words.map((w) => measureContext.measureText(w).width), space = measureContext.measureText(' ').width;
      for (let n = 1; n <= 8; n++) {
        const edge = (n - 1) / 2 * leading + leading * 0.45;
        if (edge >= radius) break;
        const chord = Array.from({ length: n }, (_, i) => 2 * Math.sqrt(radius * radius - (Math.abs(i - (n - 1) / 2) * leading + leading * 0.45) ** 2));
        /* cost[i] after each line: the cheapest way to have set the first i words */
        let cost = [0], from = [];
        for (let l = 0; l < n; l++) {
          const next = [], back = [];
          for (let i = 0; i < words.length; i++) {
            if (cost[i] === undefined) continue;
            let w = -space;
            for (let j = i; j < words.length; j++) {
              w += widths[j] + space;
              if (w > chord[l]) break;
              const lonely = j === i && w < radius * 0.6 ? 0.4 : 0; /* a line of one short word reads as a slip */
              const c = cost[i] + (1 - w / chord[l]) ** 2 + lonely;
              if (next[j + 1] === undefined || c < next[j + 1]) { next[j + 1] = c; back[j + 1] = i; }
            }
          }
          cost = next; from.push(back);
        }
        const total = cost[words.length];
        if (total === undefined) continue;
        top = top || size;
        const score = total / n + (1 - size / top) * 0.8;
        if (best && best.score <= score) continue;
        const out = [];
        for (let l = n - 1, j = words.length; l >= 0; l--) { out.unshift(words.slice(from[l][j], j).join(' ')); j = from[l][j]; }
        best = { score, size, leading, lines: out };
      }
    }
    return best || { size: 7, leading: 8.4, lines: [sentence] };
  }

  /* ---- the example, drawn round the statement ---- */
  function example(op, d, u) {
    const ex = op.example || {};
    const f = Math.max(11, 16 * u);
    let out = '';
    if (ex.bytes && ex.bytes.length === 3) {
      const text = [ex.input, ex.result].find((t) => t && t.length === 4);
      if (!text) return '';
      const bits = ex.bytes.map((b) => b.toString(2).padStart(8, '0')).join('');
      const block = (r0, r1, a, b, r, label) => '<path class="block" d="' + d.sector(r0 * u, r1 * u, a + 1.5, b - 1.5) + '"/>' + d.text(r * u, (a + b) / 2, label, 'sym', f + 2);
      for (let i = 0; i < 4; i++) out += block(169, 193, i * 90, i * 90 + 90, 181, text[i]);
      for (let i = 0; i < 24; i++) out += d.text(203.5 * u, i * 15 + 7.5, bits[i], 'bit', f);
      for (let i = 0; i < 3; i++) out += block(214, 238, i * 120, i * 120 + 120, 226, String.fromCharCode(ex.bytes[i]));
      return out;
    }
    const pair = String(ex.input || '').split(' and ');
    if (pair.length === 2) {
      const [a, b] = pair.map((v) => v.split(/[.-]/));
      const n = Math.max(a.length, b.length);
      const first = a.findIndex((p, i) => p !== b[i]);
      const sign = { lt: '<', gt: '>', eq: '=' }[ex.result] || '';
      for (let i = 0; i < n; i++) {
        const from = i * 360 / n, mid = from + 180 / n;
        out += '<path class="block' + (first >= 0 && i > first ? ' block-open' : i === first ? ' block-first' : '') + '" d="' + d.sector(169 * u, 238 * u, from + 1.2, from + 360 / n - 1.2) + '"/>';
        const spread = 13 * (n > 3 ? 1 : 1.4);
        out += d.text(206 * u, mid - spread, a[i] || '', 'sym', f + 1);
        out += d.text(206 * u, mid, i === first ? sign : first < 0 || i < first ? '=' : '', 'bit', f + 1);
        out += d.text(206 * u, mid + spread, b[i] || '', 'sym', f + 1);
      }
    }
    return out;
  }

  /* ---- the dial ---- */
  function geometry(size) {
    const compact = size < 560;
    const u = size / 1000;
    const inner = (compact ? 205 : 250) * u, outer = 438 * u;
    return {
      size, compact, u, c: size / 2,
      disc: (compact ? 188 : 163) * u,
      radius: (lines) => inner + (outer - inner) * lines / maxLines,
      inner, outer, bead: compact ? Math.max(6.5, 17 * u) : 9,
      rim: [450 * u, 497 * u],
    };
  }

  /* o: op, size (px), input, scale, here ('statement' | 'all' | step number), hot (step number), angles (step → degrees) */
  function draw(o) {
    const g = geometry(o.size), d = drawer(g.c), u = g.u, c = r2(g.c);
    const scale = scaleOf(o.op, o.scale);
    const circle = (r, cls) => '<circle class="' + cls + '" cx="' + c + '" cy="' + c + '" r="' + r2(r) + '"/>';
    let s = '';

    s += circle(g.rim[1], 'rim') + circle(g.rim[0], 'face');

    /* rim marks, engraved along the rim */
    const small = g.compact ? 10 : 13;
    const engrave = (r, a, label, cls, size) => {
      const flip = a > 91 && a < 269, [x, y] = d.at(r, a);
      return '<text class="' + cls + '" transform="translate(' + x + ' ' + y + ') rotate(' + r2(flip ? a - 180 : a) + ')" y="' + r2(size * 0.35) + '" font-size="' + r2(size) + '">' + esc(label) + '</text>';
    };
    for (const m of scale.marks()) {
      const a = scale.angle(m.v);
      const len = [0, 6, 10, 15][m.size] * u * (g.compact ? 1.2 : 1);
      if (g.compact && m.size === 1) continue;
      s += d.ray(g.rim[0], g.rim[0] + len, a, m.size === 3 ? 'mark mark-main' : 'mark');
      if (m.label && (!g.compact || m.size === 3 || o.size > 400)) {
        const label = (m.v >= 1000 ? m.v.toLocaleString('en-US') : String(+m.v.toPrecision(3))) + (a < 0.01 ? ' MB/s' : '');
        s += engrave(482 * u, a, label, m.size === 3 ? 'num num-main' : 'num', m.size === 3 ? small + 1 : small - 1);
      }
    }
    for (let a = 0; a < 360; a += 90) s += d.ray(g.inner - 2, g.rim[0], a, a ? 'quarter' : 'start');

    /* open places: even line-count circles, whether or not a program is there */
    for (let n = 10; n <= maxLines; n += 10) s += circle(g.radius(n), 'open');

    /* rings */
    const beads = [];
    const rings = o.op.steps.map((step) => {
      const r = g.radius(step.lines);
      const v = speedAt(step, o.input);
      const a = o.angles[step.number];
      const here = o.here === step.number, hot = o.hot === step.number;
      const cls = 'ring' + (here ? ' here' : '') + (hot ? ' hot' : '');
      let bead = v == null ? 0 : a + (g.bead + 2) / r / TAU;
      const way = v == null ? -1 : 1;
      const clear = () => beads.every(([x, y]) => { const p = d.at(r, bead); return Math.hypot(p[0] - x, p[1] - y) >= g.bead * 2 + 1; });
      if (v == null) bead = -(g.bead + 2) / r / TAU;
      for (let i = 0; i < 120 && !clear(); i++) bead += way * 0.75;
      const p = d.at(r, bead);
      beads.push(p);
      return { step, r, v, a, cls, p, here, hot };
    });
    for (const k of rings) s += '<circle class="' + k.cls + ' track" cx="' + c + '" cy="' + c + '" r="' + r2(k.r) + '"/>';

    /* line-count labels sit on the open places */
    for (let n = 10; n <= maxLines; n += 10) {
      s += d.text(g.radius(n), 335, g.compact ? String(n) : n === maxLines ? n + ' lines' : String(n), 'lines', small);
    }

    /* speed arcs */
    const order = rings.slice().sort((x, y) => (x.here + x.hot * 0.5) - (y.here + y.hot * 0.5));
    for (const k of order) if (k.v != null && k.a > 0) s += '<path class="' + k.cls + ' travel" d="' + d.arc(k.r, 0, k.a) + '"/>';

    /* growth: from the statement through the end of every arc */
    if (o.here === 'all') {
      const ends = rings.filter((k) => k.v != null);
      let path = '';
      ends.forEach((k, i) => {
        if (!i) { path = 'M' + d.at(k.r, k.a).join(' '); return; }
        const q = ends[i - 1];
        for (let t = 1; t <= 24; t++) path += 'L' + d.at(q.r + (k.r - q.r) * t / 24, q.a + (k.a - q.a) * t / 24).join(' ');
      });
      if (path) s += '<path class="growth-back" d="' + path + '"/><path class="growth" d="' + path + '"/>';
    }

    /* the open ring leaves the dial as a tape; app.js gives it its length */
    const open = rings.find((k) => k.here);
    if (open) s += '<path class="tape" d=""/>';

    /* one proof for each program, from the statement straight to its ring */
    if (rings.length) {
      const n = rings.length, gap = n > 1 ? Math.min(6.2, 38 / (n - 1)) : 0;
      const seal = g.compact ? Math.max(3.6, 10 * u) : 7;
      rings.forEach((k, i) => {
        const a = 306 + (i - (n - 1) / 2) * gap, [x, y] = d.at(k.r, a);
        const ok = k.step.proof && k.step.proof.status === 'proven';
        const cls = (k.here ? ' here' : '') + (k.hot ? ' hot' : '');
        if (ok) s += d.ray(g.compact ? g.disc : 238 * u, k.r, a, 'proof-line' + cls);
        s += '<circle class="seal' + (ok ? '' : ' seal-open') + cls + '" cx="' + x + '" cy="' + y + '" r="' + r2(seal) + '"/>';
        if (ok) s += '<path class="tick-mark" d="M' + r2(x - seal * 0.48) + ' ' + r2(y + seal * 0.04) + 'l' + r2(seal * 0.34) + ' ' + r2(seal * 0.38) + 'l' + r2(seal * 0.62) + ' ' + r2(-seal * 0.76) + '"/>';
      });
    }

    /* the cursor reads the speed of the open step at the rim */
    let plate = '';
    if (open && open.v != null) {
      s += d.ray(open.r, g.rim[1], open.a, 'cursor');
      const label = format(open.v) + ' MB/s', fs = g.compact ? 12 : 16;
      measureContext.font = fs + 'px ' + FACE;
      const w = measureContext.measureText(label).width + 16, h = (g.rim[1] - g.rim[0]) - (g.compact ? 0 : 3);
      const [x, y] = d.at((g.rim[0] + g.rim[1]) / 2, open.a), turn = open.a > 91 && open.a < 269 ? open.a - 180 : open.a;
      plate = '<g transform="translate(' + x + ' ' + y + ') rotate(' + r2(turn) + ')"><rect class="plate" x="' + r2(-w / 2) + '" y="' + r2(-h / 2) + '" width="' + r2(w) + '" height="' + r2(h) + '"/>' +
        '<text class="plate-text" y="' + r2(fs * 0.35) + '" font-size="' + fs + '">' + label + '</text></g>';
    }

    /* numbers */
    for (const k of order) {
      const f = g.compact ? Math.max(9.5, g.bead * 1.4) : 13;
      s += '<circle class="' + k.cls + ' bead' + (k.v == null ? ' unknown' : '') + '" cx="' + k.p[0] + '" cy="' + k.p[1] + '" r="' + r2(g.bead) + '"/>';
      s += '<text class="' + k.cls + ' bead-text" x="' + k.p[0] + '" y="' + r2(k.p[1] + f * 0.35) + '" font-size="' + r2(f) + '">' + k.step.number + '</text>';
    }
    s += plate;

    /* the statement */
    if (!g.compact) s += '<g class="example">' + example(o.op, d, u) + '</g>';
    s += circle(g.disc, 'disc' + (o.here === 'statement' ? ' here' : '') + (o.hot === 'statement' ? ' hot' : ''));
    const t = fitCircle(o.op.statement.short, g.disc * 0.95);
    t.lines.forEach((line, i) => {
      s += '<text class="sentence" x="' + c + '" y="' + r2(g.c + (i - (t.lines.length - 1) / 2) * t.leading + t.size * 0.34) + '" font-size="' + t.size + '">' + esc(line) + '</text>';
    });

    return s;
  }

  function hit(op, size, x, y) {
    const g = geometry(size), r = Math.hypot(x - g.c, y - g.c);
    if (r <= g.inner - 6 * g.u) return 'statement';
    if (r > g.rim[0]) return null;
    let best = null, near = Infinity;
    for (const s of op.steps) {
      const gap = Math.abs(g.radius(s.lines) - r);
      if (gap < near) { near = gap; best = s.number; }
    }
    return near < Math.max(14, 40 * g.u) ? best : null;
  }

  function format(v) {
    if (v == null) return '';
    return v < 10 ? String(+v.toFixed(1)) : Math.round(v).toLocaleString('en-US');
  }

  window.Dial = { draw, hit, geometry, scaleOf, evenTurn, turnDecades, speedAt, format };
})();
