// Pictures of what each program handles. Everything here is computed from the reader's own small input:
// an illustration of the idea. No speed comes from this file.
(function () {
  'use strict';
  const ALPHABET = 'ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
  const HUES = ['a', 'b', 'c', 'd'];
  const esc = Lean.esc;
  const nf = new Intl.NumberFormat('en-US');
  const WORDS = ['no', 'one', 'two', 'three', 'four', 'five', 'six', 'seven', 'eight'];
  const word = n => WORDS[n] || nf.format(n);
  const Word = n => { const w = word(n); return w[0].toUpperCase() + w.slice(1); };
  const plural = (n, one, more) => (n === 1 ? one : more || one + 's');
  const code = t => '<code>' + esc(t) + '</code>';

  const show = b => (b === 32 ? '␣' : b > 32 && b < 127 ? String.fromCharCode(b) : '');
  const byteLabel = b => (show(b) ? '<span class="ch">' + esc(show(b)) + '</span>' : '') + '<span class="nu">' + b + '</span>';

  // A formula with the program's own variable names in the hue of their data.
  function formula(text, names) {
    const hued = t => esc(t).replace(/[a-z]\w*/g, v => (names[v] ? '<span class="h-' + names[v] + '">' + v + '</span>' : v));
    return '<code>' + text.split(' + ').map((t, i) => '<span class="part">' + (i ? '+ ' : '') + hued(t) + '</span>').join(' ') + '</code>';
  }

  function scene(W, measure) {
    const s = { W, measure, h: 0, c: W / 24, small: W < 480, nodes: [], paths: [], zones: [], open: null };
    s.box = (k, x, y, w, h, cls, html, more) => s.nodes.push(Object.assign({ k, x, y, w, h, cls, html: html || '' }, more));
    s.line = (k, d, cls) => s.paths.push({ k, d, cls });
    // lines = the program lines that do this work; tag = the name that stands at the first of them (or at the first match of at)
    s.zone = (id, verb, text, lines, tag, at) => {
      s.close();
      const html = '<b>' + verb + '</b> ' + text, h = measure(html);
      s.open = { lines, tag, at: at || lines, y0: s.h };
      s.zones.push(s.open);
      s.box('cap-' + id, 0, s.h, W, h, 'cap', html);
      s.h += h + 8;
    };
    s.close = () => {
      if (!s.open) return;
      s.open.y1 = s.h;
      s.open = null;
      s.h += s.small ? 16 : 18;
    };
    return s;
  }

  // From one list cell to the next: right, up or down, right, with cut corners.
  function hop(x1, y1, x2, y2) {
    const mid = (x1 + x2) / 2, dy = y2 - y1, dir = Math.sign(dy), r = Math.min(4, Math.abs(x2 - x1) / 2, Math.abs(dy) / 2);
    if (Math.abs(dy) < 1) return 'M' + x1 + ' ' + y1 + 'H' + x2;
    return 'M' + x1 + ' ' + y1 + 'H' + (mid - r) + 'l' + r + ' ' + dir * r + 'V' + (y2 - dir * r) + 'l' + r + ' ' + dir * r + 'H' + x2;
  }
  // Down, across at ym, down, with cut corners.
  function drop(x1, y1, x2, y2, ym) {
    const dir = Math.sign(x2 - x1), r = Math.min(5, Math.abs(x2 - x1) / 2, ym - y1, y2 - ym);
    if (Math.abs(x2 - x1) < 1) return 'M' + x1 + ' ' + y1 + 'V' + y2;
    return 'M' + x1 + ' ' + y1 + 'V' + (ym - r) + 'l' + dir * r + ' ' + r + 'H' + (x2 - dir * r) + 'l' + dir * r + ' ' + r + 'V' + y2;
  }
  function band(s, k, x0, x1, y0, X0, X1, y1, hue) {
    s.line(k, 'M' + x0 + ' ' + y0 + 'H' + x1 + 'L' + X1 + ' ' + y1 + 'H' + X0 + 'Z', 'band f-' + hue);
  }

  function bit(s, k, x, y, w, h, v, hue, flip, cls) {
    s.box('bit-' + k, x, y, w, h, 'bit ' + (hue ? 'h-' + hue : 'h-none') + (v ? ' on' : ' off') + (cls ? ' ' + cls : ''), String(v),
      flip === undefined ? undefined : { flip, label: 'Bit ' + (flip + 1) + ' is ' + v + '. Flip it.' });
  }

  // A row of values: separate list cells with links, or places side by side in an array.
  function row(s, id, y, h, cells, list, more) {
    const gap = s.small ? 12 : 22, lift = i => (list ? [0, 9, 3, 12][i % 4] : 0);
    cells.forEach((t, i) => {
      const x = t.x0 + (list ? gap / 2 : 0), w = t.x1 - t.x0 - (list ? gap : 0), yy = y + lift(i);
      s.box(id + i, x, yy, w, h, 'cell ' + (list ? 'loose ' : 'flush ') + t.cls, t.html);
      if (!list) return;
      const next = cells[i + 1], from = x + w, my = yy + h / 2;
      s.box(id + 'link' + i, from - 5, my - 5, 10, 10, 'via');
      if (next) s.line(id + 'to' + i, hop(from, my, next.x0 + gap / 2, y + lift(i + 1) + h / 2), 'wire');
      else if (more) s.line(id + 'to' + i, 'M' + from + ' ' + my + 'H' + Math.min(s.W, from + gap), 'wire dashed');
    });
    return h + (list ? 12 : 0);
  }

  // Numbers with their binary digits; every digit has the hue of the value it came from.
  function numbers(s, y, items) {
    if (!items.length) return 0;
    const pad = s.small ? 2 : 5, dh = s.small ? 17 : 18, room = items[0].x1 - items[0].x0 - 2 * pad;
    const long = Math.max(0, ...items.map(i => (i.formula || '').replace(/<[^>]*>/g, '').length)), tight = long && long * 6.5 + 50 > room, two = long * 6 > room;
    const body = !long ? 28 : tight ? (two ? 50 : 38) : 30;
    items.forEach((t, j) => {
      const digits = t.digits.map(d => '<i class="' + (d.hue ? 'h-' + d.hue : 'h-none') + (d.v ? ' on' : ' off') + (d.spare ? ' spare' : '') + '">' + d.v + '</i>').join('');
      s.box('num' + j, t.x0 + pad, y, t.x1 - t.x0 - 2 * pad, dh + body, tight ? 'num tight' : 'num',
        '<span class="digits" style="height:' + dh + 'px">' + digits + '</span><span class="val"><span class="nu">' + t.value + '</span>' + (t.formula || '') + '</span>');
    });
    return dh + body;
  }

  // The walk along a list: one lane for each search, filled as far as the program goes.
  function walk(s, y, items) {
    const h = 17, step = s.W / 64;
    items.forEach((t, j) => {
      const w = Math.max(2, t.links * step), yy = y + j * (h + 4), text = t.links + ' ' + t.unit(t.links), inside = w > 90;
      s.box('lane' + j, 0, yy, s.W, h, 'walkway', '');
      s.box('walk' + j, 0, yy, Math.min(w, s.W - 19), h, 'walked', inside ? '<span>' + text + '</span>' : '');
      s.box('stop' + j, Math.min(s.W - 19, w), yy - 1, 19, h + 2, t.miss ? 'hit miss' : 'hit', esc(t.label));
      if (!inside) s.box('count' + j, w + 26, yy, 90, h, 'tally', text);
    });
    return items.length * (h + 4);
  }

  // The table: one read for each value, straight to its place.
  function table(s, y, places, items, marks) {
    const cols = 64, rows = places / cols, L = s.W / cols, rh = rows === 1 ? 22 : 15, letters = rows === 1 && L >= 9;
    const pill = 20, lanes = s.small ? 24 : 26, top = y + pill + lanes;
    s.box('table', 0, top, s.W, rows * rh, 'table', letters ? [...marks].map(ch => '<i>' + esc(ch) + '</i>').join('') : '', { vars: '--cell:' + L + 'px;--rh:' + rh + 'px' });
    items.forEach((t, j) => {
      const mid = (t.x0 + t.x1) / 2, w = Math.min(t.x1 - t.x0 - 4, t.check ? 96 : 52);
      s.box('gate' + j, mid - w / 2, y, w, pill, t.check ? 'gate' : 'gate open', t.gate);
      if (t.at === null) return;
      const hw = 17, hx = Math.max(0, Math.min(s.W - hw, (t.at % cols + 0.5) * L - hw / 2)), hy = top + Math.floor(t.at / cols) * rh;
      s.box('stop' + j, hx, hy - 1, hw, rh + 2, t.miss ? 'hit miss' : 'hit', esc(t.label));
      s.line('read' + j, drop(mid, y + pill, hx + hw / 2, hy, y + pill + 5 + ((j * 5) % (lanes - 6))), 'wire bright');
    });
    return pill + lanes + rows * rh;
  }

  // Memory, one small square for each byte. A list cell = header, value, link: 8 bytes each.
  function memory(s, groups) {
    const u = s.small ? 4 : 5, w = 8 * u, h = 3 * u, left = s.small ? 40 : 52, gx = s.small ? 6 : 7;
    for (const g of groups) {
      let x = left, y = s.h;
      s.box('mem-' + g.name, 0, y - 3, left, 20, 'memname', g.name);
      if (g.list) {
        g.hues.forEach((hue, i) => {
          if (x + w > s.W) { x = left; y += h + 6; }
          s.box('mem-' + g.name + i, x, y, w, h, 'mem', '<i class="f-' + hue + '" style="left:0;top:' + u + 'px;width:' + u + 'px;height:' + u + 'px"></i>', { vars: '--u:' + u + 'px' });
          x += w + gx;
        });
        s.h = y + h + 8;
      } else {
        const lit = g.hues.map((hue, i) => '<i class="f-' + hue + '" style="left:' + (24 + i) * u + 'px;top:0;width:' + u + 'px;height:' + u + 'px"></i>').join('');
        s.box('mem-' + g.name + 0, x, y, (24 + g.hues.length) * u, u, 'mem', lit, { vars: '--u:' + u + 'px' });
        s.h = y + 20;
      }
    }
  }

  function result(s, id, html) {
    const h = Math.round(s.measure(html) / 20) * 22 + 8;
    s.box(id, 0, s.h, s.W, h, 'verdict', html);
    s.h += h;
  }

  // ---------------------------------------------------------------- base64.encode

  function encodeFeatures(src) {
    const piece = /def groups : Nat := (\d+)/.exec(src);
    return {
      bits: /List Bool/.test(src),
      word: /toNat \* 65536/.test(src),
      array: /ByteArray/.test(src),
      look: /\.uget/.test(src) ? 'wide' : /toArray/.test(src) ? 'table' : 'walk',
      reserve: /emptyWithCapacity/.test(src),
      piece: /Task\.spawn/.test(src) && piece ? 3 * Number(piece[1]) : 0,
    };
  }

  function group(bytes, g) {
    const part = bytes.slice(3 * g, 3 * g + 3), n = part.length;
    const all = ((part[0] || 0) << 16) | ((part[1] || 0) << 8) | (part[2] || 0);
    const count = Math.ceil((n * 8) / 6);
    const nums = Array.from({ length: count }, (_, j) => (all >> (18 - 6 * j)) & 63);
    return { part, n, all, count, nums, zeros: count * 6 - n * 8, pads: n ? 4 - count : 0, bit: k => (all >> (23 - k)) & 1, hue: k => (k < 8 * n ? HUES[k >> 3] : '') };
  }

  function encode(s, bytes, g, F, ctx) {
    const G = group(bytes, g), { n, count } = G, c = s.c, names = { a: 'a', b: 'b', c: 'c' };
    if (!n) {
      s.zone('read', 'Read.', 'There are no bytes, so the text is empty. Type something above.');
      return s.close();
    }
    const more = bytes.length > 3 * g + 3, last = !more;

    if (F.piece) cores(s, F, ctx);

    // Read
    const at = i => 3 * g + i;
    s.zone('read', 'Read.', F.piece ? 'Inside a piece the work is the same as before. The position is i = ' + 3 * g + '.' : F.array
      ? Word(n) + ' ' + plural(n, 'byte') + (n > 1 ? ', side by side' : '') + ' in an array. The program keeps a position: i = ' + 3 * g + '.'
      : Word(n) + ' ' + plural(n, 'byte') + ' in ' + word(n) + ' separate list ' + plural(n, 'cell') + '. Each cell has a link to the next one.',
      F.bits ? /flatMap byteBits/ : F.word && F.array ? /if h : i \+ 2 </ : F.array ? /let [abc] := input/ : /\| a :: b :: c :: rest/, F.bits ? '' : 'Read');
    const cells = [...G.part].map((b, i) => ({
      x0: 8 * i * c, x1: 8 * (i + 1) * c, cls: 'byte f-' + HUES[i],
      html: byteLabel(b) + (F.array && !s.small ? '<span class="where">input[' + at(i) + ']</span>' : ''),
    }));
    const y0 = s.h, ch = s.small ? 32 : 34;
    s.h += row(s, 'byte', y0, ch, cells, !F.array, more);
    const byteBottom = i => y0 + ch + (F.array ? 0 : [0, 9, 3][i]);

    // Bits: loose in list cells, joined in one number, or still in their bytes
    const X = [], Yb = [];
    if (F.bits) {
      s.zone('spread', 'Spread.', 'Each bit gets a list cell of its own: ' + n * 8 + ' more cells and ' + n * 8 + ' more links.', /flatMap byteBits/, 'Spread');
      const w = Math.max(10, c - (s.small ? 4 : 9)), h = s.small ? 19 : 22, levels = [0, 2, 1, 0, 1, 2, 0, 1], dy = s.small ? 15 : 17, y = s.h;
      const pos = k => [k * c + (c - w) / 2, y + levels[k % 8] * dy];
      for (let k = 0; k < n * 8; k++) {
        const [x, yy] = pos(k);
        bit(s, k, x, yy, w, h, G.bit(k), G.hue(k), 24 * g + k, 'loose');
        if (k + 1 < n * 8) { const [x2, y2] = pos(k + 1); s.line('link' + k, hop(x + w, yy + h / 2, x2, y2 + h / 2), 'wire'); }
        X[k] = [x, x + w]; Yb[k] = yy + h;
      }
      for (let k = n * 8; k < count * 6; k++) { X[k] = [k * c + (c - w) / 2, k * c + (c + w) / 2]; Yb[k] = null; }
      s.h += h + 2 * dy;
    } else if (F.word) {
      const mult = [65536, 256, 1], sum = [...G.part].map((b, i) => b + (mult[i] > 1 ? ' × ' + nf.format(mult[i]) : '')).join(' + ');
      s.zone('join', 'Join.', 'The ' + (n > 1 ? word(n) + ' bytes become' : 'byte becomes') + ' one number of 24 bits: ' + sum + ' = ' + nf.format(G.all) + '.', /let n :=/, 'Join');
      const h = s.small ? 24 : 28, y = s.h + 3;
      s.box('frame', -3, y - 3, s.W + 6, h + 6, 'frame');
      for (let k = 0; k < 24; k++) {
        bit(s, k, k * c, y, c, h, G.bit(k), G.hue(k), k < 8 * n ? 24 * g + k : undefined);
        X[k] = [k * c, (k + 1) * c]; Yb[k] = y + h;
      }
      s.h = y + h + 3;
    } else {
      const inset = s.small ? 3 : 8, w = (8 * c - 2 * inset) / 8, h = s.small ? 22 : 26, y = s.h + 6;
      for (let k = 0; k < n * 8; k++) {
        const x = 8 * (k >> 3) * c + inset + (k % 8) * w;
        bit(s, k, x, y, w, h, G.bit(k), G.hue(k), 24 * g + k);
        X[k] = [x, x + w]; Yb[k] = y + h;
      }
      for (let k = n * 8; k < 24; k++) { X[k] = [k * c, (k + 1) * c]; Yb[k] = null; }
      s.h = y + h;
    }
    for (let i = 0; i < n; i++) {
      if (F.bits) for (let k = 8 * i; k < 8 * i + 8; k++) band(s, 'fall' + k, k * c + c / 2 - 1, k * c + c / 2 + 1, byteBottom(i), X[k][0], X[k][1], Yb[k] - (s.small ? 19 : 22), HUES[i]);
      else band(s, 'fall' + i, cells[i].x0 + (F.array ? 0 : 11), cells[i].x1 - (F.array ? 0 : 11), byteBottom(i), X[8 * i][0], X[8 * i + 7][1], Yb[8 * i] - (s.small ? 22 : 26), HUES[i]);
    }

    // Cut into groups of six
    const wide = F.look === 'wide';
    const how = F.bits ? 'Cut the row after every six bits, and read each group as a number.'
      : F.word ? 'Division takes ' + word(count) + ' groups of six bits out of the number.'
        : wide ? 'Each group comes from one or two bytes. Two spare bits (dashed) may stay in front: the table allows them.'
          : 'Each group comes from the one or two bytes that hold its bits. No 24-bit number is necessary.';
    s.zone('cut', 'Cut.', how + (G.zeros ? ' ' + Word(G.zeros) + ' zeros fill the last group.' : ''),
      F.bits ? /sixes|:: rest => \[a/ : F.word ? /n \/ 262144|n \/ 4096|n \/ 64|n % 64/ : /out\.push|\(letter \(b/, 'Cut');
    const f = F.bits ? [] : F.word ? ['n / 262144', 'n / 4096 % 64', 'n / 64 % 64', 'n % 64']
      : wide ? ['a / 4', n > 1 ? 'a * 16 + b / 16' : 'a * 16', n > 2 ? 'b * 4 + c / 64' : 'b * 4', 'c']
        : ['a / 4', n > 1 ? 'a % 4 * 16 + b / 16' : 'a % 4 * 16', n > 2 ? 'b % 16 * 4 + c / 64' : 'b % 16 * 4', 'c % 64'];
    const spare = j => (wide && j ? [6 * j - 2, 6 * j - 1] : []);
    const index = G.nums.map((v, j) => (wide ? spare(j).reduce((acc, k, i) => acc + (G.bit(k) << (7 - i)), v) : v));
    const items = G.nums.map((v, j) => ({
      x0: 6 * j * c, x1: 6 * (j + 1) * c, value: index[j], formula: f[j] && formula(f[j], names),
      digits: (wide ? (j ? spare(j).map(k => ({ v: G.bit(k), hue: G.hue(k), spare: true })) : [{ v: 0, hue: '', spare: true }, { v: 0, hue: '', spare: true }]) : [])
        .concat(Array.from({ length: 6 }, (_, i) => ({ v: G.bit(6 * j + i), hue: G.hue(6 * j + i) }))),
    }));
    const yn = s.h, pad = s.small ? 2 : 5;
    s.h += numbers(s, yn, items);
    G.nums.forEach((_, j) => {
      const w = (6 * c - 2 * pad) / (wide ? 8 : 6), left = 6 * j * c + pad + (wide ? 2 * w : 0);
      for (let i = 0; i < 6;) {
        const k = 6 * j + i, hue = G.hue(k);
        let e = i + 1;
        while (!F.bits && e < 6 && G.hue(6 * j + e) === hue) e++;
        if (hue) band(s, 'flow' + k, X[k][0], X[6 * j + e - 1][1], Yb[k], left + i * w, left + e * w, yn, hue);
        i = e;
      }
    });

    // Look up
    const syms = G.nums.map(v => ALPHABET[v]);
    if (F.look === 'walk') {
      const total = G.nums.reduce((x, y) => x + y, 0);
      s.zone('look', 'Look up.', 'The alphabet is a list too. The program follows ' + nf.format(total) + ' ' + plural(total, 'link') + ' from A to find ' + word(count) + ' symbols.',
        F.bits ? /symbol \(number/ : /symbol \(/, '');
      s.h += walk(s, s.h, G.nums.map((v, j) => ({ links: v, label: syms[j], unit: x => plural(x, 'link') })));
    } else {
      s.zone('look', 'Look up.', wide
        ? 'The table holds the alphabet four times: 256 places. Every byte is a place in it, so the program checks nothing.'
        : 'The alphabet is a table now. Each read goes to its place at once, after a check that the place exists.',
        /letters|symbols|def letter |def symbolAt/, 'Look up');
      s.h += table(s, s.h, wide ? 256 : 64, items.map((t, j) => ({
        x0: t.x0, x1: t.x1, at: index[j], check: !wide, label: syms[j],
        gate: wide ? String(index[j]) : index[j] + ' &lt; 64 ✓',
      })), ALPHABET);
    }

    // Write
    const out = syms.concat(Array(G.pads).fill('='));
    const sizeOut = 4 * Math.ceil(bytes.length / 3);
    s.zone('write', 'Write.', F.array
      ? (F.reserve ? 'The room for all ' + sizeOut + ' bytes of text is there from the start. The program fills it.' : 'The program adds the symbols to the end of an array. A full array must move to a larger place.')
      : 'Each symbol gets a new list cell' + (G.pads ? ', and so does each = sign.' : '.'),
      F.bits ? /replicate \(3/ : F.array ? /\.push|emptyWithCapacity|ByteArray\.empty/ : /encode rest|'='\]/, F.bits || !F.array ? 'Write' : '');
    const yo = s.h, oh = s.small ? 32 : 34;
    s.h += row(s, 'sym', yo, oh, out.map((ch2, j) => ({
      x0: 6 * j * c, x1: 6 * (j + 1) * c, cls: j < count ? 'sym' : 'sym eq',
      html: '<span class="ch">' + esc(ch2) + '</span>' + (F.array ? '<span class="nu">' + ch2.charCodeAt(0) + '</span>' : ''),
    })), !F.array, !last);

    // In memory
    if (!F.piece) {
      const hues = [...G.part].map((_, i) => HUES[i]), list = !F.array;
      const total = list ? 24 * (n + 4) + (F.bits ? 24 * 8 * n : 0) : 48 + n + 4;
      s.zone('memory', 'In memory.', (list ? 'A list cell takes 24 bytes: a header, the value and the link.' : 'An array has one header of 24 bytes. Then each byte takes one byte.')
        + ' Each square is one byte: ' + nf.format(total) + ' for this picture.');
      memory(s, [{ name: 'bytes', list, hues }].concat(F.bits ? [{ name: 'bits', list, hues: Array.from({ length: n * 8 }, (_, k) => HUES[k >> 3]) }] : [],
        [{ name: 'text', list, hues: Array(4).fill('w') }]));
    }
    s.close();
  }

  // Pieces of a large input on the threads of the measured computer.
  function cores(s, F, ctx) {
    const pieces = Math.ceil(ctx.size / F.piece), T = ctx.threads || 8, used = Math.min(pieces, T);
    s.zone('share', 'Share.', nf.format(ctx.size) + ' bytes make ' + (pieces === 1 ? 'one piece. One core works and the others wait' : nf.format(pieces) + ' pieces of at most ' + nf.format(F.piece) + ' bytes. ' + Word(used) + ' tasks run at the same time')
      + '. The small block at the left of a piece is the start of its task (not to scale).', /Task\.spawn|encodePiece|groups|pieces/, 'Share');
    const h = s.small ? 11 : 13, start = 5, per = Math.ceil(pieces / T), room = (s.W - per * (start + 2)) / Math.max(per, 1);
    for (let t = 0; t < T; t++) {
      const y = s.h + t * (h + 3);
      s.box('core' + t, 0, y, s.W, h, 'core');
      for (let i = t, x = 0; i < pieces; i += T) {
        const part = Math.min(F.piece, ctx.size - i * F.piece), w = Math.max(2, (room * part) / F.piece);
        s.box('piece' + i, x, y, start + w, h, 'piece');
        x += start + w + 2;
      }
    }
    s.h += T * (h + 3) - 3;
  }

  // ---------------------------------------------------------------- base64.decode

  function decodeFeatures(src) {
    const range = /List\.range (\d+)/.exec(src);
    return {
      bits: /List Bool/.test(src),
      again: /encode bytes = text/.test(src),
      array: /ByteArray/.test(src),
      places: range ? Number(range[1]) : 0,
      check: !/\.uget/.test(src),
      or: /\|\|\|/.test(src),
    };
  }

  // What every correct decoder answers, with the reason for a refusal.
  function decodeText(text) {
    const out = [];
    const groups = Math.ceil(text.length / 4);
    for (let g = 0; g < groups; g++) {
      const q = text.slice(4 * g, 4 * g + 4), v = [...q].map(ch => ALPHABET.indexOf(ch)), last = g === groups - 1;
      const no = (why, kind) => ({ bytes: null, group: g, why, kind });
      if (q.length < 4) return no('The last group has ' + word(q.length) + ' ' + plural(q.length, 'character') + ', not four.', 'length');
      const n = last && q[3] === '=' ? (q[2] === '=' ? 1 : 2) : 3;
      const bad = v.findIndex((x, i) => x < 0 && i <= n);
      if (bad >= 0) return no(q[bad] === '=' ? 'The = sign may stand only at the end.' : '“' + q[bad] + '” is not one of the 64 symbols.', 'symbol');
      const spare = n === 1 ? v[1] % 16 : n === 2 ? v[2] % 4 : 0;
      if (spare) return no('The last ' + (n === 1 ? 'four' : 'two') + ' bits belong to no byte, so they must be zero.', 'spare');
      const all = (v[0] << 18) | (v[1] << 12) | (n > 1 ? v[2] << 6 : 0) | (n > 2 ? v[3] : 0);
      out.push((all >> 16) & 255);
      if (n > 1) out.push((all >> 8) & 255);
      if (n > 2) out.push(all & 255);
    }
    return { bytes: out };
  }
  function encodeBytes(bytes) {
    let t = '';
    for (let g = 0; 3 * g < bytes.length; g++) { const G = group(bytes, g); t += G.nums.map(v => ALPHABET[v]).join('') + '='.repeat(G.pads); }
    return t;
  }

  function decode(s, text, g, F, ctx) {
    const c = s.c, q = text.slice(4 * g, 4 * g + 4), m = q.length, answer = decodeText(text);
    if (!m) {
      s.zone('read', 'Read.', 'The text is empty, so there are no bytes. Type something above.');
      return s.close();
    }
    const last = 4 * g + 4 >= text.length;
    if (answer.bytes === null && answer.group < g && !F.again) {
      s.zone('read', 'Stop.', 'The program refused an earlier group. It does not read this one.');
      return s.close();
    }
    const cut = text.indexOf('='), used = i => cut < 0 || 4 * g + i < cut;
    const v = [...q].map(ch => ALPHABET.indexOf(ch));
    const names = { v0: 'a', v1: 'b', v2: 'c', v3: 'd', x: 'a', y: 'b', z: 'c', w: 'd' };
    const tail = !F.bits && last && m === 4 && q[3] === '=' ? (q[2] === '=' ? 1 : 2) : 3;
    const read = F.bits ? [...q].filter((_, i) => used(i)).length : Math.min(m, tail + 1);

    s.zone('read', 'Read.', F.array
      ? Word(m) + ' ' + plural(m, 'symbol') + ', side by side in an array. The program keeps a position: i = ' + 4 * g + '.'
      : Word(m) + ' ' + plural(m, 'symbol') + ' in ' + word(m) + ' separate list ' + plural(m, 'cell') + '. Each cell has a link to the next one.',
      F.bits ? /takeWhile/ : F.array ? /if h : i \+ 4|value text\[/ : /\| c0 :: c1/, 'Read');
    const y0 = s.h, ch = s.small ? 32 : 34;
    s.h += row(s, 'sym', y0, ch, [...q].map((t, i) => ({
      x0: 6 * i * c, x1: 6 * (i + 1) * c, cls: i < read ? 'byte f-' + HUES[i] : 'sym eq',
      html: '<span class="ch">' + esc(t === ' ' ? '␣' : t) + '</span>' + (F.array ? '<span class="nu">' + t.charCodeAt(0) + '</span>' : ''),
    })), !F.array, !last);

    // Look up
    const idx = [...q].slice(0, read);
    if (!F.places) {
      const steps = idx.map((_, i) => (v[i] < 0 ? 64 : v[i] + 1)), total = steps.reduce((a, b) => a + b, 0);
      s.zone('look', 'Look up.', 'The program compares each symbol with the alphabet from A on: ' + total + ' ' + plural(total, 'comparison') + '.',
        F.bits ? /alphabet\.idxOf/ : /def value|← value/, 'Look up');
      s.h += walk(s, s.h, idx.map((t, i) => ({ links: steps[i], label: v[i] < 0 ? '✗' : t, miss: v[i] < 0, unit: x => plural(x, 'comparison') })));
    } else {
      s.zone('look', 'Look up.', 'A table holds the number of each character. ' + (F.places === 256
        ? 'It has 256 places' + (F.check ? '. Each read first checks that the place exists.' : ', one for each byte, so the program checks nothing.')
        : 'It has ' + F.places + ' places. Each read first checks that the place exists.'), /def value|List\.range|values/, 'Look up');
      s.h += table(s, s.h, F.places, idx.map((t, i) => ({
        x0: 6 * i * c, x1: 6 * (i + 1) * c, at: t.charCodeAt(0), check: F.check, miss: v[i] < 0, label: v[i] < 0 ? '✗' : t,
        gate: t.charCodeAt(0) + (F.check ? ' &lt; ' + F.places + ' ✓' : ''),
      })), '');
    }
    const refused = answer.bytes === null && answer.group === g;
    const stop = () => {
      s.h += 10;
      result(s, 'verdict', '✗ ' + (F.or ? '' : 'Stop. ') + esc(answer.why) + ' The result is “nothing”.');
      s.close();
    };
    if (refused && !F.again && !F.or && answer.kind !== 'spare') return stop();
    if (refused && answer.kind === 'length' && !F.again) return stop();

    // The bits of the numbers: loose in list cells, or together in four small numbers
    const val = i => (v[i] < 0 ? (F.or ? 64 : 0) : v[i]);
    const X = [], bh = s.small ? 20 : 22;
    const n = F.bits ? Math.floor((read * 6) / 8) : tail;
    const digits = () => {
      const yb = s.h, levels = [0, 2, 1, 0, 1, 2], dy = s.small ? 14 : 16;
      for (let i = 0; i < read; i++) {
        const inset = F.bits ? 0 : s.small ? 2 : 6, w0 = (6 * c - 2 * inset) / 6, w = F.bits ? Math.max(10, c - (s.small ? 4 : 9)) : w0;
        for (let b = 0; b < 6; b++) {
          const k = 6 * i + b, x = F.bits ? k * c + (c - w) / 2 : 6 * i * c + inset + b * w0, yy = yb + (F.bits ? levels[b] * dy : 20);
          const one = v[i] < 0 ? 0 : (v[i] >> (5 - b)) & 1;
          bit(s, k, x, yy, w, bh, one, v[i] < 0 ? '' : HUES[i], v[i] < 0 ? undefined : 24 * g + k, F.bits ? 'loose' : '');
          X[k] = [x, x + w, yy + bh];
        }
        if (!F.bits) s.box('value' + i, 6 * i * c + inset, yb - 2, 6 * c - 2 * inset, 20, 'under', '<code><span class="h-' + HUES[i] + '">' + (F.array ? 'xyzw'[i] : 'v' + i) + '</span> = ' + val(i) + '</code>');
      }
      if (F.bits) for (let k = 0; k + 1 < read * 6; k++) s.line('link' + k, hop(X[k][1], X[k][2] - bh / 2, X[k + 1][0], X[k + 1][2] - bh / 2), 'wire');
      s.h += F.bits ? bh + 2 * dy : bh + 20;
    };
    if (F.bits) {
      s.zone('bits', 'Spread.', 'Each number becomes six bits, and each bit gets a list cell of its own: ' + read * 6 + ' cells.', /flatMap fun c/);
      digits();
    }

    // One test for all
    if (F.or) {
      const vals = idx.map((_, i) => val(i)), or = vals.reduce((a, b) => a | b, 0), rows = vals.concat([or]);
      s.zone('test', 'Test.', 'Join the numbers with “or”. A wrong symbol has the number 64, and its bit would stay in the result. One test covers them all.', /\|\|\|/, 'Test');
      const w = s.small ? 16 : 18, h = 15, left = s.small ? 20 : 26;
      rows.forEach((x, r) => {
        const y = s.h + r * (h + 2) + (r === vals.length ? 5 : 0), own = r < vals.length;
        s.box('or-name' + r, 0, y, left, h, 'orname', '<code>' + (own ? '<span class="h-' + HUES[r] + '">' + 'xyzw'[r] + '</span>' : 'or') + '</code>');
        s.box('or' + r, left, y, 7 * w, h, 'ors', Array.from({ length: 7 }, (_, i) => {
          const one = (x >> (6 - i)) & 1;
          return '<i class="' + (own ? 'h-' + HUES[r] : 'h-w') + (one ? ' on' : ' off') + (i ? '' : ' flag') + '">' + one + '</i>';
        }).join(''));
      });
      const y = s.h + vals.length * (h + 2) + 5;
      s.box('or-result', left + 7 * w + 14, y - 4, s.W - left - 7 * w - 14, 24, 'tally big', or < 64 ? '✓ ' + or + (s.small ? ' < 64' : ' is less than 64') + ': all are symbols' : '✗ ' + or + (s.small ? ' ≥ 64' : ' is not less than 64') + ': refuse');
      s.h = y + h;
    }
    if (refused && !F.again) {
      if (answer.kind === 'spare') {
        s.zone('bits', 'Numbers.', 'The last number has bits that no byte uses.', /% 16 = 0|% 4 = 0/);
        digits();
      }
      return stop();
    }

    // Six-bit groups to bytes
    const bytes = Array.from({ length: n }, (_, i) => { let x = 0; for (let k = 8 * i; k < 8 * i + 8; k++) { const d = v[Math.floor(k / 6)]; x = 2 * x + (d < 0 ? 0 : (d >> (5 - (k % 6))) & 1); } return x; });
    const N = F.array ? ['x', 'y', 'z', 'w'] : ['v0', 'v1', 'v2', 'v3'];
    s.zone('join', 'Join.', F.bits ? (n ? 'Read the row again, eight bits at a time.' : 'There are fewer than eight bits here, so they make no byte.') : 'Each byte takes its bits from two numbers.' + (n < 3 ? ' The bits that are left are zero.' : ''),
      F.bits ? /eights|number \[/ : F.array ? /out\.push/ : /toUInt8/, 'Join', F.bits || F.array ? null : /v2 \/ 4\)\.toUInt8,$/);
    if (!F.bits) { digits(); s.h += s.small ? 16 : 20; }
    const yj = s.h, pad = s.small ? 2 : 5;
    const forms = [N[0] + ' * 4 + ' + N[1] + ' / 16', N[1] + ' % 16 * 16 + ' + N[2] + ' / 4', N[2] + ' % 4 * 64 + ' + N[3]];
    s.h += numbers(s, yj, bytes.map((b, i) => ({
      x0: 8 * i * c, x1: 8 * (i + 1) * c, value: b, formula: F.bits ? '' : formula(forms[i], names),
      digits: Array.from({ length: 8 }, (_, d) => { const k = 8 * i + d, src = v[Math.floor(k / 6)]; return { v: (b >> (7 - d)) & 1, hue: src < 0 ? '' : HUES[Math.floor(k / 6)] }; }),
    })));
    bytes.forEach((_, i) => {
      const w = (8 * c - 2 * pad) / 8;
      for (let d = 0; d < 8;) {
        const k = 8 * i + d, src = Math.floor(k / 6);
        let e = d + 1;
        while (!F.bits && e < 8 && Math.floor((8 * i + e) / 6) === src) e++;
        band(s, 'flow' + k, X[k][0], X[8 * i + e - 1][1], X[k][2], 8 * i * c + pad + d * w, 8 * i * c + pad + e * w, yj, HUES[src]);
        d = e;
      }
    });

    // Write, or check by encoding again
    if (F.again) {
      const all = [...text].slice(0, cut < 0 ? text.length : cut).map(t => Math.max(0, ALPHABET.indexOf(t)));
      const whole = [];
      for (let i = 0; 8 * i + 8 <= all.length * 6; i++) { let x = 0; for (let k = 8 * i; k < 8 * i + 8; k++) x = 2 * x + ((all[Math.floor(k / 6)] >> (5 - (k % 6))) & 1); whole.push(x); }
      const back = encodeBytes(whole), part = back.slice(4 * g, 4 * g + 4), same = back === text;
      s.zone('check', 'Check.', 'Encode the bytes again, and compare the text with the input. This is the only test in the program.', /if Encode/, 'Check');
      for (let i = 0; i < Math.max(4, m); i++) {
        const x = 6 * i * c + (s.small ? 2 : 5), w = 6 * c - (s.small ? 4 : 10), a = part[i] || '', b = q[i] || '', eq = a === b;
        s.box('again' + i, x, s.h, w, 30, 'pair' + (eq ? '' : ' bad'), '<span class="ch">' + esc(a || '–') + '</span><span>' + (eq ? '=' : '≠') + '</span><span class="ch">' + esc(b || '–') + '</span>');
      }
      s.h += 40;
      result(s, 'verdict', same ? '✓ The same text. The result is ' + ctx.name(whole) + '.' : '✗ A different text. The result is “nothing”.');
    } else {
      s.zone('write', 'Write.', F.array ? 'The bytes go into an array with room for all of them.' : 'Each byte gets a new list cell. The program then joins the lists of all groups.', F.array ? /out\.push|emptyWithCapacity/ : /bytes \+\+ more/, F.array ? '' : 'Write');
      s.h += row(s, 'byte', s.h, ch, bytes.map((b, i) => ({ x0: 8 * i * c, x1: 8 * (i + 1) * c, cls: 'sym', html: byteLabel(b) })), !F.array, !last);
    }
    const list = !F.array, hues = [...q].map((_, i) => (i < read ? HUES[i] : 'w'));
    const total = list ? 24 * (m + bytes.length) + (F.bits ? 24 * read * 6 : 0) : 48 + m + bytes.length;
    s.zone('memory', 'In memory.', (list ? 'A list cell takes 24 bytes: a header, the value and the link.' : 'An array has one header of 24 bytes. Then each byte takes one byte.') + ' Each square is one byte: ' + nf.format(total) + ' for this picture.');
    memory(s, [{ name: 'text', list, hues }].concat(F.bits ? [{ name: 'bits', list, hues: Array.from({ length: read * 6 }, (_, k) => HUES[Math.floor(k / 6)]) }] : [], [{ name: 'bytes', list, hues: bytes.map(() => 'w') }]));
    s.close();
  }

  // ---------------------------------------------------------------- semver.compare

  function parseVersion(text) {
    const m = /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)(?:-([0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*))?(?:\+([0-9A-Za-z-]+(?:\.[0-9A-Za-z-]+)*))?$/.exec(text.trim());
    if (!m) return null;
    const pre = m[4] ? m[4].split('.') : [];
    if (pre.some(p => /^0\d+$/.test(p))) return null;
    return { nums: m.slice(1, 4).map(BigInt), pre, build: m[5] || '' };
  }
  const order = (a, b) => (a < b ? -1 : a > b ? 1 : 0);
  function firstDifference(a, b) {
    for (let i = 0; i < Math.max(a.length, b.length); i++) if (a[i] !== b[i]) return i;
    return -1;
  }
  function compareIdent(x, y) {
    const nx = /^\d+$/.test(x), ny = /^\d+$/.test(y);
    if (nx && ny) return [order(BigInt(x), BigInt(y)), 'number'];
    if (nx !== ny) return [nx ? -1 : 1, 'kind'];
    return [order(x, y), 'word'];
  }
  function compareVersions(a, b) {
    const cols = ['major', 'minor', 'patch'].map((name, i) => ({ name, a: String(a.nums[i]), b: String(b.nums[i]), sign: order(a.nums[i], b.nums[i]), why: 'number' }));
    const k = Math.max(a.pre.length, b.pre.length);
    for (let i = 0; i < k; i++) {
      const x = a.pre[i], y = b.pre[i];
      let sign, why;
      if (x === undefined || y === undefined) {
        const release = !a.pre.length || !b.pre.length;
        sign = (x === undefined ? -1 : 1) * (release ? -1 : 1);
        why = release ? 'release' : 'end';
      } else [sign, why] = compareIdent(x, y);
      cols.push({ name: k > 1 ? 'pre-release ' + (i + 1) : 'pre-release', a: x, b: y, sign, why });
    }
    const at = cols.findIndex(t => t.sign);
    return { cols, at, sign: at < 0 ? 0 : cols[at].sign };
  }

  function compare(s, pair) {
    const a = parseVersion(pair[0]), b = parseVersion(pair[1]);
    if (!a || !b) {
      s.zone('read', 'Read.', '“' + esc(a ? pair[1] : pair[0]) + '” is not a version number. Write it like 1.2.3 or 1.2.3-beta.1.');
      return s.close();
    }
    const R = compareVersions(a, b), n = R.cols.length, gap = s.small ? 4 : 10, w = Math.min(s.small ? 72 : 118, (s.W - gap * (n - 1)) / n), h = 38;
    s.zone('numbers', 'Compare from left to right.', R.at < 0 ? 'Every part is the same.' : 'Stop at the first difference. ' + (R.at + 1 < n ? 'The program does not read the parts after it.' : ''), /number a\.|\.then|lists compare|def pre|def lists/, 'Compare', /number a\.major/);
    R.cols.forEach((t, i) => {
      const x = i * (w + gap), read = R.at < 0 || i <= R.at, y = s.h, dim = read ? '' : ' unread';
      s.box('part-name' + i, x, y, w, 18, 'partname' + dim, s.small ? t.name.replace('pre-release', 'pre') : t.name);
      s.box('pa' + i, x, y + 22, w, h, 'cell loose ' + (t.a === undefined ? 'sym eq none' : 'byte f-a') + dim, '<span class="ch">' + (t.a === undefined ? 'none' : esc(t.a)) + '</span>');
      s.box('sign' + i, x, y + 22 + h, w, 26, 'sign' + (i === R.at ? ' first' : '') + dim, read ? (t.sign < 0 ? '&lt;' : t.sign > 0 ? '&gt;' : '=') : 'not read');
      s.box('pb' + i, x, y + 48 + h, w, h, 'cell loose ' + (t.b === undefined ? 'sym eq none' : 'byte f-c') + dim, '<span class="ch">' + (t.b === undefined ? 'none' : esc(t.b)) + '</span>');
      if (i) for (const [r, dy] of [['a', 22 + h / 2], ['b', 48 + h * 1.5]]) s.line('chain' + r + i, 'M' + (x - gap) + ' ' + (y + dy) + 'H' + x, 'wire' + dim);
    });
    s.h += 48 + 2 * h;
    const d = R.cols[R.at];
    if (d && d.why === 'word') {
      const i = firstDifference(d.a, d.b), len = Math.max(d.a.length, d.b.length), lw = Math.min(30, s.W / len - 2);
      s.zone('words', 'Compare the words.', 'Letter by letter, by character code: ' + (d.a[i] === undefined || d.b[i] === undefined ? 'one word ends first, so it is lower.' : d.a[i] + ' is ' + d.a.charCodeAt(i) + ' and ' + d.b[i] + ' is ' + d.b.charCodeAt(i) + '.'), /alnum a, \.alnum b/, 'Letters');
      for (let j = 0; j < len; j++) for (const [r, t, hue] of [[0, d.a, 'a'], [1, d.b, 'c']]) if (t[j] !== undefined) s.box('let' + r + j, j * (lw + 2), s.h + r * 30, lw, 27, 'cell byte f-' + hue + (j > i ? ' unread' : ''), '<span class="ch small">' + esc(t[j]) + '</span>');
      s.h += 58;
    }
    const lower = R.sign < 0 ? pair[0] : pair[1], higher = R.sign < 0 ? pair[1] : pair[0];
    const why = !d ? '' : d.why === 'release' ? ' A pre-release comes before its release.' : d.why === 'end' ? ' The shorter list comes first.' : d.why === 'kind' ? ' A number comes before a word.' : '';
    s.zone('answer', 'Answer.', (R.sign ? esc(lower.trim()) + ' comes before ' + esc(higher.trim()) + '.' + why : 'The two versions have the same place in the order.') + (a.build || b.build ? ' The build metadata after + does not count.' : ''));
    result(s, 'verdict', 'The result is ' + code(R.sign < 0 ? 'lt' : R.sign > 0 ? 'gt' : 'eq') + (R.sign < 0 ? ', lower' : R.sign > 0 ? ', higher' : ', equal'));
    s.close();
  }

  // ---------------------------------------------------------------- statements

  function rowsOf(s, groups) { const per = s.W >= 900 && groups > 1 ? 2 : 1; return { per, c: s.W / (24 * per) }; }

  function encodeStatement(s, bytes) {
    const groups = Math.ceil(bytes.length / 3);
    if (!groups) { s.zone('row', 'No bytes.', 'The text of no bytes is empty.'); return s.close(); }
    const { per, c } = rowsOf(s, groups), bh = s.small ? 32 : 44, h = s.small ? 24 : 36, flow = s.small ? 14 : 20, sh = s.small ? 34 : 46, line = 2 * flow + bh + h + sh + 18 + (s.small ? 16 : 26);
    for (let g = 0; g < groups; g++) {
      const G = group(bytes, g), left = (g % per) * 24 * c, top = Math.floor(g / per) * line, id = k => g * 24 + k;
      [...G.part].forEach((b, i) => {
        s.box('byte' + (3 * g + i), left + 8 * i * c, top, 8 * c, bh, 'cell flush byte f-' + HUES[i], byteLabel(b));
        band(s, 'fall' + (3 * g + i), left + 8 * i * c, left + 8 * (i + 1) * c, top + bh, left + 8 * i * c, left + 8 * (i + 1) * c, top + bh + flow, HUES[i]);
      });
      const y = top + bh + flow, yn = y + h + flow, pad = Math.max(2, c / 8), dw = (6 * c - 2 * pad) / 6;
      for (let k = 0; k < G.count * 6; k++) bit(s, id(k), left + k * c, y, c, h, G.bit(k), G.hue(k), k < 8 * G.n ? id(k) : undefined, k < 8 * G.n ? '' : 'added');
      G.nums.forEach((v, j) => {
        for (let i = 0; i < 6;) {
          const hue = G.hue(6 * j + i);
          let e = i + 1;
          while (e < 6 && G.hue(6 * j + e) === hue) e++;
          band(s, 'flow' + id(6 * j + i), left + (6 * j + i) * c, left + (6 * j + e) * c, y + h, left + 6 * j * c + pad + i * dw, left + 6 * j * c + pad + e * dw, yn, hue || 'w');
          i = e;
        }
        s.box('sym' + (4 * g + j), left + 6 * j * c + pad, yn, 6 * c - 2 * pad, sh, 'cell sym', '<span class="nu">' + v + '</span><span class="ch">' + esc(ALPHABET[v]) + '</span>');
      });
      for (let j = G.count; j < 4; j++) s.box('sym' + (4 * g + j), left + 6 * j * c + pad, yn, 6 * c - 2 * pad, sh, 'cell sym eq', '<span class="ch">=</span>');
    }
    s.h = Math.ceil(groups / per) * line - (s.small ? 16 : 26);
  }

  function decodeStatement(s, text) {
    const answer = decodeText(text), groups = Math.max(1, Math.ceil(text.length / 4));
    const { per, c } = rowsOf(s, groups), sh = s.small ? 34 : 46, h = s.small ? 24 : 36, flow = s.small ? 14 : 20, bh = s.small ? 32 : 44, line = sh + h + 2 * flow + bh + (s.small ? 16 : 26);
    let n = 0;
    for (let g = 0; g < groups; g++) {
      const q = text.slice(4 * g, 4 * g + 4), v = [...q].map(ch => ALPHABET.indexOf(ch)), left = (g % per) * 24 * c, top = Math.floor(g / per) * line, pad = Math.max(2, c / 8);
      [...q].forEach((t, j) => {
        const ok = v[j] >= 0;
        s.box('sym' + (4 * g + j), left + 6 * j * c + pad, top, 6 * c - 2 * pad, sh, 'cell ' + (ok ? 'byte f-' + HUES[j] : 'sym eq'), (ok ? '<span class="nu">' + v[j] + '</span>' : '') + '<span class="ch">' + esc(t === ' ' ? '␣' : t) + '</span>');
        if (!ok) return;
        const y = top + sh + flow;
        band(s, 'fall' + (4 * g + j), left + 6 * j * c + pad, left + 6 * (j + 1) * c - pad, top + sh, left + 6 * j * c, left + 6 * (j + 1) * c, y, HUES[j]);
        for (let b = 0; b < 6; b++) bit(s, 24 * g + 6 * j + b, left + (6 * j + b) * c, y, c, h, (v[j] >> (5 - b)) & 1, HUES[j], 24 * g + 6 * j + b);
      });
      if (!answer.bytes) continue;
      const own = answer.bytes.slice(3 * g, 3 * g + 3), y = top + sh + flow + h;
      own.forEach((b, i) => {
        for (let d = 0; d < 8;) {
          const src = Math.floor((8 * i + d) / 6);
          let e = d + 1;
          while (e < 8 && Math.floor((8 * i + e) / 6) === src) e++;
          band(s, 'flow' + (24 * g + 8 * i + d), left + (8 * i + d) * c, left + (8 * i + e) * c, y, left + (8 * i + d) * c, left + (8 * i + e) * c, y + flow, HUES[src]);
          d = e;
        }
        s.box('byte' + n++, left + 8 * i * c + pad, y + flow, 8 * c - 2 * pad, bh, 'cell sym', byteLabel(b));
      });
    }
    s.h = Math.ceil(groups / per) * line - (s.small ? 16 : 26);
    if (!answer.bytes) { s.h -= bh; result(s, 'verdict', '✗ ' + esc(answer.why) + ' No bytes have this text, so the result is “nothing”.'); }
  }

  // For each clause of a statement: what it says about the reader's input. '' when this file does not know the clause.
  function clauseFact(kind, lean, input) {
    if (kind === 'encode') {
      const n = input.length, count = Math.ceil((n * 8) / 6), zeros = count * 6 - n * 8, len = 4 * Math.ceil(n / 3), pads = len - count;
      if (/groupBits/.test(lean)) return n * 8 + ' bits and ' + zeros + ' zeros make ' + count + ' groups of six';
      if (/zeros </.test(lean)) return 'zeros = ' + zeros;
      if (/symbol/.test(lean)) return encodeBytes(input) || 'no symbols';
      if (/pads </.test(lean)) return 'pads = ' + pads + ', length ' + len;
    }
    if (kind === 'decode') {
      const r = decodeText(input);
      if (/^decode/.test(lean)) return r.bytes ? r.bytes.join(', ') || 'no bytes' : 'nothing';
      if (/IsBase64/.test(lean)) return r.bytes ? 'true for these bytes' : 'false for all bytes';
    }
    if (kind === 'compare') {
      const a = parseVersion(input[0]), b = parseVersion(input[1]);
      if (!a || !b) return '';
      const R = compareVersions(a, b), nums = a.nums.join('.') === b.nums.join('.');
      if (/^Before \(/.test(lean)) return nums ? 'the same: ' + a.nums.join('.') : R.cols[R.at].name + ' decides';
      if (!nums) return 'not necessary';
      if (/ =/.test(lean)) return a.pre.length && b.pre.length ? 'both are pre-releases' : a.pre.length || b.pre.length ? 'one is a release' : 'both are releases';
      if (/LowerIdent/.test(lean)) return a.pre.length && b.pre.length ? (R.at < 0 ? 'the same' : R.cols[R.at].why === 'end' ? 'one list ends first' : R.cols[R.at].a + ' and ' + R.cols[R.at].b + ' decide') : 'not necessary';
    }
    return '';
  }

  // Hues in the program text: the same data, the same colour as in the picture.
  function hues(kind, src) {
    const id = (name, h) => [new RegExp('(?<![\\w.])' + name + '(?![\\w])', 'g'), h];
    if (kind === 'encode') {
      const F = encodeFeatures(src);
      if (F.bits) return null;
      const at = [[/input\[i\]/g, 'a'], [/input\[i \+ 1\]/g, 'b'], [/input\[i \+ 2\]/g, 'c']];
      const vars = [id('a', 'a'), id('b', 'b'), id('c', 'c')];
      return line => (/fun c/.test(line) ? [] : F.word && F.array ? at : F.array ? at.concat(vars) : vars);
    }
    if (kind === 'decode') {
      const F = decodeFeatures(src);
      if (F.bits) return null;
      return line => (/fun c/.test(line) ? [] : [0, 1, 2, 3].flatMap(i => [id('c' + i, HUES[i]), id('v' + i, HUES[i]), id('xyzw'[i], HUES[i]), [i ? new RegExp('text\\[i \\+ ' + i + '\\]', 'g') : /text\[i\]/g, HUES[i]]]));
    }
    if (kind === 'compare') return line => (/def compare|a\.\w+ b\.|ident a b|\.num|\.alnum|number \(a b|if a </.test(line) ? [id('a', 'a'), id('b', 'c')] : []);
    return null;
  }

  window.Scenes = {
    ALPHABET, scene, group, encodeBytes, decodeText, compareVersions, parseVersion, clauseFact, hues,
    step(kind, s, input, g, src, ctx) {
      if (kind === 'encode') encode(s, input, g, encodeFeatures(src), ctx);
      else if (kind === 'decode') decode(s, input, g, decodeFeatures(src), ctx);
      else compare(s, input);
    },
    statement(kind, s, input) {
      if (kind === 'encode') encodeStatement(s, input);
      else if (kind === 'decode') decodeStatement(s, input);
      else compare(s, input);
    },
    parallel: src => !!encodeFeatures(src).piece,
  };
})();
