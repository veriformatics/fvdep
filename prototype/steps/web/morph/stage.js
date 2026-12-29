// Draws a program at rest, and the in-between of two programs at any moment p from 0 to 1.
"use strict";

const escapeHTML = (s) => String(s).replace(/[&<>"]/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
/** Moves a part of the stage. Writes only what changed; a part that cannot be seen is not painted. */
function put(node, x, y, opacity = 1) {
  const at = "translate(" + x.toFixed(1) + "px," + y.toFixed(1) + "px)";
  if (node.at !== at) node.style.transform = node.at = at;
  if (node.seen !== opacity) {
    node.style.opacity = node.seen = opacity;
    node.style.visibility = opacity ? "" : "hidden";
  }
}
const clamp = (v, lo, hi) => Math.min(hi, Math.max(lo, v));
const mix = (a, b, p) => a + (b - a) * p;
const smooth = (p) => p * p * (3 - 2 * p);

/** Tokens i..j of a line as HTML, with the spaces between them. named = names and literals can be found again. */
function inkHTML(tokens, from = 0, to = tokens.length, named = false) {
  let html = "";
  let at = tokens.length > from ? tokens[from].a : 0;
  for (let i = from; i < to; i++) {
    const t = tokens[i];
    const gap = " ".repeat(t.a - at);
    html += t.k === "sign" || (t.k === "name" && !named)
      ? gap + escapeHTML(t.s)
      : gap + '<span class="' + t.k + '">' + escapeHTML(t.s) + "</span>";
    at = t.a + t.s.length;
  }
  return html;
}

const lineHTML = (tokens, named) => (tokens.length ? " ".repeat(tokens[0].a) + inkHTML(tokens, 0, tokens.length, named) : "");

function markHTML(row) {
  if (row.mark === "kept" || !row.tokens.length) return "";
  const tints = row.parts.map(([a, b]) => '<i class="tint" style="--a:' + a + ";--n:" + (b - a) + '"></i>').join("");
  return '<span class="mark ' + row.mark + '" aria-hidden="true">' + tints + "</span>";
}

const codeHTML = (lean, named) => tokenize(lean).map((t) => '<span class="line">' + lineHTML(t, named) + "\n</span>").join("");

const programHTML = (rows) => '<pre class="program"><code>'
  + rows.map((r) => '<span class="line">' + markHTML(r) + '<span class="ink' + (r.mark === "gone" ? " leaving" : "") + '">'
    + lineHTML(r.tokens) + "\n</span></span>").join("") + "</code></pre>";

/**
 * One transformation. A view = {rows} (a program) or {html} (the statement).
 * Lines in both views glide. Lines in the first view alone leave. Lines in the second view alone arrive.
 */
function makeTransformation(from, to) {
  const root = document.createElement("div");
  root.className = "transformation";
  const moves = [];
  const add = (className, html, move) => {
    const node = document.createElement("div");
    node.className = className;
    node.innerHTML = html;
    root.append(node);
    moves.push((p, m) => move(node, p, m));
    return node;
  };

  // Three parts that overlap: leave, glide, arrive.
  const leaving = (p) => clamp(p / 0.45, 0, 1);
  const gliding = (p) => smooth(clamp((p - 0.14) / 0.66, 0, 1));
  const arriving = (p) => smooth(clamp((p - 0.55) / 0.45, 0, 1));

  const statement = from.html ?? to.html;
  if (statement !== undefined) {
    const out = from.html !== undefined;
    add("layer", statement, (node, p, m) => {
      const q = out ? leaving(p) : 1 - arriving(p);
      put(node, 0, (out ? -m.line : m.line) * 1.5 * q, 1 - q);
    });
  }

  // Words of the statement land before the rest of the program arrives.
  const flying = (p) => smooth(clamp((p - 0.08) / 0.54, 0, 1));

  const leave = (row, y) => add("line fly", markHTML({ ...row, mark: "gone", parts: [[row.tokens[0].a, lineEnd(row.tokens)]] }) + '<span class="ink leaving">' + lineHTML(row.tokens) + "</span>", (node, p, m) => {
    const q = leaving(p);
    put(node, -3 * m.char * q * q, y * m.line, 1 - q);
  });
  const arrive = (row, y) => add("line fly", markHTML(row) + '<span class="ink' + (row.mark === "gone" ? " leaving" : "") + '">' + lineHTML(row.tokens) + "</span>", (node, p, m) => {
    const q = arriving(p);
    put(node, statement === undefined ? 4 * m.char * (1 - q) : 0, y * m.line, q);
  });
  const glide = (a, ya, b, yb) => {
    if (markHTML(a)) add("line fly", markHTML(a), (node, p, m) => put(node, 0, mix(ya, yb, gliding(p)) * m.line, 1 - leaving(p)));
    if (markHTML(b)) add("line fly", markHTML(b), (node, p, m) => put(node, 0, mix(ya, yb, gliding(p)) * m.line, arriving(p)));
    const line = (html, move) => add("line fly", '<span class="ink">' + html + "</span>", move);
    if (lineHTML(a.tokens) === lineHTML(b.tokens)) {
      const node = line(lineHTML(a.tokens), (n, p, m) => put(n, 0, mix(ya, yb, gliding(p)) * m.line));
      if (b.mark === "gone") node.firstChild.classList.add("leaving");
      return;
    }
    // The line changes in part: the words in both lines glide, the others leave or arrive.
    const pairs = commonTokens(a.tokens, b.tokens);
    const runs = [];
    for (const [i, j] of pairs) {
      const last = runs.at(-1);
      const shift = b.tokens[j].a - a.tokens[i].a;
      if (last && last.i + last.n === i && last.j + last.n === j && last.shift === shift) last.n++;
      else runs.push({ i, j, n: 1, shift });
    }
    for (const run of runs) {
      const xa = a.tokens[run.i].a, xb = b.tokens[run.j].a;
      line(inkHTML(a.tokens, run.i, run.i + run.n), (n, p, m) => {
        const q = gliding(p);
        put(n, mix(xa, xb, q) * m.char, mix(ya, yb, q) * m.line);
      });
    }
    const rest = (tokens, used, out) => {
      for (let i = 0; i < tokens.length; i++) {
        if (used.has(i)) continue;
        let end = i + 1;
        while (end < tokens.length && !used.has(end)) end++;
        const x = tokens[i].a;
        const node = line(inkHTML(tokens, i, end), (n, p, m) => {
          put(n, x * m.char, mix(ya, yb, gliding(p)) * m.line, out ? 1 - leaving(p) : arriving(p));
        });
        if (out) node.firstChild.classList.add("leaving");
        i = end;
      }
    };
    rest(a.tokens, new Set(pairs.map(([i]) => i)), true);
    rest(b.tokens, new Set(pairs.map(([, j]) => j)), false);
  };

  const rowsA = from.rows || [], rowsB = to.rows || [];
  const placeInA = new Map(rowsA.map((r, y) => [r.id, y]));
  const inB = new Set(rowsB.map((r) => r.id));
  rowsA.forEach((r, y) => { if (r.tokens.length && !inB.has(r.id)) leave(r, y); });
  rowsB.forEach((r, y) => {
    if (!r.tokens.length) return;
    if (placeInA.has(r.id)) glide(rowsA[placeInA.get(r.id)], placeInA.get(r.id), r, y);
    else arrive(r, y);
  });

  /** The words that the statement and the program share fly from one to the other. Needs the root in the page. */
  const share = (gutter) => {
    const layer = root.querySelector(".layer");
    if (!layer) return 0;
    const box = root.getBoundingClientRect();
    const said = [...layer.querySelectorAll(".name, .literal")].filter((n) => n.textContent.length > 2).map((node) => ({
      s: node.textContent, node, x: node.getBoundingClientRect().left - box.left,
      y: node.closest(".line").getBoundingClientRect().top - box.top,
    }));
    const written = (from.rows || to.rows).flatMap((r, y) => r.tokens.filter((t) => (t.k === "name" || t.k === "literal") && t.s.length > 2).map((t) => ({ s: t.s, k: t.k, a: t.a, y })));
    const out = from.html !== undefined;
    for (const [i, j] of commonTokens(said, written)) {
      const a = said[i], b = written[j];
      a.node.style.visibility = "hidden";
      add("fly word", '<span class="' + b.k + '">' + escapeHTML(b.s) + "</span>", (node, p, m) => {
        const q = out ? flying(p) : 1 - flying(p);
        put(node, mix(a.x, gutter + b.a * m.char, q), mix(a.y, b.y * m.line, q), out ? 1 - clamp((p - 0.9) / 0.1, 0, 1) : clamp(p / 0.1, 0, 1));
      });
    }
    return layer.offsetHeight;
  };

  return { root, share, set: (p, metrics) => moves.forEach((move) => move(p, metrics)) };
}
