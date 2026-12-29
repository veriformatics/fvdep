// Draws Lean text: a program at rest, and the in-between of two programs at each moment p from 0 to 1.
// Text enters the page as text, never as markup, and no markup holds a style, so the page works where only its own files may run.
"use strict";

/** An element: attributes, then its children (elements, texts, lists of them; nothing for false, null and undefined). */
function h(tag, attributes = {}, ...children) {
  const node = document.createElement(tag);
  for (const [name, value] of Object.entries(attributes)) {
    if (value === false || value === null || value === undefined) continue;
    if (typeof value === "function") node.addEventListener(name, value);
    else node.setAttribute(name, value === true ? "" : value);
  }
  node.append(...children.flat(Infinity).filter((c) => c !== false && c !== null && c !== undefined));
  return node;
}

const clamp = (v, low, high) => Math.min(high, Math.max(low, v));
const mix = (a, b, p) => a + (b - a) * p;
const smooth = (p) => p * p * (3 - 2 * p);

/** Tokens from..to of a line, with the spaces between them. link makes a name into something else; parts = columns
 * [first, end) that get a mark of their own. */
function ink(tokens, { from = 0, to = tokens.length, link, parts } = {}) {
  const out = [];
  let into = out, part = null;
  let at = tokens.length > from ? tokens[from].a : 0;
  for (let i = from; i < to; i++) {
    const t = tokens[i];
    const inside = parts?.find(([a, b]) => t.a >= a && t.a < b) || null;
    if (inside !== part && part) into = out;
    if (t.a > at) into.push(" ".repeat(t.a - at));
    if (inside !== part && inside) out.push(into = []);
    part = inside;
    const linked = link && t.k === "name" && link(t.s);
    into.push(linked || (t.k === "sign" || t.k === "name" ? t.s : h("span", { class: t.k }, t.s)));
    at = t.a + [...t.s].length;
  }
  return out.map((piece) => (Array.isArray(piece) ? h("span", { class: "part" }, piece) : piece));
}
const lineInk = (tokens, options) => (tokens.length ? [" ".repeat(tokens[0].a), ...ink(tokens, options)] : []);

/** Lean text at rest, without marks. */
const lean = (text, options) => tokenize(text).map((t) => h("span", { class: "line" }, lineInk(t, options), "\n"));

/** The mark of a changed line, with a tint behind each changed part. */
function markOf(row) {
  if (row.mark === "kept" || !row.tokens.length) return null;
  return h("span", { class: "mark " + row.mark, "aria-hidden": "true" }, row.parts.map(([a, b]) => {
    const tint = h("i", { class: "tint" });
    tint.style.setProperty("--a", a);
    tint.style.setProperty("--n", b - a);
    return tint;
  }));
}
const SAID = { new: "New line: ", edit: "Changed line: ", gone: "Removed line: " };

/** A line of a program. wrapped = a long line goes on below itself, so its marks follow the words; told = its mark is
 * said too. */
function lineNode(row, wrapped, told = false) {
  const { tokens, mark, parts } = row, changed = mark !== "kept" && tokens.length > 0;
  const node = h("span", { class: "line" + (wrapped && changed ? " " + mark : "") }, wrapped ? null : markOf(row),
    changed && told ? h("span", { class: "sr" }, SAID[mark]) : null,
    h("span", { class: "ink" + (mark === "gone" ? " leaving" : "") }, wrapped ? ink(tokens, { parts: changed ? parts : null }) : lineInk(tokens), "\n"));
  if (wrapped) node.style.setProperty("--in", tokens[0]?.a || 0);
  return node;
}

/** Moves a part of the stage. Writes only what changed; a part that cannot be seen is not painted. */
function put(node, x, y, opacity = 1) {
  const at = "translate(" + x.toFixed(1) + "px," + y.toFixed(1) + "px)";
  if (node.at !== at) node.style.transform = node.at = at;
  if (node.seen !== opacity) {
    node.style.opacity = node.seen = opacity;
    node.style.visibility = opacity ? "" : "hidden";
  }
}

/** One transformation between two programs, each {rows, tops}: tops = where each line starts, in pixels. Lines in both
 * glide; lines of the first one alone leave; lines of the second one alone arrive. Returns {root, set(p, width of a letter)}. */
function makeTransformation(from, to, wrapped) {
  const root = h("div", { class: "transformation" });
  const moves = [];
  const add = (node, move) => {
    node.classList.add("fly");
    root.append(node);
    moves.push((p, char) => move(node, p, char));
  };
  const line = (...children) => h("div", { class: "line" }, children);
  // Three phases that overlap: leave, glide, arrive.
  const leaving = (p) => clamp(p / 0.45, 0, 1);
  const gliding = (p) => smooth(clamp((p - 0.14) / 0.66, 0, 1));
  const arriving = (p) => smooth(clamp((p - 0.55) / 0.45, 0, 1));
  const same = (a, b) => lineText(a.tokens) === lineText(b.tokens) && a.mark === b.mark && String(a.parts) === String(b.parts);

  const leave = (row, y) => add(lineNode({ ...row, mark: "gone", parts: [[row.tokens[0].a, lineEnd(row.tokens)]] }, wrapped), (node, p, char) => {
    const q = leaving(p);
    put(node, -3 * char * q * q, y, 1 - q);
  });
  const arrive = (row, y) => add(lineNode(row, wrapped), (node, p, char) => {
    const q = arriving(p);
    put(node, 4 * char * (1 - q), y, q);
  });
  const glide = (a, ya, b, yb) => {
    if (same(a, b)) return add(lineNode(b, wrapped), (node, p) => put(node, 0, mix(ya, yb, gliding(p))));
    if (wrapped) {
      add(lineNode(a, true), (node, p) => put(node, 0, mix(ya, yb, gliding(p)), 1 - leaving(p)));
      add(lineNode(b, true), (node, p) => put(node, 0, mix(ya, yb, gliding(p)), arriving(p)));
      return;
    }
    if (markOf(a)) add(line(markOf(a)), (node, p) => put(node, 0, mix(ya, yb, gliding(p)), 1 - leaving(p)));
    if (markOf(b)) add(line(markOf(b)), (node, p) => put(node, 0, mix(ya, yb, gliding(p)), arriving(p)));
    if (lineText(a.tokens) === lineText(b.tokens)) {
      add(line(h("span", { class: "ink" + (b.mark === "gone" ? " leaving" : "") }, lineInk(b.tokens))), (node, p) => put(node, 0, mix(ya, yb, gliding(p))));
      return;
    }
    // The line changes in part: the words of both lines glide, the others leave or arrive.
    const pairs = commonTokens(a.tokens, b.tokens);
    const runs = [];
    for (const [i, j] of pairs) {
      const last = runs.at(-1);
      const shift = b.tokens[j].a - a.tokens[i].a;
      if (last && last.i + last.n === i && last.j + last.n === j && last.shift === shift) last.n++;
      else runs.push({ i, j, n: 1, shift });
    }
    const words = (tokens, first, end, more = "") => line(h("span", { class: "ink" + more }, ink(tokens, { from: first, to: end })));
    for (const run of runs) {
      const xa = a.tokens[run.i].a, xb = b.tokens[run.j].a;
      add(words(a.tokens, run.i, run.i + run.n), (node, p, char) => {
        const q = gliding(p);
        put(node, mix(xa, xb, q) * char, mix(ya, yb, q));
      });
    }
    const rest = (tokens, used, out) => {
      for (let i = 0; i < tokens.length; i++) {
        if (used.has(i)) continue;
        let end = i + 1;
        while (end < tokens.length && !used.has(end)) end++;
        const x = tokens[i].a;
        add(words(tokens, i, end, out ? " leaving" : ""), (node, p, char) => put(node, x * char, mix(ya, yb, gliding(p)), out ? 1 - leaving(p) : arriving(p)));
        i = end;
      }
    };
    rest(a.tokens, new Set(pairs.map(([i]) => i)), true);
    rest(b.tokens, new Set(pairs.map(([, j]) => j)), false);
  };

  const places = new Map(from.rows.map((row, i) => [row.id, i]));
  const after = new Set(to.rows.map((row) => row.id));
  from.rows.forEach((row, i) => { if (row.tokens.length && !after.has(row.id)) leave(row, from.tops[i]); });
  to.rows.forEach((row, i) => {
    if (!row.tokens.length) return;
    const old = places.get(row.id);
    if (old === undefined || !from.rows[old].tokens.length) arrive(row, to.tops[i]);
    else glide(from.rows[old], from.tops[old], row, to.tops[i]);
  });
  return { root, set: (p, char) => moves.forEach((move) => move(p, char)) };
}
