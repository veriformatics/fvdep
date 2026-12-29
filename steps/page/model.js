// What the page computes and does not draw: the places in the page (links), and the lines of the programs, which keep
// their identity from step to step. No document here, so Node tests it (tests/page/model.mjs).
"use strict";

/* ---------- places ---------- */

const linkOf = (sheet, step) => "#" + sheet.id + "@" + sheet.version + (step ? "/" + step.slug : "");

/** What an address opens: {sheet, step?} | {list: true} | {says, near: [{text, href}]}. */
function resolve(hash, sheets) {
  let text = hash.replace(/^#/, "");
  try { text = decodeURIComponent(text); } catch { /* The text as it is: no operation has this name. */ }
  if (!text) return { list: true };
  const [place, slug, ...more] = text.split("/");
  const [id, version] = place.split("@");
  const versions = sheets.filter((s) => s.id === id);
  const all = { text: "All operations", href: "#" };
  if (!versions.length) return { says: "There is no operation “" + id + "” here.", near: [all] };
  // The current version, or the last one when the library has retracted each of them.
  const current = versions.find((s) => s.version === s.current) || versions.at(-1);
  const statement = (s) => ({ text: s.title + " (version " + s.version + ")", href: linkOf(s) });
  const sheet = version === undefined ? current : versions.find((s) => s.version === version);
  if (!sheet) {
    const older = current.older.includes(version) ? " It came before this operation had a statement." : "";
    return { says: "Version " + version + " of " + id + " has no sheet." + older, near: [statement(current), all] };
  }
  if (slug === undefined) return { sheet };
  const step = more.length ? undefined : sheet.steps.find((s) => s.slug === slug);
  if (step) return { sheet, step };
  const gone = sheet.retired.find((r) => r.slug === slug);
  return {
    says: gone ? "The step “" + slug + "” is no longer part of " + id + "@" + sheet.version + ". " + gone.reason
        + " Its program was last in commit " + gone.commit + "."
      : id + "@" + sheet.version + " has no step “" + [slug, ...more].join("/") + "”.",
    near: [statement(sheet), all],
  };
}

/* ---------- Lean text ---------- */

const WORDS = new Set(("def theorem abbrev structure inductive where let have if then else match with do for in mut fun by using show return "
  + "termination_by decreasing_by deriving import open namespace end").split(" "));
const TOKEN = /(\/-[\s\S]*?-\/|--[^\n]*)|("(?:\\.|[^"\\])*"|'(?:\\.[^']*|[^'\\])')|(\b\d+|\b0x[0-9A-Fa-f]+)|([\p{L}_][\p{L}\p{N}_₀-₉'!?]*)|(\n)|([^\S\n]+)|([^\s])/gu;

/** Lean text → one list of tokens per line. A token = {s: text, a: its column, k: its kind}. */
function tokenize(code) {
  const lines = [[]];
  let column = 0;
  const put = (s, k) => {
    if (s.trim()) lines.at(-1).push({ s, a: column, k });
    column += [...s].length;
  };
  const newline = () => { lines.push([]); column = 0; };
  for (const m of code.matchAll(TOKEN)) {
    if (m[1]) {
      m[1].split("\n").forEach((part, i) => {
        if (i) newline();
        for (const word of part.match(/\s+|\S+/g) || []) put(word, "comment");
      });
    } else if (m[2] || m[3]) put(m[0], "literal");
    else if (m[4]) put(m[4], WORDS.has(m[4]) && code[m.index - 1] !== "." ? "keyword" : "name");
    else if (m[5]) newline();
    else if (m[6]) put(m[0], "");
    else put(m[0], "∀∃↔∧∨".includes(m[0]) ? "keyword" : "sign");
  }
  return lines;
}

const lineEnd = (tokens) => (tokens.length ? tokens.at(-1).a + [...tokens.at(-1).s].length : 0);
/** The line that the tokens were made of. */
const lineText = (tokens) => tokens.reduce((s, t) => s + " ".repeat(t.a - [...s].length) + t.s, "");

/** The longest common sequence of two lists of tokens → [[place in a, place in b]]. */
function commonTokens(a, b) {
  const w = b.length + 1;
  const best = new Uint16Array((a.length + 1) * w);
  for (let i = a.length - 1; i >= 0; i--) {
    for (let j = b.length - 1; j >= 0; j--) {
      best[i * w + j] = a[i].s === b[j].s ? best[(i + 1) * w + j + 1] + 1 : Math.max(best[(i + 1) * w + j], best[i * w + j + 1]);
    }
  }
  const pairs = [];
  for (let i = 0, j = 0; i < a.length && j < b.length;) {
    if (a[i].s === b[j].s) pairs.push([i++, j++]);
    else if (best[(i + 1) * w + j] >= best[i * w + j + 1]) i++;
    else j++;
  }
  return pairs;
}

const ALIKE = 0.55; // two lines with less in common are two lines, not one that changed
const letters = (t) => (t.k === "sign" ? 0 : t.s.length); // signs alone do not make two lines alike
const sum = (tokens) => tokens.reduce((n, t) => n + letters(t), 0);
/** The words of a line, each with its letters over all its places. */
function wordsOf(tokens) {
  const words = new Map();
  for (const t of tokens) if (letters(t)) words.set(t.s, (words.get(t.s) || 0) + letters(t));
  return words;
}

/** How much two lines have in common, from ALIKE to 1, by their letters; 0 for less. wa, wb = their words. */
function likeness(a, b, wa, wb) {
  if (!a.length || !b.length || (a[0].k === "comment") !== (b[0].k === "comment")) return 0;
  const all = sum(a) + sum(b) || 1;
  // The words that both lines hold, in any order: too few of them settle most pairs without the long comparison.
  let most = 0;
  for (const [word, n] of wa) most += Math.min(n, wb.get(word) || 0);
  if (2 * most < ALIKE * all) return 0;
  const like = 2 * sum(commonTokens(a, b).map(([i]) => a[i])) / all;
  return like >= ALIKE ? like : 0;
}

/** Pairs the lines of two programs in their order: equal lines, and lines that are more alike than not.
 * Returns for each line of b the place of its line in a, or -1. */
function alignLines(a, b) {
  const [ta, tb] = [a, b].map((lines) => lines.map(lineText));
  const from = Array(b.length).fill(-1);
  // The lines that both programs start or end with are pairs; only the ones between them need the search.
  const least = Math.min(a.length, b.length);
  let head = 0, tail = 0;
  while (head < least && ta[head] === tb[head]) { from[head] = head; head++; }
  while (tail < least - head && ta[a.length - 1 - tail] === tb[b.length - 1 - tail]) { tail++; from[b.length - tail] = a.length - tail; }
  const n = a.length - head - tail, m = b.length - head - tail, w = m + 1;
  const [wa, wb] = [a, b].map((lines) => lines.slice(head, lines.length - tail).map(wordsOf));
  // An equal line counts more the longer it is, so that a bracket or an empty line never pulls a pair apart.
  const worth = (i, j) => {
    const text = ta[head + i];
    if (text === tb[head + j]) return text.trim() ? 1 + Math.min(text.trim().length, 40) / 40 : 0.05;
    return likeness(a[head + i], b[head + j], wa[i], wb[j]);
  };
  const pair = new Float64Array(n * m);
  const best = new Float64Array((n + 1) * w);
  for (let i = n - 1; i >= 0; i--) {
    for (let j = m - 1; j >= 0; j--) {
      const p = pair[i * m + j] = worth(i, j);
      best[i * w + j] = Math.max(best[(i + 1) * w + j], best[i * w + j + 1], p ? p + best[(i + 1) * w + j + 1] : 0);
    }
  }
  for (let i = 0, j = 0; i < n && j < m;) {
    const p = pair[i * m + j];
    if (p && best[i * w + j] === p + best[(i + 1) * w + j + 1]) from[head + j++] = head + i++;
    else if (best[i * w + j] === best[(i + 1) * w + j]) i++;
    else j++;
  }
  return from;
}

/** The parts of line b that line a does not have, as [first column, end column]. */
function newParts(a, b) {
  const kept = new Set(commonTokens(a, b).map(([, j]) => j));
  const parts = [];
  b.forEach((t, j) => {
    const end = t.a + [...t.s].length;
    if (kept.has(j)) return;
    if (j && !kept.has(j - 1) && parts.length) parts.at(-1)[1] = end;
    else parts.push([t.a, end]);
  });
  // A sign alone says nothing where the line has a better difference to show.
  const telling = parts.filter(([from, to]) => b.some((t) => t.k !== "sign" && t.a >= from && t.a < to));
  return telling.length ? telling : parts;
}

/** The programs of a sheet as rows {id, tokens, mark, parts}: a line that stays, or changes in part, keeps its id.
 * mark = kept | new | edit against the step before; allRows = the rows with the lines that left it (gone) at their place;
 * counts = the marked lines of code: a line that is a comment alone is no line of code, as in steps/page.py.
 * Gives a function: the rows of step i, made when they are first asked for, each from those of the step before. */
function programRows(codes) {
  let ids = 0;
  const out = [];
  const next = () => {
    const tokens = tokenize(codes[out.length]);
    const before = out.at(-1)?.rows;
    const whole = (t) => (t.length ? [[t[0].a, lineEnd(t)]] : []);
    const from = before ? alignLines(before.map((r) => r.tokens), tokens) : tokens.map(() => -1);
    const rows = tokens.map((t, j) => {
      const old = before?.[from[j]];
      if (!before) return { id: ids++, tokens: t, mark: "kept", parts: [] };
      if (!old) return { id: ids++, tokens: t, mark: "new", parts: whole(t) };
      if (lineText(old.tokens) === lineText(t)) return { id: old.id, tokens: t, mark: "kept", parts: [] };
      return { id: old.id, tokens: t, mark: "edit", parts: newParts(old.tokens, t) };
    });
    // Between two lines that stay, first the lines that left, then the ones that came.
    const allRows = [];
    let old = 0;
    const leave = (until) => {
      for (; before && old < until; old++) {
        const t = before[old].tokens;
        if (t.length) allRows.push({ id: before[old].id, tokens: t, mark: "gone", parts: whole(t) });
      }
    };
    rows.forEach((row, j) => {
      const next = from.slice(j).find((i) => i >= 0) ?? before?.length ?? 0;
      leave(next);
      if (row.mark === "edit") allRows.push({ id: "was" + row.id, tokens: before[from[j]].tokens, mark: "gone", parts: whole(before[from[j]].tokens) });
      allRows.push(row);
      if (from[j] >= 0) old = from[j] + 1;
    });
    leave(before?.length ?? 0);
    const count = (mark) => allRows.filter((r) => r.mark === mark && r.tokens.some((t) => t.k !== "comment")).length;
    out.push({ rows, allRows, counts: { new: count("new"), edit: count("edit"), gone: count("gone") - count("edit") } });
  };
  return (i) => {
    while (out.length <= i) next();
    return out[i];
  };
}
