// Turns window.STEPS into lines that keep their identity from step to step.
// A line that stays the same, or that only changes in part, keeps its id: this is what lets it glide.
"use strict";

const WORDS = new Set(("def theorem let if then else match with do fun by where at termination_by decreasing_by")
  .split(" "));
const TOKEN = /(\/-[\s\S]*?-\/|--[^\n]*)|("(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])')|(\d+)|([A-Za-z_\u0370-\u03ff][\w\u0370-\u03ff\u2080-\u2089'!?]*)|(\n)|([^\S\n]+)|([^\s])/gu;

/** Lean text -> one token list per line. A token = {s: text, a: column, k: class}. */
function tokenize(code) {
  const lines = [[]];
  let column = 0;
  const put = (s, k) => {
    if (s.trim()) lines.at(-1).push({ s, a: column, k });
    column += s.length;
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
    else put(m[0], "sign");
  }
  return lines;
}

const lineEnd = (tokens) => (tokens.length ? tokens.at(-1).a + tokens.at(-1).s.length : 0);
const isCode = (tokens) => tokens.length > 0 && tokens[0].k !== "comment";

/** Longest common token sequence of two lines -> [[indexInA, indexInB]]. */
function commonTokens(a, b) {
  const w = b.length + 1;
  const best = new Uint16Array((a.length + 1) * w);
  for (let i = a.length - 1; i >= 0; i--) {
    for (let j = b.length - 1; j >= 0; j--) {
      best[i * w + j] = a[i].s === b[j].s
        ? best[(i + 1) * w + j + 1] + 1
        : Math.max(best[(i + 1) * w + j], best[i * w + j + 1]);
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

/** Share of the letters that two lines have in common, from 0 to 1. Signs do not count. */
function likeness(a, b) {
  if (!a.length || !b.length || (a[0].k === "comment") !== (b[0].k === "comment")) return 0;
  const size = (tokens) => tokens.reduce((n, t) => n + (t.k === "sign" ? 0 : t.s.length), 0);
  const shared = commonTokens(a, b).reduce((n, [i]) => n + (a[i].k === "sign" ? 0 : a[i].s.length), 0);
  return (2 * shared) / (size(a) + size(b) || 1);
}

/** Pairs each removed line with the added line that replaces it, in order, where they are alike. */
function pairLines(removed, added) {
  const R = removed.length, A = added.length;
  const score = Array.from({ length: R + 1 }, () => new Float64Array(A + 1));
  const like = removed.map((r) => added.map((a) => {
    const s = likeness(r.tokens, a.tokens);
    return s >= 0.55 ? s : 0;
  }));
  for (let i = R - 1; i >= 0; i--) {
    for (let j = A - 1; j >= 0; j--) {
      score[i][j] = Math.max(score[i + 1][j], score[i][j + 1],
        like[i][j] ? like[i][j] + score[i + 1][j + 1] : 0);
    }
  }
  const pairs = new Map();
  for (let i = 0, j = 0; i < R && j < A;) {
    if (like[i][j] && score[i][j] === like[i][j] + score[i + 1][j + 1]) pairs.set(added[j++], removed[i++]);
    else if (score[i][j] === score[i + 1][j]) i++;
    else j++;
  }
  return pairs;
}

/** The parts of line b that line a does not have, as column ranges. */
function newParts(a, b) {
  const kept = new Set(commonTokens(a, b).map(([, j]) => j));
  const parts = [];
  b.forEach((t, j) => {
    if (kept.has(j)) return;
    if (j && !kept.has(j - 1) && parts.length) parts.at(-1)[1] = t.a + t.s.length;
    else parts.push([t.a, t.a + t.s.length]);
  });
  // A bracket alone says nothing: leave it out where the line has a better difference to show.
  const telling = parts.filter(([from, to]) => b.some((t) => t.k !== "sign" && t.a >= from && t.a < to));
  return telling.length ? telling : parts;
}

/** All steps of an operation as rows {id, tokens, mark, parts}; mark = kept | new | edit | gone. */
function readSteps(operation) {
  let nextId = 0;
  const steps = [];
  for (const step of operation.steps) {
    const tokens = tokenize(step.code);
    const source = step.code.split("\n");
    const whole = (t) => (t.length ? [[t[0].a, lineEnd(t)]] : []);
    const before = steps.at(-1);
    let rows, rowsWithGone;
    const change = step.change;
    const fits = before && change
      && change.filter((c) => c.kind !== "removed").map((c) => c.text).join("\n") === step.code
      && change.filter((c) => c.kind !== "added").map((c) => c.text).join("\n") === before.source.join("\n");
    if (!fits) {
      const mark = before ? "new" : "kept";
      rows = tokens.map((t) => ({ id: "l" + nextId++, tokens: t, mark, parts: mark === "new" ? whole(t) : [] }));
      rowsWithGone = rows;
    } else {
      rows = []; rowsWithGone = [];
      let old = 0, now = 0, removed = [], added = [];
      const flush = () => {
        const pairs = pairLines(removed, added);
        const replaced = new Set(pairs.values());
        for (const r of removed) {
          if (!r.tokens.length) continue;
          rowsWithGone.push({ id: replaced.has(r) ? "g" + nextId++ : r.id, tokens: r.tokens, mark: "gone", parts: whole(r.tokens) });
        }
        for (const a of added) {
          const from = pairs.get(a);
          const row = from
            ? { id: from.id, tokens: a.tokens, mark: "edit", parts: newParts(from.tokens, a.tokens) }
            : { id: "l" + nextId++, tokens: a.tokens, mark: "new", parts: whole(a.tokens) };
          rows.push(row); rowsWithGone.push(row);
        }
        removed = []; added = [];
      };
      for (const c of change) {
        if (c.kind === "removed") removed.push(before.rows[old++]);
        else if (c.kind === "added") added.push({ tokens: tokens[now++] });
        else {
          flush();
          const row = { id: before.rows[old++].id, tokens: tokens[now++], mark: "kept", parts: [] };
          rows.push(row); rowsWithGone.push(row);
        }
      }
      flush();
    }
    const count = (mark) => rowsWithGone.filter((r) => r.mark === mark && r.tokens.length).length;
    const edited = count("edit");
    steps.push({
      ...step, source, rows, rowsWithGone,
      counts: { new: count("new"), edit: edited, gone: count("gone") - edited },
    });
  }
  return steps;
}

/** Splits a Lean statement where its clauses begin and end -> [{lean, plain?}], or null when a clause is not in it. */
function splitAtClauses(lean, clauses) {
  const parts = [];
  let at = 0;
  for (const clause of clauses) {
    const words = clause.lean.trim().split(/\s+/).map((w) => w.replace(/[.*+?^${}()|[\]\\]/g, "\\$&"));
    const find = new RegExp(words.join("\\s+"), "u");
    const m = find.exec(lean.slice(at));
    if (!m) return null;
    let start = at + m.index;
    let end = start + m[0].length;
    const lineStart = lean.lastIndexOf("\n", start - 1) + 1;
    const lead = lean.slice(lineStart, start);
    let indent = "";
    if (!lead.trim()) start = Math.max(at, lineStart);
    else indent = " ".repeat(lead.length - lead.trimStart().length + 2);
    end += /^[ ]*[∧∨)]*/u.exec(lean.slice(end))[0].length;
    if (lean.slice(at, start).trim()) parts.push({ lean: lean.slice(at, start).replace(/^\n+|\s+$/g, "") });
    parts.push({ lean: indent + lean.slice(start, end).replace(/^\n+/, ""), plain: clause.plain });
    at = end;
  }
  if (lean.slice(at).trim()) parts.push({ lean: lean.slice(at).replace(/^\n+/, "") });
  return parts;
}

/** The parts of a statement in reading order. */
function readStatement(statement) {
  const { lean, correctLean, clauses, helpers, says } = statement;
  const main = splitAtClauses(lean, clauses);
  if (main) return [{ parts: main }, { says, parts: [{ lean: correctLean }] }];
  const correct = splitAtClauses(correctLean, clauses);
  if (correct) {
    const shown = helpers.some((h) => h.lean === lean);
    return [{ says, parts: correct }, ...(shown ? [] : [{ parts: [{ lean }] }])];
  }
  return [{ parts: [{ lean }] }, { says, parts: [{ lean: correctLean }] }, { parts: clauses }];
}
