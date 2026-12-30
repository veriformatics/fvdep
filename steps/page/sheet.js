// Draws the sheets from window.STEPS: the list, a statement with its examples, the table of steps, one open step.
// The table is the overview; the open row is a frame that keeps its place while one program turns into the next.
"use strict";

const { sheets, run, repository } = window.STEPS;
const still = matchMedia("(prefers-reduced-motion: reduce)");
const medium = matchMedia("screen and (max-width: 1080px)"), narrow = matchMedia("screen and (max-width: 760px)"); // as in sheet.css
const MOVE = 420; // ms
const mast = document.querySelector("#mast");
const page = document.querySelector("#sheet");
const said = document.querySelector("#said");

/* ---------- small parts ---------- */

function svg(tag, attributes = {}, ...children) {
  const node = document.createElementNS("http://www.w3.org/2000/svg", tag);
  for (const [name, value] of Object.entries(attributes)) node.setAttribute(name, value);
  node.append(...children.flat().filter(Boolean));
  return node;
}
const icon = (path, size = 16) => svg("svg", { width: size, height: size, viewBox: "0 0 16 16", "aria-hidden": "true", class: "icon" }, svg("path", { d: path }));
const CHECK = "M2 8.5l4 4L14 3.5", CROSS = "M3.5 3.5l9 9M12.5 3.5l-9 9", LEFT = "M10.5 2.5L5 8l5.5 5.5", RIGHT = "M5.5 2.5L11 8l-5.5 5.5";
const sr = (text) => h("span", { class: "sr" }, text);

/** Text with the parts between backticks as code. */
const prose = (text) => text.split("`").map((part, i) => (i % 2 ? h("code", {}, part) : part));
/** Text whose white space can be seen. */
const visible = (text) => text.split(/([\n\t]| (?= |$)|^ )/).map((part) => part === "\n" ? h("span", { class: "unseen", title: "line end" }, "↵", sr("(line end)"))
  : part === " " ? h("span", { class: "unseen", title: "space" }, "␣") : part);
const outside = (href, ...text) => h("a", { href, rel: "noreferrer" }, ...text);
const fileLink = ({ file, line }, text = file) => outside(repository + "/blob/main/" + file + (line ? "#L" + line : ""), text);
const code = (...text) => h("code", {}, ...text);
const plural = (n, word) => n + " " + word + (n === 1 ? "" : "s");
const low = (text) => text[0].toLowerCase() + text.slice(1);
/** What the first call of a memory measurement takes, in a sentence: "400,004 bytes of correct text", "one text with long identifiers". */
const amount = ({ label, of }) => low(label) + (of ? (/^\d/.test(label) ? " of " : " with ") + of : "");
/** The name of an input, with its number to the fore. */
const label = (text) => { const m = text.match(/^([\d,]+) (.+)$/); return m ? [h("b", {}, m[1]), " " + m[2]] : h("b", {}, text); };

/** A value that goes into a program or comes out of it. */
function value(v) {
  if (v.kind === "word") return v.text === "refused" ? h("span", { class: "refused" }, icon(CROSS, 13), "refused") : v.text;
  // A string with a code unit that is no character: half of one, without its other half.
  if (v.kind === "units") return code(v.parts.map((p) => p.unit ? h("span", { class: "half", title: "one half of a character" }, sr("(code unit "), p.unit, sr(")")) : visible(p.text)));
  if (v.kind === "bytes") {
    return v.hex ? [code(v.hex), v.text ? h("small", {}, " “" + v.text + "”") : null] : h("span", { class: "nothing" }, "no bytes");
  }
  return v.text ? code(visible(v.text)) : h("span", { class: "nothing" }, "the empty text");
}

/* ---------- one example as a picture ---------- */

function bitsFigure(f) {
  const across = f.bits.length + f.zeros + 6 * f.pads * (f.pads && 1);
  const cell = (from, count, className, ...content) => {
    const node = h("span", { class: className }, ...content);
    node.style.gridColumn = from + 1 + " / span " + count;
    return node;
  };
  const top = f.bytes.map((b, i) => cell(8 * i, 8, "span down", b.text ? h("b", {}, b.text) : code(b.hex)));
  const middle = [...f.bits, ..."0".repeat(f.zeros)].map((b, i) => cell(i, 1, "bit" + (i >= f.bits.length ? " added" : ""), b));
  const bottom = [...f.symbols].map((s, i) => cell(6 * i, 6, "span up", h("b", {}, s)));
  const pads = Array.from({ length: f.pads }, (_, i) => cell(6 * (f.symbols.length + i), 6, "span up pad", h("b", {}, "=")));
  const rows = [["Bytes", top], ["Bits", middle], ["Text", [...bottom, ...pads]]];
  const told = f.bytes.map((b) => b.text || b.hex).join(f.bytes.every((b) => b.text) ? "" : " ");
  const says = f.back ? "The text " + f.symbols + "=".repeat(f.pads) + " gives the bytes " + told : "The bytes " + told + " give the text " + f.symbols + "=".repeat(f.pads);
  const grid = h("div", { class: "bits", "aria-hidden": "true" }, (f.back ? rows.reverse() : rows).map(([name, cells]) => {
    const row = h("div", { class: "row" }, cells);
    row.style.gridTemplateColumns = "repeat(" + across + ", 1fr)";
    return [h("small", {}, name), row];
  }));
  return h("figure", { class: "figure wide" }, grid, h("figcaption", { class: "sr" }, says + "."));
}

const versionParts = (parts, mark = -1) => parts.map((p, i) => h("span", { class: p.name ? "part" + (i === mark ? " decides" : "") : "joint", "data-name": p.name || false }, p.text));

function anatomyFigure(f) {
  // One label for each run of parts with the same name.
  const groups = [];
  for (const p of f.pieces) {
    const last = groups.at(-1);
    if (p.name && last?.name === p.name) last.text += p.text;
    else if (!p.name && last?.name && f.pieces[f.pieces.indexOf(p) + 1]?.name === last.name) last.text += p.text;
    else groups.push({ ...p });
  }
  return h("figure", { class: "figure anatomy" }, h("div", { "aria-hidden": "true" }, groups.map((g) =>
    h("span", { class: g.name ? "part" : "joint" }, h("b", {}, g.text), g.name ? h("small", {}, g.name) : null))),
  h("figcaption", { class: "sr" }, "The parts of a version: " + groups.filter((g) => g.name).map((g) => g.name + " " + g.text).join(", ") + "."));
}

function orderFigure(f) {
  const text = (parts) => parts.map((p) => p.text).join("");
  const [a, b] = f.versions;
  return h("figure", { class: "figure order" }, h("div", { "aria-hidden": "true" },
    h("span", { class: "version" }, versionParts(a, f.decides)), h("span", { class: "sign" }, "comes " + (f.answer === "lower" ? "before" : "after")),
    h("span", { class: "version" }, versionParts(b, f.decides))),
  h("figcaption", {}, "The first difference decides: ", a[f.decides].text, " is ", f.answer, " than ", b[f.decides].text, "."), sr(text(a) + ", " + text(b)));
}

function charactersFigure(f) {
  return h("figure", { class: "figure characters" }, h("div", { "aria-hidden": "true" }, f.pieces.map((p) =>
    h("span", { class: p.from === p.to ? "same" : "changed" }, h("b", {}, visible(p.from)), h("b", {}, visible(p.to))))),
  h("figcaption", { class: "sr" }, "The text " + f.pieces.map((p) => p.from).join("") + " becomes " + f.pieces.map((p) => p.to).join("") + "."));
}
const FIGURES = { bits: bitsFigure, anatomy: anatomyFigure, order: orderFigure, characters: charactersFigure };

/* ---------- the list ---------- */

/** The shape of a series: a bar for the lines of each program, or a dot for its time (a factor of 10 is always as high). */
function shape(numbers, dots) {
  const n = numbers.length, w = 13, high = 40;
  const known = numbers.filter((v) => v), top = Math.max(...known);
  const node = svg("svg", { class: "shape", width: n * w, height: high, viewBox: "0 0 " + n * w + " " + high, "aria-hidden": "true" });
  if (!dots) return node.append(...numbers.map((v, i) => svg("rect", { x: i * w + 1, width: w - 3, y: high - high * v / top, height: high * v / top }))), node;
  const at = numbers.map((v, i) => v && [i * w + w / 2, 4 + Math.min(high - 8, 9 * Math.log10(top / v))]);
  node.append(svg("polyline", { points: at.filter(Boolean).map((p) => p.join(",")).join(" ") }), ...at.filter(Boolean).map(([x, y]) => svg("circle", { cx: x, cy: y, r: 3 })));
  return node;
}

function entry(s) {
  const lines = s.steps.map((x) => x.program.lines);
  const main = s.measured.memory?.case, c = s.measured.cases?.find((x) => x.name === main);
  const times = c ? s.steps.map((x) => x.measured.times[main]) : [];
  const known = times.filter((t) => t.ns);
  return h("li", {}, h("a", { href: linkOf(s), "data-key": linkOf(s) },
    h("span", { class: "what" }, h("strong", {}, s.title), h("span", {}, s.short), h("small", {}, s.standard)),
    h("span", { class: "trend" }, shape(lines), h("span", {}, lines.length > 1 ? lines[0] + " to " + plural(lines.at(-1), "line") : plural(lines[0], "line"))),
    known.length ? h("span", { class: "trend" }, shape(times.map((t) => t.ns), true),
      h("span", {}, known[0].text + (known.length > 1 ? " to " + known.at(-1).text : "") + " " + c.unit, h("small", {}, amount(s.measured.memory.first[main]))))
      : h("span", { class: "trend" }, h("small", {}, s.measured.why)),
    h("span", { class: "many" }, plural(s.steps.length, "step"), icon(RIGHT))));
}

function list() {
  const groups = Map.groupBy(sheets.filter((s) => s.version === s.current), (s) => s.id.split(".")[0]);
  return [
    h("section", { class: "opening" }, h("h1", {}, "Specification sheets"),
      h("p", { class: "short" }, "Each sheet states what a correct result is. Then it shows programs that are proven to give this result. The first program is the simplest one. Each later one adds one idea.")),
    [...groups].map(([name, mine]) => h("section", { class: "group" }, h("div", { class: "strip" }, h("h2", {}, name),
      h("small", {}, "Lines of each program"), h("small", {}, "Measured time of each program")), h("ul", {}, mine.map(entry)))),
  ];
}

/* ---------- a statement ---------- */

let sheet = null, current = null; // what is open
let rows = null; // step number → its program as rows (model.js)
let removed = false, group = "", chosen = ""; // how the reader looks at the steps

const notice = (s) => s.notice ? h("p", { class: "notice" }, h("strong", {}, "The library retracted this version. "), s.notice.reason,
  s.notice.replacement ? [" Use version ", h("a", { href: "#" + s.id + "@" + s.notice.replacement }, s.notice.replacement), " instead."] : null)
  : s.current && s.version !== s.current ? h("p", { class: "notice" }, "There is a newer version of this operation: ", h("a", { href: "#" + s.id }, s.current), ".") : null;

const intro = (s) => h("section", { class: "intro" },
  h("div", {}, h("h1", {}, s.title), h("p", { class: "short" }, s.short),
    h("p", { class: "source" }, outside(s.link, s.standard), h("span", {}, code(s.id), " " + s.version), code(s.type))),
  s.figure ? FIGURES[s.figure.kind](s.figure) : null);

/** A name in a statement's Lean text → the way to its definition. */
const wordLink = (s) => (name) => {
  const known = [...s.statement.words, ...s.statement.blocks].some((w) => w.name === name);
  return known && h("button", { class: "word", type: "button", "data-word": name }, name);
};

/** An example that shows what a part of the statement is for: values, or a program with its Lean text one step away. */
const witness = (at) => at.length === 1 && at[0].kind === "name"
  ? h("details", { class: "witness" }, h("summary", {}, code(at[0].text)), h("pre", {}, h("code", {}, lean(at[0].lean))))
  : at.map((v, i) => [i ? ", " : null, h("span", { class: "given" }, h("small", {}, v.name + " "), v.kind === "name" ? code(v.text) : value(v))]);

/** Why a statement needs a part: the statement with this part changed, and an example for which the two differ. */
function needs(row) {
  return row.needs.map((n) => {
    let change = n.if;
    if (row.needs.some((other) => other.part !== n.part)) change = change.replace(/this part|`=`/, () => "`" + n.part + "`");
    return h("div", { class: "need", title: n.proof }, h("span", {}, prose(change), ", ", n.then, ": "), witness(n.at));
  });
}

const signature = (head) => head.replace(/^(def|abbrev) /, "").replace(/ : Prop :=$/, "").replace(/ :=$/, "");

/** A definition as a table: each sentence, its Lean text, and why its parts are there. wide = with a column for the
 * last one, and heads that can be seen. */
function clauses(s, block, { main = false, wide = false } = {}) {
  const third = wide && block.rows.some((row) => row.needs.length);
  return h("table", { class: "clauses" + (main ? " main" : ""), id: "def-" + block.name, role: "table" },
    h("caption", {}, h("div", {}, h(main ? "h2" : "h3", {}, block.lead), code(signature(block.head)))),
    h("thead", { class: !wide && "sr", role: "rowgroup" }, h("tr", { role: "row" }, ["In words", "In Lean", third && "Why each part is needed"].filter(Boolean).map((t) => h("th", { scope: "col", role: "columnheader" }, t)))),
    h("tbody", { role: "rowgroup" }, block.rows.map((row) => h("tr", { role: "row" }, h("td", { class: "says", role: "cell" }, row.says),
      h("td", { class: "lean", role: "cell" }, h("code", {}, lean(row.lean, { link: wordLink(s) })), !wide && row.needs.length ? h("div", { class: "needs" }, sr("Why this part is needed: "), needs(row)) : null),
      third ? h("td", { class: "needs", role: "cell" }, needs(row)) : null))));
}

/** Where the theorems stand behind "why each part is needed". */
function reasons(s) {
  const files = [...new Set([...s.statement.blocks, ...s.statement.bytes].flatMap((b) => b.rows.flatMap((row) => row.needs.map((n) => n.file))))];
  return files.length ? [" Lean proves why each part is needed: ", files.map((file, i) => [i ? ", " : "", fileLink({ file })]), "."] : null;
}

/** A name that can go on in the next line before a capital letter. */
const broken = (name) => name.split(/(?=[A-Z])/).map((part, i) => [i ? h("wbr") : null, part]);

const words = (s) => s.statement.words.length ? h("section", { class: "words" }, h("h3", {}, "Words in the statement"), s.statement.words.map((w) =>
  h("details", { id: "def-" + w.name }, h("summary", {}, code(broken(w.name)), h("span", {}, prose(w.doc))), h("pre", {}, h("code", {}, lean(w.lean, { link: wordLink(s) })))))) : null;

const about = (s) => h("section", { class: "notes" }, h("h3", {}, "Notes in the contract"), h("p", {}, "The contract is the Lean file of this specification: ", fileLink(s), ".", reasons(s)), h("div", { class: s.about.join("").length > 700 && "long" }, s.about.map((p) => h("p", {}, prose(p)))));

const exampleTable = (s) => h("section", { class: "examples" }, h("h2", {}, "Examples"), h("table", { role: "table" },
  h("thead", { role: "rowgroup" }, h("tr", { role: "row" }, ["Input", "Result", "Why"].map((t) => h("th", { scope: "col", role: "columnheader" }, t)))),
  h("tbody", { role: "rowgroup" }, s.examples.map((e) => h("tr", { role: "row" }, h("td", { role: "cell" }, e.given.map((g, i) => [i ? ", " : "", value(g)])),
    h("td", { role: "cell" }, value(e.answer)), h("td", { class: "why", role: "cell" }, e.note))))));

const proven = (text = "Proven") => h("span", { class: "proven" }, icon(CHECK), text);

const onlyOne = (s) => h("section", { class: "only" }, h("h2", {}, "One correct result"), s.only.map((o) => h("div", {}, h("p", {}, prose(o.says)),
  h("p", {}, h("code", {}, lean(o.lean))), h("p", { class: "with-proof" }, o.proven ? proven() : null, fileLink(o.proof, "Read the proof")))));

/* ---------- the table of steps ---------- */

/** The cases that the reader can see at once: all of them, or one group where there are many. */
function inView(s) {
  const cases = s.measured.cases || [];
  if (cases.length <= 5) return cases;
  if (!cases.some((c) => c.group === group)) group = cases[0].group;
  return cases.filter((c) => c.group === group);
}
/** The cases that stand in the table: on a small screen one of them, at first the one with a measured memory. */
function columns(s) {
  const cases = inView(s);
  if (!medium.matches) return cases;
  if (!cases.some((c) => c.name === chosen)) chosen = (cases.find((c) => c.name === s.measured.memory?.case) || cases[0])?.name;
  return cases.filter((c) => c.name === chosen);
}

const groupsOf = (cases) => [...new Set(cases.map((c) => c.group))];
/** What kind of input these cases have in common ("correct text"), on a sheet that measures other kinds too. */
const kindOf = (s, cases) => (groupsOf(cases).length === 1 && groupsOf(s.measured.cases).length > 1 ? low(cases[0].group) : "");

/** Where a number stands on an axis that all columns of a table share: each has its largest number near the right
 * end, and the same width is the same factor everywhere. */
const known = (numbers) => numbers.filter((n) => n);
const factor = (numbers) => Math.max(...known(numbers)) / Math.min(...known(numbers));
function chart(numbers, n, span, each) {
  const top = Math.max(...known(numbers));
  const at = (v) => 94 - 88 * Math.log10(top / v) / span;
  const x = numbers.map((v) => (v ? at(v) : null));
  const cell = svg("svg", { class: "trace", "aria-hidden": "true" });
  for (let d = 0; d <= span; d++) cell.append(svg("line", { class: "decade", x1: at(top / 10 ** d) + "%", x2: at(top / 10 ** d) + "%", y1: 0, y2: "100%" }));
  if (x[n] === null) return cell;
  const half = (other) => (x[n] + x[other]) / 2 + "%";
  if (n && x[n - 1] !== null) cell.append(svg("line", { class: "way", x1: half(n - 1), y1: 0, x2: x[n] + "%", y2: "50%" }));
  if (n + 1 < x.length && x[n + 1] !== null) cell.append(svg("line", { class: "way", x1: x[n] + "%", y1: "50%", x2: half(n + 1), y2: "100%" }));
  if (each) cell.append(svg("line", { class: "range", x1: at(Math.min(...each)) + "%", x2: at(Math.max(...each)) + "%", y1: "50%", y2: "50%" }));
  cell.append(svg("circle", { cx: x[n] + "%", cy: "50%", r: 4 }));
  return cell;
}

function reading(numbers, n, span, cell, unit) {
  if (!cell) return h("span", { class: "none" }, "–", sr("Not measured"));
  if (cell.why) return h("span", { class: "none", title: cell.why }, "not measured");
  if (cell.under) return h("span", { class: "none" }, "under " + cell.under);
  const mark = cell.best ? " best" : cell.near ? " near" : "";
  return h("div", { class: "reading" + mark }, chart(numbers, n, span, cell.each),
    h("span", { class: "number" }, cell.text, unit ? h("small", {}, " " + unit) : null, cell.unsteady ? h("small", {}, " unsteady") : null,
      cell.best ? sr(", fastest measured here for this input") : cell.near ? sr(", within 10% of the lowest time") : null));
}

const bar = (part) => svg("svg", { class: "bar", "aria-hidden": "true" }, svg("rect", { class: "track", width: "100%", height: "100%" }), svg("rect", { width: 100 * part + "%", height: "100%" }));

function steps(s) {
  const shown = columns(s), n = s.steps.length;
  const timeOf = shown.map((c) => s.steps.map((x) => x.measured.times[c.name]));
  const memoryCase = s.measured.memory?.case, first = s.measured.memory?.first[memoryCase];
  const memoryOf = s.steps.map((x) => x.measured.memory?.[memoryCase]);
  const spans = (all) => Math.max(1, Math.ceil(2 * Math.log10(Math.max(...all.map(factor).filter(Number.isFinite), 1))) / 2);
  const times = timeOf.map((cells) => cells.map((c) => c?.ns));
  const memory = memoryOf.map((c) => c?.kib);
  const timeSpan = spans(times), memorySpan = spans([memory]);
  const longest = Math.max(...s.steps.map((x) => x.program.lines));
  const groups = groupsOf(shown);
  const small = narrow.matches; // a phone: the lines + the memory stand in the open row alone
  const deep = !shown.length ? 1 : groups.length > 1 ? 3 : 2;
  const one = shown.length === 1, kind = kindOf(s, shown);
  const head = h("thead", {},
    h("tr", {}, h("th", { scope: "col", rowspan: deep, class: "step" }, "Step"), small ? null : h("th", { scope: "col", rowspan: deep, class: "lines" }, "Lines"),
      shown.length ? [h("th", { scope: "colgroup", colspan: shown.length, class: "over" }, "Measured time", h("small", {}, " for " + s.measured.per + (kind && !one ? ", " + kind : ""))),
        small ? null : h("th", { scope: "col", class: "over memory", rowspan: deep - 1 }, "Measured memory")] : null,
      h("th", { scope: "col", rowspan: deep, class: "proof" }, "Proof")),
    deep > 2 ? h("tr", {}, groups.map((g) => h("th", { scope: "colgroup", colspan: shown.filter((c) => c.group === g).length, class: "over" }, g))) : null,
    shown.length ? h("tr", {}, shown.map((c) => h("th", { scope: "col", class: "time" }, h("span", { class: "case" }, h("span", {}, label(c.label)), h("small", {}, [one && kind, c.unit].filter(Boolean).join(", "))))),
      small ? null : h("th", { scope: "col", class: "memory" }, h("span", { class: "case" }, h("span", {}, label(first.label)), h("small", {}, [first.of, known(memory).length && "MiB"].filter(Boolean).join(", "))))) : null);
  const body = s.steps.map((x, i) => {
    const open = x === current;
    return h("tbody", { class: open ? "open" : false }, h("tr", { class: "summary", "data-step": x.slug },
      h("th", { scope: "row" }, h("a", { class: "rowlink", "data-key": open ? "row" : "row" + i, href: linkOf(s, open ? null : x), "aria-expanded": String(open) },
        h("span", { class: "switch" }), sr("Step "), h("span", { class: "count" }, i + 1), h("span", {}, x.title))),
      small ? null : h("td", { class: "lines" }, h("div", {}, bar(x.program.lines / longest), h("span", {}, x.program.lines))),
      shown.length ? [shown.map((c, k) => h("td", { class: "time" }, reading(times[k], i, timeSpan, timeOf[k][i], small && c.unit),
          small && open ? h("small", { class: "of" }, [kind, low(c.label)].filter(Boolean).join(", ")) : null)),
        small ? null : h("td", { class: "memory" }, reading(memory, i, memorySpan, memoryOf[i]))] : null,
      h("td", { class: "proof" }, x.proven.why ? h("small", {}, x.proven.why) : proven())),
    open ? h("tr", { class: "expanded" }, h("td", { colspan: (small ? 2 : 3) + shown.length + (small || !shown.length ? 0 : 1) }, detail(s, x, i))) : null);
  });
  return h("section", { id: "steps", tabindex: "-1" },
    h("div", { class: "strip" }, h("h2", {}, n > 1 ? "Programs" : "The only program so far", n > 1 ? h("span", { class: "count" }, n) : null),
      n > 1 ? h("p", { class: "hint" }, "Press ", h("kbd", {}, "←"), " ", h("kbd", {}, "→"), " to move from step to step.") : null, shown.length ? choice(s) : h("p", { class: "unmeasured" }, whyUnmeasured(s))),
    h("table", { class: "ledger" + (shown.length ? "" : " plain") }, h("caption", { class: "sr" }, "The programs of " + s.id + ", from the simplest one on"),
      h("colgroup", {}, ["step", !small && "lines", ...shown.map(() => "time"), !small && shown.length && "memory", "proof"].filter(Boolean).map((c) => h("col", { class: c }))), head, body), legend(s, shown));
}

const whyUnmeasured = (s) => [s.measured.why, s.stepsOf ? [". ", h("a", { href: "#" + s.stepsOf }, s.stepsOf.split("@")[0]), " has the numbers of the same programs with the standard alphabet."] : null];

/** Which numbers stand in the table: a group of inputs, and on a small screen one input. */
function choice(s) {
  const groups = groupsOf(s.measured.cases || []), cases = inView(s), one = groupsOf(cases).length < 2;
  return [cases.length < (s.measured.cases || []).length ? h("div", { class: "choice", role: "group", "aria-label": "Time for" }, groups.map((g) =>
    h("button", { type: "button", "data-group": g, "aria-pressed": String(g === group) }, g))) : null,
  medium.matches && cases.length > 1 ? h("label", { class: "one-case" }, "Time for ", h("select", { "data-key": "case" }, cases.map((c) =>
    h("option", { value: c.name, selected: c.name === chosen }, one ? c.label : c.group + ", " + c.label)))) : null];
}

/** The programs of a series over byte arrays that work on lists: their numbers hold the conversion too. */
const onLists = (s) => (s.bytesForm ? s.steps.flatMap((x, i) => (x.shape === "fn" ? [i + 1] : [])) : []);

function legend(s, shown) {
  if (!shown.length) return null;
  const loops = shown.filter((c) => c.loop), lists = onLists(s);
  const out = [...new Set(s.steps.flatMap((x) => shown.map((c) => x.measured.times[c.name]).filter((t) => t.left).map((t) => t.why)))];
  return h("footer", { class: "legend" },
    h("p", {}, h("strong", {}, "Inputs. "), s.measured.inputs,
      lists.length ? " Step" + (lists.length > 1 ? "s " + lists[0] + (lists.length > 2 ? " to " : " and ") + lists.at(-1) + " work" : " " + lists[0] + " works") + " on lists: the numbers include the change from a byte array to a list and back." : null,
      out.map((why) => [" “Not measured”: ", low(why), " Another machine showed this before the run."])),
    h("p", {}, h("strong", {}, "Dots. "), "Compare the dots inside one column. The largest value of the column is at its right. From one vertical line to the next one at its left, the value is ten times smaller. A horizontal line through a dot goes from the lowest to the highest time of 8 processes."),
    h("p", {}, h("strong", {}, "Numbers. "), "Each time is the median of 8 processes, one in each of 8 passes over all programs. “Unsteady” means that these 8 differ too much for a comparison. Memory is how much the first call raised the peak memory of its process, the median of 3 processes. Lines are lines of code, without comments and empty lines."),
    s.notice ? null : h("p", {}, h("strong", {}, "Marks. "), h("b", { class: "near" }, "Bold"), ": within 10% of the lowest time in its column. ", h("b", { class: "best" }, "Bold and underlined"), ": fastest measured here for this input. Every other measured program took over 10% longer in all 8 passes. A column with an unsteady time has no marks.",
      loops.length ? [" A column also has no marks when a program that does nothing takes over 20% of the lowest time: ", loops.map((c, i) => [i ? ", " : "", c.loop + " " + c.unit + " for “" + c.label + "”"]), "."] : null));
}

/* ---------- an open step ---------- */

function detail(s, x, i) {
  const { counts } = rows(i);
  const key = (mark, count, text) => count ? h("span", { class: "key " + mark }, count + " " + text) : null;
  return h("div", { class: "inspector" },
    h("div", { class: "program" },
      h("div", { class: "marks" }, h("span", { class: "tally" }, h("b", {}, plural(x.program.lines, "line") + " of code"), i ? [key("new", counts.new, "new"), key("edit", counts.edit, "changed"), key("gone", counts.gone, "removed")]
        : s.steps.length > 1 ? h("span", {}, "Each later step marks new and changed lines.") : null),
      h("span", { class: "tools" }, i ? h("label", {}, h("input", { type: "checkbox", id: "removed", "data-key": "removed", checked: removed }), "Show removed lines") : null,
        h("button", { type: "button", "data-copy": "program", "data-key": "copy" }, "Copy the whole file"))),
      h("div", { class: "code" }, h("div", { class: "nums", "aria-hidden": "true" }),
        h("div", { class: "pane" }, h("pre", { id: "rest", tabindex: "0", role: "region", "aria-label": "The program of step " + (i + 1) }), h("div", { id: "motion", "aria-hidden": "true", hidden: true }))),
      h("p", { class: "file" }, "The program from ", fileLink(x.program), ", without " + (x.proof ? "imports." : "imports or the statement."))),
    h("aside", {}, h("div", {}, h("section", { class: "thought" }, h("h3", {}, "Idea"), h("p", { class: "lead" }, x.idea)),
      h("section", { class: "more" }, h("h3", {}, "Why this step"), h("p", {}, x.why), h("h3", {}, "What to learn"), h("p", {}, x.learn), against(s, x, i)))),
    h("div", { class: "below" }, measured(s, x, i), proof(s, x)));
}

/** Why a time stands without a comparison: in the short list, and in full beside the time. */
const alone = (t, i) => ({ this: "unsteady", before: "step " + i + " is unsteady", null: "not compared" })[t.apart];
const aloneFor = (t, c, i) => "no comparison: " + { this: "this time is unsteady", before: "the time of step " + i + " is unsteady",
  null: "a program that does nothing " + (c.loop ? "takes " + c.loop + " " + c.unit + ", over 20% of the faster time" : "has an unsteady time") }[t.apart];

/** The step against the one before it, in short: a line for each input of the table. */
function against(s, x, i) {
  const before = s.steps[i - 1]?.measured, now = x.measured;
  if (!before || before.why || now.why) return null;
  const cases = inView(s), kind = kindOf(s, cases);
  const told = cases.map((c) => {
    const t = now.times[c.name], old = before.times[c.name];
    return [[label(c.label), !kind && kindOf(s, [c]) ? ", " + kindOf(s, [c]) : null], t.why ? "not measured" : old.why ? "step " + i + " is not measured here" : t.change ? t.change.replace(/ (as|from) the step before$/, "") : alone(t, i)];
  });
  const main = s.measured.memory.case, m = now.memory[main], old = before.memory[main], { of } = s.measured.memory.first[main];
  if (m?.text && old?.text) told.push([[h("b", {}, "Memory"), of ? ", " + of : null], old.text === m.text ? m.text + " MiB, as before" : old.text + " to " + m.text + " MiB"]);
  return h("section", { class: "against" }, h("h3", {}, "Measured against step " + i, kind ? h("small", {}, ", " + kind) : null), h("dl", {}, told.map(([what, text]) => [h("dt", {}, what), h("dd", {}, text)])));
}

/** The 8 processes behind a time, as marks, above those of the step before. All strips of a step share one scale. */
function strip(now, before, span) {
  const all = [...now.each, ...(before?.each || [])], middle = Math.sqrt(Math.min(...all) * Math.max(...all));
  const at = (v) => 50 + 92 * Math.log10(v / middle) / span + "%";
  const ticks = (cell, name, y) => cell ? cell.each.map((v) => svg("line", { class: name, x1: at(v), x2: at(v), y1: y, y2: y + 9 })) : [];
  return svg("svg", { class: "ticks", "aria-hidden": "true" }, ...ticks(before, "before", 12), ...ticks(now, "now", 0));
}

function measured(s, x, i) {
  const none = !s.measured.cases && x.measured.why === s.measured.why ? whyUnmeasured(s) : x.measured.why ? [x.measured.why, "."] : null;
  if (none) return h("section", { class: "numbers" }, h("h3", {}, "Measured"), h("p", {}, none));
  const { cases, memory } = s.measured;
  const timeOf = (step, c) => { const t = step?.measured.times?.[c.name]; return t?.each ? t : null; };
  const before = s.steps[i - 1];
  // Wide enough for the widest pair of steps, and never less than a factor of 2.
  const span = Math.max(Math.log10(2), ...cases.map((c) => { const all = [timeOf(x, c), timeOf(before, c)].flatMap((t) => t?.each || []); return all.length ? Math.log10(Math.max(...all) / Math.min(...all)) : 0; }));
  const many = groupsOf(cases).length > 1;
  let last = "";
  const items = cases.map((c) => {
    const t = x.measured.times[c.name], old = timeOf(before, c);
    const first = many && c.group !== last;
    last = c.group;
    if (t.why) return [first ? h("h4", {}, c.group) : null, h("li", { class: "without" }, h("span", {}, label(c.label)), h("span", {}, t.why, t.left ? " Another machine showed this before the run." : "."))];
    const told = [t.change && t.change.replace("the step before", "step " + i), t.apart && aloneFor(t, c, i),
      t.best ? "fastest measured here for this input" : t.near ? "within 10% of the lowest time" : null].filter(Boolean);
    return [first ? h("h4", {}, c.group) : null, h("li", {}, h("span", {}, label(c.label)), strip(t, old, span), h("strong", {}, t.text + " " + c.unit),
      h("small", { class: "told" }, told.join(", ")), h("small", { class: "each" }, t.unsteady ? "unsteady, " : null, t.least === t.most ? t.most : t.least + " to " + t.most),
      t.several ? h("small", { class: "used" }, t.used + " " + c.unit + " of processor time") : null)];
  });
  return h("section", { class: "numbers" }, h("h3", {}, "Measured time", h("small", {}, " for " + s.measured.per)), h("ul", {}, items),
    h("p", { class: "key-ticks" }, h("span", { class: "now" }, "8 processes of this step"), before && cases.some((c) => timeOf(before, c)) ? h("span", { class: "before" }, "8 processes of step " + i) : null),
    cases.some((c) => x.measured.times[c.name].change?.startsWith("no clear")) ? h("p", {}, "No clear difference: the difference was not above 10% in the same direction in all 8 passes.") : null,
    cases.some((c) => x.measured.times[c.name].several) ? h("p", {}, "Processor time: the time of all processors together.") : null,
    h("h3", {}, "Measured memory"), Object.entries(x.measured.memory).map(([name, m]) => h("p", {}, "The first call on " + amount(memory.first[name]),
      m.why ? [": ", m.why, "."] : [" raised the peak memory of its process by ", m.under ? "less than " + m.under + ", the smallest rise that this measurement reports."
        : ["about ", h("strong", {}, m.text + " MiB"), m.less ? ", less than in step " + i : null, "."]])),
    onLists(s).includes(i + 1) ? h("p", {}, "This program works on lists. The time and the memory include the change from a byte array to a list and back.") : null);
}

/** What the check held together, member of the receipt → its name for a person. */
const CHECKED = { module: "Operation", version: "Version", shape: "Shape", impl: "Program", proof: "Proof", spec_closure: "SHA-256 of the contract’s files", impl_sources: "SHA-256 of the program’s files",
  proof_sources: "SHA-256 of the proof’s files", phase1_export: "SHA-256 of the program as Lean exports it", solution_export: "SHA-256 of program and proof as Lean exports them" };

/** What a project takes over to use a program: its files, its entry, the command. */
const use = (s, { files, text }) => h("details", { class: "use" }, h("summary", {}, "Use this program in your project"), h("ol", {},
  h("li", {}, "Copy these files from the directory ", code("steps"), " of the repository into your project. Keep their paths.", h("ul", {}, files.map((f) => h("li", {}, fileLink({ file: "steps/" + f }, code(f)))))),
  h("li", {}, h("p", { class: "file" }, h("span", {}, "Add this entry to ", code("fvdep.toml"), ". ", code("fvdep init"), " makes this file."), h("button", { type: "button", "data-copy": "use" }, "Copy the entry")), h("pre", { tabindex: "0" }, h("code", {}, text))),
  h("li", {}, "In your project, run ", code("fvdep check " + s.id), ". It prints ", code("PROVEN"), ".")),
h("p", {}, "Read more in the guide: ", outside(repository + "/blob/main/docs/implementing.md#start-from-a-proven-program", "Start from a proven program"), "."));

function proof(s, x) {
  const p = x.proven;
  const text = x.proof ? h("details", {}, h("summary", {}, "Read the proof"), h("p", { class: "file" }, fileLink(x.proof), h("button", { type: "button", "data-copy": "proof" }, "Copy the whole file")), h("pre", { tabindex: "0" }, h("code", {}, lean(x.proof.text)))) : null;
  if (p.why) return h("section", { class: "proof-of" }, h("h3", {}, p.why), text);
  const only = s.only.find((o) => o.name === p.by);
  const own = !x.proof;
  return h("section", { class: "proof-of" }, h("h3", {}, proven("Proven for every input")),
    h("p", { class: "equation" }, h("code", {}, lean(p.equation.replace(" = ", "\n  = ")))),
    h("p", {}, own ? ["This is the contract’s own program. ", code("fvdep check"), " judged a program that only calls it. "] : [code("fvdep check"), " accepted a proof that the two sides give the same result for every input. "],
      "The library’s theorem ", code(only.name), " says that ", prose(low(only.says))),
    text, x.use ? use(s, x.use) : null,
    h("details", {}, h("summary", {}, "Details of this check"), h("dl", {}, [["Verification profile", p.profile], ...Object.entries(CHECKED).map(([k, name]) => [name, p.request[k] || p.digests[k]])].map(([name, v]) => [h("dt", {}, name), h("dd", {}, code(v))]))));
}

const covers = (s) => h("section", { class: "covers" }, h("h2", {}, "What is proven, measured and explained"),
  h("div", {}, h("p", {}, h("strong", {}, "Proven. "), "A proof covers the result of a program for every input, refusals included. It does not cover the time, the memory, or a run that ends because the memory is full. Three proof checkers must accept each proof. The check also trusts Lean’s tools, the sandbox and the operating system. A program that runs also depends on the Lean compiler and its runtime. ",
    code("fvdep trust"), " prints the whole list. The scripts that make this page are tested, not proven. Your own ", code("fvdep check"), " does not use them."),
  run && s.measured.cases ? h("p", {}, h("strong", {}, "Measured. "), "All numbers come from ", outside(run.url, "one job"), " on " + run.date + " on a shared virtual machine: " + run.processor + ", " + run.processors + " virtual processors, " + run.memory + " of memory, " + run.system + ". ",
    run.void.length ? run.void.length + " earlier " + (run.void.length > 1 ? "attempts were" : "attempt was") + " discarded: the speed of the machine changed too much." : "It was the first attempt, and none was discarded.",
    " The times and their order can change when the same test runs again. They apply only to these Lean programs and these inputs.") : null,
  h("p", {}, h("strong", {}, "Explained. "), "The sentences beside the Lean text, the ideas and the notes explain in plain words. The check covers the Lean text, not these words.")));

const wholeSheet = (s) => [notice(s), intro(s), h("section", { id: "statement", "aria-label": "Statement" }, s.statement.blocks.map((b, i) => clauses(s, b, { main: !i, wide: i > 0 })),
  h("div", { class: "beside" }, words(s), s.statement.bytes.length ? h("section", { class: "bytes" }, s.statement.bytes.map((b) => clauses(s, b))) : null), about(s)),
h("div", { class: "pair" }, exampleTable(s), onlyOne(s)), steps(s), covers(s)];

/* ---------- motion ---------- */

// On a phone a long line of code goes on below itself; elsewhere its frame scrolls sideways.
const wrapped = () => narrow.matches;

let letter = 8.1; // the width of a letter of the code, as the page draws it
function measure() {
  const probe = h("pre", { class: "probe" }, "0".repeat(100));
  page.append(probe);
  letter = probe.getBoundingClientRect().width / 100;
  probe.remove();
  page.style.setProperty("--char", letter + "px");
}
/** The open row sticks below the head of the table, whose height follows its texts. On a phone the head is not seen. */
const headHeight = () => (narrow.matches ? 0 : page.querySelector(".ledger thead").offsetHeight);
const fit = () => page.style.setProperty("--head", headHeight() + "px");

const topOf = (node) => node.getBoundingClientRect().top + scrollY;
/** The place of the page at which the open row lies directly below the head of the table. */
const frameTop = () => topOf(page.querySelector("tbody.open")) - mast.offsetHeight - headHeight();

/** Where each line of the program at rest starts, and where the last one ends. */
function tops() {
  const at = page.querySelector("#rest"), nodes = [...at.querySelectorAll(".line")];
  return [...nodes.map((n) => n.offsetTop), nodes.length ? nodes.at(-1).offsetTop + nodes.at(-1).offsetHeight : 0];
}

/** How far below the frame's top the page goes, so that the first changed line is in view. */
function camera(lines) {
  const at = tops(), first = lines.findIndex((r) => r.mark !== "kept" && r.tokens.length);
  const top = topOf(page.querySelector("#rest")) - frameTop();
  const space = innerHeight - top;
  if (first < 0 || at[first] < space - 130) return 0;
  return clamp(at[Math.max(0, first - 3)], 0, Math.max(0, at.at(-1) - space + 70));
}

let trip = null;
function finish() {
  if (!trip) return;
  cancelAnimationFrame(trip.frame);
  const { end } = trip;
  trip = null;
  end();
}
/** Runs the parts together: each part is a function of the time from 0 to 1. */
function play(parts, end, ms = MOVE) {
  finish();
  parts = parts.filter(Boolean);
  if (still.matches || !parts.length) return end();
  const start = performance.now();
  trip = { end };
  const frame = (now) => {
    const u = clamp((now - start) / ms, 0, 1);
    parts.forEach((part) => part(u));
    if (u < 1) trip.frame = requestAnimationFrame(frame);
    else finish();
  };
  frame(start);
}
const scrollPart = (from, to) => (u) => scrollTo(0, mix(from, to, smooth(clamp((u - 0.1) / 0.8, 0, 1))));

/** The lines of one program become the lines of the next one, and the frame takes the new height. */
function change(from, to) {
  const box = page.querySelector(".code"), motion = page.querySelector("#motion");
  const move = makeTransformation(from, to, wrapped());
  const heights = [from.tops.at(-1), to.tops.at(-1)];
  move.root.style.height = Math.max(...heights) + "px";
  if (!wrapped()) move.root.style.minWidth = "calc(var(--gutter) + " + (Math.max(0, ...from.rows.concat(to.rows).map((r) => lineEnd(r.tokens))) * letter + 16) + "px)";
  motion.replaceChildren(move.root);
  motion.hidden = false;
  page.querySelector("#rest").hidden = true;
  return (u) => {
    box.style.height = "calc(" + mix(...heights, smooth(u)) + "px + 2 * var(--air))";
    move.set(u, letter);
  };
}
function settle() {
  const box = page.querySelector(".code");
  if (!box) return;
  box.style.height = "";
  box.querySelector("#rest").hidden = false;
  box.querySelector("#motion").hidden = true;
  box.querySelector("#motion").replaceChildren();
}

const linesOf = (i) => (removed ? rows(i).allRows : rows(i).rows);
function rest(lines) {
  page.classList.toggle("wraps", wrapped());
  let n = 0;
  page.querySelector(".nums").replaceChildren(...lines.map((r) => h("span", {}, r.mark === "gone" ? "" : ++n)));
  page.querySelector("#rest").replaceChildren(h("code", {}, lines.map((row) => lineNode(row, wrapped(), true))));
}

/** The marks of the open row run from their old places to the new ones. */
const dots = () => [...page.querySelectorAll("tbody.open .summary circle")];
const bars = () => [...page.querySelectorAll("tbody.open .summary .bar rect:last-child")];
function readings(old) {
  const now = dots(), wide = bars();
  if (!old || old.dots.length !== now.length) return null;
  const to = now.map((n) => parseFloat(n.getAttribute("cx"))), widths = wide.map((n) => parseFloat(n.getAttribute("width")));
  const ways = [...page.querySelectorAll("tbody.open .summary :is(.way, .half)")];
  return (u) => {
    now.forEach((n, i) => n.setAttribute("cx", mix(old.dots[i], to[i], smooth(u)) + "%"));
    wide.forEach((n, i) => n.setAttribute("width", mix(old.bars[i], widths[i], smooth(u)) + "%"));
    ways.forEach((w) => w.setAttribute("opacity", smooth(clamp((u - 0.6) / 0.4, 0, 1))));
  };
}

/* ---------- places ---------- */

const indexOf = (step) => sheet.steps.indexOf(step);

/** The way to every step; the bars = the lines of the programs, so the reader sees how they grow. */
function rail() {
  if (!sheet) return null;
  const at = current ? indexOf(current) : -1, all = sheet.steps, most = Math.max(...all.map((x) => x.program.lines));
  const arrow = (to, key, name, path) => to === undefined ? h("span", { class: "arrow off" }, icon(path)) : h("a", { class: "arrow", href: linkOf(sheet, to), "data-key": key, "aria-label": name, title: name }, icon(path));
  const stair = (lines) => svg("svg", { class: "stair", "aria-hidden": "true" }, svg("rect", { y: 100 - 100 * lines / most + "%", width: "100%", height: 100 * lines / most + "%" }));
  return h("nav", { class: "rail", "aria-label": "Statement and steps" },
    arrow(at < 0 ? undefined : all[at - 1] || null, "previous", at > 0 ? "The step before (left arrow key)" : "Statement (left arrow key)", LEFT),
    h("a", { href: linkOf(sheet), "data-key": "statement", "aria-current": current ? false : "page" }, "Statement"),
    all.map((x, i) => h("a", { class: "stage", href: linkOf(sheet, x), "data-key": i === at ? "here" : "to" + i, title: x.title + ", " + plural(x.program.lines, "line"), "aria-current": i === at ? "step" : false },
      h("span", {}, sr("Step "), i + 1), stair(x.program.lines))),
    arrow(all[at + 1], "next", "The next step (right arrow key)", RIGHT));
}

function head() {
  document.querySelector(".skip").hidden = !sheet;
  document.title = (current ? current.title + " | " : "") + (sheet ? sheet.title : "Specification sheets") + " | fvdep";
  mast.replaceChildren(h("div", { class: "paper" }, h("a", { class: "brand", href: "#", "data-key": "brand" }, svg("svg", { width: 26, height: 26, viewBox: "0 0 28 28", "aria-hidden": "true" }, svg("path", { d: "M0 2h28v6H0zM0 11h20v6H0zM0 20h12v6H0z" })), "fvdep"),
    sheet ? [h("p", { class: "place" }, h("strong", {}, sheet.title), " ", outside(sheet.link, sheet.standard)), rail()] : h("p", { class: "source" }, outside(repository, "The repository on GitHub"))));
}

/** Room below the table, so that the last row can reach the frame too. */
function room(extra = 0) {
  page.style.minHeight = "";
  if (current) page.style.minHeight = frameTop() + extra + innerHeight - topOf(page) + "px";
}

let open = null; // the address that is drawn
/** first = the page was just loaded; back = what the reader left at this place earlier: {y, key}. */
function show({ first = false, back = null } = {}) {
  if (!first && location.hash === open) return;
  finish();
  const found = resolve(location.hash, sheets);
  const key = back?.key || document.activeElement?.dataset?.key;
  const before = { sheet, current };
  if (found.sheet && location.hash !== linkOf(found.sheet, found.step)) history.replaceState(history.state, "", linkOf(found.sheet, found.step));
  open = location.hash;
  const same = found.sheet && found.sheet === sheet;
  // What the reader sees now.
  const old = same && current ? { at: scrollY - frameTop(), rows: linesOf(indexOf(current)), tops: tops(), dots: dots().map((n) => parseFloat(n.getAttribute("cx"))), bars: bars().map((n) => parseFloat(n.getAttribute("width"))) } : null;
  const target = found.step || before.current;
  const rowTop = same && target ? page.querySelector('[data-step="' + target.slug + '"]').getBoundingClientRect().top : 0;
  sheet = found.sheet || null;
  current = found.step || null;
  if (sheet && !same) rows = programRows(sheet.steps.map((x) => x.program.code));
  head();
  if (!sheet) page.replaceChildren(...(found.list ? list() : [unknown(found)]).flat());
  else if (!same) page.replaceChildren(...wholeSheet(sheet).filter(Boolean));
  else page.querySelector("#steps").replaceWith(steps(sheet));

  if (current) {
    const lines = linesOf(indexOf(current));
    fit();
    rest(lines);
    const end = camera(lines);
    room(Math.max(end, old?.at || 0));
    const base = frameTop();
    scrollTo(0, back?.y ?? base + end);
    if (!first && same && !back) {
      const begin = before.current ? base + clamp(old.at, 0, Math.max(end, old.at)) : topOf(page.querySelector("tbody.open")) - rowTop;
      play([old ? change(old, { rows: lines, tops: tops() }) : null, scrollPart(begin, base + end), readings(old)], () => { settle(); room(end); scrollTo(0, frameTop() + end); });
    }
    if (!first) said.textContent = "Step " + (indexOf(current) + 1) + " of " + sheet.steps.length + ": " + current.title + ". " + plural(current.program.lines, "line") + " of code. " + (current.proven.why || "Proven") + ".";
  } else {
    room();
    if (same && before.current && !back) {
      // From a step back to the statement: the row closes, then the page goes up.
      const begin = topOf(page.querySelector('[data-step="' + before.current.slug + '"]')) - rowTop;
      play([scrollPart(begin, 0)], () => scrollTo(0, 0), 300);
    } else scrollTo(0, back?.y ?? 0);
    said.textContent = first ? "" : sheet ? "Statement: " + sheet.title : "";
  }
  if (first) return;
  // The focus stays on the control that the reader used; the control moves with the step.
  const places = [key, key?.startsWith("to") ? "here" : null, current ? "here" : "statement", "brand"];
  const node = places.filter(Boolean).map((k) => document.querySelector('a[data-key="' + CSS.escape(k) + '"], button[data-key="' + CSS.escape(k) + '"]')).find(Boolean);
  if (key || document.activeElement === document.body) node?.focus({ preventScroll: true });
}

const unknown = (found) => h("section", { class: "opening" }, h("h1", {}, "Not found"), h("p", { class: "short" }, found.says),
  h("p", {}, "Go to: ", found.near.map((n, i) => [i ? ", " : "", h("a", { href: n.href }, n.text)]), "."));

/* What the reader left at each entry of the history: the place on the page, and the control with the focus. An entry
 * holds this itself when the reader goes on from it. The browser's Back and Forward leave an entry without a word, so
 * the page keeps it here too, by the entry's name. */
const left = new Map();
let visit = "", visits = 0;
function leave() {
  const now = { visit, y: scrollY, key: document.activeElement?.dataset?.key };
  left.set(visit, now);
  return now;
}
/** The entry that is open now, by its state → what the reader left there. */
function enter(state) {
  visit = state?.visit || performance.timeOrigin + "/" + ++visits; // no other document gives this name
  if (!state?.visit) history.replaceState({ visit }, "");
  return left.get(visit) || state || {};
}

function go(hash) {
  if (hash === location.hash) return;
  history.replaceState(leave(), "");
  history.pushState(null, "", hash);
  enter(null);
  show();
}

/** The table again, at the same place. */
function redraw(key) {
  finish();
  const at = scrollY;
  page.querySelector("#steps").replaceWith(steps(sheet));
  if (current) {
    fit();
    rest(linesOf(indexOf(current)));
  }
  scrollTo(0, at);
  page.querySelector(key)?.focus({ preventScroll: true });
}

async function copy(button) {
  const { text } = current[button.dataset.copy];
  const label = button.textContent;
  try {
    await navigator.clipboard.writeText(text);
    button.textContent = "Copied";
  } catch {
    // No clipboard here (a file, a plain http address): show the whole file and select it.
    const whole = h("pre", { class: "whole", tabindex: "0" }, text);
    button.closest(".file, .marks").after(whole);
    getSelection().selectAllChildren(whole);
    button.textContent = document.execCommand("copy") ? "Copied" : "Selected: press Ctrl+C or Cmd+C";
    if (button.textContent === "Copied") whole.remove();
  }
  said.textContent = button.textContent;
  setTimeout(() => { button.textContent = label; }, 2500);
}

document.addEventListener("click", (event) => {
  const { target } = event;
  const link = target.closest("a");
  if (link?.classList.contains("skip")) {
    event.preventDefault();
    page.querySelector("#steps")?.scrollIntoView();
    page.querySelector("#steps")?.focus({ preventScroll: true });
  } else if (link?.getAttribute("href")?.startsWith("#") && !event.ctrlKey && !event.metaKey && !event.shiftKey && !event.button) {
    event.preventDefault();
    go(link.getAttribute("href"));
  } else if (target.closest("[data-word]")) {
    const place = document.getElementById("def-" + target.closest("[data-word]").dataset.word);
    if (place.matches("details")) place.open = true;
    place.scrollIntoView({ block: "nearest", behavior: still.matches ? "auto" : "smooth" });
    place.classList.remove("shown");
    requestAnimationFrame(() => place.classList.add("shown"));
  } else if (target.closest("[data-group]")) {
    group = target.closest("[data-group]").dataset.group;
    chosen = "";
    redraw('[data-group="' + CSS.escape(group) + '"]');
  } else if (target.closest("[data-copy]")) copy(target.closest("[data-copy]"));
  else if (target.closest(".summary") && !link && !getSelection().toString()) target.closest(".summary").querySelector("a").click();
});
page.addEventListener("change", (event) => {
  if (event.target.dataset.key === "case") {
    chosen = event.target.value;
    redraw('[data-key="case"]');
  } else if (event.target.id === "removed") {
    finish();
    const from = { rows: linesOf(indexOf(current)), tops: tops() }, at = scrollY;
    removed = event.target.checked;
    rest(linesOf(indexOf(current)));
    room();
    play([change(from, { rows: linesOf(indexOf(current)), tops: tops() })], () => { settle(); room(); scrollTo(0, at); }, 300);
  }
});
addEventListener("keydown", (event) => {
  if (!sheet || event.altKey || event.ctrlKey || event.metaKey || event.shiftKey) return;
  const at = document.activeElement;
  if (at.matches("select, textarea, input:not([type=checkbox])")) return;
  if (event.key === "Escape" && current) {
    event.preventDefault();
    return go(linkOf(sheet));
  }
  const by = { ArrowRight: 1, ArrowLeft: -1 }[event.key];
  // A wide code frame keeps the arrow keys for itself while it has the focus.
  if (!by || (at.matches("pre") && at.scrollWidth > at.clientWidth + 1)) return;
  const to = (current ? indexOf(current) : -1) + by;
  if (to < -1 || to >= sheet.steps.length) return;
  event.preventDefault();
  go(linkOf(sheet, sheet.steps[to]));
});
for (const size of [medium, narrow]) size.addEventListener("change", () => { if (sheet) redraw("nothing"); });
let waiting = 0;
function refit() {
  finish();
  const at = current && scrollY - frameTop();
  measure();
  if (!current) return;
  fit();
  rest(linesOf(indexOf(current)));
  room(Math.max(0, at));
  if (Math.abs(at) <= 1) scrollTo(0, frameTop());
}
addEventListener("resize", () => { cancelAnimationFrame(waiting); waiting = requestAnimationFrame(refit); });
// Paper has no button to press: the words of the statement and the programs beside it stand open there.
let opened = [];
addEventListener("beforeprint", () => {
  finish();
  opened = [...page.querySelectorAll(".words details:not([open]), .witness:not([open])")];
  opened.forEach((d) => { d.open = true; });
});
addEventListener("afterprint", () => opened.forEach((d) => { d.open = false; }));
history.scrollRestoration = "manual";
addEventListener("popstate", (event) => {
  leave();
  show({ back: enter(event.state) });
});
addEventListener("pagehide", () => history.replaceState(leave(), "")); // to another page, and maybe back
measure();
const start = enter(history.state);
show({ first: true, back: start });
document.fonts.ready.then(() => {
  measure();
  if (current) {
    fit();
    const end = camera(linesOf(indexOf(current)));
    room(end);
    scrollTo(0, start.y ?? frameTop() + end);
  } else if (start.y) scrollTo(0, start.y);
});
