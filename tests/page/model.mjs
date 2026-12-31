// What the page computes without a document (steps/page/model.js), over its real data + over made one, and the rules that
// its files keep (docs/contracts/U17-page.md G1, S1–S3). Usage: node tests/page/model.mjs
import { existsSync, readFileSync, readdirSync } from "node:fs";
import { fileURLToPath } from "node:url";
import vm from "node:vm";

const PAGE = fileURLToPath(new URL("../../steps/page/", import.meta.url));
const read = (name) => readFileSync(PAGE + name, "utf8");
const { STEPS } = vm.runInNewContext(read("data.js") + "\n;window", { window: {} });
const { linkOf, resolve, tokenize, lineText, alignLines, newParts, programRows } =
  vm.runInNewContext(read("model.js") + "\n;({ linkOf, resolve, tokenize, lineText, alignLines, newParts, programRows })");
const check = (holds, says) => { if (!holds) throw new Error(says); };
const equal = (got, wanted, says) => check(JSON.stringify(got) === JSON.stringify(wanted), says + ": " + JSON.stringify(got) + ", not " + JSON.stringify(wanted));
const textOf = (rows) => rows.map((r) => lineText(r.tokens)).join("\n");

/** Checks the rows of a list of programs: each program comes out of its own ones, and each line tells the truth. */
function rowsHold(name, codes) {
  const rows = programRows(codes), ever = new Set();
  codes.forEach((code, i) => {
    const at = name + ", program " + (i + 1), { rows: now, allRows, counts } = rows(i), before = i ? rows(i - 1).rows : [];
    check(textOf(now) === code, at + ": its rows are not its text");
    check(textOf(allRows.filter((r) => r.mark !== "gone")) === code, at + ": the rows with the removed lines are not its text");
    const old = new Map(before.map((r, n) => [r.id, [n, lineText(r.tokens)]]));
    check(new Set(now.map((r) => r.id)).size === now.length, at + ": two lines with one identity");
    let last = -1;
    for (const r of now) {
      const text = lineText(r.tokens), [place, was] = old.get(r.id) || [];
      if (!i || r.mark === "kept") check(!i || was === text, at + ": a kept line is another one: " + text);
      else if (r.mark === "edit") check(was !== undefined && was !== text && r.parts.every(([a, b]) => a < b && b <= text.length), at + ": a changed line: " + text);
      else check(r.mark === "new" && !ever.has(r.id), at + ": a new line: " + text);
      if (place !== undefined) { check(place > last, at + ": two lines that changed places"); last = place; }
    }
    const left = before.filter((r) => r.tokens.length && !now.some((n) => n.id === r.id)).map((r) => lineText(r.tokens));
    equal(allRows.filter((r) => r.mark === "gone" && !String(r.id).startsWith("was")).map((r) => lineText(r.tokens)), left, at + ": the removed lines");
    // What it counts are lines of code: with them the lines of the step before give those of this one.
    const isCode = (r) => r.tokens.some((t) => t.k !== "comment"), many = (list, mark) => list.filter((r) => r.mark === mark && isCode(r)).length;
    equal(counts, { new: many(now, "new"), edit: many(now, "edit"), gone: many(allRows, "gone") - many(now, "edit") }, at + ": the counts");
    check(!i || before.filter(isCode).length + counts.new - counts.gone === now.filter(isCode).length, at + ": the counts do not add up");
    now.forEach((r) => ever.add(r.id));
  });
}

const step = (slug) => ({ slug });
const made = (version, current, more = {}) => ({ id: "a.b", version, current, title: "Made", older: ["0.9.0"], retired: [], steps: [step("contract"), step("fast")], ...more });

const CASES = {
  "rows.real"() {
    for (const s of STEPS.sheets) {
      rowsHold(s.id, s.steps.map((x) => x.program.code));
      const rows = programRows(s.steps.map((x) => x.program.code));
      s.steps.forEach((x, i) => i && equal(s.steps[i - 1].program.lines + rows(i).counts.new - rows(i).counts.gone, x.program.lines, s.id + "/" + x.slug + ": the lines of code"));
    }
  },
  "rows.made"() {
    rowsHold("made", ["def f := 1", "def f := 2\n\n-- a word\ndef g := f", "", "def g := f", "def g := f"]);
    const rows = programRows(["def f (n : Nat) := n + 1\n  tail one", "def f (n : Nat) := n + 2\n  new line here\n  tail one"])(1).rows;
    equal(rows.map((r) => r.mark), ["edit", "new", "kept"], "the marks");
    equal(rows[0].parts, [[23, 24]], "the changed part");
  },
  "rows.a-link-opens-late-steps-alone"() {
    const s = STEPS.sheets[0], codes = s.steps.map((x) => x.program.code), n = codes.length - 1;
    const one = programRows(codes), all = programRows(codes);
    codes.forEach((_, i) => all(i));
    equal(one(n), all(n), "the rows of the last step");
  },
  "lines.pairs"() {
    const from = (a, b) => alignLines(...[a, b].map((t) => tokenize(t)));
    equal(from("a b c\nx y z\nlast one", "a b c\nlast one"), [0, 2], "a line that leaves");
    equal(from("let a := first second third", "-- let a := first second third"), [-1], "a comment is no changed line");
    equal(from("p\nq", "q\np"), [1, -1], "lines never cross");
    equal(from("let sum := first second third", "let one := another word here"), [-1], "two lines with one word in common");
    equal(from("\n\na long line of words", "a long line of words\n\n"), [2, -1, -1], "empty lines pull a pair apart");
    equal(from("foo bar baz one\nfoo bar baz two\nlast here", "foo bar baz two\nanother end"), [1, -1], "a line that is alike before the equal one");
    equal(from("same line", "same line\nsame line"), [0, -1], "a line that comes twice");
    equal(newParts(...["let x := f (a b)", "let x := g (a b)"].map((t) => tokenize(t)[0])), [[9, 10]], "a changed word");
    equal(newParts(...["f a", "(f b)"].map((t) => tokenize(t)[0])), [[3, 5]], "a bracket alone beside a changed word");
    equal(newParts(...["f a", "(f a)"].map((t) => tokenize(t)[0])), [[0, 1], [4, 5]], "brackets alone");
  },
  "text.lean"() {
    const code = '/-- A doc\n  of two lines. -/\ndef x := "a -- b" ++ s!"{y}" -- end\n  𝟙 ≤ (b.end, \'\\n\')';
    check(textOf(tokenize(code).map((tokens) => ({ tokens }))) === code, "the tokens lose a character");
    equal(tokenize(code)[2].filter((t) => t.k === "literal").map((t) => t.s), ['"a -- b"', '"{y}"'], "texts");
    check(tokenize("a.end")[0].every((t) => t.k !== "keyword"), "a field is a keyword");
    equal(tokenize("0x20A0 <= u && u < 128")[0].filter((t) => t.k === "literal").map((t) => t.s), ["0x20A0", "128"], "numbers");
  },
  "links.every-place"() {
    for (const s of STEPS.sheets) {
      for (const x of [undefined, ...s.steps]) {
        const found = resolve(linkOf(s, x), STEPS.sheets);
        check(found.sheet === s && found.step === x, linkOf(s, x) + " opens something else");
        if (s.version === s.current) check(resolve("#" + s.id + (x ? "/" + x.slug : ""), STEPS.sheets).sheet === s, "the short form of " + linkOf(s, x));
      }
    }
    for (const list of ["", "#"]) check(resolve(list, STEPS.sheets).list, "the list");
  },
  "links.unknown"() {
    const s = STEPS.sheets[0];
    for (const [hash, word] of [["#a.b", "a.b"], ["#" + s.id + "@9.9.9", "9.9.9"], ["#" + s.id + "/none", "none"], [linkOf(s) + "/none", "none"], [linkOf(s, s.steps[0]) + "/more", "more"], ["#%", "%"], ["#__proto__", "__proto__"]]) {
      const found = resolve(hash, STEPS.sheets);
      check(found.says?.includes(word) && !found.sheet && !found.list, hash + " is not told as unknown: " + JSON.stringify(found).slice(0, 80));
      check(found.near.length && found.near.every(({ href }) => { const to = resolve(href, STEPS.sheets); return to.list || to.sheet; }), hash + ": a way on that leads nowhere");
    }
    check(resolve("#" + s.id + "@" + s.older[0], STEPS.sheets).says.includes("before this operation had a statement"), "a version from before the statements");
  },
  "links.versions"() {
    const two = [made("1.2.0", "1.10.0"), made("1.10.0", "1.10.0")];
    equal(["#a.b", "#a.b/fast", "#a.b@1.2.0/fast"].map((h) => resolve(h, two).sheet.version), ["1.10.0", "1.10.0", "1.2.0"], "the current version");
    const back = [made("1.2.0", "1.2.0"), made("1.10.0", "1.2.0", { notice: { reason: "", replacement: null } })];
    equal(["#a.b", "#a.b@1.10.0"].map((h) => resolve(h, back).sheet.version), ["1.2.0", "1.10.0"], "a retracted version");
    check(resolve("#a.b", [made("1.2.0", null)]).sheet, "an operation without a current version");
    const gone = [made("1.2.0", "1.2.0", { retired: [{ slug: "old", reason: "A better one took its place.", commit: "abc123" }] })];
    const told = resolve("#a.b/old", gone).says;
    check(told.includes("A better one took its place.") && told.includes("abc123"), "a step that left: " + told);
    check(resolve("#a.b/contract", [made("1.0.0", "1.0.0", { steps: [step("contract")] })]).step.slug === "contract", "a single step");
  },
  "files.policy"() {
    const html = read("index.html");
    for (const [what, bad] of [["a style element", /<style/i], ["a style attribute", /\sstyle\s*=/i], ["an event attribute", /\son\w+\s*=/i], ["a script without a file", /<script(?![^>]*\ssrc=)/i], ["a script with text", /<script[^>]*>[^<]/i], ["a module", /type="module"/i]]) check(!bad.test(html), "index.html holds " + what);
    const places = [...html.matchAll(/\s(?:src|href)="([^"#][^"]*)"/g)].map((m) => m[1]);
    const css = read("sheet.css"), code = ["model.js", "stage.js", "sheet.js"].map(read).join("\n");
    places.push(...[...css.matchAll(/url\(([^)]*)\)/g)].map((m) => m[1]));
    check(places.length >= 9, "too few files: " + places);
    for (const place of places) check(!/^(?:[a-z]+:|\/)/i.test(place) && existsSync(PAGE + place), "no file beside the page: " + place);
    check(!/@import|expression\(/.test(css), "sheet.css loads something");
    for (const bad of [/innerHTML|outerHTML|insertAdjacentHTML|document\.write|createContextualFragment/, /\beval\(|new Function|setTimeout\(["'`]/, /cssText|["']style["']\s*[:,]|\bstyle:/, /\bfetch\(|XMLHttpRequest|WebSocket|sendBeacon|\bimport\s*\(|^\s*import\s/m, /["'`]data:/]) check(!bad.test(code), "a script holds " + (code.match(bad) || [])[0]);
  },
  "files.fonts"() {
    const files = readdirSync(PAGE + "fonts");
    for (const name of ["Archivo-OFL.txt", "JuliaMono-LICENSE.txt"]) check(files.includes(name) && read("fonts/" + name).includes("SIL OPEN FONT LICENSE"), "no licence " + name);
    // Each letter of a program has its place in the font of the code: another font would move the letters after it.
    const range = read("sheet.css").match(/sheet-mono-regular[^}]*unicode-range: ([^;]+);/)[1].split(",").map((r) => r.trim().slice(2).split("-").map((x) => parseInt(x, 16)));
    const strange = new Set(STEPS.sheets.flatMap((s) => s.steps.flatMap((x) => [...x.program.text, ...(x.proof?.text || "")])).filter((c) => c !== "\n" && !range.some(([a, b = a]) => c.codePointAt(0) >= a && c.codePointAt(0) <= b)));
    check(!strange.size, "the font of the code lacks " + [...strange].join(" ") + ": widen unicode-range in sheet.css, then bash tools/page-fonts.sh");
  },
};

let failed = 0;
for (const [name, body] of Object.entries(CASES)) {
  try {
    body();
  } catch (bad) {
    failed++;
    console.log("FAIL page." + name + ": " + bad.message);
  }
}
console.log("page.model: " + Object.keys(CASES).length + " cases, " + failed + " failed");
process.exit(failed ? 1 : 0);
