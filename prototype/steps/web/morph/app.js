// The viewer: one sheet of code, one slider. The slider's height above the lowest line is the measured speed.
"use strict";

const $ = (id) => document.getElementById(id);
const operations = window.STEPS.operations.map((o) => ({ ...o, steps: readSteps(o), parts: readStatement(o.statement) }));
const still = matchMedia("(prefers-reduced-motion: reduce)");
const narrow = matchMedia("(max-width: 699px)");
const MOVE = 380; // ms, the longest a transformation takes

const sizes = [...new Set(operations.flatMap((o) => o.steps.flatMap((s) => Object.keys(s.speed))))]
  .sort((a, b) => a - b);
const longest = Math.max(...operations.map((o) => o.steps.length));
const fastest = Math.max(...operations.flatMap((o) => o.steps.flatMap((s) => Object.values(s.speed).map((v) => v.megabytesPerSecond))));

const state = {
  operation: null, stop: 0, at: 0, all: false, gone: false,
  size: sizes.includes("1000000") ? "1000000" : sizes.at(-1),
};

// ---------------------------------------------------------------- words

const icon = {
  proven: '<svg class="icon" viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="11"/><path d="M6.8 12.6l3.5 3.6 7-8"/></svg>',
  open: '<svg class="icon open" viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="10"/></svg>',
  sheet: '<svg class="sheet-icon" viewBox="0 0 16 16" aria-hidden="true"><path d="M2 4h12M2 8h12M2 12h7"/></svg>',
};
const plural = (n, one, many = one + "s") => n.toLocaleString("en-US") + " " + (n === 1 ? one : many);
const sizeName = (size) => (size >= 1e6 ? plural(size / 1e6, "million bytes", "million bytes") : plural(+size, "byte"));
const sizeShort = (size) => (size >= 1e6 ? size / 1e6 + " MB" : size / 1e3 + " kB");
const speedName = (v) => (v < 10 ? v.toFixed(1) : Math.round(v).toLocaleString("en-US"));
const times = (v) => (v < 19.95 ? v.toFixed(1) : Math.round(v).toLocaleString("en-US"));
const speedOf = (step, size = state.size) => step?.speed[size]?.megabytesPerSecond;
const measured = (o) => o.steps.some((s) => Object.keys(s.speed).length);
const provenHTML = (status) => (status === "proven" ? icon.proven + "Proven" : icon.open + "Not proven yet");
const scaleText = "Logarithmic scale: each line is 10 times the line below.";
const address = (o, stop) => "#" + o.id + "/" + stop;

// ---------------------------------------------------------------- the sheet

const views = new Map();

/** What the sheet shows at a stop: {html} for the statement, {rows} for a program. */
function view(stop) {
  const o = state.operation;
  if (stop) return { rows: state.gone ? o.steps[stop - 1].rowsWithGone : o.steps[stop - 1].rows };
  if (!views.has(o)) {
    const part = (p) => (p.plain
      ? '<div class="pair"><p>' + escapeHTML(p.plain) + '</p><pre>' + codeHTML(p.lean, true) + "</pre></div>"
      : "<pre>" + codeHTML(p.lean, true) + "</pre>");
    views.set(o, { html: '<div class="statement"><p class="short">' + escapeHTML(o.statement.short) + "</p>"
      + o.parts.map((b) => (b.says ? '<p class="says">' + escapeHTML(b.says) + "</p>" : "") + b.parts.map(part).join("")).join("")
      + "</div>" });
  }
  return views.get(o);
}

const metrics = { line: 20, char: 8, gutter: 34 };
function measure() {
  const probe = document.createElement("pre");
  probe.className = "program";
  probe.innerHTML = '<code><span class="line"><span class="ink">' + "0".repeat(100) + "</span></span></code>";
  $("rest").append(probe);
  metrics.char = probe.querySelector(".ink").getBoundingClientRect().width / 100;
  metrics.gutter = parseFloat(getComputedStyle(probe.querySelector(".line")).paddingLeft);
  metrics.line = probe.querySelector(".line").getBoundingClientRect().height;
  probe.remove();
  $("sheet").style.setProperty("--char", metrics.char + "px");
  $("sheet").style.setProperty("--seen", $("scroller").clientWidth + "px");
}

/** Where the sheet scrolls to, so that the first changed line is in view. */
function camera(stop) {
  if (!stop) return 0;
  const rows = view(stop).rows;
  const style = getComputedStyle($("scroller"));
  const room = $("scroller").clientHeight - parseFloat(style.paddingTop) - parseFloat(style.paddingBottom);
  const most = rows.length * metrics.line - room;
  const first = rows.findIndex((r) => r.mark !== "kept" && r.tokens.length);
  if (first * metrics.line < room / 2) return 0;
  return clamp((first - 2) * metrics.line, 0, Math.max(0, most));
}

function heightOf(v) { return v.rows ? v.rows.length * metrics.line : 0; }

function rest(stop) {
  const v = view(stop);
  $("rest").innerHTML = v.html ?? programHTML(v.rows);
  $("rest").hidden = false;
  $("stage").hidden = true;
  $("stage").replaceChildren();
  $("main").dataset.shows = stop ? "program" : "statement";
  $("scroller").scrollTop = camera(stop);
  moreBelow();
}

let shown = null; // the transformation on the stage
function stage(from, to, p) {
  const key = [state.operation.id, state.gone, from, to].join();
  if (shown?.key !== key || $("stage").hidden) {
    const a = view(from), b = view(to);
    shown = { key, ...makeTransformation(a, b), ya: camera(from), yb: camera(to), ha: heightOf(a), hb: heightOf(b) };
    $("stage").replaceChildren(shown.root);
    $("stage").hidden = false;
    $("rest").hidden = true;
    $("below").hidden = true;
    const longestLine = Math.max(0, ...[a, b].flatMap((v) => (v.rows || []).map((r) => lineEnd(r.tokens))));
    shown.root.style.minWidth = metrics.gutter + longestLine * metrics.char + 16 + "px";
    shown.root.style.height = Math.max(shown.ha, shown.hb, shown.share(metrics.gutter)) + "px";
  }
  shown.set(p, metrics);
  $("scroller").scrollTop = mix(shown.ya, shown.yb, smooth(clamp((p - 0.1) / 0.8, 0, 1)));
}

function moreBelow() {
  const s = $("scroller");
  const lines = Math.floor((s.scrollHeight - s.clientHeight - s.scrollTop) / metrics.line);
  const show = state.stop > 0 && $("stage").hidden && lines >= 2;
  $("below").hidden = !show;
  if (show) $("below").textContent = plural(lines, "more line") + " below";
}
$("scroller").addEventListener("scroll", moreBelow, { passive: true });
$("below").addEventListener("click", () => $("scroller").scrollBy({ top: $("scroller").clientHeight * 0.8, behavior: still.matches ? "auto" : "smooth" }));

// ---------------------------------------------------------------- the text beside the sheet

function compareSpeed(o, stop) {
  const step = o.steps[stop - 1], before = o.steps[stop - 2];
  const v = speedOf(step), w = speedOf(before);
  const input = "with " + sizeName(state.size);
  if (!measured(o)) return ["Speed not measured", "No speed is known for this program yet."];
  if (!v) return ["Not measured", "This program was not measured " + input + ". Choose a smaller input."];
  let text = "";
  if (w) {
    const r = v / w;
    text = r > 1.05 ? times(r) + " times as fast as step " + (stop - 1) + ", "
      : r < 0.95 ? "Slower than step " + (stop - 1) + ", which has " + speedName(w) + " MB/s, "
      : "About as fast as step " + (stop - 1) + ", ";
  }
  text += input + ".";
  text = text[0].toUpperCase() + text.slice(1);
  if (w && v > w) {
    const other = sizes.find((s) => speedOf(step, s) < speedOf(before, s) * 0.95);
    if (other) text += " Change the input size below: this is not always true.";
  }
  return [speedName(v) + " MB/s", text];
}

function exampleHTML(o) {
  const e = o.example;
  const plain = '<p class="example-text">' + escapeHTML(e.input) + ' <span aria-hidden="true">→</span><span class="sr"> gives </span> ' + escapeHTML(e.result) + "</p>";
  const caption = (text) => "<figcaption>" + escapeHTML(text) + "</figcaption>";
  if (e.bytes) {
    const symbols = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    const bits = e.bytes.map((b) => b.toString(2).padStart(8, "0")).join("");
    const groups = bits.match(/.{6}/g) || [];
    const text = groups.map((g) => symbols[parseInt(g, 2)]).join("");
    const letters = String.fromCharCode(...e.bytes);
    if (bits.length !== 24 || ![e.input, e.result].includes(text)) return "<figure>" + plain + caption("An example") + "</figure>";
    const byteRow = e.bytes.map((b, i) => '<span class="cell wide"><b>' + escapeHTML(letters[i]) + "</b> " + b + "</span>").join("");
    const groupRow = groups.map((g, i) => '<span class="cell"><b>' + escapeHTML(text[i]) + "</b> " + parseInt(g, 2) + "</span>").join("");
    const bitRow = [...bits].map((b, i) => '<span class="bit' + (Math.floor(i / 6) % 2 ? " odd" : "") + '">' + b + "</span>").join("");
    const encodes = e.result === text;
    return '<figure class="bits" role="img" aria-label="' + escapeHTML(e.input + " gives " + e.result) + '">'
      + '<div class="row">' + (encodes ? byteRow : groupRow) + '</div><div class="row">' + bitRow + '</div><div class="row">' + (encodes ? groupRow : byteRow) + "</div>"
      + caption("An illustration: " + e.input + " gives " + e.result + ". The numbers are the values of the " + (encodes ? "bytes and of the groups of six bits." : "groups of six bits and of the bytes.")) + "</figure>";
  }
  const pair = e.input.split(" and ");
  if (pair.length === 2) {
    const [a, b] = pair.map((v) => v.split(/[.-]/));
    const first = a.findIndex((x, i) => x !== b[i]);
    const row = (parts) => '<div class="parts">' + parts.map((x, i) => '<span class="part' + (i === first ? " differs" : "") + '">' + escapeHTML(x) + "</span>").join("") + "</div>";
    const words = { lt: "lower", gt: "higher", eq: "equal" };
    return '<figure>' + row(a) + row(b)
      + caption("An illustration: " + pair[0] + " is " + (words[e.result] || e.result) + (e.result === "eq" ? " to " : " than ") + pair[1] + ". The first difference has a frame.") + "</figure>";
  }
  return "<figure>" + plain + caption("An example") + "</figure>";
}

const checkedHTML = (label, names, note = "") => '<details><summary>' + label + "</summary>"
  + '<pre class="small">' + codeHTML(names.statement) + "</pre><p>Theorem: <code>" + escapeHTML(names.theorem).replace(/\./g, ".<wbr>") + "</code>. " + note + "</p></details>";

const helpersHTML = (helpers, label) => (helpers.length
  ? '<div class="names"><h2>' + label + "</h2>" + helpers.map((h) => "<details><summary><code>" + escapeHTML(h.name) + '</code></summary><pre class="small">' + codeHTML(h.lean) + "</pre></details>").join("") + "</div>"
  : "");

function words(stop) {
  const o = state.operation;
  if (!stop) {
    const s = o.statement;
    $("head").innerHTML = '<p class="where">The statement</p><h1>' + escapeHTML(o.title) + "</h1><p>From " + escapeHTML(o.standard) + ". Every program for <code>" + escapeHTML(o.id) + "</code> must meet this statement.</p>";
    $("more").innerHTML = exampleHTML(o)
      + '<div class="fact"><p><strong>' + provenHTML(s.only.status) + ".</strong> " + escapeHTML(s.only.plain) + "</p>" + checkedHTML("What the machine checked", s.only) + "</div>"
      + (s.library ? '<div class="fact"><p><strong>' + provenHTML(s.library.status) + ".</strong> " + escapeHTML(s.library.plain) + "</p>"
        + checkedHTML("What the machine checked", s.library, "Published as <code>" + escapeHTML(s.library.id) + "</code>.") + "</div>" : "")
      + helpersHTML(s.helpers, "Names in the statement");
    return;
  }
  const step = o.steps[stop - 1], before = o.steps[stop - 2];
  const more = before && step.lines - before.lines;
  const [speed, speedText] = compareSpeed(o, stop);
  const used = new Set(step.rows.flatMap((r) => r.tokens.filter((t) => t.k === "name").map((t) => t.s)));
  const helpers = o.statement.helpers.filter((h) => used.has(h.name) && !step.definitions.includes(h.name));
  $("head").innerHTML = '<p class="where">Step ' + stop + " of " + o.steps.length + "</p><h1>" + escapeHTML(step.title) + '</h1><p class="idea">' + escapeHTML(step.idea) + "</p>";
  $("more").innerHTML = "<p>" + escapeHTML(step.why) + '</p><p><strong>To learn for this step:</strong> ' + escapeHTML(step.learn) + ".</p>"
    + (o.note ? '<p class="note">' + escapeHTML(o.note) + "</p>" : "")
    + '<div class="fact"><h2>' + plural(step.lines, "line") + " of code</h2><p>"
    + (before ? (more > 0 ? more + " more than step " + (stop - 1) : more < 0 ? -more + " fewer than step " + (stop - 1) : "As many as step " + (stop - 1)) + ". " : "")
    + "It works on " + escapeHTML(step.data) + '.</p></div><div class="fact"><h2>' + speed + "</h2><p>" + escapeHTML(speedText) + "</p></div>"
    + '<div class="fact"><h2 class="with-icon">' + provenHTML(step.proof.status) + "</h2><p>"
    + (step.proof.status === "proven" ? "A machine checked the proof that this program is correct." : "No machine has checked a proof for this program.") + "</p>"
    + checkedHTML("What the machine checked", step.proof, "Its proof has " + plural(step.proof.lines, "line") + ".") + "</div>"
    + helpersHTML(helpers, "Names from the statement");
}

function marks(stop) {
  const step = state.operation.steps[stop - 1];
  const c = step?.counts;
  const has = c && c.new + c.edit + c.gone > 0;
  $("marks").innerHTML = !has ? "" : [
    c.new && '<span class="key new">' + c.new + ' new<span class="word"> ' + (c.new === 1 ? "line" : "lines") + "</span></span>",
    c.edit && '<span class="key edit">' + c.edit + " changed</span>",
    c.gone && '<span class="key gone">' + c.gone + " removed</span>",
  ].filter(Boolean).join("");
  $("gone-toggle").hidden = !has;
}

// ---------------------------------------------------------------- the slider

let shape = null; // where each stop is now
function trackShape() {
  const o = state.operation;
  const W = $("track").clientWidth, H = $("track").clientHeight;
  const small = narrow.matches;
  const left = small ? 24 : 44, right = small ? 26 : 150;
  const gap = (W - left - right) / longest;
  const top = small ? 32 : 46, floor = H - (small ? 30 : 46);
  const roomy = left + 4 * gap > 470; // the note on the scale fits on the highest line, before step 4
  const yOf = (v) => floor - (Math.log10(v) / Math.log10(fastest)) * (floor - top);
  const lane = H - (small ? 14 : 30);
  const points = [{ x: left, y: lane }];
  o.steps.forEach((s, i) => {
    const v = speedOf(s);
    points.push({ x: left + (i + 1) * gap, y: v ? yOf(v) : lane, v });
  });
  return { W, H, gap, points, yOf, small, roomy };
}

function buildStops() {
  const o = state.operation;
  $("stops").innerHTML = ["", ...o.steps].map((s, i) =>
    '<div class="stop"><span class="speed"><b></b></span><span class="dot">' + (i || icon.sheet)
    + '</span><a class="title" href="' + address(o, i) + '">' + "<span>" + (i ? '<span class="sr">Step ' + i + ": </span>" + escapeHTML(s.title) : "Statement") + "</span></a></div>").join("");
}

function drawTrack(points = shape.points) {
  const { W, H, yOf } = shape;
  const o = state.operation;
  let grid = "";
  if (measured(o)) {
    for (let v = 1; v <= fastest; v *= 10) {
      const y = yOf(v);
      grid += '<path class="grid" d="M0 ' + y + "H" + W + '"/><text x="0" y="' + (y - 4) + '">' + v.toLocaleString("en-US") + (v * 10 > fastest ? " MB/s" + (shape.roomy ? ". " + scaleText : "") : "") + "</text>";
    }
  }
  let known = "", unknown = "";
  for (let i = 1; i < points.length; i++) {
    const a = points[i - 1], b = points[i];
    const part = "M" + a.x + " " + a.y + "L" + b.x + " " + b.y;
    if (shape.points[i - 1].v && shape.points[i].v) known += part;
    else unknown += part;
  }
  $("chart").setAttribute("viewBox", "0 0 " + W + " " + H);
  $("chart").innerHTML = grid + '<path class="unknown" d="' + unknown + '"/><path class="known" d="' + known + '"/>';
  [...$("stops").children].forEach((node, i) => {
    node.style.transform = "translate(" + points[i].x + "px," + points[i].y + "px)";
  });
  shape.now = points;
  placeThumb();
}

function placeThumb() {
  const points = shape.now;
  const i = clamp(Math.floor(state.at), 0, points.length - 2);
  const p = state.at - i;
  const thumb = $("thumb");
  thumb.style.transform = "translate(" + mix(points[i].x, points[i + 1].x, p) + "px," + mix(points[i].y, points[i + 1].y, p) + "px)";
  const near = Math.round(state.at);
  if (thumb.dataset.near !== String(near)) {
    thumb.dataset.near = near;
    thumb.innerHTML = '<span aria-hidden="true">' + (near || icon.sheet) + "</span>";
  }
}

let bend = 0;
/** Draws the slider for the present operation and input size. animate = bend from the old shape. */
function setTrack(animate) {
  cancelAnimationFrame(bend);
  const old = shape;
  shape = trackShape();
  const o = state.operation;
  $("stops").style.setProperty("--gap", shape.gap + "px");
  document.body.classList.toggle("tight", !shape.roomy);
  [...$("stops").children].forEach((node, i) => {
    const v = shape.points[i].v, w = shape.points[i - 1]?.v;
    node.classList.toggle("unmeasured", i > 0 && !v);
    const slower = v && w && v < w * 0.95 && !shape.small;
    node.firstChild.firstChild.textContent = i === 0 ? "" : v ? speedName(v) + (slower ? ", slower" : "") : measured(o) && !shape.small ? "not measured" : "";
  });
  if (!measured(o)) $("scale").style.left = shape.points.at(-1).x + shape.gap + "px";
  const same = animate && !still.matches && old?.now && old.now.length === shape.points.length;
  if (!same) return drawTrack();
  // The slider can change its height between views: start from the old place on the page.
  const lift = old.H - shape.H;
  const from = old.now.map((q) => ({ x: q.x, y: q.y - lift }));
  const start = performance.now();
  const frame = (now) => {
    const p = clamp((now - start) / 340, 0, 1), q = smooth(p);
    drawTrack(shape.points.map((b, i) => ({ x: mix(from[i].x, b.x, q), y: mix(from[i].y, b.y, q) })));
    if (p < 1) bend = requestAnimationFrame(frame);
  };
  frame(start);
}

function controls(stop) {
  const o = state.operation, step = o.steps[stop - 1];
  $("previous").disabled = stop === 0;
  $("next").disabled = stop === o.steps.length;
  $("next").innerHTML = stop === 0 ? "First program" : 'Next<span class="word"> step</span>';
  $("previous").innerHTML = stop === 1 ? "Statement" : 'Previous<span class="word"> step</span>';
  $("hint").hidden = stop !== 0 || state.all;
  [...$("stops").children].forEach((node, i) => {
    node.classList.toggle("here", i === stop);
    const link = node.querySelector("a");
    if (i === stop) link.setAttribute("aria-current", "step"); else link.removeAttribute("aria-current");
  });
  const thumb = $("thumb"), v = speedOf(step);
  thumb.setAttribute("aria-valuemin", 0);
  thumb.setAttribute("aria-valuemax", o.steps.length);
  thumb.setAttribute("aria-valuenow", stop);
  thumb.setAttribute("aria-valuetext", stop ? "Step " + stop + ": " + step.title + (v ? ", " + speedName(v) + " megabytes per second" : "") : "The statement");
  $("compare").textContent = state.all ? (stop ? "Open step " + stop : "Open the statement") : "Compare all steps";
  $("compare").href = state.all ? address(o, stop) : "#" + o.id + "/all";
  document.title = (state.all ? "All steps" : stop ? "Step " + stop + ": " + step.title : "The statement") + " | " + o.id + " | fvdep";
  [...$("growth").querySelectorAll("[data-stop]")].forEach((n) => n.classList.toggle("here", +n.dataset.stop === stop));
}

// ---------------------------------------------------------------- all steps at once

let asTable = false;
function growth() {
  const o = state.operation;
  const first = o.steps.find((s) => speedOf(s)), last = o.steps.findLast((s) => speedOf(s));
  const a = o.steps[0], z = o.steps.at(-1);
  let title = o.note || "";
  if (z !== a) {
    title = "From " + a.lines + " to " + z.lines + " lines of code.";
    if (first !== last) {
      const before = o.steps[last.number - 2];
      title += " Step\u00a0" + last.number + " is " + times(speedOf(last) / speedOf(first)) + " times as fast as step\u00a0" + first.number
        + (speedOf(last) < speedOf(before) * 0.95 ? ", but slower than step\u00a0" + before.number : "") + ".";
    }
  }
  const input = measured(o) ? "Speed with " + sizeName(state.size) + ", on " + window.STEPS.measured.processor + ", " + window.STEPS.measured.date + "." : "";
  $("growth").innerHTML = '<div class="growth-head"><div><h1>' + escapeHTML(title) + "</h1><p>"
    + (asTable ? "" : "Each column is a whole program. Each bar is one line of code, without comments and empty lines. " + (o.steps.length > 1 ? "Red bars are new or changed in that step. " : ""))
    + "</p>" + (input ? "<p>" + escapeHTML(input) + "</p>" : "") + '</div><button type="button" class="button" id="as-table">' + (asTable ? "Show the programs" : "Show the numbers") + "</button></div>"
    + (asTable ? tableHTML(o) : '<div class="columns"></div>');
  $("as-table").addEventListener("click", () => { asTable = !asTable; growth(); controls(state.stop); $("as-table").focus(); });
  if (!asTable) columns(o);
}

function tableHTML(o) {
  const head = ["Step", "Lines of code", "Lines of proof", ...(measured(o) ? [...sizes.map((s) => "MB/s with " + sizeName(s)), "Memory with " + sizeName(state.size)] : [])];
  const cell = (v) => "<td>" + (v ?? '<span class="none">not measured</span>') + "</td>";
  return '<div class="table"><table><thead><tr>' + head.map((h) => '<th scope="col">' + h + "</th>").join("") + "</tr></thead><tbody>"
    + o.steps.map((s) => '<tr data-stop="' + s.number + '"><th scope="row"><a href="' + address(o, s.number) + '">' + s.number + ". " + escapeHTML(s.title) + "</a></th>" + cell(s.lines) + cell(s.proof.lines)
      + (measured(o) ? sizes.map((z) => cell(speedOf(s, z) && speedName(speedOf(s, z)))).join("") + cell(s.speed[state.size] && Math.round(s.speed[state.size].memoryMiB) + " MiB") : "") + "</tr>").join("")
    + "</tbody></table></div>";
}

function columns(o) {
  const box = $("growth").querySelector(".columns");
  const programs = [
    { rows: o.parts.flatMap((b) => b.parts).flatMap((p) => tokenize(p.lean)).map((tokens) => ({ tokens, mark: "kept" })) },
    ...o.steps,
  ].map((p) => p.rows.filter((r) => isCode(r.tokens)));
  const most = Math.max(...operations.flatMap((x) => x.steps.map((s) => s.lines)), programs[0].length);
  const room = box.clientHeight - 34;
  const pitch = Math.min(10, room / most);
  const width = Math.min(shape.gap - (shape.small ? 8 : 26), 150);
  const char = width / 100;
  box.innerHTML = programs.map((rows, i) => {
    const h = rows.length * pitch;
    let kept = "", fresh = "";
    rows.forEach((r, y) => {
      let part = "", from = null, to = 0;
      const flush = () => { if (from !== null) part += "M" + (from * char).toFixed(1) + " " + ((y + 0.5) * pitch).toFixed(1) + "H" + (to * char).toFixed(1); };
      for (const t of r.tokens) {
        if (from !== null && t.a === to) to += t.s.length;
        else { flush(); from = t.a; to = t.a + t.s.length; }
      }
      flush();
      if (r.mark === "new" || r.mark === "edit") fresh += part; else kept += part;
    });
    const label = i ? plural(rows.length, "line") : "Statement";
    return '<a class="column' + (i ? "" : " says-it") + '" data-stop="' + i + '" href="' + address(o, i) + '" style="left:' + (shape.points[i].x - 14) + "px;width:" + width + 'px">'
      + '<span class="count"><span class="sr">' + (i ? "Step " + i + ": " : "") + "</span>" + (shape.small ? (i ? rows.length : "") : label) + "</span>"
      + '<svg width="' + width + '" height="' + h + '" viewBox="0 0 ' + width + " " + h + '" aria-hidden="true" style="stroke-width:' + (pitch * 0.55).toFixed(1) + '"><path d="' + kept + '"/><path class="fresh" d="' + fresh + '"/></svg></a>';
  }).join("");
}

/** The sheet shrinks into its column, or the column grows into the sheet. */
function zoom(opening, before) {
  if (still.matches || asTable) return;
  const picture = $("growth").querySelector('[data-stop="' + state.stop + '"] svg')?.getBoundingClientRect();
  const slot = opening ? picture : before;
  if (!slot) return;
  const target = opening ? before : $("scroller").getBoundingClientRect();
  if (!target?.width) return;
  if (opening) {
    const node = $("growth").querySelector('[data-stop="' + state.stop + '"] svg');
    const k = target.width / slot.width;
    node.animate([
      { transformOrigin: "0 0", transform: "translate(" + (target.left - slot.left) + "px," + (target.top - slot.top) + "px) scale(" + k + ")" },
      { transformOrigin: "0 0", transform: "none" }], { duration: 360, easing: "cubic-bezier(.3,0,.1,1)" });
    $("growth").querySelectorAll('.column:not([data-stop="' + state.stop + '"])').forEach((n) => n.animate([{ opacity: 0 }, { opacity: 0, offset: 0.4 }, { opacity: 1 }], 360));
  } else {
    const k = slot.width / target.width;
    $("rest").animate([
      { transformOrigin: "0 0", transform: "translate(" + (slot.left - target.left) + "px," + (slot.top - target.top) + "px) scale(" + k + ")", opacity: 0.2 },
      { transformOrigin: "0 0", transform: "none", opacity: 1 }], { duration: 360, easing: "cubic-bezier(.3,0,.1,1)" });
  }
}

// ---------------------------------------------------------------- moves

let trip = null;
function finish() {
  if (!trip) return;
  cancelAnimationFrame(trip.frame);
  const { to } = trip;
  trip = null;
  state.at = to;
  placeThumb();
  if (!state.all) rest(to);
}

/** Text, marks and controls answer at once. The sheet and the marker follow. */
function announce(stop) {
  state.stop = stop;
  words(stop);
  marks(stop);
  controls(stop);
}

function travel(to, from = state.at) {
  finish();
  const lo = Math.floor(from), between = from !== lo;
  announce(to);
  if (still.matches || state.all || from === to) {
    state.at = to;
    placeThumb();
    if (!state.all) rest(to);
    return;
  }
  const pair = between ? [lo, lo + 1] : [from, to];
  const p0 = between ? grip(from - lo) : 0, p1 = between ? clamp(to - lo, 0, 1) : 1;
  const duration = between ? 120 + 200 * Math.abs(to - from) : MOVE;
  const start = performance.now();
  trip = { to };
  const frame = (now) => {
    const u = clamp((now - start) / duration, 0, 1);
    state.at = mix(from, to, smooth(u));
    placeThumb();
    stage(pair[0], pair[1], mix(p0, p1, u));
    if (u < 1) trip.frame = requestAnimationFrame(frame);
    else finish();
  };
  frame(start);
}

/** Near a stop the program holds still, so that it can be read during a slow drag. */
const grip = (p) => clamp((p - 0.1) / 0.8, 0, 1);

function scrub(at) {
  const near = Math.round(at);
  state.at = still.matches ? near : at;
  if (near !== state.stop) {
    announce(near);
    if (still.matches && !state.all) rest(near);
  }
  placeThumb();
  if (still.matches || state.all) return;
  const lo = clamp(Math.floor(at), 0, state.operation.steps.length - 1);
  stage(lo, lo + 1, grip(at - lo));
}

function go(stop) {
  const o = state.operation;
  stop = clamp(stop, 0, o.steps.length);
  const wasAll = state.all;
  if (location.hash !== address(o, stop)) history.pushState(null, "", address(o, stop));
  if (wasAll) route(); else travel(stop);
}

function route() {
  const [id, place] = decodeURIComponent(location.hash.slice(1)).split("/");
  const o = operations.find((x) => x.id === id) || operations[0];
  const all = place === "all";
  const stop = all ? (o === state.operation ? state.stop : o.steps.length) : clamp(Math.round(+place) || 0, 0, o.steps.length);
  if (o === state.operation && all === state.all && (all || stop === state.stop) && !drag) return;
  const from = state.at;
  finish();
  const changed = o !== state.operation, wasAll = state.all;
  const before = !changed && (all
    ? $("scroller").getBoundingClientRect()
    : $("growth").querySelector('[data-stop="' + stop + '"] svg')?.getBoundingClientRect());
  state.operation = o;
  state.all = all;
  document.body.classList.toggle("all", all);
  $("growth").hidden = !all;
  if (changed) {
    const known = measured(o);
    buildStops();
    $("sizes").hidden = !known;
    $("scale").textContent = known ? scaleText : "No speed has been measured for this operation yet.";
    document.body.classList.toggle("no-speed", !known);
    document.querySelectorAll("#operations a").forEach((a) => {
      if (a.dataset.id === o.id) a.setAttribute("aria-current", "page"); else a.removeAttribute("aria-current");
    });
    $("operation-select").value = o.id;
    state.stop = state.at = stop;
  }
  if (changed || all !== wasAll) {
    state.stop = state.at = stop;
    setTrack(!changed);
    if (all) growth(); else { words(stop); marks(stop); measure(); rest(stop); }
    controls(stop);
    placeThumb();
    if (!changed) zoom(all, before);
    return;
  }
  travel(stop, from);
}

// ---------------------------------------------------------------- input

let drag = null;
const track = $("track");
const stopAt = (x) => clamp((x - track.getBoundingClientRect().left - shape.points[0].x) / shape.gap, 0, state.operation.steps.length);
track.addEventListener("pointerdown", (e) => {
  if (e.button || e.target.closest("a")) return;
  finish();
  const onThumb = e.target.closest("#thumb");
  const thumbX = track.getBoundingClientRect().left + mix(shape.points[0].x, shape.points.at(-1).x, state.at / (shape.points.length - 1));
  drag = { id: e.pointerId, x: e.clientX, off: onThumb ? e.clientX - thumbX : 0, moved: false };
  track.setPointerCapture(e.pointerId);
  $("thumb").focus({ preventScroll: true });
  e.preventDefault();
});
track.addEventListener("pointermove", (e) => {
  if (!drag || e.pointerId !== drag.id) return;
  if (!drag.moved && Math.abs(e.clientX - drag.x) < 4) return;
  drag.moved = true;
  document.body.classList.add("dragging");
  scrub(stopAt(e.clientX - drag.off));
});
const drop = (e) => {
  if (!drag || e.pointerId !== drag.id) return;
  const { moved, off } = drag;
  drag = null;
  document.body.classList.remove("dragging");
  const to = Math.round(moved ? state.at : stopAt(e.clientX - off));
  if (e.type === "pointercancel" && !moved) return;
  go(to);
};
track.addEventListener("pointerup", drop);
track.addEventListener("pointercancel", drop);

const target = () => (trip ? trip.to : state.stop);
addEventListener("keydown", (e) => {
  if (e.altKey || e.ctrlKey || e.metaKey || e.shiftKey) return;
  const at = document.activeElement, onThumb = at === $("thumb");
  if (at?.matches("input, select, textarea")) return;
  const s = $("scroller");
  if (at === s && (s.scrollWidth > s.clientWidth + 1 || ["Home", "End"].includes(e.key))) return;
  const n = state.operation.steps.length;
  const to = { ArrowRight: target() + 1, ArrowLeft: target() - 1,
    ...(onThumb && { ArrowUp: target() + 1, ArrowDown: target() - 1, PageUp: target() + 1, PageDown: target() - 1, Home: 0, End: n }) }[e.key];
  if (to === undefined) return;
  e.preventDefault();
  if (to >= 0 && to <= n) go(to);
});
$("next").addEventListener("click", () => go(target() + 1));
$("previous").addEventListener("click", () => go(target() - 1));
$("gone").addEventListener("change", (e) => {
  finish();
  const from = view(state.stop);
  state.gone = e.target.checked;
  if (still.matches) return rest(state.stop);
  // The removed lines arrive or leave in the same sheet.
  const to = view(state.stop), start = performance.now();
  const change = makeTransformation(from, to);
  const top = $("scroller").scrollTop;
  shown = null;
  $("stage").replaceChildren(change.root);
  $("stage").hidden = false;
  $("rest").hidden = true;
  change.root.style.height = Math.max(heightOf(from), heightOf(to)) + "px";
  $("scroller").scrollTop = top;
  const end = camera(state.stop);
  trip = { to: state.stop };
  const frame = (now) => {
    const u = clamp((now - start) / 300, 0, 1);
    change.set(u, metrics);
    $("scroller").scrollTop = mix(top, end, smooth(u));
    if (u < 1) trip.frame = requestAnimationFrame(frame); else finish();
  };
  frame(start);
});

// ---------------------------------------------------------------- start

const families = [...new Set(operations.map((o) => o.dependency))];
$("operations").innerHTML = families.map((f) => "<div><span>" + escapeHTML(f) + "</span>"
  + operations.filter((o) => o.dependency === f).map((o) => '<a data-id="' + o.id + '" href="' + address(o, 0) + '">' + escapeHTML(o.title) + "</a>").join("") + "</div>").join("");
$("operation-select").innerHTML = families.map((f) => '<optgroup label="' + escapeHTML(f) + '">'
  + operations.filter((o) => o.dependency === f).map((o) => '<option value="' + o.id + '">' + escapeHTML(o.title) + "</option>").join("") + "</optgroup>").join("");
$("operation-select").addEventListener("change", (e) => { location.hash = e.target.value + "/0"; });
$("sizes").insertAdjacentHTML("beforeend", sizes.map((s) => '<label><input type="radio" name="size" value="' + s + '"' + (s === state.size ? " checked" : "") + '><span><span class="long">' + sizeName(s) + '</span><span class="brief" aria-hidden="true">' + sizeShort(s) + "</span></span></label>").join(""));
$("sizes").addEventListener("change", (e) => {
  state.size = e.target.value;
  setTrack(true);
  if (state.all) growth(); else words(state.stop);
  controls(state.stop);
});

function refit() {
  if (!state.operation) return;
  finish();
  if (state.all) { setTrack(false); growth(); controls(state.stop); return; }
  measure();
  setTrack(false);
  rest(state.stop);
}
let waiting = 0;
addEventListener("resize", () => { cancelAnimationFrame(waiting); waiting = requestAnimationFrame(refit); });
addEventListener("hashchange", route);
addEventListener("popstate", route);
route();
document.fonts.ready.then(refit);
