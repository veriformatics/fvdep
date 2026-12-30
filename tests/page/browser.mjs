// The page of the steps in a browser (docs/contracts/U17-page.md G2): headless Chrome over its debugging protocol, driven
// by Node alone. The page is served under a nested path with the policy it must work under (S2), and opened once as a file.
// A key, a click = the browser's own input, never a call into the page's scripts.
// Usage: node tests/page/browser.mjs [TEXT]    the cases whose name holds TEXT. FVDEP_CHROME = the browser's program.
//        node tests/page/browser.mjs --times   no case: how long a small device takes (G4), with the data of today and
//                                              with the data of 100 operations made from it
// A host without Chrome: SKIP by name; with CI set (a runner has one): a failure.
import { spawn } from "node:child_process";
import { existsSync } from "node:fs";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import { createServer } from "node:http";
import { tmpdir } from "node:os";
import { extname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { gzipSync } from "node:zlib";

const PAGE = fileURLToPath(new URL("../../steps/page/", import.meta.url));
const ROOT = fileURLToPath(new URL("../../", import.meta.url));
const PLACE = "/a/nested/place/";
const POLICY = "default-src 'none'; script-src 'self'; style-src 'self'; font-src 'self'; img-src 'self'; base-uri 'none'; form-action 'none'";
const TYPES = { ".html": "text/html; charset=utf-8", ".js": "text/javascript; charset=utf-8", ".css": "text/css; charset=utf-8", ".svg": "image/svg+xml", ".woff2": "font/woff2" };
const pause = (ms) => new Promise((done) => setTimeout(done, ms));
const check = (holds, says) => { if (!holds) throw new Error(says); };
const near = (a, b, by, says) => check(Math.abs(a - b) <= by, says + ": " + a + " and " + b);

/** The page under a nested path. instead = file name → bytes that stand in its place. */
function serve(instead = {}) {
  const server = createServer(async (request, answer) => {
    const path = new URL(request.url, "http://x").pathname;
    const name = path.startsWith(PLACE) ? path.slice(PLACE.length) || "index.html" : null;
    try {
      if (!name || name.includes("..")) throw new Error("outside");
      const bytes = instead[name] || await readFile(join(PAGE, name));
      answer.writeHead(200, { "content-type": TYPES[extname(name)] || "text/plain; charset=utf-8", "content-security-policy": POLICY }).end(bytes);
    } catch {
      answer.writeHead(404).end();
    }
  });
  return new Promise((done) => server.listen(0, "127.0.0.1", () => done(server)));
}

/** Chrome + one connection to it. */
async function launch(program) {
  const profile = await mkdtemp(join(tmpdir(), "page-"));
  const child = spawn(program, ["--headless=new", "--remote-debugging-port=0", "--user-data-dir=" + profile, "--no-first-run", "--no-default-browser-check",
    "--disable-background-networking", "--disable-component-update", "--force-color-profile=srgb", "--disable-features=BackForwardCache", "about:blank"], { stdio: ["ignore", "ignore", "pipe"] });
  let told = "";
  const address = await new Promise((done, fail) => {
    child.stderr.on("data", (d) => { told += d; const m = told.match(/DevTools listening on (ws:\S+)/); if (m) done(m[1]); });
    child.on("error", fail);
    child.on("exit", (code) => fail(new Error("Chrome ended with " + code + ": " + told.slice(-400))));
    setTimeout(() => fail(new Error("Chrome did not start in 30 s: " + told.slice(-400))), 30000).unref();
  });
  const socket = new WebSocket(address);
  await new Promise((done, fail) => { socket.onopen = done; socket.onerror = () => fail(new Error("no connection to Chrome")); });
  const waiting = new Map(), listeners = new Set();
  let ids = 0;
  socket.onmessage = ({ data }) => {
    const m = JSON.parse(data);
    if (!m.id) return listeners.forEach((f) => f(m));
    const { done, fail } = waiting.get(m.id);
    waiting.delete(m.id);
    if (m.error) fail(new Error(m.error.message)); else done(m.result);
  };
  socket.onclose = () => waiting.forEach(({ fail }) => fail(new Error("Chrome is gone")));
  const send = (method, params = {}, sessionId = undefined) => new Promise((done, fail) => {
    waiting.set(++ids, { done, fail });
    socket.send(JSON.stringify({ id: ids, method, params, sessionId }));
  });
  const close = async () => {
    child.removeAllListeners("exit");
    const ended = new Promise((done) => child.on("exit", done));
    send("Browser.close").catch(() => {});
    await Promise.race([ended, pause(5000).then(() => child.kill("SIGKILL"))]);
    await rm(profile, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 });
  };
  return { send, listeners, close };
}

const KEYS = { ArrowRight: 39, ArrowLeft: 37, Escape: 27, Tab: 9, Enter: 13 };

/** A page of its own in the browser; every error, refused or foreign request is kept in `wrong`. */
async function tab(chrome, base, { width = 1440, height = 900, still = false, slow = 1 } = {}) {
  const { browserContextId } = await chrome.send("Target.createBrowserContext");
  const { targetId } = await chrome.send("Target.createTarget", { url: "about:blank", browserContextId });
  const { sessionId } = await chrome.send("Target.attachToTarget", { targetId, flatten: true });
  const send = (method, params) => chrome.send(method, params, sessionId);
  const wrong = [];
  const listen = (m) => {
    if (m.sessionId !== sessionId) return;
    const { method, params: p } = m;
    if (method === "Runtime.exceptionThrown") wrong.push(p.exceptionDetails.exception?.description || p.exceptionDetails.text);
    if (method === "Runtime.consoleAPICalled" && ["error", "warning", "assert"].includes(p.type)) wrong.push("console: " + p.args.map((a) => a.value).join(" "));
    if (method === "Log.entryAdded" && ["error", "warning"].includes(p.entry.level)) wrong.push(p.entry.text);
    if (method === "Network.loadingFailed") wrong.push("a request failed: " + p.errorText);
    if (method === "Network.requestWillBeSent" && !p.request.url.startsWith(base)) wrong.push("a request to " + p.request.url);
  };
  chrome.listeners.add(listen);
  for (const part of ["Page", "Runtime", "Log", "Network"]) await send(part + ".enable");
  await send("Emulation.setDeviceMetricsOverride", { width, height, deviceScaleFactor: 1, mobile: width < 500 });
  // Set anew for each page: another page can run in another process, which does not know the old setting.
  const media = async () => { for (const value of ["", still ? "reduce" : "no-preference"]) await send("Emulation.setEmulatedMedia", { features: [{ name: "prefers-reduced-motion", value }] }); };
  await send("Emulation.setFocusEmulationEnabled", { enabled: true });
  // A slower clock for the page: a motion then has many frames on a busy host too.
  if (slow > 1) await send("Page.addScriptToEvaluateOnNewDocument", { source: "{ const now = performance.now.bind(performance), frame = requestAnimationFrame; performance.now = () => now() / " + slow + "; window.requestAnimationFrame = (f) => frame((t) => f(t / " + slow + ")); }" });
  /** Runs a function in the page and gives back its value. */
  const run = async (f, ...args) => {
    const { result, exceptionDetails: bad } = await send("Runtime.evaluate", { expression: "(" + f + ")(..." + JSON.stringify(args) + ")", awaitPromise: true, returnByValue: true });
    if (bad) throw new Error(bad.exception?.description || bad.text);
    return result.value;
  };
  /** Until nothing moves. */
  const rest = () => run(async () => {
    const frame = () => new Promise((done) => requestAnimationFrame(done));
    await document.fonts.ready;
    let last = "", same = 0;
    for (let n = 0; n < 600 && same < 6; n++) {
      await frame();
      const now = [scrollY, location.hash, document.querySelector("#motion")?.hidden, document.querySelector(".code")?.offsetHeight].join();
      same = now === last ? same + 1 : 0;
      last = now;
    }
    if (same < 6) throw new Error("the page does not come to rest");
  });
  return {
    wrong, run, rest, send,
    /** Loads the page anew: from another page first, else a change of the address alone would load nothing. */
    async open(hash = "") {
      for (const url of ["about:blank", base + "index.html" + hash]) {
        const loaded = new Promise((done) => { const f = (m) => { if (m.sessionId === sessionId && m.method === "Page.loadEventFired") { chrome.listeners.delete(f); done(); } }; chrome.listeners.add(f); });
        await send("Page.navigate", { url });
        await loaded;
      }
      await media();
      await run(async (wanted) => {
        const set = () => matchMedia("(prefers-reduced-motion: reduce)").matches === wanted;
        for (let n = 0; n < 100 && !set(); n++) await new Promise((done) => setTimeout(done, 20));
        if (!set()) throw new Error("the setting for motion does not reach the page");
      }, still);
      await rest();
    },
    async key(name, { repeat = false } = {}) {
      const key = { key: name, code: name, windowsVirtualKeyCode: KEYS[name], ...(name === "Enter" ? { text: "\r" } : {}) };
      await send("Input.dispatchKeyEvent", { type: name === "Enter" ? "keyDown" : "rawKeyDown", autoRepeat: repeat, ...key });
      await send("Input.dispatchKeyEvent", { type: "keyUp", ...key });
    },
    async click(selector) {
      const at = await run((s) => { const r = document.querySelector(s).getBoundingClientRect(); return [r.x + r.width / 2, r.y + r.height / 2]; }, selector);
      for (const type of ["mousePressed", "mouseReleased"]) await send("Input.dispatchMouseEvent", { type, x: at[0], y: at[1], button: "left", clickCount: 1 });
    },
    /** Another width of the window, drawn. */
    async wide(width) {
      await send("Emulation.setDeviceMetricsOverride", { width, height: 900, deviceScaleFactor: 1, mobile: width < 500 });
      await run(() => new Promise((done) => requestAnimationFrame(() => requestAnimationFrame(() => done()))));
    },
    text: (selector) => run((s) => [...document.querySelectorAll(s)].map((n) => n.innerText).join("\n"), selector),
    async close() {
      chrome.listeners.delete(listen);
      await chrome.send("Target.disposeBrowserContext", { browserContextId });
    },
  };
}

const hash = (t) => t.run(() => location.hash);
const DATA = JSON.parse((await readFile(join(PAGE, "data.js"), "utf8")).replace(/^window\.STEPS = /, "").replace(/;\s*$/, ""));
const sheet = (id) => DATA.sheets.find((s) => s.id === id && s.version === s.current);
const encode = sheet("base64.encode"), at = (s, n) => "#" + s.id + "@" + s.version + (n ? "/" + s.steps[n - 1].slug : "");
/** Whether an element stands inside the window. */
const inWindow = (selector) => { const r = document.querySelector(selector)?.getBoundingClientRect(); return !!r && r.top >= 0 && r.bottom <= innerHeight && r.width > 0; };

/** The way from step n to the next one, frame by frame: the head of the open row, the page, the lines that move. */
async function frames(t, n) {
  await t.open(at(encode, n));
  const watch = t.run(async () => {
    const frame = () => new Promise((done) => requestAnimationFrame(done));
    const before = location.hash, seen = [];
    for (let i = 0; i < 2000; i++) {
      const row = document.querySelector("tbody.open .summary").getBoundingClientRect().top;
      const lines = [...document.querySelectorAll("#motion .fly")].map((f) => [new DOMMatrix(getComputedStyle(f).transform).m42, Number(getComputedStyle(f).opacity)]);
      seen.push({ row, page: scrollY, lines });
      if (location.hash !== before && document.querySelector("#motion").hidden) return seen;
      await frame();
    }
    throw new Error("no motion, or no end of it");
  });
  await pause(60);
  await t.key("ArrowRight");
  return watch;
}

const CASES = {
  async "statement.first-screen"(t) {
    await t.open("#base64.encode");
    check(await hash(t) === at(encode), "the short address is not replaced by the full one: " + await hash(t));
    check(await t.run(inWindow, ".says"), "the sentence that says when a program is correct is not on the first screen");
    check((await t.text(".says")).startsWith(encode.statement.blocks[0].rows[0].says), "another sentence comes first");
    const proofs = [...new Set([...encode.statement.blocks, ...encode.statement.bytes].flatMap((b) => b.rows.flatMap((r) => r.needs.map((n) => n.file))))];
    check(proofs.length && proofs.every((f) => f), "no proof behind the reasons");
    check(await t.run((names) => names.every((name) => document.querySelector('.notes a[href$="/' + name + '"]')), proofs), "no way to the proofs that each part is needed: " + proofs);
    check((await t.text(".covers")).includes("not proven"), "nothing says that the page's own scripts are not proven");
    for (const name of ["Sheet Sans", "Sheet Mono"]) check(await t.run((n) => [...document.fonts].some((f) => f.family.replaceAll('"', "") === n && f.status === "loaded"), name), name + " is not loaded");
  },
  async "step.deep-link"(t) {
    const n = encode.steps.findIndex((x) => x.proven.by === "oneResultBytes") + 1;
    await t.open(at(encode, n));
    const proof = await t.text(".proof-of");
    check(proof.includes("oneResultBytes") && proof.includes(encode.steps[n - 1].proven.request.impl), "the proof does not name what it proves: " + proof);
    check(await t.run(inWindow, '.rail a[data-key="statement"]'), "no way back to the statement in view");
    const top = await t.text("#mast");
    check(top.includes(encode.title) && top.includes(encode.standard), "title + standard are not in view: " + top);
    check(await t.run(inWindow, "tbody.open .rowlink"), "the open row is not in view");
    check(await t.run(inWindow, "#rest .mark"), "no changed line is in view");
    // The last program changes far below its first line: the page goes down to the change, the row's head stays.
    await t.open(at(encode, encode.steps.length));
    check(await t.run(inWindow, "#rest .mark") && await t.run(inWindow, "tbody.open .rowlink"), "the first change of the last step is not in view below the head of its row");
  },
  async "keys.arrows"(t) {
    await t.open(at(encode));
    for (let n = 1; n <= encode.steps.length; n++) {
      await t.key("ArrowRight");
      check(await hash(t) === at(encode, n), "right arrow " + n + ": " + await hash(t));
    }
    const length = await t.run(() => history.length);
    await t.key("ArrowRight");
    check(await hash(t) === at(encode, encode.steps.length) && await t.run(() => history.length) === length, "the right arrow at the last step does something");
    for (let n = encode.steps.length - 1; n >= 0; n--) {
      await t.key("ArrowLeft");
      check(await hash(t) === at(encode, n), "left arrow to " + n + ": " + await hash(t));
    }
    await t.key("ArrowLeft");
    check(await hash(t) === at(encode), "the left arrow leaves the statement");
    await t.rest();
    check(await t.run(() => !document.querySelector("tbody.open")), "a row is open beside the statement");
  },
  async "keys.not-inside-a-field"(t) {
    await t.open(at(sheet("base64.decode"), 3));
    await t.run(() => { const s = document.createElement("input"); document.querySelector("#sheet").prepend(s); s.focus(); });
    await t.key("ArrowRight");
    check(await hash(t) === at(sheet("base64.decode"), 3), "an arrow key in a field moves the page");
  },
  async "motion.glide"(t) {
    const moving = (await frames(t, 1 + encode.steps.findIndex((x) => x.slug === "words"))).filter((s) => s.lines.length);
    check(moving.length >= 5, "only " + moving.length + " frames of a motion");
    const ways = moving[0].lines.map((_, i) => moving.map((s) => s.lines[i]));
    const between = ways.filter((way) => { const y = way.map(([v]) => v), [a, b] = [y[0], y.at(-1)]; return Math.abs(a - b) > 20 && y.some((v) => v > Math.min(a, b) + 5 && v < Math.max(a, b) - 5) && way.every(([, o]) => o === 1); });
    check(between.length > 3, "no line glides: " + between.length + " between two places");
  },
  async "motion.head-stays"(t) {
    // The first change of the last program stands far below: the page goes down while the head of the row stays.
    const seen = await frames(t, encode.steps.length - 1);
    check(seen.at(-1).page - seen[0].page > 200, "the page does not go to the change: " + seen[0].page + " to " + seen.at(-1).page);
    for (const s of seen) near(s.row, seen[0].row, 1, "the head of the open row leaves its place");
  },
  async "motion.key-during-motion"(t) {
    await t.open(at(encode, 1));
    for (let n = 0; n < 4; n++) await t.key("ArrowRight", { repeat: n > 0 });
    check(await hash(t) === at(encode, 5), "four quick keys lead to " + await hash(t));
    const start = Date.now();
    await t.rest();
    check(Date.now() - start < 2000, "held keys queue up motions");
    const shown = await t.run(() => [...document.querySelectorAll("#rest .line .ink")].map((n) => n.textContent.replace(/\n$/, "")).join("\n"));
    check(shown === encode.steps[4].program.code, "the program at rest is not the one of the address");
  },
  async "motion.reduced"(t) {
    await t.open(at(encode, 4));
    await t.key("ArrowRight");
    check(await t.run(() => document.querySelector("#motion").hidden && !document.querySelector(".transformation")), "a motion runs");
    check((await t.text("tbody.open .rowlink")).includes(encode.steps[4].title), "the next step is not open");
  },
  async "places.escape-back-forward"(t) {
    await t.open(at(encode));
    await t.run(() => scrollTo(0, 260));
    await t.click('.rail a[data-key="to2"]');
    await t.rest();
    check(await hash(t) === at(encode, 3), "a click on the rail opens " + await hash(t));
    await t.key("Escape");
    await t.rest();
    check(await hash(t) === at(encode), "Escape does not lead back to the statement");
    await t.run(() => history.back());
    await t.rest();
    check(await hash(t) === at(encode, 3) && await t.run(inWindow, "tbody.open .rowlink"), "Back does not open the step again");
    await t.run(() => history.back());
    await t.rest();
    near(await t.run(() => scrollY), 260, 2, "Back does not return to the place on the statement");
    await t.run(() => history.forward());
    await t.rest();
    check(await hash(t) === at(encode, 3), "Forward");
  },
  async "places.inside-a-step"(t) {
    // Back and Forward return to where the reader was, not to the head of the step.
    const go = async (way) => { await t.run((w) => history[w](), way); await t.rest(); return t.run(() => scrollY); };
    const down = async (by) => { await t.run((y) => scrollTo(0, scrollY + y), by); return t.run(() => scrollY); };
    await t.open(at(encode, 3));
    const third = await down(300);
    await t.key("ArrowRight");
    await t.rest();
    const fourth = await down(120);
    near(await go("back"), third, 2, "Back in a step");
    const again = await down(40);
    near(await go("forward"), fourth, 2, "Forward in a step");
    near(await go("back"), again, 2, "Back in a step that the reader left twice");
    await go("forward");
    await down(60);
    await t.key("Escape");
    await t.rest();
    near(await go("back"), fourth + 60, 2, "Back after the way to the statement");
    const later = await down(30);
    // To another document and back: the page is loaded anew.
    await t.send("Page.navigate", { url: "about:blank" });
    await pause(300);
    await t.run(() => history.back());
    for (let n = 0; n < 50 && !(await t.run(() => !!document.querySelector("tbody.open")).catch(() => false)); n++) await pause(100);
    await t.rest();
    check(await hash(t) === at(encode, 4), "Back from another page opens " + await hash(t));
    near(await t.run(() => scrollY), later, 2, "Back from another page");
    // An address that the reader types is a new place: the change of the step comes into view.
    await t.run((h) => { location.hash = h; }, at(encode, 5));
    await t.rest();
    check(await t.run(inWindow, "tbody.open .rowlink") && await t.run(inWindow, "#rest .mark"), "a typed address does not show its step");
  },
  async "places.unknown"(t) {
    for (const [address, word] of [["#base64.encode/nothing", "nothing"], ["#base64.encode@9.9.9", "9.9.9"], ["#base32.encode", "base32.encode"]]) {
      await t.open("");
      await t.open(address);
      const says = await t.text("#sheet");
      check(says.includes(word) && !(await t.run(() => document.querySelector("#statement"))), address + ": " + says.slice(0, 200));
      check(await t.run(() => document.querySelectorAll('#sheet a[href^="#"]').length > 0), address + ": no way on");
    }
  },
  async "numbers.named"(t) {
    // V4: a time says to which input it belongs. Where a sheet measures several kinds of input, it names the kind too:
    // in what stays on the screen beside an open program, and in the short comparison.
    const low = (text) => text[0].toLowerCase() + text.slice(1);
    for (const s of DATA.sheets.filter((s) => s.measured.cases)) {
      const kinds = [...new Set(s.measured.cases.map((c) => c.group))];
      const alone = s.steps.length === 1; // no step before it, so no comparison
      await t.open(at(s, s.steps.length));
      for (const width of [1440, 1024, 390]) {
        await t.wide(width);
        const groups = await t.run(() => [...document.querySelectorAll("[data-group]")].map((b) => b.dataset.group));
        for (const group of groups.length ? groups : [null]) {
          if (group) await t.run((g) => document.querySelector('[data-group="' + CSS.escape(g) + '"]').click(), group);
          const shown = s.measured.cases.filter((c) => !group || c.group === group), where = at(s, s.steps.length) + ", " + width + " pixels" + (group ? ", " + group : "") + ": ";
          // The memory's own input stands beside it too: it answers for no time.
          const names = (await t.run(() => [...document.querySelectorAll(".against dt")].map((n) => n.innerText))).filter((n) => !n.startsWith("Memory"));
          check(new Set(names).size === names.length && names.length === (alone ? 0 : shown.length), where + "two inputs under one name: " + names.join(" | "));
          const held = await t.text(width < 500 ? "tbody.open .summary .time" : ".ledger > thead :is(.over:not(.memory), .time)"), short = await t.text(".against h3") + " | " + names.join(" | ");
          const chosen = width > 1080 ? shown : [shown.find((c) => c.name === s.measured.memory.case) || shown[0]];
          for (const c of chosen) check(held.includes(c.label) || held.includes(low(c.label)), where + "no input “" + c.label + "” beside the open program: " + held);
          if (kinds.length > 1) for (const c of chosen) check(held.includes(c.group) || held.includes(low(c.group)), where + "no kind of input beside the open program: " + held);
          if (kinds.length > 1 && !alone) for (const c of shown) check(short.includes(low(c.group)), where + "no kind of input in the short comparison: " + short);
        }
      }
    }
  },
  async "size.320"(t) {
    for (const s of DATA.sheets) {
      for (const n of [0, s.steps.length]) {
        await t.open(at(s, n));
        await t.run(() => document.querySelectorAll("details").forEach((d) => { d.open = true; }));
        const wide = await t.run(() => document.scrollingElement.scrollWidth);
        check(wide <= 320, at(s, n) + ": the page is " + wide + " pixels wide");
      }
    }
    await t.open("");
    check(await t.run(() => document.scrollingElement.scrollWidth) <= 320, "the list is too wide");
  },
  async "size.words"(t) {
    // The names of the words have a column of their own: a long name goes on in the next line.
    for (const s of DATA.sheets) {
      await t.open(at(s, 0));
      for (const width of [1440, 820, 390]) {
        await t.wide(width);
        const cut = await t.run(() => [...document.querySelectorAll(".words summary > code")].filter((n) => n.scrollWidth > n.clientWidth + 1).map((n) => n.innerText));
        check(!cut.length, at(s, 0) + ", " + width + " pixels: " + cut.join(", ") + " runs into the text beside it");
      }
    }
  },
  async "size.titles"(t) {
    // V5: the title + the standard stay on the screen, whole, on each side of each change of the layout.
    for (const s of DATA.sheets) {
      await t.open(at(s));
      for (const width of [1440, 1081, 1080, 761, 760, 390, 320]) {
        await t.wide(width);
        const cut = await t.run(() => {
          const band = document.querySelector("#mast").getBoundingClientRect(), place = document.querySelector("#mast .place"), box = place.getBoundingClientRect();
          return [...place.querySelectorAll("*")].some((n) => n.scrollWidth > n.clientWidth + 1) || box.top < band.top || box.bottom > band.bottom;
        });
        check(!cut, at(s) + ", " + width + " pixels: the title or the standard is cut: " + await t.text("#mast .place"));
      }
    }
  },
  async "size.code"(t) {
    // A2: in a window of 1,366 pixels each line of each program stands whole in its frame, and a wider window has no narrower frame.
    const frame = () => t.run(() => { const pane = document.querySelector("tbody.open .pane"); return [pane.clientWidth, pane.scrollWidth]; });
    let least = 0;
    for (const s of DATA.sheets) {
      for (let n = 1; n <= s.steps.length; n++) {
        await t.open(at(s, n));
        const [room, line] = await frame();
        check(line <= room, at(s, n) + ": a line ends " + (line - room) + " pixels outside its frame");
        least = room;
      }
    }
    for (const width of [1440, 1512, 1920]) {
      await t.wide(width);
      const [room] = await frame();
      check(room >= least, width + " pixels: the frame of a program is " + room + " pixels wide, " + least + " in a window of 1,366");
    }
  },
  async "size.targets"(t) {
    await t.open(at(encode, 7));
    const small = await t.run(() => [...document.querySelectorAll("#mast .arrow, .rowlink, .tools button, .tools label, select, .choice button")].filter((n) => n.getBoundingClientRect().height < 44 || n.getBoundingClientRect().width < 44).map((n) => n.outerHTML.slice(0, 80)));
    check(!small.length, "smaller than 44 pixels: " + small.join(" "));
  },
  async "focus.visible"(t) {
    await t.open(at(encode));
    for (let n = 0; n < 8; n++) {
      await t.key("Tab");
      const told = await t.run(() => { const n = document.activeElement, s = getComputedStyle(n); return [n.tagName, n.textContent.slice(0, 30), s.outlineStyle, parseFloat(s.outlineWidth), n.getBoundingClientRect().width]; });
      check(told[0] === "A" || told[0] === "BUTTON" || told[0] === "SUMMARY", "Tab " + n + " leads to " + told);
      check(told[2] === "solid" && told[3] >= 2 && told[4] > 1, "no visible focus on " + told);
    }
    await t.open(at(encode, 2));
    await t.run(() => document.querySelector('[data-key="next"]').focus());
    await t.key("Enter");
    await t.rest();
    check(await hash(t) === at(encode, 3) && await t.run(() => document.activeElement.dataset.key) === "next", "the focus leaves the control that the reader used");
    check((await t.text("#said")).includes("Step 3 of"), "the new step is not announced");
  },
  async "text.contrast"(t) {
    // A1: 4.5 to 1, or 3 to 1 for large text, against the colour that lies behind the letters.
    for (const [place, open] of [["", false], [at(encode), true], [at(encode, 7), true], [at(sheet("semver.compare"), 2), true], ["#nothing", false]]) {
      await t.open(place);
      if (open) await t.run(() => document.querySelectorAll("details").forEach((d) => { d.open = true; }));
      await t.run(() => document.querySelector("#removed")?.click());
      await t.rest();
      const [seen, faint] = await t.run(() => {
        const rgb = (c) => { const m = c.match(/[\d.]+/g).map(Number); return [m[0], m[1], m[2], m[3] ?? 1]; };
        const light = (c) => { const [r, g, b] = c.map((v) => { v /= 255; return v <= 0.04045 ? v / 12.92 : ((v + 0.055) / 1.055) ** 2.4; }); return 0.2126 * r + 0.7152 * g + 0.0722 * b; };
        const over = (top, below) => [0, 1, 2].map((i) => top[i] * top[3] + below[i] * (1 - top[3]));
        const faint = new Set(), walk = document.createTreeWalker(document.body, NodeFilter.SHOW_TEXT);
        let seen = 0;
        for (let n = walk.nextNode(); n; n = walk.nextNode()) {
          const box = n.parentElement, s = getComputedStyle(box), range = document.createRange();
          range.selectNodeContents(n);
          const at = range.getBoundingClientRect();
          if (!n.data.trim() || at.width < 2 || at.height < 2 || s.visibility === "hidden" || box.closest(".sr, .skip, noscript")) continue;
          const layers = [];
          let opacity = 1;
          for (let e = box; e; e = e.parentElement) { const c = getComputedStyle(e); layers.unshift(rgb(c.backgroundColor)); opacity *= Number(c.opacity); }
          // The tint of a changed part lies behind its letters, in an element beside them.
          const tint = box.closest(".line")?.querySelector(".tint");
          if (tint) layers.push(rgb(getComputedStyle(tint).backgroundColor));
          const back = layers.reduce((below, top) => over(top, below), [255, 255, 255]);
          const [a, b] = [light(over([...rgb(s.color).slice(0, 3), rgb(s.color)[3] * opacity], back)), light(back)].sort((x, y) => y - x);
          const size = parseFloat(s.fontSize), large = size >= 24 || (size >= 18.66 && Number(s.fontWeight) >= 700);
          seen++;
          if ((a + 0.05) / (b + 0.05) < (large ? 3 : 4.5)) faint.add(((a + 0.05) / (b + 0.05)).toFixed(2) + " " + box.tagName + "." + box.className + " “" + n.data.trim().slice(0, 24) + "”");
        }
        return [seen, [...faint].slice(0, 8)];
      });
      check(seen > 5 && !faint.length, (place || "the list") + ": of " + seen + " texts too faint: " + faint.join("; "));
    }
  },
  async "copy.whole-file"(t) {
    await t.open(at(encode, 3));
    await t.run(() => { navigator.clipboard.writeText = async (text) => { window.copied = text; }; });
    await t.click('[data-copy="program"]');
    await pause(200);
    check(await t.text('[data-copy="program"]') === "Copied", "the button says " + await t.text('[data-copy="program"]'));
    check(await t.run(() => window.copied) === await readFile(join(ROOT, encode.steps[2].program.file), "utf8"), "the copy is not the file, byte for byte");
  },
  async "copy.without-clipboard"(t) {
    // A page from a plain http address has no clipboard, and a browser can refuse the old way too.
    await t.open(at(encode, 3));
    await t.run(() => {
      Object.defineProperty(navigator, "clipboard", { value: undefined });
      document.execCommand = () => false;
      document.querySelector('[data-copy="proof"]').closest("details").open = true;
    });
    for (const [what, { file }] of [["program", encode.steps[2].program], ["proof", encode.steps[2].proof]]) {
      await t.run((s) => document.querySelector(s).scrollIntoView({ block: "center" }), '[data-copy="' + what + '"]');
      await t.click('[data-copy="' + what + '"]');
      await pause(200);
      check((await t.text('[data-copy="' + what + '"]')).startsWith("Selected"), what + ": the button says " + await t.text('[data-copy="' + what + '"]'));
      check((await t.run(() => String(getSelection()))).trimEnd() === (await readFile(join(ROOT, file), "utf8")).trimEnd(), what + ": the selected text is not the file");
    }
  },
  async "use.files-and-entry"(t) {
    const step = encode.steps.at(-1);
    await t.open(at(encode, encode.steps.length));
    check(await t.run(() => document.querySelector(".use").closest(".proof-of") && !document.querySelector(".use").open), "the way to use a program stands open, or not beside its proof");
    await t.run(() => { navigator.clipboard.writeText = async (text) => { window.copied = text; }; document.querySelector(".use > summary").scrollIntoView({ block: "center" }); });
    await t.click(".use > summary");
    const links = await t.run(() => [...document.querySelectorAll(".use li li a")].map((a) => [a.textContent, a.getAttribute("href")]));
    check(JSON.stringify(links) === JSON.stringify(step.use.files.map((f) => [f, DATA.repository + "/blob/main/steps/" + f])), "other files: " + links);
    await t.click('[data-copy="use"]');
    await pause(200);
    check(await t.run(() => window.copied) === step.use.text && (await t.text(".use pre")).trimEnd() === step.use.text.trimEnd(), "the copy is not the entry");
    await t.open(at(encode, 1));
    check(await t.run(() => !document.querySelector(".use")), "the library's own program has files to copy");
  },
  async "paper.nothing-cut"(t) {
    await t.open(at(encode, 7));
    const { data } = await t.send("Page.printToPDF", { printBackground: false });
    check(data.length > 20000, "an empty print");
    await t.send("Emulation.setEmulatedMedia", { media: "print" });
    // The width between the margins of a sheet of paper (A4): 100 letters of a program must fit.
    await t.send("Emulation.setDeviceMetricsOverride", { width: 717, height: 1000, deviceScaleFactor: 1, mobile: false });
    const cut = await t.run(() => {
      dispatchEvent(new Event("beforeprint"));
      const wide = [...document.querySelectorAll(".pane, pre, .equation, table, .page")].filter((n) => n.scrollWidth > n.clientWidth + 1 && n.offsetParent).map((n) => n.className || n.id || n.tagName);
      return document.scrollingElement.scrollWidth > innerWidth ? ["the page", ...wide] : wide;
    });
    check(!cut.length, "cut off on paper: " + cut);
    check(await t.run(() => [...document.querySelectorAll(".words details")].every((d) => d.open)), "a word of the statement is closed on paper");
    check(await t.run(() => [...document.querySelectorAll("#mast, tbody.open .summary, .ledger > thead")].every((n) => getComputedStyle(n).position === "static")), "a part sticks on paper");
    await t.run(() => dispatchEvent(new Event("afterprint")));
    check(await t.run(() => ![...document.querySelectorAll(".words details")].some((d) => d.open)), "the words stay open after the print");
  },
};

// What page.py makes of a version that the library retracted (tests/page/data.py a_retracted_version).
const past = { ...DATA, sheets: DATA.sheets.map((s) => (s !== encode ? s : { ...s, current: null, notice: { reason: "A made reason.", replacement: null },
  only: s.only.map((o) => ({ ...o, proven: false })), steps: s.steps.map((x) => ({ ...x, proven: { why: "Version retracted" }, use: null })) })) };
async function retracted(t) {
  await t.open("");
  check(!(await t.text("#sheet")).includes(encode.title), "the list offers a retracted version");
  for (const n of [0, 3]) {
    await t.open(at(encode, n));
    const says = await t.text(".notice");
    check(says.includes("retracted") && says.includes("A made reason."), "the sheet does not say it first: " + says);
    check(await t.run(() => !document.querySelector("#sheet .proven, .use")), at(encode, n) + ": a mark of a proof, or a way to use the program");
  }
  check(!(await t.text(".legend")).includes("Marks."), "the notes explain marks that no number has");
  check((await t.text(".proof-of")).startsWith("Version retracted") && (await t.text(".proof-of summary")) === "Read the proof", "the open step says " + await t.text(".proof-of"));
}

// Two versions of one operation; the newer one has the library's own program alone (a new operation starts so).
const versions = { ...DATA, sheets: [{ ...encode, current: "1.2.0" }, { ...encode, version: "1.2.0", current: "1.2.0", steps: encode.steps.slice(0, 1) }] };
async function newer(t) {
  await t.open("#base64.encode");
  check(await hash(t) === "#base64.encode@1.2.0" && await t.run(() => !document.querySelector(".notice")), "the short address opens " + await hash(t));
  const table = await t.text("#steps");
  check(table.includes("The only program so far") && !table.includes("Press"), "one program alone: " + table.slice(0, 120));
  await t.key("ArrowRight");
  await t.rest();
  check(await hash(t) === "#base64.encode@1.2.0/contract" && await t.run(() => !document.querySelector(".against, .key-ticks .before, #removed")), "one program alone is compared with another one");
  check(!(await t.text(".program")).includes("Each later step"), "one program alone speaks of later ones");
  await t.open("#base64.encode@1.1.0");
  check((await t.text(".notice")).includes("newer version") && await t.run(() => document.querySelector(".notice a").getAttribute("href")) === "#base64.encode", "an older version does not name the newer one");
  await t.click(".notice a");
  check(await hash(t) === "#base64.encode@1.2.0", "the way to the newer version opens " + await hash(t));
}

const chrome = [process.env.FVDEP_CHROME, "/usr/bin/google-chrome", "/usr/bin/google-chrome-stable", "/usr/bin/chromium", "/usr/bin/chromium-browser"].find((p) => p && existsSync(p));
if (!chrome) {
  console.log("SKIP page.browser: no Chrome on this host (FVDEP_CHROME)");
  process.exit(process.env.CI ? 1 : 0);
}
const addressOf = (server) => "http://127.0.0.1:" + server.address().port + PLACE;
const stop = (server) => { server.closeAllConnections(); server.close(); };
const middle = (numbers) => numbers.sort((a, b) => a - b)[numbers.length >> 1];

/** G4: a telephone (390 pixels wide, a processor four times as slow): from the address to the open step on the screen,
 * and from the key to the first frame of its motion. The middle one of five loads. */
async function times() {
  const many = { ...DATA, sheets: Array.from({ length: 100 }, (_, i) => ({ ...DATA.sheets[i % DATA.sheets.length], id: "made" + i + "." + DATA.sheets[i % DATA.sheets.length].id.split(".")[1] })) };
  const browser = await launch(chrome);
  for (const [name, data, s] of [["today", DATA, encode], ["100 operations", many, many.sheets[0]]]) {
    const text = "window.STEPS = " + JSON.stringify(data, null, 1) + ";\n", server = await serve({ "data.js": Buffer.from(text) });
    const first = [], motion = [];
    for (let i = 0; i < 5; i++) {
      const t = await tab(browser, addressOf(server), { width: 390, height: 844 });
      await t.send("Emulation.setCPUThrottlingRate", { rate: 4 });
      await t.send("Page.addScriptToEvaluateOnNewDocument", { source: `{
        const look = () => document.querySelector("tbody.open .line") && document.fonts.status === "loaded" ? requestAnimationFrame(() => { window.seen = performance.now(); }) : requestAnimationFrame(look);
        look();
        addEventListener("keydown", (e) => { const wait = () => document.querySelector("#motion .fly") ? (window.moved = performance.now() - e.timeStamp) : requestAnimationFrame(wait); requestAnimationFrame(wait); }, true);
      }` });
      await t.open(at(s, s.steps.length - 1));
      first.push(await t.run(() => window.seen));
      await t.key("ArrowRight");
      await pause(1500);
      motion.push(await t.run(() => window.moved));
      await t.close();
    }
    console.log(name + ": data.js " + Buffer.byteLength(text) + " bytes (" + gzipSync(text).length + " with gzip); a step's address to its first view " + Math.round(middle(first)) + " ms; a key to the first frame of the motion " + Math.round(middle(motion)) + " ms");
    stop(server);
  }
  await browser.close();
}
if (process.argv[2] === "--times") {
  await times();
  process.exit(0);
}

const only = process.argv[2] || "";
const server = await serve(), served = addressOf(server);
const [older, two] = await Promise.all([past, versions].map((data) => serve({ "data.js": Buffer.from("window.STEPS = " + JSON.stringify(data) + ";\n") })));
const browser = await launch(chrome);
let failed = 0, ran = 0;
const OPTIONS = { "motion.glide": { slow: 8 }, "motion.head-stays": { slow: 4 }, "motion.reduced": { still: true }, "size.320": { width: 320, height: 640 }, "size.targets": { width: 390, height: 844 }, "size.code": { width: 1366, height: 768 } };
/** One case on a page of its own. */
async function one(name, body, base) {
  if (!name.includes(only)) return;
  ran++;
  const start = Date.now(), t = await tab(browser, base, OPTIONS[name.replace(/^file\./, "")]);
  try {
    await body(t);
    check(!t.wrong.length, "the browser reports: " + t.wrong.slice(0, 4).join(" | "));
    console.log("PASS page." + name + " " + (Date.now() - start) + " ms");
  } catch (bad) {
    failed++;
    console.log("FAIL page." + name + ": " + bad.message);
  }
  await t.close();
}
try {
  for (const [name, body] of Object.entries(CASES)) await one(name, body, served);
  await one("history.retracted", retracted, addressOf(older));
  await one("versions.newer", newer, addressOf(two));
  for (const name of ["statement.first-screen", "step.deep-link", "keys.arrows"]) await one("file." + name, CASES[name], pathToFileURL(PAGE).href);
} finally {
  await browser.close();
  [server, older, two].forEach(stop);
}
console.log("page.browser: " + ran + " cases, " + failed + " failed");
process.exit(failed || !ran ? 1 : 0);
