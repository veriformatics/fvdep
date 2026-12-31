"""N3, N4, L5, C4: the written files in more than one engine, under a compiler, + their pinned bytes."""

import json
import os
import random
import re
import shutil
import subprocess
import tempfile
import threading
import tomllib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path

from tests.statements import reference
from tests.wasm.artifacts import loader_text
from tests.wasm.fixtures import DEC, DURL, ENC, ESC, GUARD, HERE, PAIR, ROOT, URL, Lab, Skip, digest, execute, same
from tests.wasm.suite import EXTS, Build, case, sample

# The builds that a probe gets, in this order: four programs of base64, the escape, one pair of ids from two implementations.
PACKS = (('launch', None), ('runs', None), ('reverse', None), ('launch', PAIR))
NAME = {ENC: 'encode', URL: 'encodeUrl', DEC: 'decode', DURL: 'decodeUrl', ESC: 'escape'}
STRICT = "default-src 'none'; script-src 'self' 'wasm-unsafe-eval'; connect-src 'self'; base-uri 'none'; form-action 'none'"
ANSWER_BOUND, PAGE_BOUND = 600, 300


def packs(lab: Lab) -> list[Build]:
    return [sample(lab, kind, ids) for kind, ids in PACKS]


def questions(op: str, version: str, rng: random.Random) -> list[list]:
    """The operation's arguments: the reference's own inputs, the examples of its steps, every code unit alone."""
    page = '1.1.0' if version == '1.0.0' else version
    series = tomllib.loads((ROOT / f'steps/series/{op}/{page}.toml').read_text())
    rows = [reference.example_args(e) for e in series['examples']]
    if op == ESC:
        return rows + reference.generated('regexp.escape units', rng) + [[[u]] for u in range(65536)]
    return rows + reference.generated(op, rng)


def oracle(lab: Lab, op: str, version: str, rows: list[list]) -> list:
    """The contract's answers (interface §8); None = refused."""
    assert lab.cli is not None
    batch = ''.join(json.dumps({'op': NAME[op], 'args': args}) + '\n' for args in rows).encode()
    res = subprocess.run([lab.cli, 'oracle', f'{op}@{version}'], cwd=lab.root, env=lab.env, input=batch,
                         capture_output=True, timeout=ANSWER_BOUND)
    assert res.returncode == 0, f'oracle {op}: exit {res.returncode} {res.stderr.decode()[:200]}'
    replies = [json.loads(line) for line in res.stdout.splitlines()]
    same(len(replies), len(rows), f'{op}: oracle replies')
    assert all(reply.keys() <= {'ok', 'err'} for reply in replies), f'{op}: a reply without an answer'
    return [reply.get('ok') for reply in replies]


def written(value):
    """answers.mjs's form of a value of the protocol."""
    return None if value is None else {'u': value}


def answers(lab: Lab) -> Path:
    """answers.json: for each build [id, input, answer], each answer the contract's + the reference's."""
    def make() -> Path:
        rng, known = random.Random(lab.seed), []
        for build in packs(lab):
            rows = []
            for op in build.ids:
                version = build.project.receipts()[op]['request']['version']
                asked = questions(op, version, rng)
                for args, got in zip(asked, oracle(lab, op, version, asked), strict=True):
                    want = reference.answer(op, args)
                    same(got, want, f'{op} {json.dumps(args)[:80]}: oracle against reference')
                    given = args[0]
                    if op in (ENC, URL):
                        assert isinstance(want, str)
                        rows.append([op, {'b': given}, written(reference.units(want))])
                    elif op in (DEC, DURL):
                        rows.append([op, written(reference.units(given)), want if want is None else {'b': want}])
                    else:
                        rows.append([op, written(given), written(want)])
            known.append(rows)
        path = lab.root / 'answers.json'
        path.write_text(json.dumps(known, separators=(',', ':')))
        return path
    return lab.once(('answers',), make)


def node(lab: Lab, program: str, base: Path, files: list[Path], label='all') -> None:
    known = answers(lab) if label in ('all', 'N3.answers') else '-'
    res = execute([program, '--expose-gc', HERE / 'host.mjs', label, str(lab.seed), known, *files], base, lab.env, timeout=ANSWER_BOUND)
    assert res.rc == 0, ' | '.join(res.err.splitlines()[:6]) or f'Node exit {res.rc}'
    ran = [line for line in res.out.splitlines() if line.startswith('OK ')]
    assert len(ran) == (1 if label != 'all' else len(ran)) and len(set(ran)) == len(ran) >= 1, res.out[:200]
    assert label != 'all' or len(ran) > 20, f'only {len(ran)} probes ran'


@case('N3.node')
def newest(lab: Lab, base: Path):
    node(lab, lab.node, base, [b.out / b.name for b in packs(lab)])


@case('N3.node-oldest')
def oldest(lab: Lab, base: Path):
    node(lab, lab.oldest, base, [b.out / b.name for b in packs(lab)])


@case('N3.head')
def head_lines(lab: Lab, base: Path):
    """The lines that the loader's head shows, run as they stand."""
    for b in packs(lab):
        head, _ = loader_text(b)
        make = re.search(r'Node\.js:\s+(const programs = .+;)$', head, re.M)
        then = re.search(r'Then:\s+(programs\["[^"]+"\])\(input\)$', head, re.M)
        assert make and then, 'no line for Node'
        given = 'new Uint8Array([251])' if b.ids[0] in (ENC, URL) else '""'
        script = base / b.out.name / 'user.mjs'
        shutil.copytree(b.out, script.parent)
        script.write_text(f'import {{ readFileSync }} from "node:fs";\nimport {{ instantiate }} from "./{b.name}.mjs";\n'
                          f'{make[1]}\nconst input = {given};\nconsole.log(JSON.stringify({then[0].split(None, 1)[1]}));\n')
        res = execute([lab.oldest, script.name], script.parent, lab.env)
        same(res.out + res.err, {ENC: '"+w=="\n', DEC: '{}\n', ESC: '""\n'}[b.ids[0]], 'the lines of the head')


@case('DOCS.guide')
def guide(lab: Lab, base: Path):
    """The command + the programs for Node that the guide + the README show, as they stand; each prints what its comments say."""
    proj = lab.project('launch').copy(base / 'project')
    commands, web = set(), proj.path / 'web'
    for name, place in (('docs/webassembly.md', web), ('README.md', proj.path)):
        text = (ROOT / name).read_text()
        commands |= set(re.findall(r'^ +fvdep (build-wasm .+)$', text, re.M))
        same(len(commands), 1, f'{name}: commands')
        if not web.exists():
            lab.call(*next(iter(commands)).split(), project=proj).code(0)
            same({f.name for f in web.iterdir()} - {GUARD}, {'base64' + ext for ext in EXTS}, 'the files that the guide names')
        programs = [block for block in re.findall(r'^```js\n(.*?)^```$', text, re.M | re.S) if 'node:fs' in block]
        same(len(programs), {'README.md': 1}.get(name, 2), f'{name}: programs for Node')
        for i, program in enumerate(programs):
            (place / f'shown{i}.mjs').write_text(program)
            said = re.findall(r'^console\.log\(.*\); // (.*)$', program, re.M)
            assert said, f'{name}: a program that prints nothing'
            execute([lab.oldest, f'shown{i}.mjs'], place, lab.env).exact(0, '\n'.join([*said, '']))


# One line of the loader wrong each time: the probe that finds it. A fault of the loader that nothing here sees would
# leave these runs green without evidence.
FAULTS = [
    ('a part of a larger buffer is read from its start', 'ask(offset, value, [])', '0', 'L2.arguments'),
    ("a subclass's own word for its length", 'ask(length, value, [])', 'value.byteLength', 'L2.arguments'),
    ('a view without its bytes passes', '  ask(values, value, []);\n', '', 'L2.arguments'),
    ('any view passes', 'ask(kind, value, []) === "Uint8Array"', 'ArrayBuffer.isView(value)', 'L2.arguments'),
    ('this realm alone', 'ask(kind, value, []) === "Uint8Array"', 'value instanceof Uint8Array', 'L2.arguments'),
    ('no compiled module passes', '  WebAssembly.Module.exports(source); // a TypeError for all but a compiled module\n',
     '  throw new TypeError("bytes");\n', 'L1.source'),
    ('a half of a character is a text', 'if (size < 0) return null;', '', 'L2.decoder'),
    ('a character of three bytes counts two', 'size += 3;', 'size += 2;', 'L2.echo'),
    ('a character of two units counts three', 'size += 4;', 'size += 3;', 'L2.echo'),
    ('a character of two bytes ends at 0x7ff', 'unit < 0x800', 'unit < 0x7ff', 'L2.echo'),
    ('the high byte of an input first', 'text.charCodeAt(i), true', 'text.charCodeAt(i), false', 'L2.echo'),
    ('the high byte first', 'view.getUint16(i, true)', 'view.getUint16(i, false)', 'L2.utf16le'),
    ('the last units are lost', 'return text + String.fromCharCode(...codes);', 'return text;', 'L2.utf16le'),
    ('one block of units alone', 'text += String.fromCharCode(...codes);', 'text = String.fromCharCode(...codes);', 'L2.utf16le'),
    ('a leading U+FEFF is eaten', 'ignoreBOM: true', 'ignoreBOM: false', 'L4.answers'),
    ('bytes that are no text pass', 'fatal: true', 'fatal: false', 'L4.answers'),
    ('an answer past the end is cut', 'new Uint8Array(new Uint8Array(memory, place, size))',
     'new Uint8Array(memory.slice(place, place + size))', 'L4.answers'),
    ('an encoder that refuses', 'refuses && status === 1', 'status === 1', 'L4.answers'),
    ('an unknown status is an answer', 'if (status !== 0 && !refused)', 'if (false)', 'L4.answers'),
    ('no place is a place', 'if (place === 0) throw', 'if (false) throw', 'L4.answers'),
    ('a dead instance is used again', '    } catch (cause) {\n      live = large = undefined;', '    } catch (cause) {', 'L4.size'),
    ('a dead large instance is used again', 'live = large = undefined;', 'live = undefined;', 'L4.large'),
    ('a large memory is kept', 'if (memory.buffer.byteLength > KEPT) {', 'if (false) {', 'L4.large'),
    ('each large call makes an instance', 'large?.deref() ?? new', 'new', 'L4.large'),
    ('an error without its cause', ', { cause }', '', 'L4.answers'),
    ('an answer that can change', 'Object.freeze(', '((x) => x)(', 'L1.answer'),
    ("a module without the programs' calls passes", 'if (exported.get(name) !== is)', 'if (false)', 'L1.source'),
    ('a module with more programs passes', 'if (!needed.has(name))', 'if (false)', 'L1.source'),
    ('every program is the first one', '[name]: program }', '[programs[0][1]]: program }', 'L2.encoder'),
    ('the memory of an answer is borrowed', 'new Uint8Array(new Uint8Array(memory, place, size))',
     'new Uint8Array(memory, place, size)', 'L2.fresh'),
]


def faulty(build: Build, base: Path, old: str, new: str) -> Path:
    text = build.file('.mjs').read_text()
    same(text.count(old), 1, f'the loader holds {old!r}')
    base.mkdir()
    shutil.copyfile(build.file('.wasm'), base / 'pack.wasm')
    (base / 'pack.mjs').write_text(text.replace(old, new))
    return base / 'pack'


@case('N3.faults')
def control(lab: Lab, base: Path):
    missed = []
    for probe in sorted({probe for *_, probe in FAULTS}):
        node(lab, lab.node, base, [b.out / b.name for b in packs(lab)], probe)
    for i, (label, old, new, probe) in enumerate(FAULTS):
        files = [faulty(b, base / f'{i}-{b.out.name}', old, new) for b in packs(lab)]
        try:
            node(lab, lab.node, base, files, probe)
            missed.append(label)
        except AssertionError:
            pass
    assert not missed, f'faults that no probe finds: {missed}'


class Site(ThreadingHTTPServer):
    """Files by name, under a policy; what the page said."""
    daemon_threads = True

    def __init__(self, files: dict[str, bytes], policy: str):
        super().__init__(('127.0.0.1', 0), Answer)
        self.files, self.policy = files, policy
        self.lines: list[str] = []
        self.ended = threading.Event()


class Answer(BaseHTTPRequestHandler):
    TYPES = {'.html': 'text/html; charset=utf-8', '.mjs': 'text/javascript', '.json': 'application/json', '.wasm': 'application/wasm'}

    @property
    def site(self) -> Site:
        assert isinstance(self.server, Site)
        return self.server

    def reply(self, code: int, body: bytes = b'', kind: str = 'text/plain') -> None:
        self.send_response(code)
        for key, value in {'Content-Type': kind, 'Content-Length': str(len(body)), 'Cache-Control': 'no-store',
                           'Content-Security-Policy': self.site.policy, 'Cross-Origin-Opener-Policy': 'same-origin',
                           'Cross-Origin-Embedder-Policy': 'require-corp'}.items():
            self.send_header(key, value)
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self) -> None:
        name = self.path.lstrip('/')
        if name in self.site.files:
            self.reply(200, self.site.files[name], self.TYPES[Path(name).suffix or '.html'])
        else:
            self.reply(404)

    def do_POST(self) -> None:
        line = self.rfile.read(int(self.headers['Content-Length'])).decode()
        self.reply(204)
        if line == 'end':
            self.site.ended.set()
        else:
            self.site.lines.append(line)

    def log_message(self, format: str, *args) -> None:
        pass


PAGE = (b'<!doctype html><html lang="en"><meta charset="utf-8"><title>fvdep</title><body>'
        b'<script type="module" src="page.mjs"></script></body></html>')
QUIET = '''user_pref("app.update.enabled", false);
user_pref("browser.shell.checkDefaultBrowser", false);
user_pref("browser.startup.homepage_override.mstone", "ignore");
user_pref("datareporting.policy.dataSubmissionEnabled", false);
user_pref("network.captive-portal-service.enabled", false);
user_pref("network.connectivity-service.enabled", false);
user_pref("toolkit.telemetry.enabled", false);
'''


def browser(kind: str) -> str:
    """The program of a browser: named by the environment, else on PATH. None: a skip, + a failure where CI is set."""
    names = {'chrome': ('google-chrome', 'google-chrome-stable', 'chromium', 'chrome'), 'firefox': ('firefox',)}[kind]
    found = os.environ.get('FVDEP_' + kind.upper()) or next(filter(None, map(shutil.which, names)), None)
    if not found:
        assert 'CI' not in os.environ, f'no {kind} on this runner'
        raise Skip(f'no {kind} here')
    return found


def visit(kind: str, lab: Lab, files: dict[str, Path], only: list[str] | None = None, policy: str = STRICT) -> list[str]:
    """What the probes said in a page of their own."""
    content = {name: (HERE / name).read_bytes() for name in ('page.mjs', 'probes.mjs', 'reference.mjs', 'answers.mjs')}
    content |= {'': PAGE, 'answers.json': answers(lab).read_bytes(),
                'plan.json': json.dumps({'seed': str(lab.seed), 'paths': list(files), 'only': only}).encode()}
    for name, path in files.items():
        content |= {name + ext: path.with_name(path.name + ext).read_bytes() for ext in ('.wasm', '.mjs')}
    return browse(kind, content, policy)


def shown(kind: str, lab: Lab) -> None:
    """The lines for a page that the guide + the head of the loader show, as they stand, each in a page of its own."""
    b = sample(lab, 'launch')
    [guide] = [block for block in re.findall(r'^```js\n(.*?)^```$', (ROOT / 'docs/webassembly.md').read_text(), re.M | re.S) if 'fetch(' in block]
    lines = re.search(r'^// A browser: (const programs = .+?;)$', loader_text(b)[0], re.M | re.S)
    assert lines, 'no lines for a browser'
    head = f'import {{ instantiate }} from "./{b.name}.mjs";\n' + re.sub(r'\n// *', '\n', lines[1])
    tell = 'const tell = (line) => fetch("said", { method: "POST", body: line });\n'
    for name, program in (('base64', guide), (b.name, head)):
        page = ('<!doctype html><meta charset="utf-8"><title>fvdep</title><script>\n' + tell +
                'for (const kind of ["error", "unhandledrejection"])\n'
                '  addEventListener(kind, (e) => tell(String(e.message ?? e.reason)).then(() => tell("end")));\n'
                '</script><script type="module">\n' + program +
                '\nawait tell(programs["base64.encode"](new Uint8Array([77, 97, 110])));\nawait tell("end");\n</script>')
        content = {'': page.encode()} | {name + ext: b.file(ext).read_bytes() for ext in ('.mjs', '.wasm')}
        same(browse(kind, content, STRICT.replace("'self'", "'self' 'unsafe-inline'", 1)), ['TWFu'], f'the lines for a page over {name}.wasm')


def browse(kind: str, content: dict[str, bytes], policy: str) -> list[str]:
    """One page in a new browser: what it said."""
    program = browser(kind)
    site = Site(content, policy)
    threading.Thread(target=site.serve_forever, daemon=True).start()
    with tempfile.TemporaryDirectory(prefix='browser.', ignore_cleanup_errors=True) as profile, \
            open(Path(profile) / 'said', 'w+b') as said:
        home = Path(profile) / 'profile'
        home.mkdir()
        (home / 'user.js').write_text(QUIET)
        args = {'chrome': ['--headless=new', f'--user-data-dir={home}', '--no-first-run', '--no-default-browser-check',
                           '--disable-background-networking', '--disable-component-update'],
                'firefox': ['--headless', '--no-remote', '--profile', home]}[kind]
        child = subprocess.Popen([program, *args, f'http://127.0.0.1:{site.server_port}/'], env=os.environ | {'HOME': profile},
                                 stdin=subprocess.DEVNULL, stdout=said, stderr=said, start_new_session=True)
        try:
            ended = site.ended.wait(PAGE_BOUND)
        finally:
            os.killpg(child.pid, 9)
            child.wait()
            site.shutdown()
            site.server_close()
        said.seek(0)
        assert ended, f'{kind}: the page went quiet after {site.lines[-1:]}; the browser said {said.read()[-300:].decode(errors="replace")!r}'
    return site.lines


def everywhere(kind: str):
    @case('N3.' + kind)
    def page(lab: Lab, base: Path):
        builds = packs(lab)
        browser(kind)
        files = {b.out.name: b.out / b.name for b in builds}
        lines = visit(kind, lab, files)
        wrong = [line for line in lines if not line.startswith('OK ')]
        assert not wrong and len(lines) > 20, ' | '.join(wrong)[:900] or f'only {len(lines)} probes ran'
        # The page can say no: a faulty loader, one that no policy stopped.
        label, old, new, probe = FAULTS[7]
        broken = {b.out.name: faulty(b, base / b.out.name, old, new) for b in builds}
        lines = visit(kind, lab, broken, [probe])
        assert len(lines) == 1 and lines[0].startswith(probe + ': '), f'{label}: {lines}'
        policy = STRICT.replace(" 'wasm-unsafe-eval'", '')
        same(visit(kind, lab, files, ['L1.policy'], policy), ['OK L1.policy'], 'under a policy without WebAssembly')
        shown(kind, lab)


for engine in ('chrome', 'firefox'):
    everywhere(engine)


USER = {
    'launch': '''const text: string = programs["base64.encode"](new Uint8Array([1]));
const bytes: Uint8Array | null = programs["base64.decode_url"](text);
// @ts-expect-error a text is no input of an encoder
programs["base64.encode"](text);
// @ts-expect-error bytes are no input of a decoder
programs["base64.decode"](new Uint8Array(1));
// @ts-expect-error a decoder can refuse
const sure: Uint8Array = programs["base64.decode"](text);
// @ts-expect-error its programs stay
programs["base64.encode"] = () => "";
// @ts-expect-error no such program
programs["regexp.escape"];
export { bytes, sure };
''',
    'runs': '''const text: string = programs["regexp.escape"]("a");
// @ts-expect-error bytes are no input of it
programs["regexp.escape"](new Uint8Array(1));
export { text };
''',
}
TSC = ['--noEmit', '--strict', '--target', 'es2022', '--lib', 'es2022', '--module', 'nodenext', '--moduleResolution', 'nodenext',
       '--types', '']


def compiled(lab: Lab, base: Path, *args) -> None:
    res = execute([lab.tsc, *args], base, lab.env)
    assert res.rc == 0, ' | '.join(res.out.splitlines()[:4])[:500]


@case('L5.tsc')
def types(lab: Lab, base: Path):
    for kind, use in USER.items():
        b = sample(lab, kind)
        place = base / kind
        shutil.copytree(b.out, place)
        (place / 'user.mts').write_text(f'import {{ instantiate }} from "./{b.name}.mjs";\n'
                                        'const programs = instantiate(new Uint8Array(8));\n'
                                        '// @ts-expect-error a number is no module\ninstantiate(1);\n' + use)
        compiled(lab, place, *TSC, 'user.mts')


# What the loader may name beside the language itself. The compiler finds every other name: Node's, a page's.
NAMES = '''declare namespace WebAssembly {
  class Module { constructor(bytes: ArrayBuffer | Uint8Array); static exports(module: Module): { name: string; kind: string }[] }
  class Instance { constructor(module: Module); readonly exports: any }
}
declare class TextDecoder {
  constructor(label: "utf-8", options: { fatal: true; ignoreBOM: true });
  decode(bytes: Uint8Array): string;
}
declare class TextEncoder { encodeInto(text: string, bytes: Uint8Array): unknown }
'''
# Names of the language that it must not use: they compile text, read a clock or chance, or hold the host's byte order.
APART = re.compile(r'\b(?:eval|Function|Date|random|Atomics|SharedArrayBuffer|import|require|async|await|Promise|'
                   r'(?:Uint|Int|Float|BigInt|BigUint)(?:16|32|64)Array)\b')


@case('N4.lint')
def lint(lab: Lab, base: Path):
    for kind in ('launch', 'runs'):
        b = sample(lab, kind)
        _, code = loader_text(b)
        found = APART.search(code)
        assert not found, f'the loader uses {found[0]}'
        place = base / kind
        place.mkdir()
        (place / 'names.d.ts').write_text(NAMES)
        shutil.copyfile(b.file('.mjs'), place / 'loader.mjs')
        compiled(lab, place, '--noEmit', '--allowJs', '--checkJs', '--strict', 'false', '--target', 'es2022', '--lib', 'es2022',
                 '--module', 'nodenext', '--moduleResolution', 'nodenext', '--types', '', 'names.d.ts', 'loader.mjs')


@case('C4.pinned')
def pinned(lab: Lab, base: Path):
    """The bytes are the same on every host: the digest that one host wrote down."""
    text = (HERE / 'PINNED.tsv').read_text()
    now = ''.join(f"{kind}\t{' '.join(b.ids)}\t{digest(b.file('.wasm').read_bytes())}\n"
                  for (kind, _), b in zip(PACKS, packs(lab), strict=True))
    same(now, text, 'the pinned modules')
