"""U28 A + T2 to T4: the consumer runs only installed files, not the packer's inputs."""

import base64
import json
import os
import re
import signal
import subprocess
import tempfile
import threading
import urllib.parse
from pathlib import Path

from tests.packages.archive import INDEXES, archive, embedded, members, module_hash
from tests.packages.harness import HERE, OPS, SCOPE, Lab
from tests.wasm.engines import PAGE_BOUND, QUIET, Answer, Site, browser
from tests.wasm.fixtures import canon, digest, same

ENTRY = {
    'esm': '''import escape from "@veriformatics/regexp-escape";
import * as base64 from "@veriformatics/base64";
export default {escape, base64};
''',
    'cjs': '''module.exports = {escape: require("@veriformatics/regexp-escape"),
  base64: require("@veriformatics/base64")};
''',
}
STRICT = "default-src 'none'; script-src 'self'"
TSC = ['--noEmit', '--strict', '--target', 'es2022', '--lib', 'es2022', '--typeRoots', './no-types']


def types(lab: Lab, mode: str) -> None:
    dest = lab.installed
    files = ['consumer.mts', 'consumer.cts']
    for name in files:
        (dest / name).write_text((HERE / name).read_text() + (HERE / 'uses.ts').read_text())
    module = 'preserve' if mode == 'bundler' else mode
    lab.run([lab.tsc, *TSC, '--module', module, '--moduleResolution', mode, *files], dest)


def bundle(lab: Lab, target: str) -> None:
    for kind, text in ENTRY.items():
        source = 'user.' + ('mjs' if kind == 'esm' else 'cjs')
        output = lab.consumer / f'{target}-{kind}.mjs'
        if not output.exists():
            (lab.consumer / source).write_text(text)
            lab.run([lab.esbuild, source, '--bundle', '--minify', '--format=esm', '--platform=' + target,
                     '--outfile=' + output.name], lab.consumer)


def versions(lab: Lab) -> None:
    # A legal Wasm custom section: different bytes, same answers. Cross the old record before updating it.
    paths = []
    for pkg in OPS:
        data = members(lab.archive(pkg), modes=False)
        old = embedded(data['index.mjs'])
        new = old + b'\x00\x04\x03two'
        for name in INDEXES:
            data[name] = data[name].replace(base64.b64encode(old), base64.b64encode(new))
        assert embedded(data['index.mjs']) == new, 'second copy unchanged'
        try:
            module_hash(pkg, data)
        except AssertionError as exc:
            assert 'module digest' in str(exc), str(exc)
        else:
            raise AssertionError('accepted bytes with the other record')
        record = pkg + '.wasm.json'
        data[record] = canon(json.loads(data[record]) | {'wasm': digest(new)}) + b'\n'
        about = json.loads(data['package.json'])
        line, _, last = about['version'].rpartition('.')
        later = f'{line}.{int(last) + 1}'
        data['package.json'] = json.dumps(about | {'version': later}).encode()
        target = lab.root / f'veriformatics-{pkg}-{later}.tgz'
        archive(target, data)
        paths.append(target)
    dest = lab.install(lab.consumer / 'second', paths)
    (dest / 'use.mjs').write_text(ENTRY['esm'].replace('export default {escape, base64}',
                                                       'export const api = {escape, ...base64}'))


def node(lab: Lab, case: str) -> None:
    if case == 'T2.bundle':
        bundle(lab, 'node')
    if case == 'T4.versions':
        versions(lab)
    mode = 'answers' if case.startswith('A.node.') else case.split('.')[-1]
    engines = [lab.oldest if 'oldest' in case else lab.node] if mode == 'answers' else [lab.oldest, lab.node]
    flag = ['--no-experimental-require-module'] if case.endswith('-flag') else []
    for program in engines:
        result = lab.run([program, *flag, 'node.mjs', mode, str(lab.seed)], lab.consumer)
        same(result.out, 'OK ' + mode + '\n', program.parent.parent.name + ' probe')


class Page(Answer):
    def do_GET(self) -> None:
        if self.path.startswith('/result?'):
            answer = urllib.parse.unquote(self.path.partition('?')[2])
            self.site.lines.append(answer)
            self.reply(200, b'done', 'text/html')
            self.site.ended.set()
        else:
            super().do_GET()


def visit(program: str, kind: str, files: dict[str, bytes], policy: str) -> None:
    # Reuse U21's COOP/COEP + loopback server. Its POST channel requires connect-src; use navigation instead.
    with Site(files, policy) as site, tempfile.TemporaryDirectory(prefix='npm-page.', ignore_cleanup_errors=True) as profile:
        site.RequestHandlerClass = Page
        home = Path(profile) / 'home'
        home.mkdir()
        (home / 'user.js').write_text(QUIET)
        args = (['--headless', '--no-remote', '--profile', home] if kind == 'firefox' else
                ['--headless=new', '--no-first-run', '--disable-background-networking', '--disable-component-update',
                 '--no-default-browser-check', '--user-data-dir=' + str(home)])
        with (home / 'log').open('w+b') as log:
            proc = subprocess.Popen([program, *args, f'http://127.0.0.1:{site.server_port}/'],
                                    env=os.environ | {'HOME': profile}, start_new_session=True,
                                    stdin=subprocess.DEVNULL, stdout=log, stderr=log)
            worker = threading.Thread(target=site.serve_forever, daemon=True)
            worker.start()
            try:
                for _ in range(PAGE_BOUND):
                    if site.ended.wait(1) or proc.poll() is not None:
                        break
            finally:
                if proc.poll() is None:
                    os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                site.shutdown()
                worker.join()
            log.seek(0)
            assert site.ended.is_set(), f'{kind}: no result; {log.read()[-500:].decode(errors="replace")}'
        same(site.lines, ['OK'], kind + ' ' + policy)


def shown(lab: Lab, program: str, kind: str) -> None:
    """The page that each README shows, as it stands: what it puts on the page = what its comment says."""
    for pkg in OPS:
        [block] = re.findall(r'^```html\n(.*?)^```$', members(lab.archive(pkg), modes=False)['README.md'].decode(), re.M | re.S)
        [text] = re.findall(r'; // (.+)$', block, re.M)
        name = 'node_modules/' + SCOPE + pkg + '/index.mjs'
        tell = (f'<script type="module">\nconst text = document.body.innerText.trim();\nlocation.replace("/result?" + '
                f'encodeURIComponent(text === {json.dumps(text)} ? "OK" : "the page of the README shows " + text));\n</script>')
        visit(program, kind, {'': ('<!doctype html><meta charset="utf-8"><body>\n' + block + tell).encode(),
                              name: (lab.consumer / name).read_bytes()},
              "default-src 'none'; script-src 'self' 'unsafe-inline' 'wasm-unsafe-eval'")


def page(lab: Lab, kind: str) -> None:
    program = browser(kind)
    bundle(lab, 'browser')
    files = {path.name: path.read_bytes() for path in lab.consumer.glob('*.mjs')}
    for pkg in OPS:
        name = 'node_modules/' + SCOPE + pkg + '/index.mjs'
        files[name] = (lab.consumer / name).read_bytes()
    files[''] = b'<!doctype html><meta charset=utf-8><script type=module src="start.mjs"></script>'
    files['start.mjs'] = (b"try { await import('./page.mjs'); } catch (error) { "
                          b"location.replace('/result?' + encodeURIComponent(String(error))); }")
    for allowed in (True, False):
        files['config.mjs'] = f'export const seed = "{lab.seed}", allowed = {json.dumps(allowed)};'.encode()
        visit(program, kind, files, STRICT + (" 'wasm-unsafe-eval'" if allowed else ''))
    shown(lab, program, kind)
