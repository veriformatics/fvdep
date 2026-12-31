"""D: statements with exact words, named package files and executable examples. Humans judge the prose."""

import re
import shlex
import shutil
import subprocess
from pathlib import Path

from tests.packages.archive import members
from tests.packages.harness import ARITHMETIC, OPS, SCOPE, Lab
from tests.wasm.fixtures import HOST_HANG, ROOT, same

TICK = chr(96)
FENCES = re.compile(r'^[ \t]*' + TICK * 3 + r'([^\n]*)\n(.*?)^[ \t]*' + TICK * 3 + r'[ \t]*$', re.M | re.S)
FILES = re.compile(r'(?<![\w.\-/])(?:[\w@.\-/]+/)?(?:[\w.\-]+\.(?:js|[mc]js|[mc]ts|json|toml|lock|lean|md)|LICENSE)\b')


def names(pkg: str, readme: str, paths: set[str]) -> None:
    for match in FILES.finditer(readme):
        path = match[0].removeprefix('./').removeprefix('node_modules/').removeprefix(SCOPE + pkg + '/')
        # Files a replay creates are not claims about the contents of the tarball.
        if Path(path).name in ('Node.js', 'node.js', pkg + '.mjs', pkg + '.d.mts') or path.startswith(('http:', 'https:')):
            continue
        if path.startswith('/'):
            path = path[1:]
        if path in paths or ('/' not in path and 'proof/' + path in paths):
            continue
        if Path(path).name == 'index.mjs' and path.endswith('/index.mjs'):
            continue  # The browser example can mount the package under another address.
        if path.endswith('.wasm.json') and Path(path).name == pkg + '.wasm.json':
            continue
        raise AssertionError(f'{pkg} README names absent file {path}')


def commands(lab: Lab, pkg: str, block: str, folder: Path) -> None:
    subprocess.run(['bash', '-n'], input=block.encode(), cwd=folder, check=True, capture_output=True, timeout=HOST_HANG)
    for line in block.replace('\\\n', ' ').splitlines():
        argv = shlex.split(line, comments=True)
        if not argv:
            continue
        cmd, *args = argv
        if cmd == 'npm':
            assert args[0] in ('i', 'install'), f'unexpected npm command: {line}'
            archive = lab.archive(pkg)
            package = {SCOPE + pkg, SCOPE + pkg + '@' + archive.stem.rpartition('-')[2]}
            assert package & set(args), f'wrong install: {line}'
            # Resolve the package argument locally, as the registry cannot be an input of this suite.
            resolved = [archive if x in package else x for x in args]
            lab.run([lab.npm, *resolved, '--offline', '--ignore-scripts', '--no-audit', '--no-fund'], folder)
        elif cmd == 'cd':
            assert len(args) == 1, f'bad directory: {line}'
            folder = (folder / args[0]).resolve()
            assert folder.is_relative_to(lab.installed) and folder.is_dir(), f'bad directory: {line}'
        elif cmd == 'cp':
            assert args[:1] == ['-r'] and len(args) == 3, f'unexercised copy: {line}'
            source, target = ((folder / x).resolve() for x in args[1:])
            assert source.is_dir() and target.is_relative_to(lab.installed), f'bad copy: {line}'
            shutil.copytree(source, target)
        elif cmd == 'fvdep':
            # The proof replay itself is P3. Check what the shown command asks the reader to replay.
            for flag in ('--project', '--out', '--name'):
                if flag in args:
                    i = args.index(flag)
                    assert i + 1 < len(args), f'missing {flag} argument'
                    del args[i:i+2]
            assert args and args[0] in ('check', 'status', 'build-wasm', 'trust', '--version'), line
            if args[0] == 'build-wasm':
                same(sorted(args[1:]), list(OPS[pkg]), 'rebuild ids')
        elif cmd == 'node' and args[:1] in (['-e'], ['--eval']):
            lab.run([lab.node, *args], folder)
        else:
            raise AssertionError('unexercised README command: ' + line)


def blocks(lab: Lab, pkg: str, readme: str) -> None:
    dest = lab.installed
    found = FENCES.findall(readme)
    assert len(found) and 2 * len(found) == readme.count(TICK * 3), 'missing or unmatched README fence'
    prose = FENCES.sub('', readme)
    for command in re.findall(TICK + r'((?:fvdep|npm|cd|node) [^' + TICK + r'\n]+)' + TICK, prose):
        if command.startswith(('fvdep check', 'fvdep status', 'fvdep trust', 'npm install ', 'npm i ', 'cd ', 'node -e ')):
            commands(lab, pkg, command, dest)
    shown = set()
    for i, (lang, body) in enumerate(found):
        file = f'{pkg}-example-{i}'
        if lang in ('sh', 'bash', 'shell', 'console') or body.startswith(('npm ', 'fvdep ', 'cd ')):
            commands(lab, pkg, body, dest)
            continue
        if lang == 'html':
            parts = re.findall(r'<script\b[^>]*>(.*?)</script>', body, re.S | re.I)
            assert parts and any(parts), 'HTML example without a program'
            body = '\n'.join(parts)
        if lang in ('ts', 'typescript', 'mts', 'cts'):
            path = file + ('.cts' if 'require(' in body else '.mts')
            (dest / path).write_text(body)
            lab.run([lab.tsc, '--strict', '--target', 'es2022', '--module', 'nodenext', '--noEmit', path], dest)
            continue
        assert lang in ('js', 'javascript', 'mjs', 'cjs', 'html', ''), f'untested README block {lang}'
        common = 'require(' in body
        page = 'index.mjs' in body or lang == 'html'
        shown.add('page' if page else 'require' if common else 'import')
        path = file + ('.cjs' if common else '.mjs')
        (dest / path).write_text(body)
        if page:
            # Address imports can use a site's own mount point. Give tsc that module's real declaration.
            mounts = re.findall(r'''(?:from\s+|import\s*\()\s*["']([^"']*index\.mjs)["']''', body)
            assert mounts, 'page example does not load index.mjs'
            declaration = dest / (file + '.d.ts')
            source = dest / 'node_modules' / SCOPE / pkg / 'index.d.mts'
            declaration.write_text('declare module "*index.mjs" {\n' + source.read_text().replace('declare ', '') + '\n}\n')
            lab.run([lab.tsc, '--noEmit', '--checkJs', '--target', 'es2022', '--module', 'preserve',
                     '--moduleResolution', 'bundler', path, declaration.name], dest)
        else:
            lab.run([lab.oldest, path], dest)
    same(shown, {'import', 'require', 'page'}, pkg + ' README programs')


def docs(lab: Lab, case: str) -> None:
    for pkg in OPS:
        data = members(lab.archive(pkg), modes=False)
        readme = data['README.md'].decode()
        if case == 'D.words':
            assert ARITHMETIC in ' '.join(readme.split()), pkg + ' README: missing U27 O1 sentences'
        elif case == 'D.files':
            names(pkg, readme, set(data))
        elif case == 'D.measurements':
            prose = FENCES.sub('', readme)
            rulings = (ROOT / 'docs/rulings/U28.md').read_text()
            number = r'(?<![\d.])\d[\d,]*(?:\.\d+)?\s*(?:[KMGTk]i?B|bytes?|ns|[µμu]s|ms|seconds?|minutes?)\b'
            for match in re.finditer(number, prose):
                assert match[0] in rulings, f'{pkg} README: no measurement record for {match[0]}'
        else:
            blocks(lab, pkg, readme)
