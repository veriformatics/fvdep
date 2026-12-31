"""Executable control for K. Uses only its copy's inputs and its two supplied programs."""

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import tomllib

ROOT = Path(__file__).resolve().parents[1]
BUG = os.getenv('PACKAGE_BUG', '')


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def check(condition: bool, fault: str) -> None:
    if not condition and BUG != fault:
        raise ValueError(fault + ' differs')


def verify(tarball: Path, expected: dict[str, bytes]) -> None:
    seen = set()
    with tarfile.open(tarball, 'r:gz') as archive:
        for member in archive:
            key = member.name.removeprefix('package/')
            check(key not in seen, 'duplicate')
            check(key in expected, 'extra')
            if key not in expected:
                continue
            seen.add(key)
            check(member.mode == 0o644, 'mode')
            check(member.isfile(), 'link')
            if member.isfile():
                f = archive.extractfile(member)
                check(f is not None and f.read() == expected[key], 'content')
    check(seen == expected.keys(), 'ignore')


def pack(args, tmp: Path) -> None:
    name = args.name
    src = ROOT / 'packages' / name
    pkg = json.loads((src / 'package.json').read_text())
    project, made, assembled = tmp / 'project', tmp / 'made', tmp / 'package'
    shutil.copytree(src / 'proof', project)
    spec = tomllib.loads((project / 'fvdep.toml').read_text())['modules']
    for module in spec.values():
        for path in module['impl_modules'] + module['proof_modules']:
            file = path.replace('.', '/') + '.lean'
            (project / file).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / 'steps' / file, project / file)
    if args.write:
        subprocess.run([args.fvdep, 'lock'], cwd=project, check=True)
    result = subprocess.run([args.fvdep, 'build-wasm', *spec, '--name', name, '--out', made], cwd=project)
    if result.returncode:
        if BUG == 'delivery':
            return
        raise ValueError('module not delivered')
    record = name + '.wasm.json'
    fresh = json.loads((made / record).read_text())
    if args.write:
        shutil.copyfile(project / 'fvdep.lock', src / 'proof/fvdep.lock')
        if BUG != 'write':
            shutil.copyfile(made / record, src / record)
    else:
        committed = json.loads((src / record).read_text())
        committed['built'] = fresh['built']
        if BUG == 'receipt':
            committed['modules'] = fresh['modules']
        check(committed == fresh, 'record')
    for key, ext in (('wasm', '.wasm'), ('types', '.d.mts'), ('loader', '.mjs')):
        check(sha((made / (name + ext)).read_bytes()) == fresh[key], key)
    assembled.mkdir()
    for path in ('package.json', 'NOTICE.md', 'README.md', 'index.d.mts', 'index.d.cts', record):
        shutil.copyfile(src / path, assembled / path)
    shutil.copyfile(ROOT / 'LICENSE', assembled / 'LICENSE')
    shutil.copytree(project, assembled / 'proof')
    content = (made / (name + '.mjs')).read_text().splitlines(keepends=True)
    while content[0].startswith('//'):
        content.pop(0)
    loader = ''.join(content).replace('export function instantiate', 'function instantiate')
    b64 = base64.b64encode((made / (name + '.wasm')).read_bytes()).decode()
    head = f"// {pkg['name']}@{pkg['version']}. See README.md for the proof.\n"
    body = loader + f'const encoded = "{b64}";\n' + (src / 'glue.js').read_text()
    if name == 'base64':
        value = '{ encode, encodeUrl, decode, decodeUrl }'
        esm = 'export ' + value
    else:
        value = 'escapeStringRegexp'
        esm = 'export default ' + value
    (assembled / 'index.mjs').write_text(head + body + esm + ';\n')
    (assembled / 'index.cjs').write_text(head + '"use strict";\n' + body + 'module.exports = ' + value + ';\n')
    expected = {}
    for path in assembled.rglob('*'):
        if path.is_file():
            path.chmod(0o644)
            expected[path.relative_to(assembled).as_posix()] = path.read_bytes()
    flags = ['--ignore-scripts'] if BUG == 'pack' else ['--offline', '--ignore-scripts']
    subprocess.run([args.npm, 'pack', *flags], cwd=assembled, check=True, stdout=subprocess.DEVNULL)
    [ball] = assembled.glob('*.tgz')
    verify(ball, expected)
    if BUG == 'umask':
        with ball.open('ab') as f:
            f.write(bytes([ORIGINAL_MASK]))
    args.out.mkdir(exist_ok=True)
    shutil.copyfile(ball, args.out / ball.name)
    print(sha(ball.read_bytes()))


if __name__ == '__main__':
    cli = argparse.ArgumentParser()
    cli.add_argument('name')
    cli.add_argument('--out', type=Path, required=True)
    cli.add_argument('--npm', required=True)
    cli.add_argument('--fvdep', required=True)
    cli.add_argument('--write', action='store_true')
    ORIGINAL_MASK = os.umask(0o022)
    try:
        with tempfile.TemporaryDirectory() as directory:
            pack(cli.parse_args(), Path(directory))
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        print(exc, file=sys.stderr)
        sys.exit(1)
