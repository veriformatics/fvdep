"""The packages through the real tools (contracts docs/contracts/U28-packages.md B5, P3, K1 + U29-release.md C1), before the
blind suite reads the tarballs that this makes.
Usage: python3 -I tests/packages/projects.py --fvdep <program> --npm <program> --out <folder> | --released <folder> | --library <new directory>
--released = C1 alone, over the tarballs of a folder. --library = the library's repository made there, its place printed
(tools/update-packages.sh). One line per case, exit 1 = a failure: B5.notice (packages/NOTICE.md = what the
pinned toolchain says), C1.readme (README.md names the packages that npm does not hold yet), then of each package
P3.<directory> (`fvdep check` in its project: every module PROVEN, the committed lock current; `fvdep status`: DELIVERED),
K1.<directory> (the packer: the build = the committed record → the tarball in <folder>, its SHA-256 in the line) +
C1.<directory> (a version that npm holds already has the same contents here; a contract version that the project names +
this tree's feed retracts = a line NOTE, with --release FAIL).
The library = FVDEP_LIBRARY_URL where it is set; else the commit that the projects pin, out of this checkout's own history:
no network. A checkout without that commit (a probe's copy) takes it from the public repository."""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import re
import shutil
import sys
import tempfile
import time
import tomllib
from collections.abc import Callable, Iterator
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / 'packages')]
import pack  # noqa: E402 — the packer's own way to put a project together
import summary  # noqa: E402 — same
from tests.wasm.fixtures import FVDEP_HANG, execute, git, same  # noqa: E402 — siblings from this checkout under -I

NAMES = sorted(path.parent.name for path in (ROOT / 'packages').glob('*/package.json'))


def project(name: str) -> dict[str, bytes]:
    at = ROOT / 'packages' / name / 'proof'
    kept = {file: (at / file).read_bytes() for file in ('fvdep.toml', 'fvdep.lock')}
    return kept | pack.sources(tomllib.loads(kept['fvdep.toml'].decode()))


def library(at: Path) -> dict[str, str]:
    """A repository whose main ends at this checkout's HEAD, its objects borrowed; {} = the public one."""
    pins = {tomllib.loads(project(name)['fvdep.toml'].decode())['library']['commit'] for name in NAMES}
    chain = git(ROOT, 'rev-list', '--first-parent', 'HEAD').split()
    if not pins <= set(chain):
        return {}
    git(ROOT, 'init', '-q', '--bare', '--template=', '--initial-branch=main', str(at))
    (at / 'objects/info').mkdir(exist_ok=True)
    (at / 'objects/info/alternates').write_text(
        git(ROOT, 'rev-parse', '--path-format=absolute', '--git-path', 'objects') + '\n')
    git(at, 'update-ref', 'refs/heads/main', chain[0])
    return {'FVDEP_LIBRARY_URL': str(at)}


def judged(name: str, at: Path, fvdep: str, env: dict[str, str]) -> None:
    pack.put(at, project(name))
    modules = tomllib.loads((at / 'fvdep.toml').read_text())['modules']
    wanted = {f"{module}@{one['version']} {one['impl']}" for module, one in modules.items()}
    for command, word in (('check', 'PROVEN '), ('status', 'DELIVERED ')):
        lines = execute([fvdep, command], at, env, timeout=FVDEP_HANG).code(0).out.splitlines()
        same({line.removeprefix(word) for line in lines if line.startswith(word)}, wanted, f'fvdep {command}')
        if command == 'check':
            same(lines.count('  fvdep.lock: current'), len(wanted), 'receipts of the lock that are current')


def held() -> list[list[str]]:
    """The versions that npm holds."""
    return [line.split('\t') for line in (ROOT / 'packages/released.tsv').read_text().splitlines() if not line.startswith('#')]


def waiting() -> None:
    told = re.search(r'not on npm yet: ([^.]+)\.', ' '.join((ROOT / 'README.md').read_text().split()))
    names = {json.loads((ROOT / 'packages' / name / 'package.json').read_text())['name'] for name in NAMES}
    same(set(re.findall('`([^`]+)`', told[1] if told else '')), names - {row[0] for row in held()},
         'packages that README.md calls not on npm yet')


def standing(name: str, release: bool) -> list[str]:
    """A contract version that the package names, retracted in this tree's feed: red for a release alone, for no notice waits for
    a package."""
    modules = tomllib.loads((ROOT / 'packages' / name / 'proof/fvdep.toml').read_text())['modules']
    return [f"{'FAIL' if release else 'NOTE'} C1.{name}: {notice['id']}@{notice['version']} is retracted ({notice['reason']}): "
            'the package needs a version without it'
            for notice in json.loads((ROOT / 'lifecycle-v1.json').read_text())['notices']
            if modules.get(notice['id'], {}).get('version') == notice['version']]


def released(archive: Path) -> None:
    about = summary.about(archive)
    for name, version, contents, *_ in held():
        if (name, version) == (about['name'], about['version']) and contents != pack.contents(archive):
            raise AssertionError(f'npm holds {name}@{version} with other contents: raise the version in package.json')


def case(name: str, act: Callable[[], str | None]) -> str:
    start = time.monotonic()
    try:
        said = act()
    except Exception as cause:
        return f'FAIL {name}: ' + ' '.join((str(cause) or type(cause).__name__).split())[:600]
    return f'PASS {name} {time.monotonic() - start:.0f} s' + (f' {said}' if said else '')


def main() -> int:
    ask = argparse.ArgumentParser()
    for option in ('--fvdep', '--npm', '--out', '--released', '--library'):
        ask.add_argument(option)
    ask.add_argument('--release', action='store_true')
    asked = ask.parse_args()
    if asked.library:
        print(library(Path(asked.library)).get('FVDEP_LIBRARY_URL', ''))
        return 0
    if asked.released:
        kept = {archive.name.removeprefix('veriformatics-').rpartition('-')[0]: archive for archive in sorted(Path(asked.released).glob('*.tgz'))}
        lines = [case('C1.readme', waiting)]
        for name, archive in kept.items():
            lines += [case(f'C1.{name}', lambda archive=archive: released(archive)), *standing(name, asked.release)]
        print('\n'.join(lines))
        return int(not kept or any(line.startswith('FAIL ') for line in lines))
    if not (asked.fvdep and asked.npm and asked.out):
        ask.error('--fvdep, --npm + --out, or --released, or --library')
    fvdep, npm = (os.path.abspath(shutil.which(program) or program) for program in (asked.fvdep, asked.npm))

    def one(name: str, tmp: Path, env: dict[str, str]) -> Iterator[str]:
        yield case(f'P3.{name}', lambda: judged(name, tmp / name, fvdep, env))
        packer = [sys.executable, '-I', ROOT / 'packages/pack.py', name, '--fvdep', fvdep, '--npm', npm, '--out', asked.out]
        made = case(f'K1.{name}', lambda: execute(packer, ROOT, env, timeout=FVDEP_HANG).code(0).out.strip())
        yield made
        if made.startswith('PASS '):
            yield case(f'C1.{name}', lambda: released(Path(asked.out) / made.split()[-1]))
        yield from standing(name, asked.release)

    lines = [case('B5.notice', lambda: execute([sys.executable, '-I', ROOT / 'packages/notice.py'], ROOT, dict(os.environ)).code(0).out),
             case('C1.readme', waiting)]
    print('\n'.join(lines), flush=True)
    with tempfile.TemporaryDirectory(prefix='packages-projects.') as scratch:
        tmp = Path(scratch)
        env = os.environ | {'FVDEP_CACHE': str(tmp / 'cache')}
        if not env.get('FVDEP_LIBRARY_URL'):
            env |= library(tmp / 'library.git')
        with concurrent.futures.ThreadPoolExecutor(len(NAMES)) as pool:
            for done in pool.map(lambda name: list(one(name, tmp, env)), NAMES):
                print('\n'.join(done), flush=True)
                lines += done
    return int(any(line.startswith('FAIL ') for line in lines))


if __name__ == '__main__':
    sys.exit(main())
