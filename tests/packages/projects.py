"""The packages through the real tools (contract docs/contracts/U28-packages.md B5, P3, K1), before the blind suite reads the
tarballs that this makes. Usage: python3 -I tests/packages/projects.py --fvdep <program> --npm <program> --out <folder>
One line per case, exit 1 = a failure: B5.notice (packages/NOTICE.md = what the pinned toolchain says), then of each package
P3.<directory> (`fvdep check` in its project: every module PROVEN, the committed lock current; `fvdep status`: DELIVERED)
+ K1.<directory> (the packer: the build = the committed record → the tarball in <folder>).
The library = the commit that the projects pin, out of this checkout's own history: no network. A checkout without that
commit (a probe's copy) takes it from the public repository."""

from __future__ import annotations

import argparse
import concurrent.futures
import os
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


def case(name: str, act: Callable[[], object]) -> str:
    start = time.monotonic()
    try:
        act()
    except Exception as cause:
        return f'FAIL {name}: ' + ' '.join((str(cause) or type(cause).__name__).split())[:600]
    return f'PASS {name} {time.monotonic() - start:.0f} s'


def main() -> int:
    ask = argparse.ArgumentParser()
    for option in ('--fvdep', '--npm', '--out'):
        ask.add_argument(option, required=True)
    asked = ask.parse_args()
    fvdep, npm = (os.path.abspath(shutil.which(program) or program) for program in (asked.fvdep, asked.npm))

    def one(name: str, tmp: Path, env: dict[str, str]) -> Iterator[str]:
        yield case(f'P3.{name}', lambda: judged(name, tmp / name, fvdep, env))
        packer = [sys.executable, '-I', ROOT / 'packages/pack.py', name, '--fvdep', fvdep, '--npm', npm, '--out', asked.out]
        yield case(f'K1.{name}', lambda: execute(packer, ROOT, env, timeout=FVDEP_HANG).code(0))

    lines = [case('B5.notice', lambda: execute([sys.executable, '-I', ROOT / 'packages/notice.py'], ROOT, dict(os.environ)).code(0))]
    print(lines[0], flush=True)
    with tempfile.TemporaryDirectory(prefix='packages-projects.') as scratch:
        tmp = Path(scratch)
        env = os.environ | {'FVDEP_CACHE': str(tmp / 'cache')} | library(tmp / 'library.git')
        with concurrent.futures.ThreadPoolExecutor(len(NAMES)) as pool:
            for done in pool.map(lambda name: list(one(name, tmp, env)), NAMES):
                print('\n'.join(done), flush=True)
                lines += done
    return int(any(line.startswith('FAIL ') for line in lines))


if __name__ == '__main__':
    sys.exit(main())
