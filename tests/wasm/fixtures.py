"""Consumer projects, with isolated local library and cache. Lock a template once, copy to mutate."""

import fcntl
import hashlib
import json
import os
import pickle
import shutil
import stat
import subprocess
import sys
import time
import tomllib
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LAUNCH = ROOT / 'examples/launch'
LIB = ('lakefile.lean', 'lean-toolchain', 'index.json', 'lifecycle-v1.json', 'Fvdep.lean',
       'FvdepPreview.lean', 'FvdepProofs.lean', 'Fvdep', 'FvdepPreview', 'FvdepProofs')
ENC, URL, DEC, DURL, ESC = 'base64.encode', 'base64.encode_url', 'base64.decode', 'base64.decode_url', 'regexp.escape'
FOUR = (ENC, DURL, URL, DEC)
PAIR = (URL, ENC)
STEP = 'Steps.Regexp.Escape.V2_0_0.Runs'
SHAPE = {ENC: 'Fvdep.Abi.V1_0_0.encoder', URL: 'Fvdep.Abi.V1_0_0.encoder',
         DEC: 'Fvdep.Abi.V1_0_0.decoder', DURL: 'Fvdep.Abi.V1_0_0.decoder', ESC: 'Fvdep.Abi.V1_1_0.utf16le'}
THIRD = 'Fvdep.Abi.V1_0_1.reversed'
KINDS = {'launch': FOUR, 'reverse': PAIR, 'collision': PAIR, 'runs': (ESC,), 'other': (ENC,)}
GUARD = '.fvdep-wasm.lock'
C_GUARD = '.fvdep-build.lock'
LOCK, MANIFEST = 'fvdep.lock', 'fvdep.toml'
FVDEP_HANG, HOST_HANG = 3600, 300


class Skip(Exception):
    """A case that this host cannot run: named, never counted as passed."""


def canon(value: object) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode()


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def same(got, want, what: str) -> None:
    if got == want:
        return
    if isinstance(got, set) and isinstance(want, set):
        raise AssertionError(f'{what}: missing {sorted(want-got)}, extra {sorted(got-want)}')
    if isinstance(got, dict) and isinstance(want, dict):
        same(set(got), set(want), what + ' keys')
        for key in sorted(want):
            same(got[key], want[key], f'{what}.{key}')
    if isinstance(got, str) and isinstance(want, str):
        for i, (a, b) in enumerate(zip(got.splitlines(True), want.splitlines(True), strict=False), 1):
            if a != b:
                what, got, want = f'{what} line {i}', a, b
                break
    raise AssertionError(f'{what}: got {str(got)[:200]!r}, expected {str(want)[:200]!r}')


@dataclass(frozen=True)
class Result:
    command: str
    rc: int
    out: str
    err: str
    start: int
    end: int

    def code(self, n: int) -> 'Result':
        assert self.rc == n, f'{self.command} exit {self.rc}, expected {n}: {(self.err or self.out)[:300]}'
        return self

    def exact(self, n: int, out: str = '', err: str = '') -> None:
        self.code(n)
        same(self.err, err, f'{self.command} stderr')
        same(self.out, out, f'{self.command} stdout')


def execute(args, cwd: Path, env: dict[str, str], *, pipe: bool = False, timeout: int = HOST_HANG) -> Result:
    # A pipe with no reader before exec: deterministic EPIPE, unlike head or closing fd 1 (`2).
    output = subprocess.PIPE
    if pipe:
        reader, output = os.pipe()
        os.close(reader)
    try:
        start = int(time.time())
        proc = subprocess.run(args, cwd=cwd, env=env, stdin=subprocess.DEVNULL, stdout=output,
                              stderr=subprocess.PIPE, timeout=timeout, text=False)
        argv = args[3:] if args[1:2] == ['-I'] else args[1:]
        return Result(' '.join(map(str, argv)), proc.returncode, (proc.stdout or b'').decode(),
                      proc.stderr.decode(), start, int(time.time()))
    finally:
        if pipe:
            os.close(output)


def tree(root: Path, skip: Path | None = None) -> dict:
    """Presence + mode + bytes. Never follow links or read special files."""
    result = {}
    if os.path.lexists(root):
        for path in [root, *root.rglob('*')]:
            if skip is not None and path.is_relative_to(skip):
                continue
            mode = path.lstat().st_mode
            value = (digest(path.read_bytes()) if stat.S_ISREG(mode) else
                     os.readlink(path) if stat.S_ISLNK(mode) else None)
            result[str(path.relative_to(root))] = (mode, value)
    return result


def unchanged(before: dict, root: Path, skip: Path | None = None) -> None:
    after = tree(root, skip)
    changed = sorted(k for k in before.keys() | after.keys() if before.get(k) != after.get(k))
    assert not changed, f'{root.name} changed: {changed[:6]}'


def git(repo: Path, *args: str) -> str:
    env = {f'GIT_{role}_{key}': value for role in ('AUTHOR', 'COMMITTER')
           for key, value in [('NAME', 'Wasm tests'), ('EMAIL', 'wasm@example.invalid'),
                              ('DATE', '2000-01-01T00:00:00Z')]}
    env.update(PATH=os.environ['PATH'], GIT_CONFIG_GLOBAL='/dev/null', GIT_CONFIG_NOSYSTEM='1')
    return execute(['git', '-c', 'maintenance.auto=false', '-c', 'core.hooksPath=/dev/null',
                    '-c', 'commit.gpgSign=false', *args], repo, env).code(0).out.strip()


def commit(repo: Path) -> str:
    git(repo, 'add', '.')
    git(repo, 'commit', '-qm', 'Temporary test snapshot')
    return git(repo, 'rev-parse', 'HEAD')


def source(directory: Path, module: str) -> Path:
    path = directory / (module.replace('.', '/') + '.lean')
    path.parent.mkdir(parents=True, exist_ok=True)
    return path


def entry(module: str, function: str, *, version: str = '1.0.0') -> dict:
    return dict(version=version, shape='abi', impl_modules=[module], proof_modules=[module + 'Proof'],
                impl=function, proof=module + 'Proof.correct')


def manifest(project: Path, pin: str, entries: dict) -> None:
    text = f'schema = 1\n[library]\ncommit = "{pin}"\n'
    for op, spec in entries.items():
        text += f'\n[modules."{op}"]\n'
        text += ''.join(f'{k} = {json.dumps(v)}\n' for k, v in spec.items())
    (project / MANIFEST).write_text(text)


def operation(project: Path, mod: str, name: str, spec: str, shape: str) -> None:
    # Separate declaration modules let the two closures reach the same public C name in R5.
    (project / f'{mod}.lean').write_text(
        f'import {spec.rsplit(".", 1)[0]}\nimport {shape.rsplit(".", 1)[0]}\n'
        f'def {name} : ByteArray → ByteArray := {shape} {spec}\n')
    (project / f'{mod}Proof.lean').write_text(
        f'import {mod}\ntheorem {mod}Proof.correct : @{name} = {shape} @{spec} := rfl\n')


def make(project: Path, pin: str, kind: str) -> None:
    project.mkdir()
    if kind == 'launch':
        shutil.copytree(LAUNCH / 'Launch', project / 'Launch')
        entries = tomllib.loads((LAUNCH / 'fvdep-abi.toml').read_text())['modules']
    elif kind == 'runs':
        proof = STEP.replace('Steps.', 'StepsProof.')
        helpers = [proof, 'StepsProof.Regexp.Units']
        for mod in [STEP, *helpers]:
            shutil.copyfile(ROOT / 'steps' / (mod.replace('.', '/') + '.lean'), source(project, mod))
        entries = {ESC: dict(version='2.0.0', shape='abi', impl_modules=[STEP], proof_modules=helpers,
                             impl=STEP + '.escape', proof=proof + '.escape')}
    elif kind == 'other':
        operation(project, 'Third', 'third', 'Fvdep.Base64.Encode.V1_0_1.encode', THIRD)
        entries = {ENC: entry('Third', 'third', version='1.0.1')}
    else:
        assert kind in {'reverse', 'collision'}
        entries = {}
        for op, mod, name, stem, func in [(URL, 'Url', 'alpha', 'EncodeUrl', 'encodeUrl'),
                                           (ENC, 'Std64', 'zulu', 'Encode', 'encode')]:
            if kind == 'collision':
                name = 'clash'
            operation(project, mod, name, f'Fvdep.Base64.{stem}.V1_0_0.{func}', SHAPE[op])
            entries[op] = entry(mod, name)
    manifest(project, pin, entries)


def extend(repo: Path) -> None:
    """U9 'cross.unsupported-shape' library: same C type, different ABI constant."""
    spec, abi = 'Fvdep.Base64.Encode.V1_0_1', THIRD.rsplit('.', 1)[0]
    row = 'Fvdep.Registry.Base64.Encode.V1_0_1'
    proof = row.replace('Fvdep.', 'FvdepProofs.')
    record = 'Fvdep.Registry.Types.V1'
    source(repo, abi).write_text(f'''namespace {abi}
def reversed : (List UInt8 → List Char) → ByteArray → ByteArray := fun f b =>
  (String.ofList (f b.toList).reverse).toUTF8
end {abi}
''')
    source(repo, spec).write_text(f'''import Fvdep.Base64.Encode.V1_0_0
namespace {spec}
def encode : List UInt8 → List Char := Fvdep.Base64.Encode.V1_0_0.encode
def total : Prop := True
end {spec}
''')
    source(repo, row).write_text(f'''import {spec}
import {abi}
import {record}
namespace {row}
def entry : {record}.Module where
  id := "{ENC}"
  version := "1.0.1"
  spec := ``{spec}.encode
  obligations := [``{spec}.total]
  abi := some ``{THIRD}
  compat := none
end {row}
''')
    source(repo, proof).write_text(f'''import {row}
namespace {proof}
theorem total : {spec}.total := True.intro
def proofs : {record}.Proofs where
  obligations := [(``{spec}.total, ``{proof}.total)]
  compat := none
end {proof}
''')
    reg = repo / 'Fvdep/Registry.lean'
    before = reg.read_text()
    anchor = f'def modules : List {record}.Module :=\n  ['
    assert before.count(anchor) == 1, 'registry operation list'
    reg.write_text(f'import {row}\n' + before.replace(anchor, anchor + row + '.entry, '))
    proofs = repo / 'FvdepProofs.lean'
    proofs.write_text(f'import {proof}\n' + proofs.read_text())


@dataclass
class Project:
    path: Path
    repo: Path
    pin: str
    status: str
    locked: str

    def copy(self, path: Path) -> 'Project':
        shutil.copytree(self.path, path)
        return Project(path, self.repo, self.pin, self.status, self.locked)

    def receipts(self) -> dict:
        return {r['request']['module']: r for r in json.loads((self.path / LOCK).read_bytes())['modules']}

    def change(self, op: str, f: Callable[[dict], None]) -> None:
        path = self.path / LOCK
        data = json.loads(path.read_bytes())
        f(next(r for r in data['modules'] if r['request']['module'] == op))
        path.write_bytes(canon(data) + b'\n')


class Lab:
    def __init__(self, root: Path, cli: Path | None, node: str, seed: int, fault: str = '', oldest: str = '', tsc: str = ''):
        self.root, self.cli, self.node, self.seed, self.fault = root, cli, node, seed, fault
        self.oldest, self.tsc = oldest or node, tsc
        self.repo, self.cache = root / 'library', root / 'cache'
        self.u9 = False
        self.env = {'PATH': os.environ['PATH'], 'HOME': os.environ['HOME'], 'LC_ALL': 'C',
                    'GIT_CONFIG_GLOBAL': '/dev/null', 'GIT_CONFIG_NOSYSTEM': '1', 'GIT_TERMINAL_PROMPT': '0',
                    'FVDEP_CACHE': str(self.cache), 'FVDEP_LIBRARY_URL': str(self.repo)}
        if not cli:
            self.env.update(PLANT=fault, CONTROL_ROOT=str(root))
            self.env['WASM_TOOLS'] = execute(['lean', '--print-prefix'], ROOT, self.env).code(0).out.strip()

    def once(self, key: tuple, make: Callable):
        """A value that cases share (a locked project, a build): made by the first one that asks, in whatever process."""
        (self.root / 'shared').mkdir(exist_ok=True)
        place = self.root / 'shared' / digest(repr(key).encode())[:16]
        with place.with_suffix('.lock').open('w') as guard:
            fcntl.flock(guard, fcntl.LOCK_EX)
            if not place.exists():
                try:
                    value = 'made', make()
                except Exception as exc:
                    value = 'failed', f"{' '.join(map(str, key))}: {str(exc) or type(exc).__name__}"
                part = place.with_suffix('.part')
                part.write_bytes(pickle.dumps(value))
                part.rename(place)
        state, value = pickle.loads(place.read_bytes())
        if state == 'failed':
            raise AssertionError(value)
        return value

    def directory(self, name: str) -> Path:
        path = self.root / name
        path.mkdir(exist_ok=True)
        return path

    def call(self, *args, project: Project | None = None, cwd: Path | None = None,
             env: dict | None = None, pipe: bool = False) -> Result:
        command = [self.cli] if self.cli else [sys.executable, '-I', HERE / 'standin/command.py']
        loc = project.path if project else self.root
        variables = self.env.copy()
        if project:
            variables['FVDEP_LIBRARY_URL'] = str(project.repo)
        res = execute([*command, *args], cwd or loc, variables | (env or {}), pipe=pipe, timeout=FVDEP_HANG)
        # Keep the pre-unit CLI's usage out of the many downstream mismatch messages.
        if self.cli and 'build-wasm' in args and res.rc == 2 and res.err.startswith('Usage: fvdep <command>'):
            raise AssertionError('build-wasm unavailable: exit 2, general fvdep usage on stderr')
        return res

    def library(self) -> str:
        self.repo.mkdir()
        for name in LIB:
            src = ROOT / name
            if src.is_dir():
                shutil.copytree(src, self.repo / name)
            elif name != 'FvdepPreview' or src.exists():
                shutil.copyfile(src, self.repo / name)
        git(self.repo, 'init', '-q', '--template=', '--initial-branch=main')
        return commit(self.repo)

    @property
    def pin(self) -> str:
        return self.once(('library',), self.library) if self.cli else '7' * 40

    def project(self, kind: str) -> Project:
        return self.once(('project', kind), lambda: self.lock_project(kind))

    def lock_project(self, kind: str) -> Project:
        pin, repo = self.pin, self.repo
        if kind == 'other' and self.cli:
            repo = self.root / 'third-library'
            shutil.copytree(self.repo, repo)
            extend(repo)
            self.call('index', cwd=repo).code(0)
            pin = commit(repo)
        path = self.root / ('locked-' + kind)
        make(path, pin, kind)
        project = Project(path, repo, pin, '', '')
        project.locked = self.call('lock', project=project).code(0).out
        project.status = self.call('status', project=project).code(0).out
        expected = set(KINDS[kind])
        same(set(project.receipts()), expected, f'{kind}: lock ids')
        for op, r in project.receipts().items():
            label = f"{op}@{r['request']['version']}"
            assert 'PROVEN ' + label in project.locked and r['evidence'] == 'proof', label
            assert f"DELIVERED {label} {r['request']['impl']}\n" in project.status, project.status
        return project


def audit(lab: Lab) -> int:
    """Check the premises against the pre-unit commands, including U9's *different* shape table."""
    failed = 0
    for kind, ops in KINDS.items():
        try:
            project = lab.project(kind)
            print(f'{kind}: lock=0 status=0', flush=True)
            for op in ops:
                dest = lab.root / f'c-{kind}-{op}'
                res = lab.call('build-lib', op, '--out', dest, project=project)
                if kind in ('runs', 'other'):
                    label, shape = (ESC + '@2.0.0', SHAPE[ESC]) if kind == 'runs' else (ENC + '@1.0.1', THIRD)
                    res.exact(1, f'NOT BUILT {label}: build-lib has no C binding for the shape {shape}\n')
                else:
                    res.code(0)
                    assert f' for {op}@1.0.0 ' in res.out and (dest / 'fvdep-build.json').is_file(), res.out
                print(f'{kind}: build-lib {op}={res.rc} {res.out.splitlines()[0].replace(str(dest), "<out>")}', flush=True)
        except Exception as exc:
            print(f'{kind}: setup failed: {exc}', flush=True)
            failed += 1
    return int(bool(failed))
