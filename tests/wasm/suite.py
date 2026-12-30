"""Checks at the command boundary only. One registry for real calls and the self-test."""

import fcntl
import json
import os
import re
import shutil
import subprocess
from collections.abc import Callable
from contextlib import contextmanager
from dataclasses import dataclass
from pathlib import Path

from tests.wasm.fixtures import (
    C_GUARD, ENC, ESC, GUARD, KINDS, LOCK, MANIFEST, PAIR, THIRD, URL,
    Lab, Project, Result, commit, entry, manifest, same, tree, unchanged,
)

CASES: dict[str, tuple[Callable, str]] = {}
CMD = 'build-wasm'
EXTS = ('.wasm', '.mjs', '.d.mts', '.wasm.json')


def case(label: str, fault: str = ''):
    def register(fn):
        assert label not in CASES
        CASES[label] = fn, fault
        return fn
    return register


def no_build(op: str, reason: str, version='1.0.0') -> str:
    return f'NOT BUILT {op}@{version}: {reason}\n'


def usage(lab: Lab) -> str:
    r = lab.call(CMD, '--help').code(0)
    assert re.search(r'(?im)^usage: fvdep build-wasm <id>(?:…|\.\.\.) \[--name <name>\] '
                     r'\[--out <dir>\] \[--project <dir>\]$', r.out), f'usage: {r.out[:180]!r}'
    assert not r.err and r.out.endswith('\n'), 'help streams or line end'
    return r.out


@case('B1.help', 'help-exit')
def help_text(lab: Lab, base: Path):
    before = tree(base)
    expected = usage(lab)
    for args in [('help', CMD), ('--project', 'absent', CMD, '--help')]:
        lab.call(*args, cwd=base).exact(0, expected)
    unchanged(before, base)


def invalid(lab: Lab, base: Path, lines: list[tuple]) -> None:
    env = {'FVDEP_CACHE': str(base / 'unused-cache')}
    msg = usage(lab)
    before = tree(base)
    for argv in lines:
        lab.call(*argv, cwd=base, env=env).exact(2, err=msg)
        unchanged(before, base)


@case('B1.ids', 'repeat-option')
def ids(lab: Lab, base: Path):
    lines: list[tuple] = [(CMD,), (CMD, '--help', ENC), (CMD, ENC, '--help'), (CMD, '--project', 'x', '--help'),
             (CMD, '--name', 'x'), (CMD, ENC, '--json'), (CMD, ENC, '--new'), (CMD, ENC, '--project'),
             ('--project', 'a', CMD, ENC, '--project', 'b')]
    for key in ('--project', '--name', '--out'):
        lines.append((CMD, key, 'x', ENC, key, 'x'))
    for op in ('', ENC + '@1.0.0', 'BASE64.encode', 'base64.0', 'base64.encode__url', 'base64.e_1',
               'b64.', '.op', 'x', 'a.b.c', 'a.b_', 'b_64.e', 'foo.é', 'a.-', 'x.y\n'):
        lines.append((CMD, op))
    invalid(lab, base, lines)


@case('B1.repeat', 'repeat-id')
def repeated(lab: Lab, base: Path):
    invalid(lab, base, [(CMD, ENC, '--name', 'x', ENC), (CMD, ENC, URL, '--name', 'x', ENC)])


@case('B1.out', 'dash-out')
def out_tokens(lab: Lab, base: Path):
    invalid(lab, base, [(CMD, ENC, '--out'), (CMD, ENC, '--out', ''), (CMD, '--out', '-x', ENC),
                        (CMD, ENC, '--out', '--name', 'x')])


@case('B1.name', 'name-65')
def name_tokens(lab: Lab, base: Path):
    lines: list[tuple] = [(CMD, *PAIR), (CMD, ENC, '--name'), (CMD, 'a.' + 'b' * 57)]
    for token in ('', 'X', 'aA', '0x', '_x', '-x', 'a.b', 'a b', 'a\n', 'é', 'a' * 65):
        lines.append((CMD, ENC, '--name', token))
    invalid(lab, base, lines)


@case('E.project', 'no-project')
def no_project(lab: Lab, base: Path):
    msg = 'No fvdep.toml found. Run "fvdep init" in your project directory.\n'
    before = tree(base)
    # 64-character default, and one over with explicit name, must both parse.
    for args in [(ENC,), ('a.' + 'b' * 56,), ('a.' + 'b' * 57, '--name', 'x')]:
        lab.call(CMD, *args, cwd=base).exact(2, err=msg)
    unchanged(before, base)


@dataclass
class Build:
    project: Project
    ids: tuple[str, ...]
    out: Path
    name: str
    result: Result
    spelling: str

    def file(self, ext: str) -> Path:
        return self.out / (self.name + ext)

    @property
    def doc(self) -> dict:
        return json.loads(self.file('.wasm.json').read_bytes())

    def complete(self):
        names = {self.name + ext for ext in EXTS} | {GUARD}
        same({f.name for f in self.out.iterdir()}, names, 'published files')
        for f in self.out.iterdir():
            assert not f.is_symlink() and f.is_file(), f.name
        same((self.out / GUARD).read_bytes(), b'', 'lock contents')


def fresh(lab: Lab, project: Project, ids: tuple[str, ...], out: Path, name: str,
          *, cwd: Path | None = None, args=None, spelling: str | None = None, pipe=False) -> Build:
    before = tree(project.path, out)
    argv = args or (CMD, ids[0], '--name', name, *ids[1:], '--out', out)
    res = lab.call(*argv, project=project, cwd=cwd, pipe=pipe)
    unchanged(before, project.path, out)
    if pipe:
        res.exact(2)
    else:
        res.code(0)
        same(res.err, '', 'build diagnostics')
    built = Build(project, tuple(sorted(ids)), out, name, res, str(out) if spelling is None else spelling)
    assert out.is_dir() and not out.is_symlink(), 'no output directory'
    built.complete()
    return built


def sample(lab: Lab, kind='launch', ids=None, name='pack') -> Build:
    ops = ids or KINDS[kind]
    key = (kind, ops, name)
    if key in lab.failed:
        raise AssertionError(lab.failed[key])
    if key not in lab.builds:
        out = lab.root / '-'.join(('build', kind, name, *ops))
        try:
            lab.builds[key] = fresh(lab, lab.project(kind), ops, out, name)
        except Exception as exc:
            lab.failed[key] = f'{kind} files unavailable: {exc}'
            raise AssertionError(lab.failed[key]) from exc
    value = lab.builds[key]
    assert isinstance(value, Build)
    return value


@case('B1.default', 'bad-default')
def default_name(lab: Lab, base: Path):
    proj = lab.project('runs').copy(base / 'project')
    out = proj.path / 'fvdep-build'
    sub = proj.path / 'nested'
    sub.mkdir()
    built = fresh(lab, proj, (ESC,), out, 'fvdep_regexp_escape', cwd=sub, args=(CMD, ESC))
    same(built.doc['name'], built.name, 'default name')
    same(built.result.out.splitlines()[0], f'Built {out}/fvdep_regexp_escape.wasm for {ESC}@2.0.0', 'default path')


@case('B1.project', 'ignore-project')
def project_options(lab: Lab, base: Path):
    proj = lab.project('reverse').copy(base / '-project')
    dest = 'relative space\toutput'
    built = fresh(lab, proj, PAIR, base / dest, 'p', cwd=base,
                  args=('--project', '-project', CMD, '--out', dest, URL, '--name', 'p', ENC), spelling=dest)
    first = built.result.out.splitlines()[0]
    same(first, 'Built relative space\\toutput/p.wasm for base64.encode@1.0.0, base64.encode_url@1.0.0', 'relative path')


@case('B1.bound', 'name-64')
def name_bound(lab: Lab, base: Path):
    name = 'a0_-' * 16
    proj = lab.project('reverse')
    built = fresh(lab, proj, PAIR, base / 'out', name, cwd=base,
                  args=(CMD, '--name', name, ENC, '--project', proj.path, URL, '--out', 'out'))
    same(built.doc['name'], name, '64-character name')


@case('B2.order', 'order-dependent')
def order(lab: Lab, base: Path):
    a = sample(lab)
    b = fresh(lab, a.project.copy(base / 'copy'), a.ids, base / 'second', a.name)
    for ext in EXTS[:-1]:
        assert a.file(ext).read_bytes() == b.file(ext).read_bytes(), f'changed bytes: {ext}'
    left, right = a.doc, b.doc
    left.pop('built')
    right.pop('built')
    same(left, right, 'record except built')


def stop(lab: Lab, base: Path, project: Project, *ids: str, out: Path | None = None,
         env: dict | None = None, c_control: str = '') -> Result:
    """All pre-publication stops check both the project and destination, also when absent."""
    out = out or base / 'absent'
    before, target = tree(project.path), tree(out)
    c = None
    if c_control:
        c = lab.call('build-lib', c_control, '--out', out, project=project, env=env)
        unchanged(before, project.path)
        unchanged(target, out)
        if lab.u9:
            return c
    r = lab.call(CMD, *ids, '--name', 'test', '--out', out, project=project, env=env)
    unchanged(before, project.path)
    unchanged(target, out)
    if c is not None:
        r.exact(c.rc, c.out, c.err)
    return r


def crossed(lab: Lab, base: Path, *, kind='fn') -> Project:
    project = base / 'project'
    project.mkdir()
    entries = {op: entry(mod, name) for op, mod, name in [(URL, 'A', 'alpha'), (ENC, 'Z', 'zulu')]}
    if kind == 'test':
        entries[ENC] = dict(version='1.0.0', evidence='differential', adapter=['python3', 'adapter.py'])
    if kind == 'fn':
        for item in entries.values():
            item['shape'] = 'fn'
    manifest(project, lab.pin, entries)
    (project / LOCK).write_text('[malformed\n')
    return Project(project, lab.repo, lab.pin, '', '')


@case('B4.member', 'sort-membership')
def membership(lab: Lab, base: Path):
    proj = crossed(lab, base)
    for ops in [('z.x', ENC, 'a.x'), ('a.x', 'z.x', ENC)]:
        stop(lab, base, proj, *ops).exact(2, err=f'{ops[0]} is not a module of fvdep.toml\n')


def wrong_shape(lab: Lab, base: Path, ops: tuple, kind='fn'):
    proj = crossed(lab, base, kind=kind)
    reason = f'build-wasm builds a proof module of shape abi; fvdep.toml gives {ENC} '
    reason += 'shape fn' if kind == 'fn' else 'test evidence'
    for ids in dict.fromkeys((ops, tuple(reversed(ops)))):
        stop(lab, base, proj, *ids).exact(1, no_build(ENC, reason))


@case('B4.shape', 'shape-exit')
def shape(lab: Lab, base: Path):
    wrong_shape(lab, base, (ENC,))


@case('B4.sorted', 'argv-first')
def sorted_shape(lab: Lab, base: Path):
    wrong_shape(lab, base, PAIR)


@case('D1.test', 'test-as-fn')
def differential(lab: Lab, base: Path):
    wrong_shape(lab, base, (ENC,), 'test')


@case('B4.lock')
def malformed(lab: Lab, base: Path):
    proj = crossed(lab, base, kind='abi')
    env = {'FVDEP_CACHE': str(base / 'absent/cache')}
    res = stop(lab, base, proj, ENC, env=env, c_control=ENC).code(2)
    assert not res.out and LOCK in res.err and 'malformed' in res.err and res.err.count('\n') == 1, res.err


@case('E.manifest')
def schema(lab: Lab, base: Path):
    proj = crossed(lab, base)
    (proj.path / MANIFEST).write_text('schema = 2\n')
    res = stop(lab, base, proj, 'z.x', c_control='z.x').code(2)
    assert not res.out and 'schema' in res.err and res.err.count('\n') == 1, res.err


def stale(project: Project, name='Std64'):
    with (project.path / f'{name}.lean').open('a') as f:
        f.write('\n-- changed after lock\n')


def refusal(lab: Lab, base: Path, project: Project, start: str, *ops: str,
            env: dict | None = None, warning: str = ''):
    id1 = min(ops)
    status = lab.call('status', '--json', project=project, env=env).code(1)
    rows = json.loads(status.out)['result']['modules']
    reason = next(x['reason']['detail'] for x in rows if x['module'] == id1)
    assert reason.startswith(start), reason
    dest = base / 'keep'
    dest.mkdir()
    (dest / 'test.wasm.json').write_bytes(b'old record')
    stop(lab, base, project, *ops, env=env, out=dest, c_control=id1).exact(
        1, no_build(id1, f'not delivered ({reason})'), warning)


@case('D2.none')
def absent_lock(lab: Lab, base: Path):
    proj = lab.project('reverse').copy(base / 'client')
    (proj.path / LOCK).unlink()
    (proj.path / 'Std64.lean').unlink()
    rev = ('a' if proj.pin[0] != 'a' else 'b') + proj.pin[1:]
    (proj.path / 'lake-manifest.json').write_text(json.dumps({'packages': [{'name': 'fvdep', 'type': 'git', 'rev': rev}]}))
    line = f'Your Lake package requires fvdep at {rev}; fvdep checks {proj.pin}. Update the requirement to {proj.pin}.\n'
    refusal(lab, base, proj, 'no lock entry', *PAIR, warning=line)


@case('D2.disagree')
def disagreement(lab: Lab, base: Path):
    proj = lab.project('reverse').copy(base / 'client')
    data = json.loads((proj.path / LOCK).read_bytes())
    data['modules'] = [r for r in data['modules'] if r['request']['module'] == ENC]
    (proj.path / LOCK).write_text(json.dumps(data, sort_keys=True, separators=(',', ':')) + '\n')
    refusal(lab, base, proj, 'fvdep.lock and fvdep.toml disagree (', *PAIR)


@case('D2.profile')
def old_profile(lab: Lab, base: Path):
    proj = lab.project('reverse').copy(base / 'client')
    proj.change(ENC, lambda r: r.update(verification_profile='fvdep/verification/0'))
    (proj.path / 'Std64.lean').unlink()
    refusal(lab, base, proj, 'the proof was checked under an older verification profile', *PAIR)


@case('D2.stale')
def impl_stale(lab: Lab, base: Path):
    proj = lab.project('reverse').copy(base / 'client')
    stale(proj, 'Url')
    # A stale *second* id vetoes the set. status of the first stays DELIVERED.
    reason = lab.call('build-lib', URL, '--out', base / 'none', project=proj).code(1).out
    assert reason.startswith(no_build(URL, 'not delivered (lock entry is stale (')[:-1]), reason
    if not lab.u9:
        stop(lab, base, proj, *PAIR).exact(1, reason)


@case('D2.proof')
def proof_stale(lab: Lab, base: Path):
    proj = lab.project('reverse').copy(base / 'client')
    stale(proj, 'Std64Proof')
    refusal(lab, base, proj, 'lock entry is stale (', *PAIR)


@case('D2.retracted')
def retracted(lab: Lab, base: Path):
    proj = lab.project('reverse').copy(base / 'client')
    repo = base / 'feed'
    shutil.copytree(proj.repo, repo)
    doc = repo / 'lifecycle-v1.json'
    data = json.loads(doc.read_bytes())
    data['notices'].append(dict(id=ENC, version='1.0.0', reason='test notice', replacement=None))
    doc.write_text(json.dumps(data, sort_keys=True, separators=(',', ':')) + '\n')
    commit(repo)
    proj.repo = repo
    lab.call('fetch', project=proj).code(0)
    refusal(lab, base, proj, 'retracted (test notice); no replacement', *PAIR)


@case('B4.changed')
def first_changed(lab: Lab, base: Path):
    proj = lab.project('reverse').copy(base / 'client')
    stale(proj)
    (proj.path / 'Url.lean').unlink()
    res = stop(lab, base, proj, *PAIR, c_control=ENC).code(1)
    assert not res.err and re.fullmatch(r'NOT BUILT base64\.encode@1\.0\.0: not delivered \(lock entry is stale \(.+\)\)\n', res.out), res.out


@case('B4.missing')
def first_missing(lab: Lab, base: Path):
    proj = lab.project('reverse').copy(base / 'client')
    stale(proj, 'Url')
    (proj.path / 'Std64.lean').unlink()
    res = stop(lab, base, proj, *PAIR, c_control=ENC).code(2)
    assert not res.out and re.fullmatch(r'infra io: .*Std64\.lean.*\n', res.err), res.err


@case('R2.digest')
def digest_mismatch(lab: Lab, base: Path):
    proj = lab.project('reverse').copy(base / 'client')
    proj.change(ENC, lambda r: r['digests'].update(phase1_export='0' * 64))
    lab.call('status', project=proj).code(0)
    stop(lab, base, proj, *PAIR, c_control=ENC).exact(1, no_build(ENC, 'the implementation changed'))


@case('R5.clash')
def conflict(lab: Lab, base: Path):
    proj = lab.project('collision')
    reason = f'its compiled code and that of {ENC} both define l_clash; build the two as two modules'
    stop(lab, base, proj, *PAIR).exact(1, no_build(URL, reason))


@case('Q2.other')
def no_form(lab: Lab, base: Path):
    proj = lab.project('other')
    stop(lab, base, proj, ENC).exact(1, no_build(ENC, f'build-wasm has no form for the shape {THIRD}', '1.0.1'))


@case('E.fetch')
def fetch_fail(lab: Lab, base: Path):
    proj = lab.project('reverse').copy(base / 'client')
    proj.repo = base / 'no-repository'
    r = stop(lab, base, proj, ENC, c_control=ENC).code(2)
    assert not r.out and re.fullmatch(r'(?:Fetch failed|infra fetch_failed): .+\n', r.err), r.err


@case('E.toolchain')
def wrong_toolchain(lab: Lab, base: Path):
    proj = lab.project('reverse').copy(base / 'client')
    repo = base / 'wrong-toolchain'
    shutil.copytree(proj.repo, repo)
    (repo / 'lean-toolchain').write_text('leanprover/lean4:v4.0.0\n')
    pin = commit(repo)
    proj.repo = repo
    file = proj.path / MANIFEST
    file.write_text(file.read_text().replace(proj.pin, pin))
    r = stop(lab, base, proj, ENC, c_control=ENC).code(2)
    assert not r.out and pin in r.err and '4.0.0' in r.err and r.err.count('\n') == 1, r.err


@case('E.sandbox')
def broken_step(lab: Lab, base: Path):
    proj = lab.project('reverse')
    # Refuse to start any step. No process ever runs outside a sandbox instead.
    bwrap = base / 'bwrap'
    real = shutil.which('bwrap')
    assert real, 'bwrap missing'
    script = (f'#!/bin/sh\nif [ "$1" = --version ]; then exec "{real}" "$@"; fi\n'
              'echo "bwrap: test refusal" >&2\nexit 1\n')
    subprocess.run(['tee', bwrap], input=script.encode(), stdout=subprocess.DEVNULL, check=True)
    bwrap.chmod(0o700)
    env = {'PATH': f"{base}:{lab.env['PATH']}"}
    r = stop(lab, base, proj, ENC, c_control=ENC, env=env).code(2)
    assert not r.out and re.fullmatch(r'infra sandbox_setup: .+\n', r.err), r.err


@case('E.missing')
def missing_tool(lab: Lab, base: Path):
    proj = lab.project('reverse')
    assert lab.cli is not None
    binary = base / 'fvdep'
    shutil.copy2(lab.cli, binary)
    other = Lab(base, binary, lab.node, lab.seed)
    other.env.update(lab.env)
    other.u9 = lab.u9
    r = stop(other, base, proj, ENC, c_control=ENC).code(2)
    assert not r.out and re.fullmatch(r'infra tool_missing: .+\n', r.err), r.err


@case('O1.cache', 'overlap')
def overlap(lab: Lab, base: Path):
    proj = lab.project('reverse')
    cache = base / 'cache'
    cache.mkdir()
    alias = base / 'alias'
    alias.symlink_to(cache)
    for out, root in [(cache, cache), (cache / 'o', cache), (base / 'absent', base / 'absent/c'),
                      (alias / 'sub', cache), (cache / 'sub', alias), (alias, cache)]:
        before = tree(base)
        res = stop(lab, base, proj, ENC, out=out, env={'FVDEP_CACHE': str(root)})
        res.exact(2, err=f'infra io: the output directory {out} overlaps the cache directory {root}\n')
        unchanged(before, base)


@case('O1.node', 'out-link')
def nodes(lab: Lab, base: Path):
    proj = lab.project('reverse')
    target, link, file = base / 'target', base / 'link', base / 'file'
    target.mkdir()
    link.symlink_to(target)
    file.write_bytes(b'keep')
    env = {'FVDEP_CACHE': str(base / 'none')}
    for out, why in [(link, 'a link (never followed)'), (file, 'not a directory')]:
        before = tree(base)
        stop(lab, base, proj, ENC, out=out, env=env).exact(2, err=f'infra io: the output directory {out} is {why}\n')
        unchanged(before, base)
    target.chmod(0)
    try:
        # A permission failure is in lstat itself: don't inventory inside the closed directory.
        out = target / 'bad'
        before = tree(proj.path)
        res = lab.call(CMD, ENC, '--out', out, project=proj, env=env).code(2)
        unchanged(before, proj.path)
        assert not res.out and res.err.startswith(f'infra io: the output directory {out} could not be examined: '), res.err
        same(res.err.count('\n'), 1, 'output lookup diagnostic lines')
        assert not (base / 'none').exists(), 'created the cache before examining --out'
    finally:
        target.chmod(0o700)
    same(list(target.iterdir()), [], 'output inside closed directory')


@case('O1.parent', 'make-parents')
def parent(lab: Lab, base: Path):
    out = base / 'missing/dir'
    r = stop(lab, base, lab.project('reverse'), ENC, out=out).code(2)
    assert not r.out and r.err.startswith(f'infra io: the output directory {out} could not be created: '), r.err
    assert not out.parent.exists(), 'created a missing parent'


@contextmanager
def held(path: Path, level=fcntl.LOCK_EX):
    with path.open('a') as f:
        fcntl.flock(f, level | fcntl.LOCK_NB)
        yield
        assert os.path.samestat(os.fstat(f.fileno()), path.stat()), f'{path.name} replaced while held'


@case('O2.busy', 'busy-line')
def busy(lab: Lab, base: Path):
    dest = base / 'locked'
    dest.mkdir()
    (dest / 'test.wasm.json').write_text('unchanged')
    for lock in (fcntl.LOCK_EX, fcntl.LOCK_SH):
        with held(dest / GUARD, lock):
            stop(lab, base, lab.project('reverse'), ENC, out=dest).exact(
                2, err=f'Another fvdep build-wasm is writing {dest}. Wait for it to finish, then run the command again.\n')


@case('O2.guard', 'guard-link')
def guard(lab: Lab, base: Path):
    other = base / 'foreign'
    other.write_text('keep')
    for kind in ('link', 'dir'):
        dest = base / kind
        dest.mkdir()
        lock = dest / GUARD
        if kind == 'link':
            lock.symlink_to(other)
            why = 'a link (never followed)'
        else:
            lock.mkdir()
            why = 'not a regular file'
        stop(lab, base, lab.project('reverse'), ENC, out=dest).exact(2, err=f'infra io: {lock} is {why}\n')
        same(other.read_text(), 'keep', 'guard target')


@case('O2.files', 'stale-record')
def directories(lab: Lab, base: Path):
    control = sample(lab, 'reverse', (ENC,), 'test')
    for i, ext in enumerate(EXTS):
        out = base / str(i)
        out.mkdir()
        paths = [out / ('test' + suffix) for suffix in EXTS]
        for j, path in enumerate(paths):
            if j == i:
                path.mkdir()
                (path / 'keep').write_text('keep')
            else:
                path.write_bytes(b'old')
        project = control.project
        before = tree(project.path)
        r = lab.call(CMD, ENC, '--out', out, '--name', 'test', project=project).code(2)
        unchanged(before, project.path)
        stage = 'removed' if i == 3 else 'written'
        prefix = f'infra io: {paths[i]} could not be {stage}: '
        assert not r.out and r.err.startswith(prefix) and r.err.count('\n') == 1, (ext, prefix, r.err)
        assert (out / GUARD).read_bytes() == b'', 'no empty output guard'
        same((paths[i] / 'keep').read_bytes(), b'keep', 'blocking directory')
        if i != 3:
            assert not paths[3].exists(), f'{ext}: old record survived partial publication'
        for j, target in enumerate(paths[:3]):
            if i != j:
                expected = control.file(EXTS[j]).read_bytes() if i < 3 and j < i else b'old'
                assert target.read_bytes() == expected, f'{ext}: wrong old/new state of {target.name}'


def preserved(old: dict, out: Path, allowed: set[str]):
    after = tree(out)
    same({k: v for k, v in after.items() if k not in allowed}, old, 'sibling build or foreign file')


@case('O2.beside', 'other-file')
def siblings(lab: Lab, base: Path):
    other = sample(lab, 'reverse')
    out = base / 'shared'
    shutil.copytree(other.out, out)
    (out / 'keep').write_bytes(b'untouched')
    before = tree(out)
    for ext in EXTS:
        (out / ('test' + ext)).write_bytes(b'old')
    project = other.project
    original = tree(project.path)
    lab.call(CMD, ENC, '--name', 'test', '--out', out, project=project).code(0)
    unchanged(original, project.path)
    preserved(before, out, {'test' + ext for ext in EXTS})
    for ext in EXTS:
        assert (out / ('test' + ext)).read_bytes() != b'old', f'{ext} not replaced'
    same(json.loads((out / 'test.wasm.json').read_bytes())['name'], 'test', 'new record')


@case('O2.clib', 'clobber-c')
def c_locks(lab: Lab, base: Path):
    proj = lab.project('reverse')
    before = tree(proj.path)
    out = base / 'shared'
    out.mkdir()
    with held(out / GUARD):
        lab.call('build-lib', ENC, '--out', out, project=proj).code(0)
    snapshot = tree(out)
    assert C_GUARD in snapshot and 'fvdep-build.json' in snapshot, 'C build absent'
    with held(out / C_GUARD):
        lab.call(CMD, ENC, '--name', 'test', '--out', out, project=proj).code(0)
    preserved(snapshot, out, {'test' + ext for ext in EXTS})
    wasm = {name: state for name, state in tree(out).items() if name not in snapshot or name == GUARD}
    assert len(wasm) == 5, 'incomplete wasm set'
    with held(out / GUARD):
        lab.call('build-lib', URL, '--out', out, project=proj).code(0)
    after = tree(out)
    same({k: after.get(k) for k in wasm}, wasm, 'wasm after a second C build')
    unchanged(before, proj.path)


EXTRA = ("WebAssembly delivery also trusts: wasm-build (fvdep/wasm-build/1: Lean's compiler, clang, wasm-ld), "
         "wasm-runtime (fvdep/wasm-runtime/1: tested, not proven), wasm-loader (tested, not proven), "
         "the engine that runs it")
NOTE = ("The module imports nothing, so under WebAssembly's rules it reaches no file, no network, "
        "no clock and no source of randomness")


@case('O5.lines', 'trust-line')
def success(lab: Lab, base: Path):
    for kind in ('launch', 'runs'):
        b = sample(lab, kind)
        lines = b.project.status.splitlines()
        trust, = (s for s in lines if s.startswith('Trusted base: '))
        assert 'lock-receipts' in trust, trust
        labels = ', '.join(f"{op}@{b.project.receipts()[op]['request']['version']}" for op in b.ids)
        status = f'Status as of library commit {b.project.pin} (never fetched)'
        same(lines[-1], status, 'status snapshot')
        first = f'Built {b.spelling}/{b.name}.wasm for {labels}'
        b.result.exact(0, '\n'.join([first, trust, EXTRA, NOTE, status, '']))


@case('A3.trust')
def provenance(lab: Lab, base: Path):
    sample(lab, 'reverse')
    proj = lab.project('reverse').copy(base / 'client')
    trust = lab.call('trust').code(0).out.splitlines()
    labels = ('wasm-build', 'wasm-loader', 'wasm-runtime')
    for name in labels:
        assert any(name in s and s.strip() != name for s in trust), f'fvdep trust omits {name} or its explanation'
    for name in ('workflow-io', 'lock-receipts'):
        assert any(name in s and CMD in s for s in trust), f'{name}: build-wasm missing from trust'
    outputs = [proj.locked, proj.status]
    for args in [('check', ENC), ('build-lib', ENC, '--out', base / 'C'), ('upgrade', ENC, '--to', '1.0.0')]:
        outputs.append(lab.call(*args, project=proj).code(0).out)
    for label, text in zip(('lock', 'status', 'check', 'build-lib', 'upgrade'), outputs, strict=True):
        assert 'Trusted base: ' in text and not any(s in text for s in labels), f'{label}: wrong trusted list'


@case('B3.cache')
def project_cache(lab: Lab, base: Path):
    proj = crossed(lab, base, kind='abi')
    (proj.path / LOCK).unlink()
    cache = proj.path / 'not-allowed'
    r = stop(lab, base, proj, ENC, c_control=ENC, env={'FVDEP_CACHE': str(cache)}).code(2)
    assert not r.out and 'cache' in r.err.lower() and r.err.count('\n') == 1, r.err


@case('D2.scope')
def selected(lab: Lab, base: Path):
    """An unrequested stale proof cannot veto this id, even with a fetched status record."""
    proj = lab.project('reverse').copy(base / 'client')
    repo = base / 'snapshot'
    shutil.copytree(proj.repo, repo)
    proj.repo = repo
    lab.call('fetch', project=proj).code(0)
    stale(proj, 'UrlProof')
    status = lab.call('status', project=proj).code(1).out.splitlines()
    assert any(s.startswith('DELIVERED base64.encode@1.0.0 ') for s in status), status
    assert any(s.startswith('NOT DELIVERED base64.encode_url@1.0.0: lock entry is stale (') for s in status), status
    assert status[-1].startswith('Status as of ') and status[-1].endswith(f'({proj.pin})'), status
    if lab.u9:
        c = lab.call('build-lib', ENC, '--out', base / 'c', project=proj).code(0)
        same(c.out.splitlines()[-1], status[-1], 'U9 fetched snapshot')
        return
    built = fresh(lab, proj, (ENC,), base / 'out', 'one')
    same(built.result.out.splitlines()[-1], status[-1], 'fetched snapshot')
    same([row['module'] for row in built.doc['modules']], [ENC], 'selected ids only')
