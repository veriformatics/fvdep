"""K: copy the packer's inputs, substitute only the two programs on its public command line."""

import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from tests.packages.archive import HEAD, INDEXES, code, files, members, module_hash, record
from tests.packages.harness import OPS, WASM, Lab, executable, lean_root, project_files
from tests.wasm.fixtures import HOST_HANG, ROOT, canon, digest, execute, same, tree, unchanged

K_FAULTS = ('record', 'receipt', 'wasm', 'loader', 'types', 'delivery',
            'extra', 'ignore', 'duplicate', 'mode', 'link', 'content')


def tools(lab: Lab) -> dict[str, str]:
    return lab.env | dict(PLANT='', CONTROL_ROOT=str(lab.root.parent), WASM_TOOLS=str(lean_root()))


def build(lab: Lab, name: str, project: Path, dest: Path, *, lock: bool) -> None:
    # The control's module and loader come from U21. Its receipt has the real project's shape but no proof credit.
    env = tools(lab)
    command = [sys.executable, '-I', WASM / 'standin/command.py']
    if lock:
        execute([*command, 'lock'], project, env).code(0)
    execute([*command, 'build-wasm', *OPS[name], '--name', name, '--out', dest], project, env).code(0)
    path = dest / (name + '.wasm.json')
    doc = json.loads(path.read_bytes())
    doc['built'] = '2001-01-01T00:00:00Z'
    receipts = json.loads((project / 'fvdep.lock').read_bytes())['modules']
    doc['verification_profile'] = receipts[0]['verification_profile']
    path.write_bytes(canon(doc) + b'\n')


def copy_inputs(lab: Lab, root: Path) -> Path:
    assert lab.packer.is_file(), f'no packer at {lab.packer.name}'
    package_dir = lab.packer.parent if lab.packer.parent.name == 'packages' else ROOT / 'packages'
    shutil.copytree(package_dir, root / 'packages', ignore=shutil.ignore_patterns('node_modules', '__pycache__'))
    shutil.copyfile(lab.packer, root / 'packages/pack.py')
    for name in ('LICENSE', 'lean-toolchain'):
        shutil.copyfile(ROOT / name, root / name)
    for d in ('Steps', 'StepsProof'):
        shutil.copytree(ROOT / 'steps' / d, root / 'steps' / d)
    return root / 'packages/pack.py'


def make_shims(path: Path) -> None:
    for command in ('fvdep', 'npm'):
        executable(path / command, f'''#!{sys.executable} -I
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, {str(ROOT)!r})
from tests.packages.shims import main
raise SystemExit(main({command!r}))
''')


def packed(lab: Lab, name: str, dest: Path, fault: str, mask=0o022) -> bytes:
    root, out, made = dest / 'tree', dest / 'out', dest / 'build'
    driver = copy_inputs(lab, root)
    folder = root / 'packages' / name
    proof, committed = folder / 'proof', folder / (name + '.wasm.json')
    write = fault == 'write'
    # Prepare a standalone build record with a deliberately different built time.
    working = dest / 'prepare'
    assert (proof / 'fvdep.toml').is_file(), f'{name}: no packer project at proof/fvdep.toml'
    shutil.copytree(proof, working)
    build(lab, name, working, made, lock=write)
    newer = (made / committed.name).read_bytes()
    committed.write_bytes(canon(json.loads(newer) | {'built': '2000-01-01T00:00:00Z'}) + b'\n')
    if write:
        old = json.loads((proof / 'fvdep.lock').read_bytes())
        old['modules'][0]['checked'] = '1999-01-01T00:00:00Z'
        (proof / 'fvdep.lock').write_bytes(canon(old) + b'\n')
        stale = json.loads(committed.read_bytes())
        stale['modules'][0]['receipt'] = digest(canon(old['modules'][0]))
        committed.write_bytes(canon(stale) + b'\n')
    before = tree(root)
    log = dest / 'calls'
    make_shims(dest)
    out.mkdir()
    env = tools(lab) | dict(CONTROL_BUILD=str(made), CONTROL_LOG=str(log), CONTROL_NPM=str(lab.npm),
                            CONTROL_PACKAGE=name, CONTROL_PLANT=fault, PACKAGE_BUG=lab.fault)
    # The packer must request both options itself. The shim forces them for safety after observing its choice.
    del env['npm_config_offline'], env['npm_config_ignore_scripts']
    argv = [sys.executable, '-I', driver, name, '--npm', dest / 'npm', '--fvdep', dest / 'fvdep', '--out', out]
    result = subprocess.run([*argv, *(['--write'] if write else [])], cwd=root, env=env, umask=mask,
                            stdin=subprocess.DEVNULL, text=True, capture_output=True, timeout=HOST_HANG)
    events = [json.loads(line) for line in log.read_text().splitlines()] if log.is_file() else []
    if fault in K_FAULTS:
        assert any(e.get('fault') == fault for e in events), f'{fault} not reached: {result.stderr[:300]}'
        same(result.returncode, 1, f'{fault}: packer exit')
        cause = r'record|receipt|built|deliver|module|build|archive|pack|member|file|mode|link|extra|reject|duplicat|differ|mismatch|missing|unexpected|digest|checksum|sha|wasm|loader|types|lean|0644|[.]m[jt]s'
        assert re.search(cause, result.stderr, re.I) and 'Traceback' not in result.stderr, f'{fault}: no cause on stderr'
        assert not list(out.rglob('*.tgz')), f'{fault}: published a tarball after refusal'
        unchanged(before, root)
        return b''
    assert result.returncode == 0, f'packer exit {result.returncode}: {(result.stderr or result.stdout)[:500]}'
    cmds = ['lock', 'build-wasm', 'pack'] if write else ['build-wasm', 'pack']
    same([e['cmd'] for e in events], cmds, 'packer calls')
    manifest = (proof / 'fvdep.toml').read_bytes()
    expected = {k: digest((root / 'steps' / k).read_bytes()) for k in project_files(manifest)}
    for event in events[:-1]:
        assert Path(event['project']) != proof, 'ran fvdep on the checked-in project'
        same(event['manifest'], digest(manifest), 'build manifest')
        same(event['sources'], expected, 'assembled sources')
        same(event['lock'], digest((working / 'fvdep.lock').read_bytes()), 'lock at build')
    if write:
        same(events[0]['project'], events[1]['project'], 'lock and build project')
        same(committed.read_bytes(), newer, 'record not written back')
        same((proof / 'fvdep.lock').read_bytes(), (working / 'fvdep.lock').read_bytes(), 'lock not written back')
        after = tree(root)
        for path in (committed, proof / 'fvdep.lock'):
            key = str(path.relative_to(root))
            before[key] = after[key]
    unchanged(before, root)
    assert events[-1]['ignore'] and events[-1]['offline'], 'npm pack without --offline or --ignore-scripts'
    version = json.loads((folder / 'package.json').read_bytes())['version']
    wanted = out / f'veriformatics-{name}-{version}.tgz'
    same(list(out.glob('*.tgz')), [wanted], 'published archive')
    raw = wanted.read_bytes()
    assert digest(raw) in result.stdout.split(), 'archive SHA-256 missing or wrong on stdout'
    items = members(wanted)
    files(name, items)
    record(name, items)
    module_hash(name, items)
    code(name, items)
    same(items[committed.name], committed.read_bytes(), 'packed a different record')
    same(items['proof/fvdep.lock'], (proof / 'fvdep.lock').read_bytes(), 'packed another lock')
    same(items['proof/fvdep.toml'], manifest, 'packed another project')
    text = (made / (name + '.mjs')).read_text()
    loader = re.sub(r'\bexport\s+(?=function\s+instantiate\b)', '', HEAD.sub('', text, count=1)).strip()
    for filename in INDEXES:
        assert loader in items[filename].decode(), f'{filename}: changed or replaced the loader'
    return raw


def packer(lab: Lab, case: str) -> None:
    fault = case.split('.')[-1]
    for name in OPS:
        with tempfile.TemporaryDirectory(dir=lab.root, prefix='pack test ') as tmp:
            first = packed(lab, name, Path(tmp), fault)
        if fault == 'umask':
            with tempfile.TemporaryDirectory(dir=lab.root, prefix='other host ') as tmp:
                second = packed(lab, name, Path(tmp), fault, 0o077)
            same(digest(first), digest(second), 'archive differs across umasks 022 and 077')
