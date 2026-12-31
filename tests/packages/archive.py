"""B: inspect members as published, never an unpacked copy whose metadata npm normalized."""

import base64
import datetime
import io
import json
import re
import tarfile
import tomllib
from pathlib import Path

from tests.packages.harness import OPS, SCOPE, VERSION, Lab, lean_root, project_files
from tests.wasm.artifacts import inspect
from tests.wasm.fixtures import ROOT, SHAPE, canon, digest, same

INDEXES = ('index.mjs', 'index.cjs')
FIXED = {'package.json', 'README.md', 'LICENSE', 'NOTICE.md', *INDEXES,
         'index.d.mts', 'index.d.cts', 'proof/fvdep.toml', 'proof/fvdep.lock'}
EXPORTS = {'.': {'import': {'types': './index.d.mts', 'default': './index.mjs'},
                 'require': {'types': './index.d.cts', 'default': './index.cjs'}, 'default': './index.mjs'},
           './package.json': './package.json'}
LICENSE = '(Apache-2.0 WITH LLVM-exception) AND Apache-2.0'
REPO = 'git+https://github.com/veriformatics/fvdep.git'
WASM_TEXT = re.compile(rb'AGFzbQE[A-Za-z0-9+/]+=*')
COMMENT = r'(?://[^\n]*|/\*[\s\S]*?\*/)'
HEAD = re.compile(rf'(?:\s*{COMMENT})+')


def members(path: Path, *, modes=True) -> dict[str, bytes]:
    items = {}
    with tarfile.open(path, 'r:gz') as tar:
        for info in tar:
            name = info.name.removeprefix('package/')
            assert name != info.name and name not in items, f'unexpected or duplicate archive path {info.name}'
            assert info.type in (tarfile.REGTYPE, tarfile.AREGTYPE), f'{name}: not a regular file'
            if modes:
                same(oct(info.mode), '0o644', name + ' mode')
            f = tar.extractfile(info)
            assert f is not None, name
            items[name] = f.read()
    return items


def archive(path: Path, items: dict[str, bytes]) -> None:
    """Test inputs for T4 and the controls. The packer runs npm, not this helper."""
    with tarfile.open(path, 'w:gz') as tar:
        for name, body in items.items():
            info = tarfile.TarInfo('package/' + name)
            info.size, info.mode = len(body), 0o644
            tar.addfile(info, io.BytesIO(body))


def files(pkg: str, data: dict[str, bytes]) -> None:
    assert 'proof/fvdep.toml' in data, 'missing proof/fvdep.toml'
    lean = project_files(data['proof/fvdep.toml'])
    assert lean, 'the project names no source files'
    same(set(data), FIXED | {pkg + '.wasm.json'} | {'proof/' + name for name in lean}, pkg + ' archive paths')
    for name in lean:
        same(digest(data['proof/' + name]), digest((ROOT / 'steps' / name).read_bytes()), name + ' vs steps')


def no_hooks(meta: dict) -> None:
    for key in ('scripts', 'dependencies', 'devDependencies', 'peerDependencies', 'optionalDependencies',
                'bundledDependencies', 'bundleDependencies', 'peerDependenciesMeta', 'bin'):
        assert not meta.get(key), f'package.json has {key}'


def metadata(pkg: str, meta: dict) -> None:
    same(meta['name'], SCOPE + pkg, 'package name')
    assert re.fullmatch(r'1\.(?:0|[1-9]\d*)\.(?:0|[1-9]\d*)', meta['version']), f"package version {meta['version']}: the contract speaks of 1.x"
    same(json.dumps(meta['exports']), json.dumps(EXPORTS), 'ordered exports')
    same(meta['license'], LICENSE, 'SPDX')
    same(meta['repository']['url'], REPO, 'repository')
    same(meta['repository']['directory'], 'packages/' + pkg, 'repository directory')
    same(meta['engines']['node'], '>=22.12', 'engines.node')
    same(meta['type'], 'module', 'type')
    assert meta['sideEffects'] is False, 'sideEffects not false'
    same(meta['publishConfig']['access'], 'public', 'publishConfig.access')


def embedded(source: bytes) -> bytes:
    [text] = WASM_TEXT.findall(source) or [b'']
    assert text, 'missing base64-encoded WebAssembly module'
    return base64.b64decode(text, validate=True)


def code(pkg: str, data: dict[str, bytes]) -> None:
    version = json.loads(data['package.json'])['version']
    bodies = []
    for name in INDEXES:
        text = data[name].decode()
        head = HEAD.match(text)
        assert head and SCOPE + pkg in head[0] and version in head[0], f'{name} header: package + version'
        assert re.search(r'readme|proof|\.wasm\.json', head[0], re.I), f'{name} header: where to read the proof'
        body = text[head.end():]
        plain = re.sub(COMMENT, ' ', WASM_TEXT.sub(b'WASM', body.encode()).decode())
        assert re.search(r'\bfunction\s+instantiate\b', plain), f'{name}: loader missing'
        for op in OPS[pkg]:
            assert op in plain, f'{name}: loader omits {op}'
        ban = re.search(r'\b(?:import\b(?!s)|require\s*\(|fetch\s*\(|XMLHttpRequest\b|WebSocket\b|'
                        r'eval\s*\(|Function\s*\(|readFile(?:Sync)?\s*\()', plain)
        assert not ban, f'{name}: external access or code from text: {ban[0]}'
        # Permit only the two export spellings and the directive to change. Keep loader + glue comments and spacing.
        if name.endswith('.cjs'):
            assert re.search(r'''['"]use strict['"]''', body), 'missing CJS strict directive'
        body = re.sub(r'''^\s*['"]use strict['"];?''', '', body)
        body = re.sub(r'(?m)^\s*(?:export\s+(?:default\s+)?|module\.exports\s*=\s*)(?=function\b)', '', body)
        body = re.sub(r'(?ms)^\s*(?:export\s+(?:default\s+)?|module\.exports\s*=\s*)(?:\{[^}]*\}|\w+)\s*;?\s*$', '', body)
        bodies.append(body.strip())
    same(bodies[0], bodies[1], pkg + ' ES vs CommonJS body')


def module_hash(pkg: str, data: dict[str, bytes]) -> None:
    record = json.loads(data[pkg + '.wasm.json'])
    for name in INDEXES:
        wasm = embedded(data[name])
        same(digest(wasm), record['wasm'], name + ' module digest')
        inspect(wasm, OPS[pkg])


def record(pkg: str, data: dict[str, bytes]) -> None:
    raw = data[pkg + '.wasm.json']
    doc = json.loads(raw)
    same(canon(doc) + b'\n', raw, pkg + ' canonical record + LF')
    same(set(doc), set('built fvdep library_commit loader modules name recipe runtime schema types verification_profile wasm'.split()),
         'record fields')
    same(doc['name'], pkg, 'record name')
    assert type(doc['schema']) is int and doc['schema'] == 1, 'record schema'
    assert re.fullmatch(r'\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ', doc['built']), 'built: UTC expected'
    datetime.datetime.fromisoformat(doc['built'])
    assert re.fullmatch(r'\d+\.\d+\.\d+', doc['fvdep']), 'fvdep version'
    same(doc['runtime'], 'fvdep/wasm-runtime/1', 'U21 H1 runtime')
    same(doc['recipe'], 'fvdep/wasm-build/1', 'U21 H1 recipe')
    assert isinstance(doc['verification_profile'], str) and doc['verification_profile'], 'verification profile'
    for k in ('wasm', 'loader', 'types'):
        assert re.fullmatch('[0-9a-f]{64}', doc[k]), k + ' digest'
    manifest = tomllib.loads(data['proof/fvdep.toml'].decode())
    pin = manifest['library']['commit']
    assert re.fullmatch('[0-9a-f]{40}', pin), 'library commit'
    same(doc['library_commit'], pin, 'record pin')
    same(sorted(manifest['modules']), list(OPS[pkg]), 'manifest operations')
    same(manifest.get('policy', {}).get('proof', 'required'), 'required', 'proof policy')
    lock = data['proof/fvdep.lock']
    locked = json.loads(lock)
    same(locked['schema'], 1, 'lock schema')
    receipts = locked['modules']
    same(sorted(r['request']['module'] for r in receipts), list(OPS[pkg]), 'lock operations')
    same([r['module'] for r in doc['modules']], list(OPS[pkg]), 'record operations')
    for row in doc['modules']:
        op = row['module']
        rec = next(r for r in receipts if r['request']['module'] == op)
        assert canon(rec) in lock, op + ' noncanonical receipt'
        same(row, dict(module=op, version=VERSION[op], shape=SHAPE[op], receipt=digest(canon(rec))), op + ' record')
        source = manifest['modules'][op]
        for key in ('version', 'shape', 'impl', 'proof'):
            same(rec['request'][key], source[key], op + ' ' + key)
        same(source['shape'], 'abi', op + ' shape')
        same(source['version'], VERSION[op], op + ' version')
        same(rec['library'], pin, op + ' library')
        same(rec['verification_profile'], doc['verification_profile'], op + ' profile')
        same(rec['policy'], 'required', op + ' policy')
        same(rec['evidence'], 'proof', op + ' evidence')
        same(rec['request']['adapter'], None, op + ' proof adapter')
        same(rec['digests']['adapter'], None, op + ' adapter digest')
        for key in ('impl_sources', 'proof_sources', 'phase1_export', 'solution_export', 'spec_closure'):
            assert re.fullmatch('[0-9a-f]{64}', rec['digests'][key]), op + ' receipt digest: ' + key


def notices(data: dict[str, bytes]) -> None:
    same(data['LICENSE'], (ROOT / 'LICENSE').read_bytes(), 'repository LICENSE')
    notice = ' '.join(data['NOTICE.md'].decode().split())
    lean = ' '.join((lean_root() / 'LICENSE').read_text().split())
    assert lean in notice, 'incomplete Lean licence'
    version = (ROOT / 'lean-toolchain').read_text().strip().split(':v')[-1]
    for term in (version, 'lean.h', 'LLVM', 'Lean'):
        assert term in notice, 'NOTICE.md missing ' + term
    assert re.search(r'copyright\s+(?:\(c\)\s*)?\d{4}', notice, re.I), 'Lean copyright line'


def tarball(lab: Lab, case: str) -> None:
    for pkg in OPS:
        path = lab.archive(pkg)
        data = members(path, modes=case == 'B1.files')
        if case == 'B1.files':
            files(pkg, data)
        elif case == 'B1.hooks':
            assert all(data.get(name) for name in INDEXES), 'missing executable entry points'
            no_hooks(json.loads(data['package.json']))
        elif case == 'B2.whole':
            code(pkg, data)
        elif case == 'B3.bytes':
            module_hash(pkg, data)
        elif case == 'B3.record':
            record(pkg, data)
        elif case == 'B4.exports':
            meta = json.loads(data['package.json'])
            metadata(pkg, meta)
            same(path.name, f"veriformatics-{pkg}-{meta['version']}.tgz", 'tarball name')
        else:
            notices(data)
