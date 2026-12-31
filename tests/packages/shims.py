"""K shims: record the actual calls. Mutate npm's own archive after the packer hands it the staging tree."""

import io
import json
import os
import shutil
import subprocess
import sys
import tarfile
from pathlib import Path

from tests.packages.harness import OPS, WASM, project_files
from tests.wasm.fixtures import HOST_HANG, canon, digest


def emit(**event) -> None:
    with Path(os.environ['CONTROL_LOG']).open('a') as stream:
        print(json.dumps(event), file=stream)


def take(args: list[str], key: str) -> str:
    index = args.index(key)
    args.pop(index)
    return args.pop(index)


def fvdep(args: list[str], name: str, fault: str) -> int:
    project = Path(take(args, '--project')).resolve() if '--project' in args else Path.cwd()
    cmd, *params = args
    manifest = (project / 'fvdep.toml').read_bytes()
    sources = {key: digest((project / key).read_bytes()) for key in project_files(manifest)}
    event = dict(cmd=cmd, project=str(project), manifest=digest(manifest), sources=sources)
    if cmd == 'lock':
        assert not params, params
        code = subprocess.call([sys.executable, '-I', WASM / 'standin/command.py', 'lock'], cwd=project, timeout=HOST_HANG)
        emit(**event, lock=digest((project / 'fvdep.lock').read_bytes()))
        return code
    assert cmd == 'build-wasm', args
    out = Path(take(params, '--out')).resolve()
    assert take(params, '--name') == name and sorted(params) == list(OPS[name]), args
    event.update(lock=digest((project / 'fvdep.lock').read_bytes()))
    if fault == 'delivery':
        emit(**event, fault=fault)
        print('NOT BUILT ' + params[0] + ': not delivered')
        return 1
    original = Path(os.environ['CONTROL_BUILD'])
    out.mkdir(exist_ok=True)
    for ext in ('.wasm', '.mjs', '.d.mts', '.wasm.json'):
        src = original / (name + ext)
        shutil.copyfile(src, out / src.name)
    record = out / (name + '.wasm.json')
    doc = json.loads(record.read_bytes())
    if fault == 'record':
        doc['library_commit'] = 'e' * 40
    elif fault == 'receipt':
        doc['modules'][0]['receipt'] = '0' * 64
    elif fault in ('wasm', 'loader', 'types'):
        path = out / (name + {'wasm': '.wasm', 'loader': '.mjs', 'types': '.d.mts'}[fault])
        path.write_bytes(path.read_bytes() + b' ')
    record.write_bytes(canon(doc) + b'\n')
    emit(**event, fault=fault if fault in ('wasm', 'loader', 'types', 'receipt', 'record') else '')
    print('Built', out / (name + '.wasm'), 'for', ', '.join(sorted(params)))
    return 0


def tamper(path: Path, fault: str) -> None:
    entries = []
    with tarfile.open(path, 'r:gz') as tar:
        for member in tar:
            f = tar.extractfile(member)
            assert f is not None, member.name
            entries.append((member, f.read()))
    i = next(i for i, (info, _) in enumerate(entries) if info.name.endswith('.lean'))
    info, data = entries[i]
    if fault == 'ignore':
        del entries[i]
    elif fault == 'extra':
        entries.append((tarfile.TarInfo('package/proof/extra.lean'), b''))
    elif fault == 'duplicate':
        entries.append((info, data))
    elif fault == 'mode':
        info.mode = 0o600
    elif fault == 'link':
        info.type, info.linkname, info.size = tarfile.SYMTYPE, 'fvdep.toml', 0
    elif fault == 'content':
        entries[i] = (info, bytes([data[0] ^ 1]) + data[1:])
    else:
        raise ValueError(fault)
    with tarfile.open(path, 'w:gz') as tar:
        for info, data in entries:
            tar.addfile(info, io.BytesIO(data))


def npm(args: list[str], name: str, fault: str) -> int:
    assert 'pack' in args, args
    def option(key: str) -> bool:
        setting = 'npm_config_' + key.replace('-', '_')
        return ('--' + key in args or '--' + key + '=true' in args or
                any(k.lower() == setting and v.lower() in ('true', '1') for k, v in os.environ.items()))
    env = os.environ | {'npm_config_offline': 'true', 'npm_config_ignore_scripts': 'true'}
    code = subprocess.call([os.environ['CONTROL_NPM'], *args], env=env, timeout=HOST_HANG)
    changed = fault in ('ignore', 'extra', 'duplicate', 'mode', 'link', 'content')
    if changed:
        where = Path.cwd()
        for i, arg in enumerate(args):
            if arg == '--pack-destination':
                where = Path(args[i+1])
            elif arg.startswith('--pack-destination='):
                where = Path(arg.partition('=')[2])
        [path] = where.glob(f'veriformatics-{name}-*.tgz')
        tamper(path, fault)
    emit(cmd='pack', offline=option('offline'), ignore=option('ignore-scripts'), fault=fault if changed else '')
    return code


def main(kind: str) -> int:
    return (npm if kind == 'npm' else fvdep)(sys.argv[1:], os.environ['CONTROL_PACKAGE'], os.environ['CONTROL_PLANT'])
