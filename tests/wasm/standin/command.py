"""Local positive/negative control for build-wasm. The receipts here are test data, never evidence."""

import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tomllib
from typing import NoReturn

HERE = Path(__file__).resolve().parent
FAULT = os.environ['PLANT']
ROOT = Path(os.environ['CONTROL_ROOT'])
TOOLS = Path(os.environ['WASM_TOOLS']) / 'bin'
USE = 'Usage: fvdep build-wasm <id>… [--name <name>] [--out <dir>] [--project <dir>]'
TRUST = 'Trusted base: lock-receipts, lean'
EXTRA = ("WebAssembly delivery also trusts: wasm-build (fvdep/wasm-build/1: Lean's compiler, clang, wasm-ld), "
         "wasm-runtime (fvdep/wasm-runtime/1: tested, not proven), wasm-loader (tested, not proven), "
         "the engine that runs it")
SCOPE = ("The module imports nothing, so under WebAssembly's rules it reaches no file, no network, "
         "no clock and no source of randomness")
SHAPES = {'encode': 'V1_0_0.encoder', 'encode_url': 'V1_0_0.encoder', 'decode': 'V1_0_0.decoder',
          'decode_url': 'V1_0_0.decoder', 'escape': 'V1_1_0.utf16le'}


def line(s: str) -> str:
    return s.replace('\t', '\\t').replace('\n', '\\n')


def stop(msg: str = USE, rc: int = 2) -> NoReturn:
    print(line(msg), file=sys.stderr if rc == 2 else sys.stdout)
    raise SystemExit(rc)


def canonical(x) -> bytes:
    return json.dumps(x, separators=(',', ':'), sort_keys=True).encode()


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def parse(argv: list[str]):
    if argv == ['help', 'build-wasm']:
        stop(USE, 0)
    options, ids = {}, []
    if argv[0] == '--project':
        options['--project'] = argv[1]
        argv = argv[2:]
    command, *args = argv
    if command != 'build-wasm':
        return command, Path.cwd(), {}, args
    if args == ['--help']:
        stop(USE, 2 if FAULT == 'help-exit' else 0)
    while args:
        arg = args.pop(0)
        if arg in ('--name', '--out', '--project'):
            if not args or (arg in options and FAULT != 'repeat-option'):
                stop()
            options[arg] = args.pop(0)
        elif re.fullmatch(r'[a-z][a-z0-9]*\.[a-z][a-z0-9]*(?:_[a-z][a-z0-9]*)*', arg):
            if arg in ids and FAULT != 'repeat-id':
                stop()
            ids.append(arg)
        else:
            stop()
    if not ids or (len(ids) > 1 and '--name' not in options):
        stop()
    name = options.setdefault('--name', 'fvdep_' + ids[0].replace('.', '_'))
    bound = {'name-65': 64, 'name-64': 62}.get(FAULT, 63)
    if not re.fullmatch(r'[a-z][a-z0-9_-]{0,' + str(bound) + '}', name):
        stop()
    if '--out' in options and (not options['--out'] or
                               (options['--out'].startswith('-') and FAULT != 'dash-out')):
        stop()
    if '--project' in options and FAULT != 'ignore-project':
        project = Path(options['--project']).resolve()
    else:
        project = next((d for d in [Path.cwd(), *Path.cwd().parents] if (d / 'fvdep.toml').is_file()), Path.cwd())
    if not (project / 'fvdep.toml').is_file():
        stop('missing project' if FAULT == 'no-project' else 'No fvdep.toml found. Run "fvdep init" in your project directory.')
    return command, project, options, ids


def wasm(ids: list[str], alt: bool) -> bytes:
    flags = ['-D' + op.split('.')[1].upper() for op in ids]
    if alt:
        flags.append('-DREVERSE')
    if FAULT in {'FAIL_EMPTY', 'LEAK_CALL', 'ALLOW_REUSE', 'FORGET_TRAP', 'REFUSE_ON_OOM',
                 'SWAP', 'BAD_ANSWER', 'FAKE_REFUSAL'}:
        flags.append('-D' + FAULT)
    if FAULT == 'order-dependent' and ids[0] == 'base64.decode':
        flags.append('-DREVERSE')
    obj = ROOT / 'standin.o'
    binary = ROOT / ('-'.join(flags) + '.wasm')
    if not binary.exists():
        subprocess.run([TOOLS / 'clang', '--target=wasm32-unknown-unknown', '-Os', '-ffreestanding',
                        '-std=gnu11', '-Wall', '-Wextra', '-Werror', *flags, '-c', HERE / 'module.c', '-o', obj],
                       check=True)
        subprocess.run([TOOLS / 'ld.lld', '-flavor', 'wasm', '--no-entry', '--gc-sections', '--stack-first',
                        '--strip-all', '-z', 'stack-size=1048576', '--max-memory=2147483648', obj, '-o', binary],
                       check=True)
    return binary.read_bytes() + (b'\x00\x02\x01x' if FAULT == 'custom-section' else b'')


def loader(name: str, forms: dict, labels: list[str]) -> bytes:
    source = (HERE / 'loader.mjs').read_text().replace('%NAME%', name).replace('%HEAD%', ', '.join(labels))
    source = source.replace('/* FORMS */ {}', json.dumps(forms))
    edits = {'broken-view': ('new WebAssembly.Module(x)', 'new WebAssembly.Module(x.buffer || x)'),
             'thawed': ('Object.freeze(api)', 'api'), 'licence': ('LLVM-exception', 'other'),
             'truncate': ('view.set(input)', 'view.set(input.subarray(1))'),
             'wrong-null': ('if (result.getUint32(0, true)) return null', 'if (result.getUint32(0, true)) return undefined'),
             'code-units': ('x.charCodeAt(i / 2) >> 8', '0'),
             'subclass': ('size = length.call(x)', 'size = x.byteLength'), 'borrowed': ('data.slice()', 'data'),
             'host-endian': ('const result = new DataView', 'void new Uint32Array(buffer); const result = new DataView'),
             'size-id': ("id + ': failed'", "'too large'"), 'no-cause': ('{ cause }', '{}'),
             'keep-large': ('buffer.byteLength > 64', 'buffer.byteLength > 2048')}
    if FAULT in edits:
        old, new = edits[FAULT]
        assert source.count(old) == 1, old
        source = source.replace(old, new)
    return source.encode()


def types(forms: dict, labels: list[str]) -> bytes:
    result = '/** source: WebAssembly.Module, ArrayBuffer or Uint8Array */\n'
    result += 'export declare function instantiate(source: object): {\n'
    for (op, form), label in zip(forms.items(), labels, strict=True):
        a, b = {'encoder': ('Uint8Array', 'string'), 'decoder': ('string', 'Uint8Array | null'),
                'utf16le': ('string', 'string')}[form]
        result += f'  /** {label} {form} */\n  readonly "{op}": (input: {a}) => {b};\n'
    if FAULT == 'mutable':
        result = result.replace('readonly ', '', 1)
    return (result + '};\n').encode()


def io(what: str) -> NoReturn:
    stop('infra io: ' + what)


def publish(out: Path, name: str, data: list[bytes]) -> None:
    try:
        out.mkdir(exist_ok=True, parents=FAULT == 'make-parents')
    except OSError as exc:
        io(f'the output directory {out} could not be created: {exc.strerror}')
    guard = out / '.fvdep-wasm.lock'
    if guard.is_symlink():
        io(f'{guard} is a link (never followed)' if FAULT != 'guard-link' else 'guard invalid')
    if guard.exists() and not guard.is_file():
        io(f'{guard} is not a regular file')
    with guard.open('a') as f:
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            if FAULT == 'busy-line':
                stop('busy')
            stop(f'Another fvdep build-wasm is writing {out}. Wait for it to finish, then run the command again.')
        paths = [out / (name + ext) for ext in ('.wasm', '.mjs', '.d.mts', '.wasm.json')]
        try:
            paths[-1].unlink(missing_ok=True)
        except OSError as exc:
            io(f'{paths[-1]} could not be removed: {exc.strerror}')
        if FAULT == 'other-file' and (out / 'keep').exists():
            (out / 'keep').write_text('changed')
        if FAULT == 'clobber-c' and (out / 'fvdep-build.json').exists():
            (out / 'fvdep-build.json').unlink()
        for path, payload in zip(paths, data, strict=True):
            tmp = out / 'temp'
            try:
                tmp.write_bytes(payload)
                tmp.replace(path)
            except OSError as exc:
                tmp.unlink(missing_ok=True)
                if FAULT == 'stale-record':
                    paths[-1].write_text('old')
                io(f'{path} could not be written: {exc.strerror}')


def main() -> None:
    cmd, project, options, ids = parse(sys.argv[1:])
    if cmd == '--version':
        stop('fvdep 0.1.0', 0)
    spec = tomllib.loads((project / 'fvdep.toml').read_text())
    modules, pin = spec['modules'], spec['library']['commit']
    lock = project / 'fvdep.lock'
    status = f'Status as of library commit {pin} (never fetched)'
    if cmd in ('lock', 'status'):
        receipts = []
        for op, row in modules.items():
            request = dict(module=op, impl=row.get('impl'), shape=row.get('shape'), version=row['version'],
                           proof=row['proof'], adapter=None)
            digests = {k: sha(canonical([request, k])) for k in
                       ('impl_sources', 'proof_sources', 'phase1_export', 'solution_export', 'spec_closure')}
            receipts.append(dict(request=request, evidence='proof', verification_profile='standin', library=pin,
                                 policy='required', checked='2000-01-01T00:00:00Z', digests={**digests, 'adapter': None}))
            print('PROVEN' if cmd == 'lock' else 'DELIVERED', op + '@' + row['version'], row.get('impl'))
        if cmd == 'lock':
            lock.write_bytes(canonical(dict(modules=receipts, schema=1)) + b'\n')
        print(TRUST, status, sep='\n')
        return
    if cmd == 'build-lib':
        out = Path(ids[ids.index('--out') + 1])
        out.mkdir(exist_ok=True)
        for file in ('fvdep-build.json', '.fvdep-build.lock', 'libfvdep_shim.so.1', 'fvdep_base64_encode.h',
                     'libfvdep_base64_encode.so'):
            (out / file).write_bytes(b'' if file.startswith('.') else b'C')
        return
    assert cmd == 'build-wasm'
    for op in sorted(ids) if FAULT == 'sort-membership' else ids:
        if op not in modules:
            stop(f'{op} is not a module of fvdep.toml')
    order = sorted(ids)
    for op in ids if FAULT == 'argv-first' else order:
        row = modules[op]
        if row.get('shape') != 'abi':
            what = 'shape fn' if row.get('shape') else 'test evidence'
            if FAULT == 'test-as-fn':
                what = 'shape fn'
            stop(f"NOT BUILT {op}@{row['version']}: build-wasm builds a proof module of shape abi; "
                 f'fvdep.toml gives {op} {what}', 2 if FAULT == 'shape-exit' else 1)
    name = options['--name']
    dest = options.get('--out', str(project / 'fvdep-build'))
    out = Path(dest)
    try:
        mode = out.lstat().st_mode
    except FileNotFoundError:
        mode = None
    except OSError as exc:
        io(f'the output directory {out} could not be examined: {exc.strerror}')
    cache = Path(os.environ['FVDEP_CACHE'])
    if out.resolve().is_relative_to(cache.resolve()) or cache.resolve().is_relative_to(out.resolve()):
        if FAULT == 'overlap':
            io('cache overlaps')
        io(f'the output directory {out} overlaps the cache directory {cache}')
    if mode is not None and not stat.S_ISDIR(mode):
        if FAULT == 'out-link':
            io('bad path')
        io(f'the output directory {out} is ' + ('a link (never followed)' if stat.S_ISLNK(mode) else 'not a directory'))
    receipts = {r['request']['module']: r for r in json.loads(lock.read_text())['modules']}
    rows, labels, forms = [], [], {}
    for op in order:
        rec = receipts[op]
        version = modules[op]['version']
        labels.append(op + '@' + version)
        shape = 'Fvdep.Abi.' + SHAPES[op.split('.')[1]]
        forms[op] = shape.split('.')[-1]
        rows.append(dict(module=op, version=version, shape=shape,
                         receipt=sha(canonical(rec) + (b'\n' if FAULT == 'receipt-lf' else b''))))
    alt = any(row.get('impl') == 'zulu' for row in modules.values()) and FAULT != 'same-program'
    binary = wasm(ids, alt)
    js = loader(name, forms, labels)
    ts = types(forms, labels)
    now = datetime.datetime.now(datetime.UTC).strftime('%Y-%m-%dT%H:%M:%SZ')
    doc = dict(built=now, fvdep='0.1.0', library_commit=pin, loader=sha(js), modules=rows, name=name,
               recipe='fvdep/wasm-build/1', runtime='fvdep/wasm-runtime/1', schema=1, types=sha(ts),
               verification_profile='standin', wasm=sha(binary))
    if FAULT == 'loader-digest':
        doc['loader'] = sha(ts)
    if FAULT == 'bad-default' and name.startswith('fvdep_'):
        name = 'different'
    publish(out, name, [binary, js, ts, canonical(doc) + b'\n'])
    try:
        print(line(f'Built {dest}/{name}.wasm for {", ".join(labels)}'), TRUST,
              'trust omitted' if FAULT == 'trust-line' else EXTRA, SCOPE, status, sep='\n', flush=True)
    except BrokenPipeError:
        os._exit(0 if FAULT == 'pipe-exit' else 2)


if __name__ == '__main__':
    main()
