"""U28: one isolated consumer, its inputs, and the boundary programs it can call."""

import json
import os
import random
import shutil
import subprocess
import tomllib
from functools import cached_property
from pathlib import Path

from tests.statements import reference
from tests.wasm.engines import questions, written
from tests.wasm.fixtures import DEC, DURL, ENC, ESC, FOUR, HOST_HANG, ROOT, URL, canon, execute, same

HERE = Path(__file__).resolve().parent
WASM = HERE.parent / 'wasm'
OPS = {'regexp-escape': (ESC,), 'base64': tuple(sorted(FOUR))}
VERSION = {op: ('2.0.0' if op == ESC else '1.1.0') for op in (*FOUR, ESC)}
SCOPE = '@veriformatics/'
ARITHMETIC = ("Lean proofs cover the results of the runtime's arithmetic on big numbers. Tests check the C code "
              "around it. The proofs do not cover the compiled WebAssembly file, the rest of the runtime or its limits.")


def lean_root() -> Path:
    return Path(subprocess.check_output(['lean', '--print-prefix'], cwd=ROOT, text=True, timeout=HOST_HANG).strip())


def project_files(manifest: bytes) -> set[str]:
    return {name.replace('.', '/') + '.lean'
            for module in tomllib.loads(manifest.decode())['modules'].values()
            for group in ('impl_modules', 'proof_modules') for name in module[group]}


def executable(path: Path, text: str) -> None:
    subprocess.run(['tee', path], input=text.encode(), stdout=subprocess.DEVNULL, check=True, timeout=HOST_HANG)
    path.chmod(0o755)


def vectors(seed: int) -> bytes:
    """The saved oracle examples + N3's exact question generator. N3's saved transcript can travel with the tarballs."""
    examples = json.loads((ROOT / 'steps/records/examples.json').read_text())['examples']
    rows: list = []
    rng = random.Random(seed)
    for op in (*OPS['base64'], ESC):
        version = VERSION[op]
        inputs = questions(op, version, rng)
        saved = examples[f'{op}@{version}']
        same([row['args'] for row in saved], inputs[:len(saved)], op + ' oracle examples')
        for i, args in enumerate(inputs):
            given = args[0]
            answer = saved[i].get('answer') if i < len(saved) else reference.answer(op, args)
            if op in (ENC, URL):
                assert isinstance(answer, str), f'{op}: missing answer'
                rows.append([op, {'b': given}, written(reference.units(answer))])
            elif op in (DEC, DURL):
                rows.append([op, written(reference.units(given)), None if answer is None else {'b': answer}])
            else:
                rows.append([op, written(given), written(answer)])
    if src := os.getenv('FVDEP_PACKAGE_ANSWERS'):
        groups = json.loads(Path(src).read_bytes())[:2]
        actual = [row for group in groups for row in group]
        same(len(actual), len(rows), 'N3 oracle count')
        for i, (got, expected) in enumerate(zip(actual, rows, strict=True)):
            same(got, expected, f'N3 oracle input or answer {i} (same FVDEP_TEST_SEED required)')
        rows = actual
    return b'export default ' + canon([rows]) + b';\n'


class Lab:
    def __init__(self, args, root: Path, tarballs: Path, packer: Path, seed: int, fault=''):
        self.args, self.root, self.tarballs, self.packer = args, root, tarballs, packer
        self.seed, self.fault = seed, fault
        self.node, self.oldest, self.tsc, self.esbuild = args.node, args.oldest, args.tsc, args.esbuild
        self.npm = self.node.with_name('npm')
        root.mkdir(parents=True, exist_ok=True)
        self.env = {k: v for k, v in os.environ.items() if not k.lower().startswith(('npm_', 'node_'))}
        self.env.update(PATH=f'{self.node.parent}{os.pathsep}{os.environ["PATH"]}',
                        npm_config_offline='true', npm_config_audit='false', npm_config_fund='false',
                        npm_config_ignore_scripts='true', npm_config_update_notifier='false',
                        npm_config_cache=str(root / 'npm'), npm_config_userconfig=os.devnull,
                        npm_config_registry='http://127.0.0.1:1/', FVDEP_CACHE=str(root / 'cache'))

    def archive(self, package: str) -> Path:
        pattern = f'veriformatics-{package}-*.tgz'
        found = list(self.tarballs.glob(pattern))
        assert len(found) == 1, f'expected one {pattern}, got {len(found)}'
        return found[0]

    def install(self, dest: Path, archives: list[Path]) -> Path:
        dest.mkdir()
        (dest / 'package.json').write_text('{"private":true}\n')
        args = [self.npm, 'install', '--offline', '--ignore-scripts', '--no-audit', '--no-fund', *archives]
        execute(args, dest, self.env).code(0)
        return dest

    @cached_property
    def installed(self) -> Path:
        return self.install(self.root / 'consumer', [self.archive(name) for name in OPS])

    @cached_property
    def consumer(self) -> Path:
        dest = self.installed
        for name in ('node.mjs', 'probes.mjs', 'reference.mjs', 'observe.mjs', 'page.mjs'):
            shutil.copyfile(HERE / name, dest / name)
        for name in ('answers.mjs', 'reference.mjs'):
            shutil.copyfile(WASM / name, dest / ('u21-' + name))
        # One immutable corpus per invocation, shared by the controls' fresh consumers.
        shared = self.root.parent / 'vectors.mjs'
        if not shared.exists():
            shared.write_bytes(vectors(self.seed))
        shutil.copyfile(shared, dest / 'vectors.mjs')
        return dest

    def run(self, argv: list, where: Path):
        result = execute(argv, where, self.env)
        if result.rc:
            output = result.err or result.out
            cause = next((line for line in output.splitlines() if 'Error: ' in line), output[:500])
            raise AssertionError(f'{Path(argv[0]).name} exit {result.rc}: {cause}')
        return result
