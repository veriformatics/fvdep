"""One-line faults of the packages' own code + of the packer that the suite must find (contract docs/contracts/U28-packages.md
T5). By hand after a change of either or of a case: python3 -I tests/packages/mutants.py [<part of a label>…]; exit 1 = one
survives. The module = the stand-in of tests/wasm, in C: nothing of fvdep is built."""

from __future__ import annotations

import concurrent.futures
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from tests.packages.harness import HERE, OPS, WASM, executable, lean_root  # noqa: E402 — siblings from this checkout under -I

BASE, ESCAPE, CALL, PACK = 'packages/base64/', 'packages/regexp-escape/', 'packages/call.js', 'packages/pack.py'
COMPILE = 'instantiate(Uint8Array.from(atob(wasm), (c) => c.charCodeAt(0)))'

# (label, edits, the case that finds it)
MUTANTS = [
    ('glue: the encoder for addresses has the other alphabet', [(BASE + 'glue.mjs', 'base64.encode_url', 'base64.encode')], 'A.node.current'),
    ('glue: the decoder for addresses reads the other alphabet', [(BASE + 'glue.mjs', 'base64.decode_url', 'base64.decode')], 'A.node.current'),
    ('glue: a refusal reads as no bytes', [(BASE + 'glue.mjs', 'call("base64.decode", text);', 'call("base64.decode", text) ?? new Uint8Array(0);')], 'A.node.current'),
    ('glue: a name too many', [(BASE + 'glue.mjs', 'decodeUrl };', 'decodeUrl, call };')], 'A.node.current'),
    ('glue: any value goes in', [(ESCAPE + 'glue.mjs', '  if (typeof string !== "string") throw new TypeError("Expected a string");\n', '')], 'A.node.current'),
    ('glue: a String object counts', [(ESCAPE + 'glue.mjs', 'typeof string !==', 'typeof string?.valueOf() !==')], 'A.node.current'),
    ('glue: another message', [(ESCAPE + 'glue.mjs', 'Expected a string', 'Expected a text')], 'A.node.current'),
    ('call: compiled at every call', [(CALL, 'functions ??=', 'functions =')], 'A4.load'),
    ('call: compiled at load', [(CALL, 'let functions;', f'let functions = {COMPILE};')], 'A4.load'),
    ('call: one failure stands for good', [(CALL, 'functions ??= ', 'if (functions === undefined) functions = null, functions = ')], 'A4.retry'),
    ('call: a way to decode that a browser lacks', [(CALL, COMPILE, 'instantiate(Buffer.from(wasm, "base64"))')], 'T2.chrome'),
    ('types: a decoder that never refuses', [(BASE + 'index.d.mts', 'decode(text: string): Uint8Array<ArrayBuffer> | null', 'decode(text: string): Uint8Array<ArrayBuffer>')], 'A6.nodenext'),
    ('types: any value may be escaped', [(ESCAPE + 'index.d.mts', '(string: string)', '(string: unknown)')], 'A6.bundler'),
    ('types: no form of their own for require', [(PACK, 'r"export = \\1"', 'r"export default \\1"')], 'A6.nodenext'),
    ('package.json: require finds the ES module', [(BASE + 'package.json', '"default": "./index.cjs"', '"default": "./index.mjs"')], 'A3.paths'),
    ('package.json: a script at the installation', [(ESCAPE + 'package.json', '"type": "module",', '"type": "module",\n  "scripts": { "postinstall": "true" },')], 'B1.hooks'),
    ('entry: not strict', [(PACK, '\'"use strict";\\n\\n\' if common else ""', '""')], 'B2.whole'),
    ('entry: the loader exports its own function', [(PACK, '"function instantiate(")', '"export function instantiate(")')], 'A.node.current'),
    ('entry: no version in the head', [(PACK, "{about['name']} {about['version']}:", "{about['name']}:")], 'B2.whole'),
    ('packer: npm may run scripts', [(PACK, '"--offline", "--ignore-scripts",', '"--offline",')], 'K1.pack'),
    ('packer: npm may ask the network', [(PACK, '"--offline", "--ignore-scripts",', '"--ignore-scripts",')], 'K1.pack'),
    ('packer: the hour of the build counts', [(PACK, ' if key != "built"}', '}')], 'K1.pack'),
    ('packer: the new record goes in', [(PACK, 'lock, kept.read_bytes())', 'lock, built["wasm.json"])')], 'K1.pack'),
    ('packer: --write without a new lock', [(PACK, '            run([os.path.abspath(fvdep), "lock"], project)\n', '            pass\n')], 'K1.write'),
    ('packer: --write forgets the lock', [(PACK, '{"proof/fvdep.lock": lock, kept.name', '{kept.name')], 'K1.write'),
    ('packer: the modes of the host', [(PACK, '        (at / path).chmod(0o644)\n', '')], 'K2.umask'),
    ('packer: another record', [(PACK, 'or lasting(kept.read_bytes()) != lasting(built["wasm.json"])', '')], 'K3.receipt'),
    ('packer: files that are not the record\'s', [(PACK, 'if sha256(made[part]) != record[key]:', 'if part == "wasm" and sha256(made[part]) != record[key]:')], 'K3.loader'),
    ('packer: a file too many', [(PACK, '                stop(f"the tarball holds {member.name}")\n', '                continue\n')], 'K3.extra'),
    ('packer: a file twice', [(PACK, 'left.pop(member.name, None)', 'left.get(member.name)'), (PACK, 'if left:', 'if not left:')], 'K3.duplicate'),
    ('packer: a file too few', [(PACK, 'if left:', 'if not left and files is None:')], 'K3.ignore'),
    ('packer: any mode', [(PACK, ' or stat.S_IMODE(member.mode) != 0o644', '')], 'K3.mode'),
    ('packer: any bytes', [(PACK, 'held is None or held.read() != wanted', 'held is None')], 'K3.content'),
    ('README: a sentence of the trust text is gone', [(BASE + 'README.md', 'Tests check the C code\naround it. ', '')], 'D.words'),
    ('README: a page that shows something else', [(BASE + 'README.md', '.encode("Hello")', '.encode("Hallo")')], 'T2.chrome'),
    ('README: a program that does not run', [(ESCAPE + 'README.md', 'import escapeStringRegexp from "@veriformatics/regexp-escape";', 'import { escapeStringRegexp } from "@veriformatics/regexp-escape";')], 'D.examples'),
]


def said(place: Path, edits: list[tuple[str, str, str]], case: str) -> str:
    """The case's line over the packages of a tree with these edits."""
    shutil.copytree(ROOT / 'packages', place / 'packages', ignore=shutil.ignore_patterns('__pycache__'))
    for name in ('LICENSE', 'lean-toolchain'):
        shutil.copyfile(ROOT / name, place / name)
    for name in ('Steps', 'StepsProof'):
        shutil.copytree(ROOT / 'steps' / name, place / 'steps' / name)
    for path, old, new in edits:
        text = (place / path).read_text(encoding='utf-8')
        if text.count(old) != 1:
            sys.exit(f'mutants: {path}: {old.splitlines()[0]!r} is there {text.count(old)} times')
        (place / path).write_text(text.replace(old, new), encoding='utf-8')
    command = str(WASM / 'standin/command.py')
    executable(place / 'fvdep', f'''#!{sys.executable} -I
import os, runpy, sys
sys.dont_write_bytecode = True
os.environ.update(PLANT='', CONTROL_ROOT={str(place)!r}, FVDEP_CACHE={str(place / 'cache')!r}, WASM_TOOLS={str(lean_root())!r})
sys.argv[0] = {command!r}
runpy.run_path({command!r}, run_name='__main__')
''')
    packer = place / 'packages/pack.py'
    if not case.startswith('K'):
        for name in OPS:
            done = subprocess.run([sys.executable, '-I', packer, name, '--fvdep', place / 'fvdep', '--npm',
                                   ROOT / '.tools/node/bin/npm', '--out', place / 'out', '--write'], capture_output=True, text=True)
            if done.returncode:
                return 'the packer stops: ' + ' '.join(done.stderr.split())[-300:]
    done = subprocess.run([sys.executable, '-I', HERE / 'run.py', '--case', case, '--tarballs', place / 'out', '--packer', packer,
                           '--esbuild', ROOT / '.tools/esbuild/bin/esbuild'], capture_output=True, text=True)
    return done.stdout.strip() or ' '.join(done.stderr.split())[-300:]


def main() -> int:
    chosen = [one for one in MUTANTS if not sys.argv[1:] or any(part in one[0] for part in sys.argv[1:])]
    clean = [('', [], case) for case in sorted({case for _, _, case in chosen})]
    wrong = 0
    with tempfile.TemporaryDirectory(prefix='packages-mutants-') as scratch, concurrent.futures.ThreadPoolExecutor(6) as pool:
        ran = [pool.submit(said, Path(scratch) / str(i), edits, case) for i, (_, edits, case) in enumerate(clean + chosen)]
        for (label, _, case), one in zip(clean + chosen, ran, strict=True):
            line = one.result()
            if not label:
                found = line == f'PASS {case}'
                print(f'clean {line[:300]}' if found else f'NOT GREEN: {line[:300]}', flush=True)
            else:
                found = line.startswith(f'FAIL {case}: ')
                print(f'killed by {case}: {label}' if found else f'SURVIVES: {label}: {line[:300]}', flush=True)
            wrong += not found
    print(f'mutants: {len(chosen)} faults, {wrong} not as they must be')
    return wrong > 0


if __name__ == '__main__':
    sys.exit(main())
