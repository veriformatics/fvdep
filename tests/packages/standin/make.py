"""Small independent package projects for --self. No generated project is proof evidence."""

import json
import shutil
import sys

from tests.packages.harness import ARITHMETIC, HERE, OPS, VERSION, WASM, Lab, executable, lean_root
from tests.packages.packing import build, tools
from tests.wasm.fixtures import ROOT, execute, manifest

GLUE = '''let loaded;
function programs() {
  return loaded ??= instantiate(Uint8Array.from(atob(encoded), c => c.charCodeAt(0)));
}
'''
ESC = '''function escapeStringRegexp(text) {
  if (typeof text !== "string") throw new TypeError("Expected a string");
  return programs()["regexp.escape"](text);
}
'''
B64 = '''function encode(bytes) { return programs()["base64.encode"](bytes); }
function encodeUrl(bytes) { return programs()["base64.encode_url"](bytes); }
function decode(text) { return programs()["base64.decode"](text); }
function decodeUrl(text) { return programs()["base64.decode_url"](text); }
'''
TYPES = '''function encode(bytes: Uint8Array): string;
function encodeUrl(bytes: Uint8Array): string;
function decode(text: string): Uint8Array<ArrayBuffer> | null;
function decodeUrl(text: string): Uint8Array<ArrayBuffer> | null;
'''


def metadata(pkg: str) -> dict:
    return dict(name='@veriformatics/' + pkg, version='1.0.0', type='module', sideEffects=False,
                engines={'node': '>=22.12'}, license='(Apache-2.0 WITH LLVM-exception) AND Apache-2.0',
                repository=dict(type='git', url='git+https://github.com/veriformatics/fvdep.git', directory='packages/' + pkg),
                publishConfig={'access': 'public'}, exports={'.': {
                    'import': {'types': './index.d.mts', 'default': './index.mjs'},
                    'require': {'types': './index.d.cts', 'default': './index.cjs'}, 'default': './index.mjs'},
                    './package.json': './package.json'})


def readme(pkg: str) -> str:
    name = '@veriformatics/' + pkg
    base = pkg == 'base64'
    binding, call, answer = ('{ decodeUrl }', 'decodeUrl("TQ==")', '77') if base else ('escape', 'escape("a.b")', r'\x61\.b')
    fence, tick = chr(96) * 3, chr(96)
    return f'''# {name} (test double)

{ARITHMETIC}
See {tick}proof/fvdep.toml{tick}, {tick}proof/fvdep.lock{tick} and {tick}{pkg}.wasm.json{tick}.

{fence}sh
npm install {name}
{fence}

{fence}js
import {binding} from "{name}";
{call};
{fence}

{fence}js
const {binding} = require("{name}");
{call};
{fence}

{fence}html
<script type="module">
  import {binding} from "/node_modules/{name}/index.mjs";

  document.body.append(String({call})); // {answer}
</script>
{fence}
'''


def project(lab: Lab, pkg: str) -> None:
    src = lab.packer.parent / pkg
    proof = src / 'proof'
    proof.mkdir(parents=True)
    entries = {}
    for op in OPS[pkg]:
        name = ('Regexp.Escape.V2_0_0.Runs' if op == 'regexp.escape' else
                'Base64.Encode.Table' if 'encode' in op else 'Base64.Decode.InPlace')
        entries[op] = dict(version=VERSION[op], shape='abi', impl_modules=['Steps.' + name],
                           proof_modules=['StepsProof.' + name], impl='Steps.' + name + '.run',
                           proof='StepsProof.' + name + '.correct')
    manifest(proof, 'a' * 40, entries)
    (src / 'package.json').write_text(json.dumps(metadata(pkg)))
    base = pkg == 'base64'
    (src / 'glue.js').write_text(GLUE + (B64 if base else ESC))
    if base:
        esm = TYPES.replace('function', 'export declare function')
        cjs = 'declare namespace b {\n' + TYPES + '}\nexport = b;\n'
    else:
        esm = 'export default function escapeStringRegexp(text: string): string;\n'
        cjs = 'declare function escapeStringRegexp(text: string): string;\nexport = escapeStringRegexp;\n'
    (src / 'index.d.mts').write_text(esm)
    (src / 'index.d.cts').write_text(cjs)
    (src / 'README.md').write_text(readme(pkg))
    version = (ROOT / 'lean-toolchain').read_text().strip().split(':v')[-1]
    (src / 'NOTICE.md').write_text(f'Lean {version} library and lean.h; copyright 2026. No LLVM exception.\n' +
                                   (lean_root() / 'LICENSE').read_text())
    made = lab.root / pkg
    build(lab, pkg, proof, made, lock=True)
    record = pkg + '.wasm.json'
    shutil.copyfile(made / record, src / record)


def make(lab: Lab) -> None:
    root = lab.packer.parents[1]
    lab.packer.parent.mkdir(parents=True)
    lab.tarballs.mkdir()
    shutil.copyfile(HERE / 'standin/pack.py', lab.packer)
    shutil.copyfile(ROOT / 'LICENSE', root / 'LICENSE')
    for name in ('Steps', 'StepsProof'):
        shutil.copytree(ROOT / 'steps' / name, root / 'steps' / name)
    shim = lab.root / 'fvdep'
    executable(shim, f'#!/bin/sh\nexec "{sys.executable}" -I "{WASM / "standin/command.py"}" "$@"\n')
    for pkg in OPS:
        project(lab, pkg)
        execute([sys.executable, '-I', lab.packer, pkg, '--out', lab.tarballs, '--fvdep', shim, '--npm', lab.npm],
                root, tools(lab)).code(0)
