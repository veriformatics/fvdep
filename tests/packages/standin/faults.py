"""One fault per test, only for --self. Each test sees a clean and a broken input through exactly the same path."""

import base64
import json
from pathlib import Path
import shutil

from tests.packages.archive import archive, embedded, members
from tests.packages.harness import OPS, Lab
from tests.wasm.fixtures import canon

FAULT = {
    'A.node.current': 'swap-url-encoder', 'A.node.oldest': 'drop-surrogate',
    'A.node.current-flag': 'swallow-refusal', 'A.node.oldest-flag': 'accept-boxed',
    'A3.paths': 'private-path', 'A4.load': 'eager-compile', 'A4.retry': 'cache-error',
    'A4.none': 'no-engine-fallback', 'A4.realms': 'realm-leak', 'A5.trap': 'omit-cause',
    'A6.nodenext': 'esm-drop-null', 'A6.bundler': 'cjs-any-argument',
    'B1.files': 'extra-source', 'B1.hooks': 'install-hook', 'B2.whole': 'different-glue',
    'B3.bytes': 'one-wasm-byte', 'B3.record': 'wrong-receipt', 'B4.exports': 'default-first',
    'B5.licences': 'short-licence', 'D.words': 'omit-arithmetic', 'D.files': 'dead-link',
    'D.examples': 'wrong-call', 'D.measurements': 'unrecorded-time', 'T2.bundle': 'bundle-glue', 'T2.chrome': 'eager-decode',
    'T2.firefox': 'worker-only', 'T4.versions': 'shared-compiled-copy',
}


# A broken fixture, missing tool or unrelated refusal is not credit for the planted fault.
REASONS = {
    'A.node.oldest': 'regexp.escape', 'A.node.oldest-flag': 'escape wrong argument',
    'A.node.current': 'view of a buffer (url)', 'A.node.current-flag': 'base64.decode',
    'A3.paths': 'base64/index.mjs', 'A4.load': 'compiled at load', 'A4.retry': 'compile control',
    'A4.none': 'without WebAssembly', 'A4.realms': 'another realm', 'A5.trap': 'cause',
    'A6.nodenext': 'consumer.mts', 'A6.bundler': 'consumer.cts',
    'B1.files': 'extra.lean', 'B1.hooks': 'has scripts', 'B2.whole': 'ES vs CommonJS body',
    'B3.bytes': 'index.cjs module digest', 'B3.record': 'record.receipt', 'B4.exports': 'ordered exports',
    'B5.licences': 'incomplete Lean licence', 'D.words': 'U27 O1', 'D.files': 'Absent.lean',
    'D.examples': 'TypeError', 'D.measurements': '246.123 ms', 'T2.bundle': 'view of a buffer (url)',
    'T2.chrome': 'decoded at load', 'T2.firefox': 'worker: Error: encode',
    'T4.versions': 'base64 did not compile', 'K1.pack': 'npm pack without',
    'K1.write': 'record not written back', 'K2.umask': 'archive differs across umasks',
}


def expected(case: str) -> str:
    return case.split('.')[-1] + ': packer exit' if case.startswith('K3.') else REASONS[case]


def corrupt(data: dict[str, bytes], fault: str) -> None:
    def change(name: str, old: str, new: str) -> None:
        assert old.encode() in data[name], f'plant anchor missing: {old}'
        data[name] = data[name].replace(old.encode(), new.encode(), 1)

    if fault in ('install-hook', 'default-first', 'private-path'):
        pkg = json.loads(data['package.json'])
        if fault == 'install-hook':
            pkg['scripts'] = dict(install='echo install')
        elif fault == 'default-first':
            entry = pkg['exports']['.']
            pkg['exports']['.'] = {'default': entry['default'], **entry}
        else:
            pkg['exports']['./index.mjs'] = './index.mjs'
        data['package.json'] = json.dumps(pkg).encode()
    elif fault == 'extra-source':
        data['proof/extra.lean'] = b''
    elif fault == 'short-licence':
        data['NOTICE.md'] = data['NOTICE.md'][:120]
    elif fault == 'wrong-receipt':
        doc = json.loads(data['base64.wasm.json'])
        doc['modules'][1]['receipt'] = '0' * 64
        data['base64.wasm.json'] = canon(doc) + b'\n'
    elif fault == 'one-wasm-byte':
        name = 'index.cjs'
        wasm = embedded(data[name])
        changed = wasm[:-1] + bytes([wasm[-1] ^ 1])
        data[name] = data[name].replace(base64.b64encode(wasm), base64.b64encode(changed))
    elif fault == 'dead-link':
        data['README.md'] += b'\nSee proof/Absent.lean\n'
    elif fault == 'unrecorded-time':
        data['README.md'] += b'\nA call takes 246.123 ms.\n'
    elif fault == 'omit-arithmetic':
        change('README.md', 'Tests check', 'Tests skip')
    elif fault == 'wrong-call':
        change('README.md', 'decodeUrl("TQ==")', 'decodeUrl(17)')
    elif fault == 'esm-drop-null':
        change('index.d.mts', ' | null', '')
    elif fault == 'cjs-any-argument':
        change('index.d.cts', 'bytes: Uint8Array', 'bytes: any')
    elif fault == 'drop-surrogate':
        change('index.mjs', '](text);', '](text.toWellFormed());')
    elif fault == 'accept-boxed':
        change('index.cjs', 'if (typeof text', 'if (text instanceof String) return ""; if (typeof text')
    elif fault == 'swallow-refusal':
        change('index.cjs', '](text);', '](text) ?? new Uint8Array();')
    elif fault == 'eager-compile':
        data['index.cjs'] += b'\nprograms();\n'
    elif fault == 'eager-decode':
        data['index.mjs'] += b'\natob(encoded);\n'
    elif fault == 'omit-cause':
        change('index.mjs', '{ cause }', '{}')
    elif fault == 'no-engine-fallback':
        change('index.mjs', 'function encode(bytes) {', 'function encode(bytes) { if (!globalThis.WebAssembly) return "";')
    elif fault == 'cache-error':
        change('index.mjs', 'function programs() {', 'let error; function programs() { if (error) throw error; try {')
        change('index.mjs', 'CodeAt(0)));', 'CodeAt(0))); } catch (e) { error = e; throw e; }')
    elif fault == 'worker-only':
        change('index.mjs', 'function encode(bytes) {', 'function encode(bytes) { if (!globalThis.document) return "";')
    elif fault == 'realm-leak':
        change('index.cjs', 'loaded ??=', 'Buffer.sharedBase64 ??=')
    elif fault == 'shared-compiled-copy':
        change('index.mjs', 'loaded ??=', 'globalThis.sharedBase64 ??=')
    elif fault in ('swap-url-encoder', 'different-glue', 'bundle-glue'):
        change('index.cjs' if fault == 'bundle-glue' else 'index.mjs', '["base64.encode_url"]', '["base64.encode"]')
    else:
        raise ValueError(fault)


def planted(lab: Lab, case: str, dest: Path) -> Lab:
    if case.startswith('K'):
        return Lab(lab.args, dest, lab.tarballs, lab.packer, lab.seed, case.split('.')[-1])
    fault = FAULT[case]
    target = 'regexp-escape' if fault in ('accept-boxed', 'drop-surrogate') else 'base64'
    dest.mkdir()
    for pkg in OPS:
        src = lab.archive(pkg)
        if pkg == target:
            data = members(src)
            corrupt(data, fault)
            archive(dest / src.name, data)
        else:
            shutil.copyfile(src, dest / src.name)
    return Lab(lab.args, dest / 'run', dest, lab.packer, lab.seed, fault)
