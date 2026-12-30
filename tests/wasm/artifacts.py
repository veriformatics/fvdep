"""Records and the linked file, independently read from the consumer's point of view."""

import datetime
import re
import tomllib
from pathlib import Path

from tests.wasm.fixtures import ENC, LOCK, MANIFEST, PAIR, SHAPE, Lab, canon, digest, same
from tests.wasm.suite import EXTS, Build, case, fresh, sample


def record(lab: Lab, b: Build) -> dict:
    doc = b.doc
    data = b.file('.wasm.json').read_bytes()
    assert data == canon(doc) + b'\n', 'record is not canonical JSON + LF'
    assert type(doc['schema']) is int, 'schema not integer'
    manifest = tomllib.loads((b.project.path / MANIFEST).read_text())
    receipts = b.project.receipts()
    modules = []
    for op in b.ids:
        receipt = canon(receipts[op])
        assert receipt in (b.project.path / LOCK).read_bytes(), f'{op}: canonical receipt not in lock'
        modules.append(dict(module=op, version=manifest['modules'][op]['version'], shape=SHAPE[op],
                            receipt=digest(receipt)))
    version = lab.call('--version').code(0).out.strip().split()
    assert len(version) == 2 and version[0] == 'fvdep', version
    expected = dict(schema=1, built=doc['built'], library_commit=manifest['library']['commit'], modules=modules,
                    fvdep=version[1], name=b.name, recipe='fvdep/wasm-build/1', runtime='fvdep/wasm-runtime/1',
                    verification_profile=receipts[b.ids[0]]['verification_profile'],
                    wasm=doc['wasm'], loader=doc['loader'], types=doc['types'])
    same(set(doc), set(expected), 'record keys')
    for key in expected:
        if key == 'modules':
            same(len(doc[key]), len(modules), 'number of receipts')
            for got, want in zip(doc[key], modules, strict=True):
                same(got, want, want['module'] + ' record')
        else:
            same(doc[key], expected[key], key)
    return doc


def hashes(b: Build) -> dict:
    return {k: digest(b.file(ext).read_bytes()) for k, ext in zip(('wasm', 'loader', 'types'), EXTS[:-1], strict=True)}


def binds(b: Build):
    doc = b.doc
    for k, value in hashes(b).items():
        same(doc[k], value, k + ' digest')
    assert re.fullmatch(r'[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z', doc['built']), 'built: expected UTC'
    ts = datetime.datetime.fromisoformat(doc['built']).timestamp()
    assert b.result.start <= ts <= b.result.end, f"built: {doc['built']} outside this command"


@case('H1.form', 'receipt-lf')
def form(lab: Lab, base: Path):
    for kind in ('launch', 'runs'):
        record(lab, sample(lab, kind))


@case('H1.digests', 'loader-digest')
def payloads(lab: Lab, base: Path):
    for kind in ('launch', 'runs'):
        binds(sample(lab, kind))


@case('H2.distinct', 'same-program')
def different(lab: Lab, base: Path):
    a, b = sample(lab, 'launch', PAIR), sample(lab, 'reverse')
    for x, y in ((a, b), (b, a)):
        binds(x)
        assert record(lab, x)['modules'] != y.doc['modules'], 'different implementations got equal receipts'
        assert x.doc['wasm'] != hashes(y)['wasm'], 'record accepted the other program with the same ids'


@case('O5.pipe', 'pipe-exit')
def broken_pipe(lab: Lab, base: Path):
    b = fresh(lab, lab.project('reverse'), (ENC,), base / 'out', 'probe', pipe=True)
    record(lab, b)
    binds(b)


class Reader:
    def __init__(self, data: bytes):
        self.data = data
        self.pos = 0

    def take(self, count: int) -> bytes:
        start = self.pos
        self.pos += count
        assert self.pos <= len(self.data), f'truncated field at {start}'
        return self.data[start:self.pos]

    def byte(self) -> int:
        return self.take(1)[0]

    def u32(self) -> int:
        value = 0
        for shift in range(0, 35, 7):
            b = self.byte()
            value |= (b & 127) << shift
            if b < 128:
                assert value <= 0xffffffff, 'u32 overflow'
                return value
        raise AssertionError('overlong u32')

    def block(self):
        return self.take(self.u32())

    def done(self):
        same(len(self.data), self.pos, 'unparsed section bytes')


def inspect(data: bytes, ids: tuple[str, ...]):
    scan = Reader(data)
    same(scan.take(8), b'\x00asm\x01\x00\x00\x00', 'magic and version')
    order = [1, 3, 4, 5, 6, 7, 9, 12, 10, 11]
    rest = order
    sections = {}
    while scan.pos < len(data):
        code = scan.byte()
        assert code in rest, f'illegal, duplicate or out-of-order section {code}'
        rest = rest[rest.index(code)+1:]
        sections[code] = Reader(scan.block())
    scan.done()
    assert {1, 3, 5, 7, 10} <= sections.keys(), 'a required section is missing'
    # For the remaining, opaque vectors read their counts; the engine also validates the bodies.
    for code in (4, 6, 9, 11, 12):
        if code in sections:
            count = sections[code].u32()
            if code == 12:
                sections[code].done()
                other = Reader(sections[11].data).u32() if 11 in sections else 0
                same(count, other, 'data count')
    types, functions, memory, exports, code = (sections[k] for k in (1, 3, 5, 7, 10))
    same(memory.u32(), 1, 'memory count')
    same(memory.byte(), 1, 'non-shared 32-bit memory with maximum')
    initial, maximum = memory.u32(), memory.u32()
    assert 16 <= initial <= maximum <= 32768, f'memory limits: {initial}..{maximum}'
    memory.done()
    signatures = []
    for _ in range(types.u32()):
        same(types.byte(), 0x60, 'function type')
        signatures.append((types.block(), types.block()))
    types.done()
    slots = [functions.u32() for _ in range(functions.u32())]
    functions.done()
    same(code.u32(), len(slots), 'body count')
    for slot in slots:
        assert slot < len(signatures), f'absent function type {slot}'
        code.block()
    code.done()
    expected = {'memory': (2, 0), 'fvdep_alloc': (0, (b'\x7f', b'\x7f'))}
    for op in ids:
        expected['fvdep_call_' + op.replace('.', '_')] = (0, (b'\x7f\x7f', b'\x7f'))
    for _ in range(exports.u32()):
        name = exports.block().decode()
        kind, index = exports.byte(), exports.u32()
        assert name in expected, f'unexpected or duplicate export {name}'
        exp_kind, exp_value = expected.pop(name)
        same(kind, exp_kind, name + ' kind')
        if kind == 0:
            assert index < len(slots), f'{name}: absent function {index}'
            same(signatures[slots[index]], exp_value, name + ' type')
        else:
            same(index, exp_value, 'exported memory')
    exports.done()
    assert not expected, f'missing exports: {list(expected)}'


@case('M1.module', 'custom-section')
def exports(lab: Lab, base: Path):
    for kind in ('launch', 'runs', 'reverse'):
        built = sample(lab, kind)
        inspect(built.file('.wasm').read_bytes(), built.ids)


def loader_text(b: Build) -> tuple[str, str]:
    source = b.file('.mjs').read_text()
    comment = r'(?://[^\n]*|/\*[\s\S]*?\*/)'
    head = re.match(rf'(?:\s*{comment})+', source)
    assert head, 'missing loader head'
    return head[0], re.sub(comment, ' ', source)


@case('L1.text', 'licence')
def header(lab: Lab, base: Path):
    for kind in ('launch', 'runs'):
        b = sample(lab, kind)
        head, code = loader_text(b)
        for op in b.ids:
            assert op in head and b.project.receipts()[op]['request']['version'] in head, f'{op}: loader head'
        for term in ('readFileSync', 'compileStreaming', 'fetch', b.name + '.wasm.json',
                     'Lean', 'Apache-2.0 WITH LLVM-exception'):
            assert term in head, f'loader head missing {term}'
        assert re.search(r'Apache-2\.0(?! WITH LLVM-exception)', head), 'Lean licence absent'
        forbidden = re.search(r'\b(import|eval|fetch)\b', code)
        assert not forbidden, f'loader uses {forbidden[0]}'


@case('L3', 'host-endian')
def endian(lab: Lab, base: Path):
    for kind in ('launch', 'runs'):
        _, code = loader_text(sample(lab, kind))
        match = re.search(r'\b(?:Uint|Int|Float|BigInt|BigUint)(?:16|32|64)Array\b', code)
        assert not match, f'host-endian typed array: {match[0]}'


@case('L5', 'mutable')
def declarations(lab: Lab, base: Path):
    for kind in ('launch', 'runs', 'reverse'):
        b = sample(lab, kind)
        src = b.file('.d.mts').read_text()
        assert re.search(r'\binstantiate\s*\(\s*source\s*:\s*object\s*\)', src), 'instantiate(source: object)'
        for item in ('WebAssembly.Module', 'ArrayBuffer', 'Uint8Array'):
            assert item in src, f'source documentation omits {item}'
        keys = re.findall(r'''["']([a-z][a-z0-9]*\.[a-z0-9_]+)["']\s*:''', src)
        same(sorted(keys), list(b.ids), 'declared ids')
        members = list(re.finditer(r'''(?m)\breadonly\s+["']([^"']+)["']\s*:\s*''', src))
        same(sorted(m[1] for m in members), list(b.ids), 'readonly ids')
        previous = 0
        for m in members:
            op = m[1]
            shape = SHAPE[op].split('.')[-1]
            comments = re.findall(r'//[^\n]*|/\*[\s\S]*?\*/', src[previous:m.start()])
            note = '\n'.join(comments)
            version = b.project.receipts()[op]['request']['version']
            assert all(s in note for s in (op, version, shape)), f'{op}: incomplete declaration comment'
            previous = m.end()
            arg, result = {'encoder': ('Uint8Array', 'string'), 'decoder': ('string', r'(?:Uint8Array\|null|null\|Uint8Array)'),
                           'utf16le': ('string', 'string')}[shape]
            signature = re.sub(r'\s+', '', src[m.end():])
            assert re.match(rf'\(\w+:{arg}\)=>{result}(?:[;,}}]|/)', signature), f'{op}: {signature[:80]}'


def host_probe(label: str, plant: str, targets: tuple[str, ...]):
    @case(label, plant)
    def probe(lab: Lab, base: Path):
        from tests.wasm.fixtures import HERE, URL, execute

        opts = ['--wasm-max-mem-pages=256'] if label in ('W3', 'W5', 'L4.exhausted') else ['--expose-gc']
        builds = ([sample(lab, 'collision', (op,)) for op in (ENC, URL)] if label == 'R5.apart' else
                  [sample(lab, kind) for kind in targets])
        args = [lab.node, *opts, HERE / 'host.mjs', label, str(lab.seed), '-', *(b.out / b.name for b in builds)]
        res = execute(args, base, lab.env)
        if res.rc:
            raise AssertionError(res.err.strip() or f'Node exit {res.rc}')
        res.exact(0, f'OK {label}\n')


for test, fault, exports_needed in [
    ('R5.apart', 'SWAP', ()),
    ('W2.answers', 'BAD_ANSWER', ('launch', 'runs')),
    ('W2.refusal', 'FAKE_REFUSAL', ('launch', 'runs')),
    ('W2.place', 'FAIL_EMPTY', ('launch',)),
    ('W2.traps', 'ALLOW_REUSE', ('launch',)),
    ('W2.names', 'SWAP', ('reverse',)),
    ('W3', 'FORGET_TRAP', ('launch',)),
    ('W4', 'LEAK_CALL', ('launch', 'runs')),
    ('W5', 'REFUSE_ON_OOM', ('launch',)),
    ('L1.source', 'broken-view', ('launch',)),
    ('L1.answer', 'thawed', ('launch', 'runs', 'reverse')),
    ('L2.encoder', 'truncate', ('launch',)),
    ('L2.decoder', 'wrong-null', ('launch',)),
    ('L2.utf16le', 'code-units', ('runs',)),
    ('L2.arguments', 'subclass', ('launch', 'runs')),
    ('L2.fresh', 'borrowed', ('launch',)),
    ('L4.size', 'size-id', ('launch',)),
    ('L4.exhausted', 'no-cause', ('launch',)),
    ('L4.large', 'keep-large', ('launch',)),
]:
    host_probe(test, fault, exports_needed)
