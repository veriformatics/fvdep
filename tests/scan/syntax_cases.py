"""Y/M/J syntax discriminants, independent of format graph validation."""

from tests.scan.harness import Context, LOCK, case
from tests.scan.samples import EMPTY_PNPM, ROOT_UV, accepted, py_package, refused, uv

PNPM = EMPTY_PNPM
CARGO = "version = 3\n"
UV = uv(py_package("consumer", ROOT_UV, version=None))

accepted("yaml.crlf", "Y1,Q1.Y.crlf", "pnpm", b"lockfileVersion: '9.0'\r\npackages: {}\r\n")
accepted("yaml.final-line", "Y1", "pnpm", PNPM.rstrip("\n"))
accepted("yaml.blank", "Y1,Y3,Q1.Y.blank", "pnpm", "  \n" + PNPM + "    \npackages: {}\n")
accepted("yaml.one-leading-marker", "Y2", "pnpm", "---\n" + PNPM)
accepted("yaml.compact-sequence", "Y3,Y4", "pnpm", PNPM + "catalogs:\n  - a: [b, {c: d}]\n    e: {}\n")
accepted("yaml.literal-clip-strip", "Y4,Y5", "pnpm", "lockfileVersion: |-\n  9.0\n\n")
accepted("yaml.quoted-scalar", "Y4,Y5", "pnpm", PNPM +
         r'''catalogs: {'<<': 'can''t', b: "\x20\u00A0\U0001F642\N\_\L\P", c: "\0\a\b\t\n\v\f\r\e\"\/\\"}''' + "\n")
accepted("yaml.printable-boundaries", "Y1,Y4", "pnpm", PNPM +
         'catalogs: "\u0085\u00a0\ud7ff\ue000\ufffd\U00010000\U0010ffff"\n')

for id_, body, clause, hint in (
    ("cr-alone", b"lockfileVersion: '9.0'\rpackages: {}\n", "Y1", "line 1"),
    ("bom", b"\xef\xbb\xbf" + PNPM.encode(), "Y1", ""),
    ("non-utf8", PNPM.encode() + b"catalogs: '\xc0\xaf'\n", "Y1,Y6", "UTF-8"),
    ("raw-control", PNPM + 'catalogs: "\x01"\n', "Y1", "U+0001"),
    ("raw-del", PNPM + 'catalogs: "\x7f"\n', "Y1", "U+007F"),
    ("indent-tab", PNPM + "catalogs:\n\ta: b\n", "Y1", "line 3"),
    ("trailing-blank", PNPM + "packages: {} \n", "Y1,Q1.Y.blank", "line 2"),
    ("trailing-tab", PNPM + "packages: {}\t\n", "Y1,Q1.Y.blank", "line 2"),
    ("end-marker", PNPM + "...\n", "Y2", "line 2"),
    ("third-doc", PNPM + "---\n" + PNPM + "---\n" + PNPM, "Y2,F1.N1", ""),
    ("root-flow", "{lockfileVersion: '9.0'}\n", "Y2", "line 1"),
    ("v13-project-flow", PNPM + "---\n\t{\"lockfileVersion\": \"13.0\"}\n", "Y1,Y2,F1.N1", "line 3"),
    ("block-empty", PNPM + "packages:\n", "Y3,Y6", "line 2 column 1"),
    ("multi-space", PNPM + "packages:  {}\n", "Y3", "line 2"),
    ("seq-same-column", PNPM + "catalogs:\n- a\n", "Y3,Y6", "line 2"),
    ("seq-empty", PNPM + "catalogs:\n  -\n", "Y3", "line 3"),
    ("seq-misaligned", PNPM + "catalogs:\n  - a: b\n   b: c\n", "Y3", "line 4"),
    ("flow-space-open", PNPM + "catalogs: [ a, b]\n", "Y4", "line 2"),
    ("flow-space-close", PNPM + "catalogs: [a, b ]\n", "Y4", "line 2"),
    ("flow-comma-space", PNPM + "catalogs: [a,b]\n", "Y4", "line 2"),
    ("flow-pair-space", PNPM + "catalogs: {a:b, c: d}\n", "Y4", "line 2"),
    ("flow-trailing-comma", PNPM + "catalogs: [a,]\n", "Y4", "line 2"),
    ("literal-empty", PNPM + "catalogs: |-\n", "Y4", ""),
    ("literal-vary", PNPM + "catalogs: |+\n    \n  text\n", "Y4", ""),
    ("noncanonical-quote", PNPM + 'catalogs: "bad\\q"\n', "Y4", "line 2"),
    ("surrogate", PNPM + 'catalogs: "\\uD800"\n', "Y4", "line 2"),
    ("beyond-unicode", PNPM + 'catalogs: "\\U00110000"\n', "Y4", "line 2"),
    ("comment", PNPM + "# hidden syntax\n", "Y4", "line 2"),
    ("inline-comment", PNPM + "catalogs: {} # trailing comment\n", "Y4", "line 2"),
    ("anchor", PNPM + "catalogs: &cat {}\n", "Y4", "line 2"),
    ("alias", PNPM + "catalogs: *cat\n", "Y4", "line 2"),
    ("tag", PNPM + "catalogs: !!str a\n", "Y4", "line 2"),
    ("directive", "%YAML 1.2\n---\n" + PNPM, "Y4", "line 1"),
    ("merge", PNPM + "catalogs: {<<: value}\n", "Y4,Y5", "line 2"),
    ("folded", PNPM + "catalogs: >\n  a\n", "Y4", "line 2"),
    ("indent-indicator", PNPM + "catalogs: |2\n  a\n", "Y4", "line 2"),
    ("multiline-plain", PNPM + "catalogs: a\n  b\n", "Y4", "line 3"),
    ("multiline-quoted", PNPM + 'catalogs: "a\n  b"\n', "Y4", "line 2"),
    ("decoded-duplicate", PNPM + 'catalogs: {a: b, "\\u0061": c}\n', "Y4,Y5", "line 2"),
    ("plain-key-bool", PNPM + "catalogs: {False: a}\n", "Y5", "line 2"),
    ("plain-key-date", PNPM + "catalogs: {2026-12-15: a}\n", "Y5", "line 2"),
    ("plain-key-jsint", PNPM + "catalogs: {0b10: a}\n", "Y5", "line 2"),
    ("plain-key-octal", PNPM + "catalogs: {0o10: a}\n", "Y5", "line 2"),
    ("plain-key-exponent", PNPM + "catalogs: {1e2: a}\n", "Y5", "line 2"),
):
    refused(f"yaml.{id_}", clause, "pnpm", body, *((hint,) if hint else ()))


def keyed(key: str, *, explicit: bool, tail: str = "{}") -> str:
    return PNPM + "catalogs:\n" + (f"  ? {key}\n  : {tail}\n" if explicit else f"  {key}: {tail}\n")


LONG = "x" * 1025
accepted("yaml.explicit-long-inline", "Y3,Y4,Q1.Y.longkey,Q1.Y.keycap", "pnpm", keyed(LONG, explicit=True))
accepted("yaml.explicit-long-compact", "Y3,Y4,Q1.Y.longkey", "pnpm", keyed(LONG, explicit=True, tail="a: b\n    c: d"))
accepted("yaml.explicit-long-block", "Y3,Y4,Q1.Y.longkey", "pnpm", keyed(LONG, explicit=True, tail="|-\n    literal  "))
accepted("yaml.implicit-key-1024", "Y4,Q1.Y.keycap", "pnpm", keyed(LONG[:-1], explicit=False))
refused("yaml.implicit-key-1025", "Y4,Q1.Y.keycap", "pnpm", keyed(LONG, explicit=False))
refused("yaml.explicit-key-1024", "Y3,Q1.Y.keycap", "pnpm", keyed(LONG[:-1], explicit=True))
accepted("yaml.explicit-astral", "Y3,Y4,Q1.Y.astral", "pnpm", keyed("🙂" * 600, explicit=True))
refused("yaml.implicit-astral", "Y4,Q1.Y.astral", "pnpm", keyed("🙂" * 600, explicit=False))
accepted("yaml.quoted-key-cap", "Y4,Q1.Y.keycap", "pnpm", keyed("'" + "x" * 1022 + "'", explicit=False))
refused("yaml.quoted-key-over", "Y4,Q1.Y.keycap", "pnpm", keyed("'" + "x" * 1023 + "'", explicit=False))

for id_, body in (
    ("seq", f"catalogs:\n  - ? {LONG}\n    : {{}}\n"),
    ("nested", f"catalogs:\n  ? {LONG}\n  : ? {LONG}\n"),
    ("flow", f"catalogs: {{? {LONG}: {{}}}}\n"),
    ("bare-colon", f"catalogs:\n  ? {LONG}\n  :\n    a: b\n"),
    ("block-seq", f"catalogs:\n  ? {LONG}\n  : - a\n"),
    ("missing-colon", f"catalogs:\n  ? {LONG}\n  b: c\n"),
    ("wrong-column", f"catalogs:\n  ? {LONG}\n    : {{}}\n"),
):
    refused(f"yaml.explicit-{id_}", "Y3,Y4,Q1.Y.longkey", "pnpm", PNPM + body)


@case("yaml.stage-before-version", "Y6,A6", "UTF-8 before line scan before stream partition before format version")
def yaml_order(ctx: Context) -> None:
    earlier = "lockfileVersion: '8.0'\n...\ncatalogs: '\x01'\n".encode()
    ctx.set_lock("pnpm", earlier + b"\xff\n")
    ctx.scan().stopped("lockfile", LOCK["pnpm"], "UTF-8")
    ctx.set_lock("pnpm", earlier)
    ctx.scan().stopped("lockfile", LOCK["pnpm"], "U+0001")


accepted("toml.crlf", "M1", "cargo", b"version = 3\r\n# comment\r\n")
accepted("toml.keys-and-comments", "M2,M3,M5", "cargo", CARGO +
         "[metadata] # comment\n'quoted.dot' = 'literal'\n\"other.key\"\t= \"basic\\u00E9\" # tail\n")
accepted("toml.values", "M3,M5", "uv", UV.replace("[[package]]", '''[options]
array = [1, +2, -9223372036854775807, # trailing comment
  9223372036854775807, true, false, { k = [0, 'a', "b\\n"] },
]
[[package]]''', 1))
accepted("toml.implicit-then-explicit", "M4,M5", "uv", UV.replace("[[package]]", '''[options . child]
x = 1
[options]
y = 2
[[package]]''', 1))

for id_, fmt, body, clause, hint in (
    ("bad-utf8", "cargo", CARGO.encode() + b"# \xff\n", "M1", "UTF-8"),
    ("bom", "cargo", b"\xef\xbb\xbf" + CARGO.encode(), "M1", ""),
    ("cr", "cargo", b"version = 3\r# comment\n", "M1", "line 1"),
    ("bad-comment", "cargo", CARGO + "# x\x7f\n", "M2", "line 2"),
    ("dotted-key", "cargo", CARGO + 'metadata.item = "x"\n', "M2", "line 2"),
    ("dotted-inline-key", "uv", UV + 'metadata = { a.b = "x" }\n', "M2", ""),
    ("control-basic", "cargo", CARGO + '[metadata]\na = "x\x01"\n', "M3", "line 3"),
    ("control-literal", "cargo", CARGO + "[metadata]\na = 'x\x7f'\n", "M3", "line 3"),
    ("surrogate", "cargo", CARGO + '[metadata]\na = "\\uD800"\n', "M3", "line 3"),
    ("multi-basic", "cargo", CARGO + '[metadata]\na = """a\nb"""\n', "M3", "line 3"),
    ("multi-literal", "cargo", CARGO + "[metadata]\na = '''a\nb'''\n", "M3", "line 3"),
    ("float", "cargo", CARGO + "[metadata]\na = 1.5\n", "M3", "line 3"),
    ("date", "cargo", CARGO + "[metadata]\na = 2026-12-15\n", "M3", "line 3"),
    ("time", "cargo", CARGO + "[metadata]\na = 12:00:00\n", "M3", "line 3"),
    ("octal", "cargo", CARGO + "[metadata]\na = 0o10\n", "M3", "line 3"),
    ("hex", "cargo", CARGO + "[metadata]\na = 0x10\n", "M3", "line 3"),
    ("binary", "cargo", CARGO + "[metadata]\na = 0b10\n", "M3", "line 3"),
    ("infinity", "cargo", CARGO + "[metadata]\na = inf\n", "M3", "line 3"),
    ("nan", "cargo", CARGO + "[metadata]\na = nan\n", "M3", "line 3"),
    ("underscored-int", "cargo", CARGO + "[metadata]\na = 1_000\n", "M3", "line 3"),
    ("leading-zero", "cargo", CARGO + "[metadata]\na = 01\n", "M3", "line 3"),
    ("min-int", "cargo", CARGO + "[metadata]\na = -9223372036854775808\n", "M3,Q1.M.min-int", "line 3"),
    ("positive-over", "cargo", CARGO + "[metadata]\na = 9223372036854775808\n", "M3", "line 3"),
    ("inline-comment", "uv", UV + "metadata = { a = [1, # break\n 2] }\n", "M3,Q1.M.inline-break", ""),
    ("inline-newline", "uv", UV + "metadata = { a = [1,\n 2] }\n", "M3,Q1.M.inline-break", ""),
    ("inline-linebreak", "uv", UV + "metadata = { a = 1,\n b = 2 }\n", "M3,Q1.M.inline-break", ""),
    ("inline-trailing-comma", "uv", UV + "metadata = { a = 1, }\n", "M3", ""),
    ("duplicate-header", "cargo", CARGO + '[metadata]\na = "x"\n[metadata]\nb = "y"\n', "M4", "line 4"),
    ("duplicate-key", "cargo", CARGO + '[metadata]\na = "x"\n"\\u0061" = "y"\n', "M4", "line 4"),
    ("table-through-scalar", "cargo", CARGO + '[metadata]\na = "x"\n[metadata.a.b]\n', "M4", "line 4"),
    ("table-through-inline", "cargo", CARGO + "metadata = { a = 'x' }\n[metadata.b]\n", "M4", "line 3"),
    ("table-through-array-value", "cargo", CARGO + "metadata = []\n[metadata.b]\n", "M4", "line 3"),
    ("array-of-tables-through-table", "cargo", CARGO + "[metadata]\n[[metadata]]\n", "M4", "line 3"),
):
    refused(f"toml.{id_}", clause, fmt, body, *((hint,) if hint else ()))


@case("toml.syntax-before-version", "M6,A6,Q1.M.mixed", "Syntax wins over version; version wins over later unknown member")
def toml_order(ctx: Context) -> None:
    ctx.set_lock("cargo", "version = 2\nz = 1.5\n")
    ctx.scan().stopped("lockfile", LOCK["cargo"], "line 2")
    ctx.set_lock("cargo", "version = 2\nz = 1\n")
    err = ctx.scan().stopped("lockfile", LOCK["cargo"], "unsupported version 2")
    assert "unknown member" not in err["detail"], err


for id_, data in (
    ("bom", b'\xef\xbb\xbf{"packages":{},"lockfileVersion":3}'),
    ("trailing", b'{"packages":{},"lockfileVersion":3}[]'),
    ("surrogate", b'{"packages":{},"lockfileVersion":3,"name":"\\uD800"}'),
    ("non-utf8", b'{"packages":{},"lockfileVersion":3,"name":"\xff"}'),
    ("raw-controls", b'{"packages":{},"lockfileVersion":3,"name":"\x1b"}'),
    ("duplicate", b'{"packages":{},"lockfileVersion":3,"lockfileVersion":3}'),
    ("decoded-duplicate", b'{"packages":{},"lockfileVersion":3,"nam\\u0065":"a","name":"a"}'),
    ("fraction", b'{"packages":{},"lockfileVersion":3,"name":1.0}'),
    ("exponent", b'{"packages":{},"lockfileVersion":3,"name":1e2}'),
    ("negative-zero", b'{"packages":{},"lockfileVersion":3,"name":-0}'),
    ("leading-zero", b'{"packages":{},"lockfileVersion":03}'),
    ("non-object", b'[{"packages":{},"lockfileVersion":3}]'),
):
    refused(f"json.{id_}", "J1,A6", "npm", data)

accepted("json.surrogate-pair", "J1,B2", "npm", b'{"packages":{},"lockfileVersion":3,"name":"\\uD83D\\uDE42"}')
accepted("json.ws", "J1", "npm", b' \r\n\t{ "packages" : {}, "lockfileVersion": 3 }\t\n')


@case("json.syntax-before-version", "J1,A6", "Whole J decode, then format version, then any layout members")
def json_order(ctx: Context) -> None:
    ctx.set_lock("npm", b'{"unknown":true,"lockfileVersion":1,"requires":3.1}')
    err = ctx.scan().stopped("lockfile", LOCK["npm"])
    assert "unsupported lockfileVersion" not in err["detail"], err
    ctx.set_lock("npm", b'{"unknown":true,"lockfileVersion":1}')
    ctx.scan().stopped("lockfile", LOCK["npm"], "unsupported lockfileVersion 1")
