"""B1–B4 exact size/count boundaries; generate the large locks only at run time."""

from hashlib import sha256, file_digest

from tests.scan.class_cases import profile, update
from tests.scan.harness import Context, LOCK, canon, case
from tests.scan.samples import EMPTY_PNPM, REGISTRY_CARGO, REGISTRY_UV, ROOT_UV, accepted, crate, npm, py_package, refused, row, uv

FILE_CAP = 16 << 20
REPORT_CAP = 64 << 20
SCALAR_CAP = 1 << 16
IDS_CAP = 1 << 18
GRAPH_CAP = 1 << 20
MODES = (("below", -1), ("at", 0), ("above", 1))


def unicode_bytes(n: int) -> str:
    # A code-point or UTF-16 counter, instead of a UTF-8 counter, passes the over-cap variant.
    return "é" * (n // 2) + "x" * (n % 2)


def json_depth(n: int) -> str:
    return '{"lockfileVersion":3,"packages":{},"name":' + "[" * (n - 1) + "0" + "]" * (n - 1) + "}"


def yaml_depth(n: int) -> str:
    return EMPTY_PNPM + "catalogs: " + "[" * (n - 1) + "x" + "]" * (n - 1) + "\n"


def toml_options(body: str) -> str:
    return uv(py_package("local-root", ROOT_UV), manifest=body)


for label, delta in MODES:
    @case(f"budget.file-{label}", "B1,A3,Q1.B.caps,X.§3", "16 MiB physical lock-file cap, inclusive and independent of syntax", heavy=True)
    def file_cap(ctx: Context, ofs: int = delta) -> None:
        data = b'{"lockfileVersion":3,"packages":{}}\n'
        path = ctx.set_lock("npm", data + b" " * (FILE_CAP + ofs - len(data)))
        assert path.stat().st_size == FILE_CAP + ofs
        result = ctx.scan(timeout=90)
        if ofs > 0:
            result.stopped("io", path.name, "is larger than 16 MiB")
            assert "is larger than 16 MiB" in result.stderr(), result.err
        else:
            assert result.rows() == []

    level = (
        ("json", "npm", 32, json_depth, "J1"),
        ("yaml", "pnpm", 64, yaml_depth, "Y6"),
        ("toml-inline", "uv", 64,
         lambda n: toml_options("[options]\nk = " + "[" * (n - 2) + "0" + "]" * (n - 2)), "M4,M6"),
        ("toml-header", "uv", 64, lambda n: toml_options("[options" + ".x" * (n - 2) + "]\nk = true"), "M4,M6"),
    )
    for lang, fmt, limit, make, spec in level:
        content = make(limit + delta)
        ref = f"B2,Q1.B.caps,{spec}"
        if delta > 0:
            refused(f"budget.{lang}-depth-{label}", ref, fmt, content)
        else:
            accepted(f"budget.{lang}-depth-{label}", ref, fmt, content)

    n = SCALAR_CAP + delta
    for lang, fmt, raw, spec in (
        ("json-value", "npm", lambda s: {"lockfileVersion": 3, "packages": {}, "name": s}, "J1"),
        ("json-key", "npm", lambda s: {"lockfileVersion": 3, "packages": {}, "name": {s: 1}}, "J1"),
        ("yaml-value", "pnpm", lambda s: EMPTY_PNPM + f"catalogs: '{s}'\n", "Y4,Y6"),
        ("yaml-key", "pnpm", lambda s: EMPTY_PNPM + f"catalogs:\n  ? '{s}'\n  : {{}}\n", "Y3,Y4,Y6"),
        ("toml-value", "cargo", lambda s: f"version = 3\n[metadata]\nk = '{s}'\n", "M3,M6"),
        ("toml-key", "cargo", lambda s: f"version = 3\n[metadata]\n'{s}' = 'v'\n", "M2,M6"),
    ):
        # Lazy: do not retain the generated boundary strings when running an unrelated case.
        def value(make=raw, size=n):
            return make(unicode_bytes(size))

        if delta > 0:
            refused(f"budget.{lang}-scalar-{label}", f"B2,Q1.B.caps,{spec}", fmt, value)
        else:
            accepted(f"budget.{lang}-scalar-{label}", f"B2,Q1.B.caps,{spec}", fmt, value)

    for sign, prefix in ((1, "positive"), (-1, "negative")):
        raw_json = {"lockfileVersion": 3, "packages": {}, "name": sign * ((1 << 53) - 1 + delta)}
        raw_toml = toml_options(f"[options]\nk = {sign * ((1 << 63) - 1 + delta)}")
        for lang, fmt, content, spec in (("json", "npm", raw_json, "J1"), ("toml", "uv", raw_toml, "M3")):
            put = refused if delta > 0 else accepted
            put(f"budget.{lang}-integer-{prefix}-{label}", f"B2,Q1.B.caps,{spec}", fmt, content)

    @case(f"budget.identities-{label}", "B3,L1,F2.P1,Q1.B.caps", "Identity cap counts the root and all unused npm entries", heavy=True)
    def identities(ctx: Context, ofs: int = delta) -> None:
        total = IDS_CAP + ofs
        entry = b':{"version":"1"}'
        body = b'{"lockfileVersion":3,"packages":{"":{},' + b','.join(
            f'"node_modules/p{i:x}"'.encode() + entry for i in range(total - 1)) + b'}}'
        assert len(body) < FILE_CAP
        ctx.set_lock("npm", body)
        result = ctx.scan(timeout=90)
        if ofs > 0:
            result.stopped("lockfile", LOCK["npm"], "identit")
        else:
            assert result.rows() == []

    @case(f"budget.edges-{label}", "B3,F3.C5,L4,Q1.B.caps", "Count Cargo dependency occurrences before collapsing to one row", heavy=True)
    def edges(ctx: Context, ofs: int = delta) -> None:
        total = GRAPH_CAP + ofs
        deps = 'dependencies = [' + '"dep",' * total + ']'
        body = "version = 4\n" + crate("root", deps) + crate("dep", source=REGISTRY_CARGO)
        assert len(body) < FILE_CAP
        ctx.set_lock("cargo", body)
        result = ctx.scan(timeout=90)
        if ofs > 0:
            result.stopped("lockfile", LOCK["cargo"], "edge")
        else:
            assert result.rows() == [row("cargo", "dep", "1.0.0")]

    @case(f"budget.uv-states-{label}", "B3,F4.U7,Q1.B.caps", "Count distinct requested extra pairs plus both base activations", heavy=True)
    def uv_states(ctx: Context, ofs: int = delta) -> None:
        # Two base activations; one edge can request a million extras; a duplicate contributes no state.
        extras = '["x0",' + ','.join(f'"x{i:x}"' for i in range(GRAPH_CAP + ofs - 2)) + ']'
        root = py_package("root", ROOT_UV, 'dependencies = [{ name = "dep", extra = ' + extras + ' }]')
        body = uv(root, py_package("dep", REGISTRY_UV))
        assert len(body) < FILE_CAP
        ctx.set_lock("uv", body)
        result = ctx.scan(timeout=90)
        if ofs > 0:
            result.stopped("lockfile", LOCK["uv"], "state")
        else:
            assert result.rows() == [row("uv", "dep", "1")]

    @case(f"budget.report-{label}", "B4,O1,O2,Q1.B.caps,X.§6", "Exactly 64 MiB canonical result budget (not file, text or envelope size)", heavy=True)
    def report(ctx: Context, ofs: int = delta) -> None:
        make_report(ctx, REPORT_CAP + ofs)


def make_report(ctx: Context, result_size: int) -> None:
    # Reuse many long suggestions on small input. No individual string nears the 64 KiB string cap.
    ctx.private_library()
    rows = [profile(ctx, f"npm:demo@p{i:03d}" + "x" * 224, tag=f"Demo{i}") for i in range(90)]
    pin = update(ctx, rows)
    suggestions = tuple(p["id"] + "@1.0.0" for p in rows)
    element = row("npm", "demo", "m0000", suggestions=suggestions)
    row_size = len(canon(element))
    count, pad = divmod(result_size - len(b'{"dependencies":[]}') + 1, row_size + 1)
    assert 2 < count < 10_000 and pad < SCALAR_CAP - 5
    versions = [f"m{i:04d}" for i in range(count)]
    versions[-1] += "x" * pad
    deps = {f"r{i}": "*" for i in range(count)}
    entries = {f"node_modules/r{i}": {"name": "demo", "version": ver} for i, ver in enumerate(versions)}
    path = ctx.set_lock("npm", npm({"": {"dependencies": deps}, **entries}))
    assert path.stat().st_size < FILE_CAP
    if result_size > REPORT_CAP:
        result = ctx.scan(timeout=90)
        assert result.stopped("report_too_large")["detail"] == "The scan report would pass 64 MiB."
        text = ctx.call("scan", timeout=90)
        text.code(2)
        assert b"The scan report would pass 64 MiB." in text.err and not text.out, text.err
    else:
        expected = dict(schema=1, command="scan", exit=0, error=None, result={"dependencies": []}, trusted=[],
                        status=dict(commit=pin, fetched=None, fetch_error=None))
        pre, post = canon(expected).split(b'"dependencies":[]')
        digest = sha256(pre + b'"dependencies":[')
        for i, ver in enumerate(versions):
            digest.update((b"," if i else b"") + canon(element | {"resolved": ver}))
        digest.update(b']' + post + b"\n")
        output = ctx.work / "report.json"
        r = ctx.scan(sink=output, timeout=90)
        r.code(0)
        assert output.stat().st_size == len(canon(expected)) - len(b'{"dependencies":[]}') + result_size + 1
        with output.open("rb") as f:
            assert file_digest(f, "sha256").digest() == digest.digest(), "large report bytes differ"


for label, delta in MODES:
    @case(f"budget.report-string-{label}", "B4,O2,E1,Q1.B.caps,X.§6", "64 KiB report string cap on operand spelling, not its resolved path")
    def report_string(ctx: Context, ofs: int = delta) -> None:
        directory = ctx.project / "short"
        directory.mkdir()
        ctx.set_lock("npm", npm({"": {"dependencies": {"dep": "1"}}, "node_modules/dep": {"version": "1"}}), directory=directory)
        n = SCALAR_CAP + ofs - len("short/" + LOCK["npm"])
        operand = "./" * (n // 2) + "/" * (n % 2) + "short"
        filename = operand + "/" + LOCK["npm"]
        assert len(filename.encode()) == SCALAR_CAP + ofs
        result = ctx.scan(operand)
        if ofs > 0:
            assert result.stopped("report_too_large")["detail"] == "The scan report would hold a string over 64 KiB."
            text = ctx.call("scan", operand)
            text.code(2)
            assert not text.out and b"The scan report would hold a string over 64 KiB." in text.err
        else:
            assert result.rows() == [row("npm", "dep", "1") | {"lockfile": filename}]
