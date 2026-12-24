"""C1–C6 black-box profile reports, oracle partition/merge, sampled package comparisons."""
from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import random
import shutil
from typing import Any

EVIDENCE = "Evidence scope: development evidence (the model against the package as run), never a proof; trusted: the adapter + the package's runtime."
LIMIT = (1 << 53) - 1


def current(f: Any, rows: list[dict[str, Any]], previews: bool) -> list[dict[str, Any]]:
    selected = []
    for id_ in sorted({row["id"] for row in rows}, key=str.encode):
        for area in (["published", "preview"] if previews else ["published"]):
            versions = [row for row in rows if row["id"] == id_ and row["area"] == area]
            if versions:
                last = max(versions, key=lambda row: f.ver_key(row["version"]))
                if last["operations"]:
                    selected.append(last)
    return selected


def subject(row: dict[str, Any]) -> str:
    return row["id"] + "@" + row["version"]


def list_lines(f: Any, doc: dict[str, Any], previews: bool) -> list[str]:
    ops = [f"{row['id']}@{row['version']}  {sum(b['status'] == 'proven' for b in row['obligations'])}/{len(row['obligations'])} obligations proven"
           for row in doc["operations"]]
    return ops + [f"{subject(row)}  {row['area']}  {len(row['operations'])} operations"
                  for row in current(f, doc.get("profiles", []), previews)]


def list_result(f: Any, doc: dict[str, Any], previews: bool) -> dict[str, Any]:
    return {"operations": [{"id": row["id"], "version": row["version"], "obligations": {
                "total": len(row["obligations"]), "proven": sum(o["status"] == "proven" for o in row["obligations"])}}
            for row in doc["operations"]],
            "profiles": [{"id": row["id"], "version": row["version"], "area": row["area"],
                          "operations": [{"name": op["name"], "status": row["area"], "contract": op["contract"]}
                                         for op in row["operations"]]} for row in current(f, doc.get("profiles", []), previews)]}


def show_lines(row: dict[str, Any]) -> list[str]:
    lines = [f"{subject(row)}  {row['area']}", f"  artifact: {row['artifact']}", f"  runtime: {row['runtime']}",
             *[f"  option: {o}" for o in row["options"]], *[f"  note: {n}" for n in row["notes"]]]
    for op in row["operations"]:
        lines += [f"  operation {op['name']}  {row['area']}  {op['api']}  contract {op['contract']}",
                  f"    model {op['model']['name']}: {op['model']['says']}",
                  f"    adapters {op['adapters']['input']} / {op['adapters']['output']}: {op['adapters']['says']}",
                  f"    domain {op['domain']['name']}: {op['domain']['says']}", f"    exact relation: {op['exact']['status']}"]
        for d in op["deviations"]:
            lines += [f"    deviation {d['name']}: {d['says']}", f"      witness: {d['witness']['status']}"]
    lines.append("  not covered: " + (", ".join(row["uncovered"]) or "none"))
    return lines


def line_batch(f: Any, items: list[Any]) -> bytes:
    return b"\n".join(item if isinstance(item, bytes) else f.canonical(item) for item in items) + b"\n"


def nat(value: int) -> int | str:
    return value if value <= LIMIT else str(value)


def model(op: str, args: list[Any]) -> dict[str, Any] | str:
    if op == "step":
        x = int(args[0])
        return {"ok": nat({1: 11, 2: 22}.get(x, x))}
    if op == "combine":
        return {"ok": nat(int(args[0]) + 2 * int(args[1]))}
    if op == "read":
        return {"ok": "2a"} if args[0] == [65] else "err"
    raise ValueError(op)


def assert_replies(result: Any, expected: list[Any]) -> None:
    result.expect(0)
    assert result.out.endswith(b"\n") if expected else result.out == b""
    got = [json.loads(line) for line in result.out.splitlines()]
    assert len(got) == len(expected), (len(got), len(expected))
    for i, (reply, want) in enumerate(zip(got, expected, strict=True)):
        if isinstance(want, str):
            assert set(reply) == {want} and isinstance(reply[want], str), (i, reply, want)
        else:
            assert reply == want, (i, reply, want)


def no_effect(ctx: Any, args: list[str]) -> None:
    cache = ctx.work / "untouched-cache"
    result = ctx.call(args, env={"FVDEP_CACHE": str(cache)})
    result.expect(2, b"")
    assert result.err and b"Fetch failed" not in result.err, result.last
    assert not cache.exists(), "usage must not create a cache"


def manifest(path: Path, commit: str) -> None:
    path.mkdir(parents=True, exist_ok=True)
    (path / "fvdep.toml").write_text(f'schema = 1\n\n[library]\ncommit = "{commit}"\n')


def adapter_project(ctx: Any, *, project: Path | None = None) -> Path:
    project = project or ctx.work / "project"
    project.mkdir(parents=True, exist_ok=True)
    shutil.copy2(ctx.suite.here / "adapter.py", project / "adapter.py")
    (project / "cwd-marker").write_text("fixture\n")
    return project


def register(suite: Any) -> None:
    f = suite.fx

    def reports(ctx: Any) -> tuple[Path, dict[str, Any], str, str]:
        lib = f.Library(ctx.work / "report-library", ctx.suite.root, ctx.suite.api_root)
        lib.finish()
        old = lib.publish(schema=1)
        # Deliberately omit the profile modules from this source: C2/C3 read index.json alone.
        rows = [
            f.Profile(version="1.2.0", operations=[f.Operation("step")], uncovered=["combine", "read", "extra"]).row(),
            f.Profile(version="1.10.0", operations=[f.Operation("step"), f.Operation("combine", "mix")],
                      uncovered=["read", "extra"]).row(),
            f.Profile(version="1.1.0", area="preview", operations=[f.Operation("combine", "mix"), f.native_op()],
                      uncovered=["step", "extra"], proofs_mode="none").row(),
            f.Profile(version="2.0.0", area="preview", operations=[f.overlap_op("read")], uncovered=["step", "combine", "extra"],
                      proof_kinds=["unmapped", "good", "unmapped"], options=["mode=strict"]).row(),
            f.Profile(id="npm:promoted@1", pname="Npm.Promoted", version="1.1.0", uncovered=[]).row(),
            f.Profile(id="npm:promoted@1", pname="Npm.Promoted", area="preview", proofs_mode="none", uncovered=[]).row(),
            f.Profile(id="npm:promoted@1", pname="Npm.Promoted", version="1.2.0", area="preview", operations=[],
                      uncovered=["step"]).row(),
            f.Profile(id="crates:preview@0.22.1#std", pname="Crates.Preview", area="preview", operations=[f.native_op()],
                      proofs_mode="none", notes=["Only this model, not its real package."], uncovered=[]).row(),
        ]
        doc = f.index(rows, operations=[f.operation_row(key, lib.root) for key in sorted(lib.keys)])
        head = lib.publish(value=doc)
        return lib.root, doc, old, head

    def report_call(ctx: Any, args: list[str], *, pin: bool = False) -> tuple[Any, dict[str, Any], str]:
        root, doc, old, head = ctx.shared("report-library", reports)
        if pin:
            project = ctx.work / "pin"
            manifest(project, old)
            cwd = project
            doc = f.index([], operations=doc["operations"], schema=1)
        else:
            cwd = ctx.work
        result = ctx.call(args, cwd=cwd, env={"FVDEP_LIBRARY_URL": str(root)})
        return result, doc, old if pin else head

    for previews in (False, True):
        for json_out in (False, True):
            def ls(ctx: Any, previews: bool = previews, json_out: bool = json_out) -> None:
                args = ["list", *(["--previews"] if previews else []), *(["--json"] if json_out else [])]
                result, doc, head = report_call(ctx, args)
                result.expect(0)
                if json_out:
                    envelope = json.loads(result.out)
                    assert envelope["schema"] == 1 and envelope["command"] == "list" and envelope["exit"] == 0
                    assert envelope["error"] is None and envelope["status"]["commit"] == head
                    assert envelope["result"] == list_result(f, doc, previews), envelope["result"]
                    assert result.out == f.doc_bytes(envelope)
                else:
                    assert result.lines == list_lines(f, doc, previews), result.lines
            suite.add("list." + ("previews" if previews else "published") + ("-json" if json_out else "-text"),
                      "P3 P4 C2 §6", "latest numeric version per area; emptied preview skipped; exact output", ls)

    def old_pin(ctx: Any) -> None:
        result, doc, _ = report_call(ctx, ["list", "--previews", "--json"], pin=True)
        result.expect(0)
        assert json.loads(result.out)["result"] == list_result(f, doc, True)
    suite.add("list.schema1-pin", "I4 C1 C2", "a schema-1 project pin has no profiles even when head does", old_pin)

    def show_current(ctx: Any) -> None:
        result, doc, _ = report_call(ctx, ["show", f.ID])
        result.expect(0)
        rows = [row for row in current(f, doc["profiles"], True) if row["id"] == f.ID]
        assert result.lines == [line for row in rows for line in show_lines(row)], result.lines
    suite.add("show.current-both", "C1 C3", "scoped + variant target without version prints current published then preview, exact fields", show_current)

    def show_explicit(ctx: Any) -> None:
        target = f.ID + "@1.2.0"
        result, doc, _ = report_call(ctx, ["show", target])
        result.expect(0)
        row = next(row for row in doc["profiles"] if subject(row) == target)
        assert result.lines == show_lines(row), result.lines
    suite.add("show.historical-explicit", "C1 C3", "explicit entry version selects its historical row, not latest", show_explicit)

    def show_pre(ctx: Any) -> None:
        target = "crates:preview@0.22.1#std"
        result, doc, _ = report_call(ctx, ["show", target])
        result.expect(0)
        row = next(row for row in doc["profiles"] if row["id"] == target)
        assert result.lines == show_lines(row), result.lines
    suite.add("show.preview-only", "C1 C3", "preview-only variant visible without an entry version", show_pre)

    def show_empty(ctx: Any) -> None:
        result, _, _ = report_call(ctx, ["show", "npm:promoted@1@1.2.0"])
        result.expect(0)
        assert result.lines[0] == "npm:promoted@1@1.2.0  preview"
        assert "  no operations" in result.lines and "  not covered: step" in result.lines
        assert not any(line.startswith("  operation ") for line in result.lines)
    suite.add("show.emptied-explicit", "P4 C3", "explicit empty historical entry shows no operations and its inventory", show_empty)

    def show_promoted(ctx: Any) -> None:
        result, doc, _ = report_call(ctx, ["show", "npm:promoted@1"])
        result.expect(0)
        row = next(row for row in current(f, doc["profiles"], True) if row["id"] == "npm:promoted@1")
        assert result.lines == show_lines(row), result.lines
    suite.add("show.emptied-current", "P4 C3", "no version skips the emptied preview, never an older preview", show_promoted)

    def unknown(ctx: Any, command: str, pin: bool) -> None:
        target = f.ID + ("@1.2.0" if pin else "@9.9.9")
        args = [command, target, *(["--check"] if command == "profile" else [])]
        result, _, commit = report_call(ctx, args, pin=pin)
        result.expect(2, b"", f"unknown target {target}: the library snapshot {commit} does not list it")
    for command in ("show", "oracle", "profile"):
        suite.add(command + ".unknown-version", "C1", "unknown exact target names the selected commit",
                  lambda ctx, command=command: unknown(ctx, command, False))
    suite.add("show.unknown-schema1-pin", "C1 I4", "schema 1 lists no profile; never consult head",
              lambda ctx: unknown(ctx, "show", True))

    for label, args in (("show-malformed-variant", ["show", "npm:p@1#bad--variant"]),
                        ("show-malformed-version", ["show", "npm:p@1@01.0.0"]),
                        ("oracle-no-entry-version", ["oracle", f.ID]),
                        ("oracle-no-entry-version-plain", ["oracle", "npm:fixture@2.3"]),
                        ("oracle-malformed-scope", ["oracle", "npm:@p@1@2.0.0@3.0.0"]),
                        ("check-empty-argv", ["profile", f.ID, "--check", "--"]),
                        ("check-malformed", ["profile", "npm:p@1#A", "--check"]),
                        ("check-duplicate-project", ["--project", ".", "profile", f.ID, "--check", "--project", ".", "--", "python3"])):
        suite.add("target." + label, "C1 C4 C5", "usage before effects", lambda ctx, args=args: no_effect(ctx, args))

    def copy_snapshot(ctx: Any, source: Path, doc: dict[str, Any], *, size: int | None = None) -> tuple[Path, str]:
        dest = ctx.work / "copy"
        shutil.copytree(source, dest, ignore=shutil.ignore_patterns(".git", ".lake", "lake-manifest.json"))
        f.init_git(dest)
        bs = f.doc_bytes(doc)
        if size is not None:
            assert len(bs) <= size
            bs += b" " * (size - len(bs))
        (dest / "index.json").write_bytes(bs)
        return dest, f.commit(dest)

    for n in (1024 * 1024, 1024 * 1024 + 1):
        def index_cap(ctx: Any, n: int = n) -> None:
            root, doc, _, _ = ctx.shared("report-library", reports)
            copied, _ = copy_snapshot(ctx, root, doc, size=n)
            result = ctx.call(["list", "--previews"], env={"FVDEP_LIBRARY_URL": str(copied)})
            if n == 1024 * 1024:
                result.expect(0)
                assert result.lines == list_lines(f, doc, True)
            else:
                result.expect(2, b"")
                assert "index.json" in result.err.decode() and ("large" in result.err.decode() or "limit" in result.err.decode())
        suite.add("list.snapshot-cap-" + str(n), "I4 C1 C2 U5b L4", "raw index file at cap accepted; one byte over refused", index_cap)

    def models(ctx: Any) -> tuple[Any, str, dict[str, Any]]:
        lib = f.Library(ctx.work / "model-library", ctx.suite.root, ctx.suite.api_root)
        pub = lib.add(f.Profile(operations=[f.overlap_op(), f.Operation("combine", "mix"), f.native_op()],
                                uncovered=["other", "extra"]))
        pre = lib.add(f.Profile(version="1.1.0", area="preview", operations=[f.Operation("other")],
                                uncovered=["step", "combine", "read", "extra"], proofs_mode="none"))
        preview = lib.add(f.Profile(id="crates:preview@0.22.1#std", pname="Crates.Preview", area="preview",
                                    operations=[f.native_op()], proofs_mode="none"))
        old = lib.add(f.Profile(id="npm:empty@1", pname="Npm.Empty", area="preview", proofs_mode="none"))
        lib.add(f.Profile(id=old.id, pname=old.pname, version="1.1.0"))
        empty = lib.add(f.Profile(id=old.id, pname=old.pname, version="1.2.0", area="preview", operations=[],
                                  uncovered=["step", "unmodelledCall"], proofs_mode="absent"))
        lib.finish()
        ctx.qualify(lib)
        head = lib.publish()
        return lib, head, {"pub": pub, "pre": pre, "preview": preview, "empty": empty}

    def oracle(ctx: Any, data: bytes, target: str | None = None) -> Any:
        lib, _, _ = ctx.shared("model-library", models)
        return ctx.call(["oracle", target or f.ID + "@1.0.0"], data=data, heavy=True,
                        env={"FVDEP_LIBRARY_URL": str(lib.root)})

    def mixed_oracle(ctx: Any) -> None:
        items = [("read", [[65]]), ("combine", [2, 1]), ("step", [2]), ("read", [[55296]]), ("step", [1]),
                 ("combine", [1, 2]), ("read", [[]]), ("step", [9]), ("read", [[55357, 56832]])]
        result = oracle(ctx, line_batch(f, [{"op": op, "args": args} for op, args in items]))
        assert_replies(result, [model(op, args) for op, args in items])
    suite.add("oracle.mixed-order", "A3 C4 §8", "partition by operation, merge each reply to its original input position", mixed_oracle)

    def generated(ctx: Any) -> None:
        rng = random.Random(ctx.suite.seed)
        items = []
        for n in (0, 1, 2, LIMIT, LIMIT + 1):
            items += [("step", [nat(n)]), ("combine", [nat(n), nat(n + 1)])]
        for _ in range(80):
            op = rng.choice(["step", "combine", "read"])
            args = ([nat(rng.getrandbits(rng.randrange(0, 68))) for _ in range(1 if op == "step" else 2)] if op != "read"
                    else [[rng.choice([65, 55296, 65533, 65535, rng.randrange(65536)]) for _ in range(rng.randrange(6))]])
            items.append((op, args))
        rng.shuffle(items)
        result = oracle(ctx, line_batch(f, [{"op": op, "args": args} for op, args in items]))
        assert_replies(result, [model(op, args) for op, args in items])
    suite.add("oracle.property.generated-mixed", "C4 §8", "90 seeded requests with native types, safe-int boundary, order + independent model replies", generated)

    def adapted_types(ctx: Any) -> None:
        lib = f.Library(ctx.work / "native-adapters", ctx.suite.root, ctx.suite.api_root, keys=("echo",))
        op = f.Operation("unitRound", "utf", deviations=[f.Deviation("native-surrogate", "fun x => x == [55296]",
                         "fun _ => [65]", "[55296]", "Native lone surrogate differs from its replacement character.")],
                         model_body=f"fun x => if x == [55296] then [65] else {f.ALG}.utf16 ({f.CONTRACTS['echo'].spec} ({f.ALG}.scalars x))",
                         adapter_says="Scalars to Unicode and back to UTF-16.")
        p = lib.add(f.Profile(area="preview", operations=[f.Operation("byteRound", "latin", adapter_says="Latin-1 and ASCII modulo 256."), op],
                              proofs_mode="none", uncovered=[]))
        lib.finish()
        ctx.qualify(lib)
        lib.publish()
        rng = random.Random(ctx.suite.seed)
        byte_values = [b"", bytes(range(256)), bytes([128, 255]), *[rng.randbytes(rng.randrange(16)) for _ in range(25)]]
        unit_values = [[], [65], [55296], [65533], [55296, 56320], [56320, 55296], [55296, 55296],
                       [55357, 56832], [65535], *[[rng.choice([65, 55296, 56320, 65533, rng.randrange(65536)])
                                                 for _ in range(rng.randrange(8))] for _ in range(25)]]
        queries: list[tuple[dict[str, Any], dict[str, Any]]] = [({"op": "byteRound", "args": [b.hex()]}, {"ok": b.hex()}) for b in byte_values]
        for units in unit_values:
            raw = b"".join(u.to_bytes(2, "little") for u in units)
            normalized = raw.decode("utf-16-le", errors="replace").encode("utf-16-le")
            expected = [65] if units == [55296] else [int.from_bytes(normalized[i:i+2], "little") for i in range(0, len(normalized), 2)]
            queries.append(({"op": "unitRound", "args": [units]}, {"ok": expected}))
        rng.shuffle(queries)
        result = ctx.call(["oracle", p.subject], data=line_batch(f, [req for req, _ in queries]), heavy=True,
                          env={"FVDEP_LIBRARY_URL": str(lib.root)})
        assert_replies(result, [answer for _, answer in queries])
    suite.add("oracle.property.native-adapters", "A3 C4 §8", "all byte values Latin-1/ASCII round trip; generated and boundary UTF-16 incl. native guard before scalar conversion", adapted_types)

    def invalid(ctx: Any) -> None:
        items = [{"op": "step", "args": [2]}, {"op": "unknown", "args": [0]}, {"op": "combine", "args": [1]},
                 b"{", {"op": "read", "args": [[65536]]}, {"op": "step", "args": ["2"]}, b"",
                 {"op": "read", "args": [[55296]]}, {"op": "combine", "args": [5, 4]}, {"op": "step", "args": [0]}]
        result = oracle(ctx, line_batch(f, items)[:-1])  # final request without LF
        assert_replies(result, [{"ok": 22}, *["invalid"] * 6, "err", {"ok": 13}, {"ok": 0}])
    suite.add("oracle.invalid-interleaved", "C4 §8", "unknown op, wrong arity/encoding, malformed and blank lines get invalid; subsequent replies preserved", invalid)
    suite.add("oracle.empty-batch", "C4 U5b V1", "empty batch has no reply", lambda ctx: oracle(ctx, b"").expect(0, b""))

    def preview_oracle(ctx: Any) -> None:
        target = "crates:preview@0.22.1#std@1.0.0"
        result = oracle(ctx, line_batch(f, [{"op": "read", "args": [[65]]}]), target)
        assert_replies(result, [{"ok": "2a"}])
    suite.add("oracle.preview-entry", "C1 C4", "explicit preview version is a valid target", preview_oracle)

    def no_ops(ctx: Any) -> None:
        lib, _, ps = ctx.shared("model-library", models)
        p = ps["empty"]
        result = ctx.call(["oracle", p.subject], data=b"", env={"FVDEP_LIBRARY_URL": str(lib.root)})
        result.expect(2, b"", f"{p.subject} lists no operations")
    suite.add("oracle.emptied", "C4", "empty historical preview refused with its own message", no_ops)

    for edit in ("digest", "model-says", "witness-says"):
        def incoherent(ctx: Any, edit: str = edit) -> None:
            lib, _, ps = ctx.shared("model-library", models)
            doc = deepcopy(lib.document())
            row = next(row for row in doc["profiles"] if subject(row) == ps["pub"].subject)
            if edit == "digest":
                row["digest"] = "c" * 64
            elif edit == "model-says":
                row["operations"][0]["model"]["says"] = "Not the record's provenance."
            else:
                row["operations"][0]["deviations"][0]["says"] = "Not the record's deviation."
            dest, head = copy_snapshot(ctx, lib.root, doc)
            result = ctx.call(["oracle", ps["pub"].subject], data=line_batch(f, [{"op": "step", "args": [1]}]),
                              heavy=True, env={"FVDEP_LIBRARY_URL": str(dest)})
            if edit == "digest":
                result.expect(2, b"")
                assert f"the library snapshot {head} is inconsistent:" in result.last, result.last
            else:
                result.expect(2, b"", f"the library snapshot {head} is incoherent: {ps['pub'].subject}'s entry differs from its index row")
        suite.add("oracle.incoherent-" + edit, "C4 I1", "reject digest/represented field disagreement before replies", incoherent)

    def checked(ctx: Any, mode: str, target: str | None = None, project_flag: str = "none",
                json_out: bool = False) -> tuple[Any, str]:
        lib, head, ps = ctx.shared("model-library", models)
        project = adapter_project(ctx)
        # The default profile target chooses the published area, while show without a version prints both.
        target = target or f.ID
        args = ["profile", target, "--check", *(["--json"] if json_out else [])]
        cwd = project
        if project_flag != "none":
            manifest(project, head)
            if project_flag == "leading":
                args = ["--project", str(project), *args]
            else:
                args += ["--project", str(project)]
            cwd = ctx.work
        argv = ["python3", "-I", "adapter.py", mode, *(["--project", "literal", "--check"] if mode == "argv" else [])]
        before = sorted((p.name, p.read_bytes()) for p in project.iterdir())
        result = ctx.call([*args, "--", *argv], cwd=cwd, heavy=True, env={"FVDEP_LIBRARY_URL": str(lib.root)})
        assert sorted((p.name, p.read_bytes()) for p in project.iterdir()) == before, "profile check writes no receipt or project file"
        if target == f.ID:
            subject_ = ps["pub"].subject
        elif target == ps["preview"].id:
            subject_ = ps["preview"].subject
        else:
            subject_ = target
        return result, subject_

    def matched(ctx: Any, mode: str = "match", target: str | None = None, count: int = 14, project_flag: str = "none") -> None:
        result, p = checked(ctx, mode, target, project_flag)
        result.expect(0, f"MODEL MATCHES {p} ({count} inputs)\n".encode())
        assert EVIDENCE in result.err.decode().splitlines()
    suite.add("check.matches", "A3 C1 C5 C6 H2", "all 14 samples+witnesses compared in per-operation order; default published; no receipt", matched)
    suite.add("check.preview-fallback", "C1 C5", "no published entry selects current preview",
              lambda ctx: matched(ctx, target="crates:preview@0.22.1#std", count=5))
    suite.add("check.explicit-preview", "C1 C5", "explicit preview of id with published area selects that entry",
              lambda ctx: matched(ctx, target=f.ID + "@1.1.0", count=4))
    suite.add("check.partial-unsupported", "C5 §8 H2", "only supported comparisons counted; nonempty per operation",
              lambda ctx: matched(ctx, mode="unsupported-one", count=13))
    for flag in ("leading", "local"):
        suite.add("check.project-" + flag, "C5 §1", "adapter cwd is explicit project; every token after -- retained",
                  lambda ctx, flag=flag: matched(ctx, mode="argv", project_flag=flag))

    def mismatch(ctx: Any, mode: str) -> None:
        result, p = checked(ctx, mode)
        result.expect(1)
        want = [f"MODEL DIFFERS {p} step: input [0]: package {('"not a nat"' if mode == 'foreign' else '99')}, model 0"]
        if mode == "multi":
            want.append(f"MODEL DIFFERS {p} combine: input [1,2]: package 98, model 5")
        assert result.lines == want, (result.lines, want)
        assert EVIDENCE in result.err.decode().splitlines()
    for mode in ("diff", "multi", "foreign"):
        suite.add("check." + mode, "C5 §8", "first mismatch per operation in record order; wrong-type ok counted as mismatch",
                  lambda ctx, mode=mode: mismatch(ctx, mode))

    def typed(ctx: Any, mode: str, code: int, matches: bool | None, inputs: int, differing: list[dict[str, Any]]) -> None:
        result, p = checked(ctx, mode, json_out=True)
        result.expect(code)
        envelope = json.loads(result.out)
        assert result.out == f.doc_bytes(envelope) and envelope["command"] == "profile" and envelope["exit"] == code
        assert envelope["result"] == {"inputs": inputs, "matches": matches, "mismatches": differing, "profile": p}, envelope["result"]
        assert (envelope["error"] is None) == (code != 2), envelope["error"]
        assert EVIDENCE in result.err.decode().splitlines()
    step = {"input": "[0]", "model": "0", "operation": "step", "package": "99"}
    combine = {"input": "[1,2]", "model": "5", "operation": "combine", "package": "98"}
    suite.add("check.json-matches", "C5 §6", "--json: the compared inputs, matches = true, no mismatch",
              lambda ctx: typed(ctx, "match", 0, True, 14, []))
    suite.add("check.json-differs", "C5 §6", "--json: exit 1 with one typed mismatch per differing operation, no cause",
              lambda ctx: typed(ctx, "multi", 1, False, 14, [step, combine]))

    def fault(ctx: Any, mode: str) -> None:
        result, p = checked(ctx, mode)
        result.expect(2)
        if mode in ("later-fault", "next-fault"):
            assert result.lines == [f"MODEL DIFFERS {p} step: input [0]: package 99, model 0"], result.lines
        else:
            assert not result.out, result.lines
        text = result.err.decode()
        assert "adapter" in text and "python3" in text, result.last
        if mode == "runtime":
            assert "fixture runtime mismatch" in text, result.last
        assert EVIDENCE in text.splitlines()
    for mode in ("empty", "runtime", "invalid", "malformed", "extra", "unsupported-all", "later-fault", "next-fault"):
        suite.add("check.fault-" + mode, "C5 §8 H1", "adapter fault exits 2; earlier mismatch retained, later operations stopped",
                  lambda ctx, mode=mode: fault(ctx, mode))

    def no_adapter(ctx: Any) -> None:
        result, _, _ = report_call(ctx, ["profile", f.ID, "--check"])
        result.expect(2, b"", 'Give the package\'s adapter after "--".')
    suite.add("check.no-adapter-known", "C5", "known target, absent -- refuses before discovery even with missing entry files", no_adapter)

    def empty_check(ctx: Any) -> None:
        lib, _, ps = ctx.shared("model-library", models)
        target = ps["empty"].subject
        result = ctx.call(["profile", target, "--check"], env={"FVDEP_LIBRARY_URL": str(lib.root)})
        result.expect(2, b"", f"{target} lists no operations")
    suite.add("check.emptied", "C5", "empty entry takes precedence over missing adapter", empty_check)

    def count_lib(ctx: Any) -> tuple[Any, dict[str, Any]]:
        lib = f.Library(ctx.work / "counts", ctx.suite.root, ctx.suite.api_root, keys=("step",))
        profiles = {}
        for name, expr in (("one", "[5]"), ("max", "List.replicate 4096 0"), ("zero", "[]"), ("tooMany", "List.replicate 4097 0")):
            profiles[name] = lib.add(f.Profile(id=f"npm:samples{name.lower()}@1", pname="Npm.Samples" + name.title(),
                                        area="preview", proofs_mode="none", operations=[f.Operation(name, samples_body=expr)]))
        lib.finish()
        ctx.qualify(lib)
        lib.publish()
        return lib, profiles

    for name, count in (("one", 1), ("max", 4096), ("zero", 0), ("tooMany", 4097)):
        def sample_count(ctx: Any, name: str = name, count: int = count) -> None:
            lib, profiles = ctx.shared("count-library", count_lib)
            project = adapter_project(ctx)
            target = profiles[name].subject
            result = ctx.call(["profile", target, "--check", "--", "python3", "-I", "adapter.py", "match"], cwd=project, heavy=True,
                              env={"FVDEP_LIBRARY_URL": str(lib.root)})
            if 1 <= count <= 4096:
                result.expect(0, f"MODEL MATCHES {target} ({count} inputs)\n".encode())
            else:
                result.expect(2, b"")
                assert "infra io" in result.err.decode(), result.last
        suite.add("check.sample-count-" + str(count), "C5 C6 H2", "sample count exact boundary 1..4096; out-of-bound before adapter", sample_count)
