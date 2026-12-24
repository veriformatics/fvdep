"""U10 B admission matrix: ordinary typed proofs, missing/wrong maps, read-only stops."""
from __future__ import annotations

import hashlib
import json
from collections import Counter
from pathlib import Path
import shutil
import subprocess
from typing import Any


def tree(root: Path) -> dict[str, str]:
    return {path.relative_to(root).as_posix(): hashlib.sha256(path.read_bytes()).hexdigest()
            if path.is_file() else "directory" for path in root.rglob("*")}


def admit(ctx: Any, lib: Any, *, args: list[str] | None = None, env: dict[str, str] | None = None,
          bad_proof: bool = False) -> Any:
    ctx.qualify(lib, bad_proof=bad_proof)
    before = tree(lib.root)
    result = ctx.call(["admit", str(lib.root), *(args or [])], heavy=True, env=env)
    assert tree(lib.root) == before, "admit changed its source working copy"
    return result


def library(ctx: Any) -> Any:
    return ctx.fx.Library(ctx.work / "library", ctx.suite.root, ctx.suite.api_root, keys=("step",))


def trace_kernels(ctx: Any, refuse_lean: int = 0) -> tuple[dict[str, str], Path]:
    # Pass-through observation; the optional fault refuses launch, never executes with weaker isolation.
    real = shutil.which("bwrap")
    assert real is not None
    bindir = ctx.work / "bin"
    bindir.mkdir()
    trace = ctx.work / "kernel-starts"
    script = bindir / "bwrap"
    # A child writes it (ETXTBSY otherwise: `.claude/rules/tests.md`).
    subprocess.run(["tee", str(script)], stdout=subprocess.DEVNULL, check=True, input=(
                      "#!/usr/bin/python3 -I\nimport os, pathlib, sys\n"
                      f"trace = pathlib.Path({str(trace)!r})\n"
                      "for name in ('leanchecker', 'con-leche', 'nanoda_bin'):\n"
                      "    if '/fvdep/sysroot/bin/' + name in sys.argv[1:]:\n"
                      "        with trace.open('a') as out: out.write(name + '\\n')\n"
                      f"        if name == 'leanchecker' and trace.read_text().splitlines().count(name) == {refuse_lean}:\n"
                      "            print('fixture: refused start', file=sys.stderr)\n            sys.exit(1)\n"
                      f"os.execv({real!r}, [{real!r}, *sys.argv[1:]])\n").encode())
    script.chmod(0o755)
    return {"PATH": str(bindir) + ":" + ctx.env["PATH"]}, trace


def kernel_census(trace: Path, entries: int) -> None:
    got = Counter(trace.read_text().splitlines()) if trace.is_file() else Counter()
    assert got == Counter({name: entries for name in ("leanchecker", "con-leche", "nanoda_bin")}), got


def register(suite: Any) -> None:
    f = suite.fx

    def matrix(ctx: Any) -> tuple[Any, dict[str, Any], Path]:
        lib = library(ctx)
        ps: dict[str, Any] = {}

        def add(key: str, **kwargs: Any) -> None:
            ps[key] = lib.add(f.Profile(id=f"npm:{key}@1", pname="Npm." + key.title(), **kwargs))
        add("good", operations=[f.overlap_op()])
        add("missing", proofs_mode="none")
        add("unmapped", area="preview", proofs_mode="none", operations=[f.overlap_op()])
        add("partly", area="preview", operations=[f.Operation("first"), f.Operation("second")],
            proof_kinds=["good", "unmapped"])
        add("notjudged", area="preview", operations=[f.Operation("first"), f.Operation("second")],
            proof_kinds=["good", "wrong"])
        add("axiom", area="preview", operations=[f.Operation("first"), f.Operation("second")],
            proof_kinds=["good", "sorry"])
        add("proven", area="preview", proofs_mode="extra", proof_kinds=["good"])
        add("absent", area="preview", proofs_mode="absent")
        add("duplicate", area="preview", proofs_mode="duplicate")
        add("unreadable", area="preview", proofs_mode="unreadable")
        lib.finish()
        env, trace = trace_kernels(ctx)
        return admit(ctx, lib, env=env), ps, trace

    def get(ctx: Any, key: str) -> tuple[Any, Any]:
        result, ps, _ = ctx.shared("admit-matrix", matrix)
        result.expect(1)
        return result, ps[key]

    def line(ctx: Any, key: str, expected: str) -> None:
        result, p = get(ctx, key)
        wanted = expected.format(p=p, claim=p.claims()[0])
        assert wanted in result.lines, (wanted, result.lines)

    def admitted(ctx: Any) -> None:
        result, p = get(ctx, "good")
        assert f"ADMITTED {p.subject}" in result.lines, result.lines
        assert "not published, not delivered; trusted base: fvdep trust" in result.err.decode(), result.last
    suite.add("admit.published", "A3 B1 B2", "ADMITTED exact relation + two ordered witnesses, including input none under first guard", admitted)
    suite.add("admit.published-missing", "B2", "published with an unmapped exact claim REFUSED",
              lambda ctx: line(ctx, "missing", "REFUSED {p.subject}: {claim} has no proof"))

    def no_mapping(ctx: Any) -> None:
        result, p = get(ctx, "unmapped")
        n = len(p.claims())
        head = f"PREVIEW {p.subject}: {n} of {n} claims unproven"
        at = result.lines.index(head)
        assert result.lines[at:at+n+1] == [head, *[f"  detail: {claim}: has no proof" for claim in p.claims()]], result.lines
    suite.add("admit.preview-unmapped", "B2(iii)", "empty mapping: every claim unproven in statement order (no e2 needed)", no_mapping)

    def partly(ctx: Any) -> None:
        result, p = get(ctx, "partly")
        head = f"PREVIEW {p.subject}: 1 of 2 claims unproven"
        at = result.lines.index(head)
        assert result.lines[at+1] == f"  detail: {p.claims()[1]}: has no proof", result.lines
        warning = f"Warning: {p.subject}: every claim of first is proven; publish it."
        assert warning in result.err.decode().splitlines(), result.last
        assert "every claim of second is proven; publish it." not in result.err.decode().replace(warning, "")
    suite.add("admit.preview-partly", "B2(iv)", "one proved operation + one unmapped: warning for proved operation alone", partly)

    for key in ("notjudged", "axiom"):
        def not_judged(ctx: Any, key: str = key) -> None:
            result, p = get(ctx, key)
            first, second = p.claims()
            head = f"PREVIEW {p.subject}: 2 of 2 claims unproven"
            at = result.lines.index(head)
            assert result.lines[at+1] == f"  detail: {first}: not judged: {second} failed", result.lines
            detail = result.lines[at+2]
            assert detail.startswith(f"  detail: {second}: "), detail
            expected = "does not prove the required statement" if key == "notjudged" else "axiom"
            assert expected in detail, detail
            assert f"Warning: {p.subject}: every claim of" not in result.err.decode(), result.last
        suite.add("admit.preview-not-judged-" + key, "B2(iv)", "a failed mapped claim leaves the passing mapped claim not judged",
                  not_judged)

    def proven(ctx: Any) -> None:
        result, p = get(ctx, "proven")
        assert f"PREVIEW {p.subject}: every claim proven" in result.lines, result.lines
        assert f"Warning: {p.subject}: every claim of step is proven; publish it." in result.err.decode().splitlines()
        assert f"ADMITTED {p.subject}" not in result.lines
    suite.add("admit.preview-all-proven", "B2(iv)", "extra mapping ignored; preview remains preview, warns to publish", proven)
    for key, expected in (("absent", "no proof registry"), ("duplicate", "{claim} is mapped twice"),
                          ("unreadable", "the proof registry uses a form fvdep cannot read")):
        suite.add("admit.preview-" + key, "B2(ii)", expected,
                  lambda ctx, key=key, expected=expected: line(ctx, key, "REFUSED {p.subject}: " + expected))

    def ordering(ctx: Any) -> None:
        result, ps, _ = ctx.shared("admit-matrix", matrix)
        result.expect(1)
        want = ["trial.step@1.0.0", *[p.subject for p in ps.values()]]
        got = [line.split(" ", 2)[1].removesuffix(":") for line in result.lines if not line.startswith(" ")]
        assert got == want, (got, want)
    suite.add("admit.order", "B1 B2 U7 B8", "operation entries, then published registry, then preview registry; exit 1 outranks previews", ordering)

    def census(ctx: Any) -> None:
        result, _, trace = ctx.shared("admit-matrix", matrix)
        result.expect(1)
        # trial.step, good published, partly mapped preview, fully mapped preview.
        kernel_census(trace, 4)
    suite.add("admit.kernel-census", "B2(ii) B2(iii) B2(iv) U7 K1", "each mapped valid entry replays once per kernel; no kernel for bad or unmapped claims", census)

    def promotion(ctx: Any) -> tuple[Any, Any, Any, Any, Any]:
        lib = library(ctx)
        p = lib.add(f.Profile(version="1.1.0", operations=[f.Operation("send"), f.Operation("receive")], uncovered=["extra"]))
        earlier = lib.add(f.Profile(area="preview", operations=[f.Operation("receive")], uncovered=["send", "extra"]))
        empty = lib.add(f.Profile(area="preview", version="2.0.0", operations=[], uncovered=["send", "receive", "extra"],
                                  proofs_mode="absent"))
        lib.finish()
        env, trace = trace_kernels(ctx)
        result = admit(ctx, lib, env=env)
        kernel_census(trace, 3)
        return lib, p, earlier, empty, result

    def emptied(ctx: Any) -> None:
        _, p, earlier, empty, result = ctx.shared("admit-promotion", promotion)
        result.expect(0)
        want = ["ADMITTED trial.step@1.0.0", f"ADMITTED {p.subject}", f"PREVIEW {earlier.subject}: every claim proven",
                f"PREVIEW {empty.subject}: no operations"]
        assert result.lines == want, (result.lines, want)
        assert f"Warning: {earlier.subject}: every claim of" not in result.err.decode()
    suite.add("admit.preview-emptied", "P4 P5 B2(i)", "empty latest preview has no proof registry or warning; earlier preview is history", emptied)

    def all_preview(ctx: Any) -> None:
        lib = library(ctx)
        p = lib.add(f.Profile(area="preview", operations=[f.Operation()], proofs_mode="none"))
        lib.finish()
        env, trace = trace_kernels(ctx)
        result = admit(ctx, lib, env=env)
        result.expect(0)
        kernel_census(trace, 1)
        assert f"PREVIEW {p.subject}: 1 of 1 claims unproven" in result.lines
        assert f"  detail: {p.claims()[0]}: has no proof" in result.lines
    suite.add("admit.preview-only-exit", "B2(iii)", "unproven preview alone does not cause exit 1", all_preview)

    def typed(ctx: Any) -> None:
        lib = library(ctx)
        good = lib.add(f.Profile(id="npm:good@1", pname="Npm.Good", operations=[f.overlap_op()]))
        missing = lib.add(f.Profile(id="npm:missing@1", pname="Npm.Missing", proofs_mode="none"))
        draft = lib.add(f.Profile(id="npm:draft@1", pname="Npm.Draft", area="preview", proofs_mode="none"))
        lib.finish()
        result = admit(ctx, lib, args=["--json"])
        result.expect(1)
        envelope = json.loads(result.out)
        assert result.out == f.doc_bytes(envelope) and envelope["command"] == "admit"
        assert envelope["exit"] == 1 and envelope["error"] is None, envelope
        got = envelope["result"]
        assert set(got) == {"entries", "snapshot", "verification_profile"}, got

        def row(entry: str, verdict: str, reason: str | None = None, claims: Any = None) -> dict[str, Any]:
            return {"claims": claims, "details": [], "entry": entry, "reason": reason, "verdict": verdict}
        assert got["entries"] == [
            row("trial.step@1.0.0", "admitted"), row(good.subject, "admitted"),
            row(missing.subject, "refused", f"{missing.claims()[0]} has no proof"),
            row(draft.subject, "preview", claims={"total": 1, "unproven": [
                {"claim": draft.claims()[0], "reason": "has no proof"}]})], got["entries"]
        scope = f"library snapshot {got['snapshot']}, verification profile {got['verification_profile']};"
        assert scope in result.err.decode(), result.last
    suite.add("admit.json", "U7 B8 §6", "--json: one object per entry in the text's order with its verdict, reason and claims; stderr unchanged", typed)

    def proof_build(ctx: Any) -> None:
        lib = library(ctx)
        p = lib.add(f.Profile(area="preview", proofs_mode="none"))
        other = lib.add(f.Profile(id="npm:next@1", pname="Npm.Next", area="preview", proofs_mode="none"))
        lib.finish()
        path = lib.root / f.module_path(p.proof_module)
        # The only intentionally unbuildable fixture: its proof module, never phase 1.
        path.write_text(path.read_text() + "\ntheorem fixtureBroken : False := True.intro\n")
        result = admit(ctx, lib, bad_proof=True)
        result.expect(1)
        assert any(line.startswith(f"REFUSED {p.subject}: proof build failed (") and f.module_path(p.proof_module) in line
                   for line in result.lines), result.lines
        assert f"PREVIEW {other.subject}: 1 of 1 claims unproven" in result.lines
    suite.add("admit.preview-proof-build", "B2(ii)", "compile refusal in one proof registry refuses that entry; later preview still judged", proof_build)

    def cap(ctx: Any) -> None:
        # Same source layout as the index cap fixture, regenerated here for the read-only operation.
        lib = f.large_library(ctx.work / "library", ctx.suite.root, ctx.suite.api_root)
        # U7 B5 (MAIN, consultant-22 R2): the candidate index is phase 1's, every status open.
        doc = lib.document()
        for op in doc["operations"]:
            for ob in op["obligations"]:
                ob["status"], ob["axioms"] = "open", []
        count = len(f.doc_bytes(doc))
        assert count > 1024*1024
        # U7 B1 + B4a (MAIN, consultant-22 R13): the 1 MiB observation request cap precedes B5.
        stopped = admit(ctx, lib)
        stopped.expect(2, b"", "infra io: the observation request passes 1048576 bytes")
        # The same plan + interpreter with T's request cap alone raised (dev seam) reaches I4.
        before = tree(lib.root)
        result = ctx.call(["admit", str(lib.root), "--limit", "requestBytes=4194304"], dev=True,
                          heavy=True)
        assert tree(lib.root) == before, "admit changed its source working copy"
        result.expect(1, f"REFUSED library: the index would pass 1 MiB ({count} bytes)\n".encode())
    suite.add("admit.cap", "I4 B1", "oversize candidate index refused before any per-entry claim", cap)

    def base_history(ctx: Any) -> None:
        lib = library(ctx)
        p = lib.add(f.Profile())
        lib.finish()
        old = lib.publish()
        path = lib.root / f.module_path(p.model_module)
        path.write_bytes(path.read_bytes() + b"\n")
        result = admit(ctx, lib, args=["--base", old])
        result.expect(1)
        # U7 B5 (MAIN, consultant-22 R1): each history line = a REFUSED line of the entry it names.
        wanted = f"REFUSED {p.subject}: history: {old}: published profile {p.subject} changed its digest"
        assert wanted in result.lines, result.lines
        assert not any(line.startswith("ADMITTED ") for line in result.lines)
    suite.add("admit.base-history", "I5 B1", "--base binds a published profile's old closure; changed source is refused before entries", base_history)

    def infrastructure(ctx: Any) -> None:
        lib = library(ctx)
        bad = lib.add(f.Profile(id="npm:missing@1", pname="Npm.Missing", proofs_mode="none"))
        mid = lib.add(f.Profile(id="npm:middle@1", pname="Npm.Middle", area="preview"))
        later = lib.add(f.Profile(id="npm:later@1", pname="Npm.Later", area="preview", proofs_mode="none"))
        lib.finish()
        env, counter = trace_kernels(ctx, refuse_lean=2)
        result = admit(ctx, lib, env=env)
        result.expect(2)
        kernel_census(counter, 2)  # K1: after one kernel starts, the remaining kernels are still attempted.
        assert f"REFUSED {bad.subject}: {bad.claims()[0]} has no proof" in result.lines
        assert not any(line.startswith((f"ADMITTED {mid.subject}", f"PREVIEW {mid.subject}")) for line in result.lines)
        assert not any(later.subject in line for line in result.lines), result.lines
        assert "infra " in result.last, result.last
    suite.add("admit.infrastructure-precedence", "B2 U7 B8 U7 K1", "a later step refusal outranks an earlier REFUSED and stops later entries", infrastructure)
