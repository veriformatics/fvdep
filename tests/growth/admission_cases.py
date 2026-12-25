"""A5/A10 bridge and R2 matrix over synthetic candidate libraries."""
from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
import shutil
from typing import Any

from .fixture import ARTIFACT, PKG, Http, bare, fx, library, log_rows, profile, public_admit, watch_tool
from .harness import FIXTURE_KEY, NOW, Case, Context, add, equal, git, json_bytes, put, queue, rec

KEY_SUBJECT = f"{FIXTURE_KEY}@1.0.0"
KERNEL_ARG = "/fvdep/sysroot/bin/leanchecker"


@dataclass
class Draft:
    ctx: Context
    lib: Any
    base: str

    @property
    def root(self) -> Path:
        return self.lib.root

    def push(self, *, commit: bool = True) -> str:
        tip = self.lib.publish() if commit else git(self.root, "rev-parse", "HEAD")
        git(self.root, "push", "-q", "--force", str(self.ctx.repo), "HEAD:refs/heads/attempt/1")
        equal(self.ctx.ref("attempt/1"), tip, "the session's draft push")
        return tip


def setup(c: Context, *, empty: bool = False, old_preview: bool = False) -> Draft:
    c.config(attempt_minutes=10, daily_minutes=20)
    lib = library(c, keys=() if empty else ("step",))
    if old_preview:
        profile(lib, area="preview", proofs_mode="none")
    lib.finish()
    base = lib.publish()
    equal(bare(c, lib.root), base)
    Http(c).package()
    c.seed(queue=queue("npm:" + PKG), qnext=2)
    c.call("start").expect(0).has(f"ATTEMPT 1 {FIXTURE_KEY}\n")
    return Draft(c, lib, base)


def scope(r: Any) -> None:
    r.has("Admitted scope: library snapshot ", stderr=True).has(
        "; checked = each entry's statement closure; not published, not delivered; trusted base: fvdep trust", stderr=True)


def compare_table(c: Context, d: Draft, result: Any, *, expected_cli: int,
                  env: dict[str, str] | None = None) -> Any:
    assert not (c.work / "ordinary-cache").exists(), "growth used caller FVDEP_CACHE"
    # Rerun the independent public command over exactly the same git tree and base.
    # Reuse cached fills only; no expected status or output comes from the cache: the kernel accepts the
    # growth run kept there (contract U7 K5b) go first, so the reference runs every kernel itself.
    shutil.rmtree(c.state / "cache" / "verdict", ignore_errors=True)
    reference = public_admit(c, d.root, d.base, env={"FVDEP_CACHE": str(c.state / "cache"), **(env or {})}).expect(expected_cli)
    equal(result.out.splitlines()[:-1], reference.out.splitlines(), "bridge stdout agrees with fvdep admit")
    return reference


def ended_record(c: Context, result: str, tip: str, reference: Any) -> None:
    a = c.read()["attempts"][0]
    end = a["end"]
    equal(end["result"], result)
    equal(end["tip"], tip)
    equal((end["at"], end["charged"]), (NOW + 61, 2), "end time and charge")
    table = reference.stdout + b"--- stderr\n" + reference.stderr
    record = c.at() / "record" / "admission.txt"
    equal(record.read_bytes(), table, "record includes full public admission stdout + stderr")
    equal(end["admission"], rec("admission.txt", table))
    equal(record.stat().st_mode & 0o777, 0o600, "private record")
    equal(c.ref("admitted/1"), tip if result in ("admitted", "drafted") else "")
    equal(len(c.read()["queue"]), 0 if result == "admitted" else 1, "Q5 applied only when admitted")


def successful(c: Context, *, preview: bool) -> None:
    d = setup(c)
    name = "transcript.jsonl"
    data = b'{"role":"fixture"}\n'
    put(c.at() / "drop" / name, data)
    # Every claim in a preview can prove, but its area still prevents the admitted label.
    p = profile(d.lib, area="preview" if preview else "published")
    d.lib.finish()
    tip = d.push()
    label = "drafted" if preview else "admitted"
    env, git_log, _ = watch_tool(c, "git", ["clone"])
    result = c.call("admit", "1", now=NOW + 61, env=env, timeout=300).expect(0)
    equal(result.out.splitlines()[-1], f"ATTEMPT 1 {FIXTURE_KEY} {label}")
    git_calls = log_rows(git_log)
    assert any({"clone", "--no-checkout", "--no-hardlinks", str(c.repo)} <= set(row["args"]) for row in git_calls), git_calls
    assert any({"checkout", "--detach", tip} <= set(row["args"]) for row in git_calls), git_calls
    scope(result)
    assert any((c.state / "cache" / "verdict" / "v1").iterdir()), "K5b: the growth run kept no kernel accept"
    reference = compare_table(c, d, result, expected_cli=0)
    reference.has(f"PREVIEW {p.subject}: every claim proven\n" if preview else f"ADMITTED {p.subject}\n")
    if preview:
        reference.has(f"Warning: {p.subject}:", stderr=True)
    ended_record(c, label, tip, reference)
    a = c.read()["attempts"][0]
    equal(a["files"], [rec(name, data)])
    equal((c.at() / "record" / "files" / name).read_bytes(), data)
    assert "transcript.jsonl" not in git(c.repo, "ls-tree", "-r", "--name-only", tip), "record in git"
    assert not list((c.state / "admit").glob("1-*")), "stale admitted clone"
    c.call("status", now=NOW + 61).expect(0).has("not merged, admitted ").has("oldest unmerged ")
    put(c.at() / "drop" / "review.md", b"review arrived after the proof\n")
    c.call("attach", "1", now=NOW + 600).expect(0).has("Attached review.md ")
    equal(c.read()["attempts"][0]["end"], a["end"], "post-admission attachment leaves judgment alone")
    git(d.root, "push", "-q", str(c.repo), "HEAD:refs/heads/main")
    status = c.call("status", now=NOW + 601).expect(0)
    status.has(f"{'merged (preview)' if preview else 'merged'} into main {tip[:12]}")
    assert "not merged," not in status.out and "published" not in status.out, status.out
    git(c.repo, "update-ref", "refs/heads/admitted/1", d.base, tip)
    for now, delete in [(NOW + 602, False), (NOW + 603, True)]:
        if delete:
            git(c.repo, "update-ref", "-d", "refs/heads/admitted/1", d.base)
        status = c.call("status", now=now)
        lines = status.out + status.err
        assert status.code in (0, 2) and "admitted/1 is missing or moved" in lines and "into main" not in lines, lines


def stop_record(c: Context, *, kind: str, tip: str, detail: str | None = None, at: int = NOW + 61) -> None:
    a = c.read()["attempts"][0]
    assert a["end"] is None, a
    stop = a["stops"][-1]
    assert stop["detail"], stop
    equal(stop, {"at": at, "detail": stop["detail"] if detail is None else detail, "kind": kind, "tip": tip},
          "recorded stop")
    assert not (c.at() / "record" / "admission.txt").exists()
    equal(c.ref("admitted/1"), "", "a stop publishes no admitted ref")
    equal(len(c.read()["queue"]), 1, "stopped attempt stays queued")


def no_entry(c: Context, mode: str) -> None:
    d = setup(c, empty=mode == "no-target", old_preview=mode == "empty-preview")
    if mode == "empty-preview":
        profile(d.lib, area="preview", version="1.1.0", operations=[], proofs_mode="absent")
        d.lib.finish()
    tip = d.push(commit=mode == "empty-preview")
    r = c.call("admit", "1", now=NOW + 61, timeout=300).expect(1)
    detail = f"the draft adds no entry of {FIXTURE_KEY}"
    equal(r.out.splitlines()[-1], f"ATTEMPT 1 {FIXTURE_KEY} not admitted: {detail}")
    reference = compare_table(c, d, r, expected_cli=0)
    if mode == "no-target":
        equal(reference.out, "")
        reference.has("no entry to admit", stderr=True)
    elif mode == "empty-preview":
        reference.has(f"PREVIEW {FIXTURE_KEY}@1.1.0: no operations\n")
    else:
        reference.has("ADMITTED trial.step@1.0.0\n")
    stop_record(c, kind="growth", tip=tip, detail=detail)


def all_idle(c: Context) -> None:
    d = setup(c, empty=True)
    ct = fx.CONTRACTS["step"]
    d.lib.add_contract(ct)
    d.lib.keys = ("step",)
    d.lib.finish()
    p = d.root / fx.module_path(ct.entry)
    source = p.read_text(encoding="utf-8")
    needle = f"obligations := [{fx.QNAME}{ct.spec_module}.law]"
    assert source.count(needle) == 1
    put(p, source.replace(needle, "obligations := []"))
    tip = d.push()
    r = c.call("admit", "1", now=NOW + 61, timeout=300).expect(1)
    reference = compare_table(c, d, r, expected_cli=1).has("REFUSED trial.step@1.0.0: no statement to prove\n")
    equal(c.read()["attempts"][0]["end"]["reason"], reference.out.splitlines()[0])
    ended_record(c, "refused", tip, reference)


def refused(c: Context, mode: str) -> None:
    d = setup(c)
    phase2 = None
    other_id = "npm:other@1"
    if mode in ("mixed", "infra"):
        profile(d.lib, id=other_id, pname="Npm.Other", proof_kinds=["wrong"])
        if mode == "mixed":
            profile(d.lib, id="npm:late-bad@1", pname="Npm.LateBad", proof_kinds=["wrong"])
        else:
            profile(d.lib, id="npm:later-preview@1", pname="Npm.LaterPreview", area="preview", proofs_mode="none")
    p = profile(d.lib, proof_kinds=["wrong"] if mode == "wrong" else None)
    d.lib.finish()
    if mode == "compile":
        phase2 = d.root / fx.module_path(p.proof_module)
        put(phase2, phase2.read_bytes() + b"\ntheorem impossibleFixture : 1 = 2 := rfl\n")
    tip = d.push()
    if mode == "infra":
        env, log, _ = watch_tool(c, "bwrap", [KERNEL_ARG], nth=2, rc=1)
        env2, _, _ = watch_tool(c, "bwrap", [KERNEL_ARG], nth=2, rc=1, label="oracle-shim")
        r = c.call("admit", "1", env=env, now=NOW + 61, timeout=300).expect(2)
        reference = compare_table(c, d, r, expected_cli=2, env=env2)
        assert "not admitted:" in r.out.splitlines()[-1]
        reference.has("ADMITTED trial.step@1.0.0").has(f"REFUSED {other_id}@1.0.0:").has("infra ")
        assert "npm:later-preview@1" not in reference.out
        assert len([row for row in log_rows(log) if row["matches"]]) == 2
        stop_record(c, kind="infrastructure", tip=tip)
        return
    result = c.call("admit", "1", now=NOW + 61, timeout=300).expect(1)
    reference = compare_table(c, d, result, expected_cli=1)
    first = next(line for line in reference.out.splitlines() if line.startswith("REFUSED "))
    if mode == "mixed":
        assert first.startswith(f"REFUSED {other_id}@1.0.0:"), reference.out
        reference.has(f"ADMITTED {KEY_SUBJECT}\n").has("REFUSED npm:late-bad@1@1.0.0:")
    else:
        assert first.startswith(f"REFUSED {KEY_SUBJECT}:"), reference.out
    if phase2 is not None:
        assert "proof build failed" in first and phase2.name in first, first
    equal(result.out.splitlines()[-1], f"ATTEMPT 1 {FIXTURE_KEY} refused: {first}")
    equal(c.read()["attempts"][0]["end"]["reason"], first)
    ended_record(c, "refused", tip, reference)


def mismatch(c: Context) -> None:
    d = setup(c)
    wrong = "sha512:" + "a" * 128
    profile(d.lib, artifact=wrong)
    profile(d.lib, version="1.1.0")
    d.lib.finish()
    tip = d.push()
    r = c.call("admit", "1", now=NOW + 61, timeout=300).expect(1)
    reference = compare_table(c, d, r, expected_cli=0)
    reference.has(f"ADMITTED {KEY_SUBJECT}\n").has(f"ADMITTED {FIXTURE_KEY}@1.1.0\n")
    reason = f"the profile measures {wrong}, the staged package is {ARTIFACT}"
    equal(r.out.splitlines()[-1], f"ATTEMPT 1 {FIXTURE_KEY} not admitted: {reason}")
    stop_record(c, kind="growth", tip=tip, detail=reason)


def delta_matrix(c: Context) -> None:
    d = setup(c)
    keep = "Fvdep/Version.lean"
    tests = [("delete", keep), ("link", "Fvdep/AuxLink.lean"), ("outside", "tests/new-check.py"),
             ("new-executable", "profiles/npm/fixture/bin.js"), ("mode", keep), ("gitlink", "Fvdep/Foreign")]
    for i, (mode, path) in enumerate(tests, 1):
        git(d.root, "reset", "--hard", d.base)
        entry = d.root / path
        if mode == "delete":
            entry.unlink()
        elif mode == "link":
            entry.symlink_to("Version.lean")
        elif mode == "mode":
            entry.chmod(0o755)
        elif mode == "gitlink":
            git(d.root, "update-index", "--add", "--cacheinfo", "160000", d.base, path)
        else:
            put(entry, b"// fixture\n")
            if mode == "new-executable":
                entry.chmod(0o755)
        if mode == "gitlink":
            git(d.root, "commit", "-q", "-m", "fixture gitlink delta")
        tip = d.push(commit=mode != "gitlink")
        detail = f"the draft changes {path} outside the growth file set"
        c.call("admit", "1", now=NOW + 61).expect(1, out=f"ATTEMPT 1 {FIXTURE_KEY} not admitted: {detail}\n")
        stop_record(c, kind="growth", tip=tip, detail=detail)
        equal(len(c.read()["attempts"][0]["stops"]), i, "one stop per call")
        assert not (c.state / "cache").exists(), "G3 refusal must precede admission"
    git(d.root, "reset", "--hard", d.base)
    put(d.root / "tests/z-last.py", b"# fixture\n")
    put(d.root / "tests/a-first.py", b"# fixture\n")
    d.push()
    c.call("admit", "1", now=NOW + 61).expect(1).has("the draft changes tests/a-first.py outside the growth file set")


def nonancestor(c: Context) -> None:
    setup(c)
    empty = c.work / "separate"
    empty.mkdir()
    fx.init_git(empty)
    fx.commit(empty)
    git(empty, "push", "-q", "--force", str(c.repo), "HEAD:refs/heads/attempt/1")
    before = c.authoritative()
    c.call("admit", "1", now=NOW + 1).expect(2, out="")
    equal(c.authoritative(), before, "non-descendant draft is not judged or recorded")
    assert not (c.state / "cache").exists()


def archive_changed(c: Context) -> None:
    d = setup(c)
    p = c.at() / "inputs" / "package.tgz"
    put(p, p.read_bytes() + b"a byte after start")
    before = c.authoritative()
    c.call("admit", "1", now=NOW + 1).expect(2).has("inputs/package.tgz changed since start", stderr=True)
    equal(c.authoritative(), before)
    equal(c.ref("attempt/1"), d.base)


def stop_cap(c: Context) -> None:
    d = setup(c)
    s = c.read()
    s["attempts"][0]["stops"] = [{"at": NOW, "detail": "earlier", "kind": "growth", "tip": d.base}] * 64
    put(c.doc, json_bytes(s))
    put(d.root / "tests/forbidden", b"outside growth delta")
    d.push()
    before = c.authoritative()
    c.call("admit", "1", now=NOW + 5).expect(2).has("io: attempt 1 holds 64 stops: finish it", stderr=True)
    equal(c.authoritative(), before)


def new_draft(c: Context) -> tuple[Draft, str]:
    d = setup(c)
    profile(d.lib)
    d.lib.finish()
    return d, d.push()


def admit_cutoff(c: Context) -> None:
    _, tip = new_draft(c)
    put(c.at() / "drop" / "help.md", b"not recorded after cutoff")
    before = c.authoritative()
    env, log, _ = watch_tool(c, "bwrap", [KERNEL_ARG])
    r = c.call("admit", "1", now=(NOW + 599, NOW + 600), env=env, timeout=300).expect(2)
    r.has("attempt 1 is not live: expired at", stderr=True)
    assert any(row["matches"] for row in log_rows(log)), "never reached admission before fencing"
    equal(c.authoritative(), before, "cutoff during admission discards the staged result")
    equal(c.ref("attempt/1"), tip)


def admit_race(c: Context, *, finish: bool) -> None:
    d, tip = new_draft(c)
    env, _, gate = watch_tool(c, "bwrap", [KERNEL_ARG], block=True)
    assert gate is not None
    after = c.authoritative()
    pushed = tip
    with c.process("admit", "1", now=NOW + 20, env=env) as first:
        try:
            gate.wait(first.process, 180)
            before = c.authoritative()
            c.call("admit", "1", now=NOW + 19, timeout=4).expect(2).has("busy", stderr=True)
            equal(c.authoritative(), before)
            if finish:
                c.call("finish", "1", "--abandon", "ended while checking", now=NOW + 20).expect(0)
                after = c.authoritative()
            else:
                put(d.root / "profiles/npm/fixture/note.txt", b"new tip after the judge took R0\n")
                pushed = d.push()
                assert pushed != tip
        finally:
            gate.release()
        r = first.result(300)
    if finish:
        r.expect(2).has("attempt 1 is not live: ended abandoned", stderr=True)
        equal(c.authoritative(), after)
    else:
        r.expect(0).has(f"ATTEMPT 1 {FIXTURE_KEY} admitted\n")
        equal(c.ref("attempt/1"), pushed, "session branch kept at the later push")
        equal(c.ref("admitted/1"), tip, "only R0 is admitted")
        equal(c.read()["attempts"][0]["end"]["tip"], tip, "record ties to R0")


def trust(c: Context) -> None:
    out = c.call("trust", binary="fvdep").expect(0).out
    for residue in ("growth-io", "http", "sha", "git"):
        assert any(line.startswith(residue + ": ") and line.strip() != residue + ":" for line in out.splitlines()), out


def register(cases: list[Case]) -> None:
    def case(id: str, tags: str, desc: str, f: Callable[[Context], None], *, judge: bool = True) -> None:
        add(cases, "admit." + id, tags, desc, f, admission=judge)

    case("published", "A5 A8 A10 Q5 R1 R2 R3 R4 R5 G4 C4 H2 T3.r2-bridge-matrix", "new published entry, exact bridge record, merge by recorded tip only", lambda c: successful(c, preview=False))
    case("preview", "A5 A10 Q5 R1 R2 R4 G4 C4 T3.r2-bridge-matrix", "proved preview stays drafted; warnings and preview merge label", lambda c: successful(c, preview=True))
    for mode in ("no-target", "unchanged", "empty-preview"):
        case(mode, "A5 A10 R2 T3.r2-bridge-matrix", "public admission completes, but draft has no qualifying new entry of key", lambda c, mode=mode: no_entry(c, mode))
    case("every-target-idle", "A5 A10 R2 U7.B6 T3.r2-bridge-matrix", "ordinary entry with no statement: refusal, not no-target or infra", all_idle)
    for mode in ("wrong", "compile", "mixed", "infra"):
        case(mode, "A5 A10 R2 R4 C2 U7.B8 T3.r2-bridge-matrix", "typed precedence and public CLI stdout retained through bridge", lambda c, mode=mode: refused(c, mode))
    case("artifact", "A5 A10 R2 T3.r2-bridge-matrix", "all new versions of key bind the staged digest, not latest alone", mismatch)
    case("delta", "A5 R2 G3 M1 M2 T3.g3-paths", "deletion, link, outside path, added executable, mode change and gitlink refuse before build", delta_matrix, judge=False)
    case("nonancestor", "A5 G1 G2", "draft head not descended from captured base refuses with no record", nonancestor, judge=False)
    case("archive-changed", "A5 I3", "rehash of staged package binds what is being judged", archive_changed, judge=False)
    case("stop-limit", "S7 A5 F3", "a 65th stop refuses without ending the attempt", stop_cap, judge=False)
    case("cutoff", "A4 A5 B6 T3.cutoff-during-admission", "real judge reached, cutoff at commit discards its result", admit_cutoff)
    case("finish-race", "S3 A4 A5 A6 F4 T3.duplicate-runs", "second admit busy; finish can end during first's judge; first fenced", lambda c: admit_race(c, finish=True))
    case("tip-race", "S3 A5 G4 T3.duplicate-runs", "judge R0 survives later push; admitted ref is not moving session branch", lambda c: admit_race(c, finish=False))
    case("trust", "N1", "fvdep trust reports new growth residues with reasons", trust, judge=False)