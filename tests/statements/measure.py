"""The published run and cache invalidation, not an attempt to time a program again."""

import re
from statistics import median
from urllib.parse import urlsplit

from tests.statements.series import digest, steps
from tests.statements.support import NEW, RECORDS, STEPS, Context, case, document, must, run

PANELS = {
    "base64.encode": "32 3000 300001 12000000",
    "base64.decode": "valid-44 valid-4000 valid-400004 valid-16000000 last-44 last-4000 last-400004 last-16000000 first-4000",
    "semver.parse": "releases identifiers long refused",
    "semver.compare": "releases identifiers long",
    "regexp.escape": "prose-32 prose-3000 prose-300000 letters-3000 signs-3000",
}


def measurement() -> dict:
    return document(RECORDS / "measured.json")


@case("measure.run")
def run_identity(ctx: Context) -> None:
    m = measurement()
    assert m["protocol"] == "steps-bench/1" and digest(m["harness"]) and m["toolchain"], "measurement identity"
    job, machine = m["run"], m["machine"]
    assert all(job[k] for k in ("id", "url", "start", "end")), job
    url = urlsplit(job["url"])
    assert url.scheme == "https" and url.hostname == "github.com" and str(job["id"]) in url.path, job
    assert machine["processors"] == 4 and all(machine[k] for k in ("processor", "memory", "system")), machine
    assert m["controls"], "no machine controls"
    for path in ("Bench.lean", "Bench/Arms.lean", "measure.py"):
        must(STEPS / path)
    assert run(must(STEPS / ".lake/build/bin/bench"), "list", cwd=STEPS).strip(), "empty program table"


def wall(sample: list) -> list[int]:
    # M3, R1: one process = a sweep count and one or three batches, wall before processor.
    n, *raw = sample
    assert isinstance(n, int) and n > 0 and not n & (n - 1), sample
    if len(raw) == 2 and all(isinstance(v, list) for v in raw):
        elapsed, cpu = raw
    else:
        elapsed, cpu = raw[:len(raw) // 2], raw[len(raw) // 2:]
    assert len(cpu) == len(elapsed) and len(elapsed) in {1, 3}, sample
    assert all(t > 0 for t in elapsed) and all(t >= 0 for t in cpu), sample
    return elapsed


@case("measure.cells")
def cells(ctx: Context) -> None:
    m = measurement()
    groups = steps()
    programs = m["programs"]
    slots = 0
    for op, cases in PANELS.items():
        items = groups[f"{op}@{NEW}"]
        for item in items:
            program = programs[item.key]
            assert digest(program["source"]) and program["constant"], item.key
        slots += (len(items) + 1) * len(cases.split())  # one null per panel
    assert not any("_url@" in k for k in programs), "URL-safe functions have no separate measurements"
    times, out = m["times"], m["left_out"]
    assert out and times.keys().isdisjoint(out) and all(reason.strip() for reason in out.values()), "omissions"
    assert len(times) + len(out) >= slots, f"fewer than {slots} cells"
    keys = "\n".join([*times, *out])
    for panels in PANELS.values():
        for label in panels.split():
            assert re.search(rf"(?<![a-z0-9-]){label}(?![a-z0-9-])", keys), f"missing panel {label}"
    for cell, samples in times.items():
        assert len(samples) == 8, f"{cell}: {len(samples)} processes"
        assert all(median(wall(sample)) / sample[0] > 0 for sample in samples), cell
    assert m["memory"], "no first-call memory measurements"
