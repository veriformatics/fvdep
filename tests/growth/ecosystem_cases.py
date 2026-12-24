"""Q1, I1–I5, A5 for crates.io + PyPI: a queued crate or Python package, its index answer, archive + source."""
from __future__ import annotations

from collections.abc import Callable
import hashlib
from typing import Any

from .fixture import SOURCE_BYTES, Http, index_repo
from .harness import MIB, NOW, Case, Context, add, attempt, equal, json_bytes, put, queue, rec, utc

INDEX = "https://index.crates.io/"
CRATES = "https://static.crates.io/crates/"
PYPI = "https://pypi.org/pypi/"
FILES = "https://files.pythonhosted.org/packages/"
ARCHIVE = b"synthetic package archive\n"
DIGEST = hashlib.sha256(ARCHIVE).hexdigest()
CRATE = "Fixture_Grow"
CRATE_INDEX = INDEX + "fi/xt/fixture_grow"
NO_SOURCE = "crates.io's index names no source archive"


def release(vers: str, *, yanked: bool = False, **fields: Any) -> dict[str, Any]:
    return {"name": CRATE, "vers": vers, "deps": [], "cksum": DIGEST, "features": {}, "yanked": yanked} | fields


def index(*rows: dict[str, Any]) -> bytes:
    return b"".join(map(json_bytes, rows))


def crate_url(vers: str) -> str:
    return f"{CRATES}{CRATE}/{CRATE}-{vers.replace('+', '%2B')}.crate"


def dist(filename: str, kind: str = "bdist_wheel", *, yanked: bool = False, **fields: Any) -> dict[str, Any]:
    return {"filename": filename, "packagetype": kind, "yanked": yanked, "url": FILES + "aa/bb/" + filename,
            "digests": {"md5": "0" * 32, "sha256": DIGEST}, "size": len(ARCHIVE)} | fields


WHEEL = dist("fixture_grow-1.2.3-py3-none-any.whl")
SDIST = dist("fixture_grow-1.2.3.tar.gz", "sdist")


def project(*files: dict[str, Any], name: str = "Fixture.Grow", version: str = "1.2.3") -> bytes:
    return json_bytes({"info": {"name": name, "version": version, "yanked": False}, "last_serial": 7,
                       "urls": list(files), "vulnerabilities": []})


def started(c: Context, h: Http, target: str, key: str, *, inputs: list[dict[str, Any]]) -> None:
    """`next` + `start` pick the key; the attempt's record + stored bytes = the registry's own."""
    _, base = index_repo(c)
    c.config(attempt_minutes=10)
    c.seed(queue=queue(target), qnext=2)
    c.call("next").expect(0, out=f"NEXT {key} (queue, 10 minutes until {utc(NOW + 600)})\n")
    c.call("start").expect(0).has(f"ATTEMPT 1 {key}\n")
    a = c.read()["attempts"][0]
    equal(a, attempt(key=key, base=base) | {"inputs": inputs}, "committed attempt")
    stored = {row["name"] for row in inputs if "absent" not in row}
    equal({p.name for p in (c.at() / "inputs").iterdir()}, stored, "stored inputs")
    for row in inputs:
        if "absent" not in row:
            data = (c.at() / "inputs" / row["name"]).read_bytes()
            equal(rec(row["name"], data), {k: row[k] for k in ("bytes", "name", "sha256")}, row["name"])


def stored(name: str, data: bytes, url: str) -> dict[str, Any]:
    return rec(name, data) | {"at": NOW, "url": url}


def crate(c: Context, target: str, version: str, body: bytes) -> Http:
    h = Http(c)
    h.answer(CRATE_INDEX, body)
    h.answer(crate_url(version), ARCHIVE)
    started(c, h, target, f"crates:{CRATE}@{version}",
            inputs=[stored("registry.json", body, CRATE_INDEX), stored("package.crate", ARCHIVE, crate_url(version)),
                    {"absent": NO_SOURCE, "at": NOW, "name": "source.tar.gz", "url": None}])
    h.expect(CRATE_INDEX, CRATE_INDEX, crate_url(version))
    h.argv(0, CRATE_INDEX, 16 * MIB, 60)
    h.argv(2, crate_url(version), 256 * MIB, 300)
    return h


def crate_latest(c: Context) -> None:
    # 1.2.10 = the greatest by number (a text order picks 1.2.9), below a yanked + a pre-release version.
    crate(c, "crates:" + CRATE, "1.2.10",
          index(release("1.2.9"), release("1.2.10"), release("2.0.0-rc.1"), release("3.0.0", yanked=True), release("0.9.0")))


def crate_pinned(c: Context) -> None:
    crate(c, f"crates:{CRATE}@1.2.3+build.5", "1.2.3+build.5", index(release("1.2.3+build.5"), release("2.0.0"))[:-1])


def crate_changed(c: Context) -> None:
    crate(c, "crates:" + CRATE, "1.2.3", index(release("1.2.3")))
    put(c.at() / "inputs" / "package.crate", ARCHIVE + b"a byte after start")
    before = c.authoritative()
    c.call("admit", "1", now=NOW + 1).expect(2).has("inputs/package.crate changed since start", stderr=True)
    equal(c.authoritative(), before, "a changed archive is not judged")


def python(c: Context, target: str, url: str, *files: dict[str, Any], source: bool = True) -> None:
    h = Http(c)
    body = project(*files)
    h.answer(url, body)
    h.answer(WHEEL["url"], ARCHIVE)
    h.answer(SDIST["url"], SOURCE_BYTES)
    last = (stored("source.tar.gz", SOURCE_BYTES, SDIST["url"]) if source
            else {"absent": "the registry lists no gzipped source distribution", "at": NOW,
                  "name": "source.tar.gz", "url": None})
    started(c, h, target, "pypi:fixture-grow@1.2.3",
            inputs=[stored("registry.json", body, url), stored("package.whl", ARCHIVE, WHEEL["url"]), last])
    h.expect(url, url, WHEEL["url"], *([SDIST["url"]] if source else []))


def python_latest(c: Context) -> None:
    # The first pure-Python wheel not yanked; a platform wheel + a yanked one before it are passed over.
    python(c, "pypi:fixture-grow", PYPI + "fixture-grow/json",
           dist("fixture_grow-1.2.3-cp314-cp314-manylinux_2_28_x86_64.whl"),
           dist("fixture_grow-1.2.3-1-py3-none-any.whl", yanked=True), SDIST, WHEEL)


def python_pinned(c: Context) -> None:
    python(c, "pypi:fixture-grow@1.2.3", PYPI + "fixture-grow/1.2.3/json", WHEEL,
           dist("fixture_grow-1.2.3.zip", "sdist"), source=False)


def digest(c: Context, target: str, url: str, body: bytes, archive: str) -> None:
    _, head = index_repo(c)
    h = Http(c)
    h.answer(url, body)
    h.answer(archive, ARCHIVE + b"changed")
    old = c.seed(queue=queue(target), qnext=2)
    c.call("start").expect(2).has("integrity mismatch", stderr=True)
    equal(c.doc.read_bytes(), old)
    equal(c.refs(), [f"refs/heads/main {head}"])
    h.expect(url, archive)
    assert not c.at().exists()


def skipped(c: Context, target: str, url: str, body: bytes, line: str) -> None:
    index_repo(c)
    h = Http(c)
    h.answer(url, body)
    old = c.seed(queue=queue(target), qnext=2)
    c.call("next").expect(0).has(f"skip {target}: {line}\n").has("no eligible candidate")
    h.expect(url)
    equal(c.doc.read_bytes(), old, "a deterministic skip has no record")


def index_paths(c: Context) -> None:
    index_repo(c)
    names = {"a": "1/a", "Ab": "2/ab", "aBc": "3/a/abc", "a-_9": "a-/_9/a-_9"}
    c.seed(queue=queue(*("crates:" + n for n in names)), qnext=5)
    h = Http(c)
    for path in names.values():
        h.answer(INDEX + path, status=404)
    r = c.call("next").expect(0)
    for name in names:
        r.has(f"skip crates:{name}: unavailable: no such version\n")
    h.expect(*(INDEX + path for path in names.values()))


def register(cases: list[Case]) -> None:
    def case(id: str, tags: str, desc: str, f: Callable[[Context], None]) -> None:
        add(cases, "ecosystem." + id, tags, desc, f)

    case("crate-latest", "Q1 I2 I3 I5 I7", "a crate's greatest release neither yanked nor a pre-release; its bytes + record", crate_latest)
    case("crate-pinned", "Q1 I2 I3", "a pinned crate version with build metadata; an index without its last LF", crate_pinned)
    case("crate-changed", "A5 I3", "admit re-hashes package.crate before judging", crate_changed)
    case("crate-paths", "I1 I2", "index paths of one-, two-, three- + four-letter names", index_paths)
    case("python-latest", "Q1 I2 I3 I5 I7", "the pure-Python wheel + the source distribution of PyPI's latest", python_latest)
    case("python-pinned", "Q1 I2 I3", "a pinned Python version; no gzipped source distribution = absent", python_pinned)
    case("crate-digest", "I3 A2", "a crate past its published SHA-256 writes nothing",
         lambda c: digest(c, "crates:" + CRATE, CRATE_INDEX, index(release("1.2.3")), crate_url("1.2.3")))
    case("python-digest", "I3 A2", "a wheel past its published SHA-256 writes nothing",
         lambda c: digest(c, "pypi:fixture-grow", PYPI + "fixture-grow/json", project(WHEEL), WHEEL["url"]))
    wide = f"crates:{CRATE}"
    for name, target, body, line in [
            ("absent", wide + "@9.9.9", index(release("1.2.3")), "unavailable: no such version"),
            ("yanked", wide + "@1.2.3", index(release("1.2.3", yanked=True)), "unsupported: the registry yanked version 1.2.3"),
            ("none", wide, index(release("1.0.0-a"), release("1.2.3", yanked=True)),
             "unsupported: the registry lists no release that is neither yanked nor a pre-release"),
            ("other-name", wide, index(release("1.2.3"), release("1.2.4", name="fixture_grow")),
             "unsupported: the registry document names another package"),
            ("checksum", wide, index(release("1.2.3", cksum=DIGEST.upper())),
             "unsupported: the registry document's checksum is not a SHA-256"),
            ("line", wide, index(release("1.2.3")) + b"{bad\n",
             "unsupported: the registry document is outside fvdep's JSON profile")]:
        case("crate-skip-" + name, "E2 I2 I5", "a crate skipped, never recorded",
             lambda c, target=target, body=body, line=line: skipped(c, target, CRATE_INDEX, body, line))
    for name, body, line in [
            ("platform", project(dist("fixture_grow-1.2.3-cp314-abi3-win_amd64.whl"), SDIST),
             "the registry lists no pure-Python wheel of the version"),
            ("other-name", project(WHEEL, name="fixture"), "the registry document names another package"),
            ("host", project(dist("fixture_grow-1.2.3-py3-none-any.whl", url="https://files.example.invalid/packages/x.whl")),
             f"the wheel is not under {FILES}"),
            ("digest", project(dist("fixture_grow-1.2.3-py3-none-any.whl", digests={"md5": "0" * 32})),
             "the wheel has no SHA-256")]:
        case("python-skip-" + name, "E2 I2 I5", "a Python package skipped, never recorded",
             lambda c, body=body, line=line: skipped(c, "pypi:fixture-grow", PYPI + "fixture-grow/json", body,
                                                     "unsupported: " + line))
