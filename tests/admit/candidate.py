"""U7 Part B G's B5 oracle: the candidate index `fvdep-dev admit <dir> --candidate` printed vs the
committed `index.json` — the toolchain, the notices, the removed records, each operation's
(id, version, digest) + each profile row's (area, id, version, module, digest) equal (statuses excluded:
phase 1 leaves every obligation + claim open; a schema-1 document lists no profile row).
Usage: python3 -I tests/admit/candidate.py <candidate.json> <index.json>; exit 0 = equal, 1 = a
difference (named), 2 = an unreadable document."""
import json
import sys


def key(doc: dict) -> dict:
    return {
        "toolchain": doc["toolchain"],
        "notices": doc["notices"],
        "removed": doc["removed"],
        "operations": [(o["id"], o["version"], o["digest"]) for o in doc["operations"]],
        "profiles": [(p["area"], p["id"], p["version"], p["module"], p["digest"])
                     for p in doc.get("profiles", [])],
    }


def main() -> int:
    try:
        a, b = (key(json.load(open(p, encoding="utf-8"))) for p in sys.argv[1:3])
    except (OSError, ValueError, KeyError, TypeError) as e:
        print(f"candidate: unreadable document: {e}")
        return 2
    bad = [k for k in a if a[k] != b[k]]
    for k in bad:
        print(f"candidate: {k} differs: {a[k]!r} vs index.json's {b[k]!r}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
