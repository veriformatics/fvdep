"""Protocol-v1 adapter (docs/interface.md §8) for pypi:pyjwt@2.15.1 (contract
docs/contracts/U10-profiles.md H1): the pinned wheel's `jwt.utils` (tools/trees.lock tree `pyjwt`) on the
pinned CPython (tree `cpython`). Refuses another runtime before any reply.
Usage: python3 -I adapter.py --runtime cpython <version>
"""

import base64
import binascii
import json
import os
import re
import sys

HEX = re.compile(r"(?:[0-9a-f]{2})*")
TOOLS = os.path.realpath(os.path.join(os.getcwd(), ".tools"))


def answer(utils: object, line: bytes) -> dict[str, object]:
    try:
        req = json.loads(line)
    except ValueError:
        return {"invalid": "not JSON"}
    if not isinstance(req, dict) or set(req) != {"op", "args"} or not isinstance(req["op"], str) \
            or not isinstance(req["args"], list):
        return {"invalid": "not a request"}
    op, args = req["op"], req["args"]
    if op not in ("base64url_encode", "base64url_decode"):
        return {"invalid": f"unknown op {op}"}
    if len(args) != 1 or not isinstance(args[0], str) or not HEX.fullmatch(args[0]):
        return {"invalid": "one bytes argument expected"}
    try:
        return {"ok": getattr(utils, op)(bytes.fromhex(args[0])).hex()}
    except binascii.Error as e:
        return {"err": str(e)}


def main() -> int:
    argv = sys.argv[1:]
    if len(argv) != 3 or argv[0] != "--runtime" or argv[1] != "cpython":
        print("usage: adapter.py --runtime cpython <version>", file=sys.stderr)
        return 2
    have = "%d.%d.%d" % sys.version_info[:3]
    if sys.implementation.name != "cpython" or sys.version_info.releaselevel != "final" \
            or have != argv[2]:
        print(f"runtime: cpython {have} is not the profile's cpython {argv[2]}", file=sys.stderr)
        return 3
    sys.path.insert(0, os.path.join(TOOLS, "pyjwt"))
    sys.dont_write_bytecode = True
    from jwt import utils
    # The pinned trees run this module, its base64 + the package: no other interpreter or module stands in.
    for tree, path in (("cpython", sys.executable), ("cpython", base64.__file__), ("pyjwt", utils.__file__)):
        if not os.path.realpath(path).startswith(os.path.join(TOOLS, tree) + os.sep):
            print(f"runtime: {path} is outside the pinned tree {tree}", file=sys.stderr)
            return 3
    lines = sys.stdin.buffer.read().split(b"\n")
    if lines[-1] == b"":
        lines.pop()
    replies = [json.dumps(answer(utils, line), separators=(",", ":")) for line in lines]
    if replies:
        sys.stdout.buffer.write(("\n".join(replies) + "\n").encode())
    return 0


if __name__ == "__main__":
    sys.exit(main())
