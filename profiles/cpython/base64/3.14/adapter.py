"""Protocol-v1 adapter (docs/interface.md §8) for cpython:base64@3.14 (contract
docs/contracts/U10-profiles.md L2 + H1): the pinned CPython's own `base64` module (tools/trees.lock tree
`cpython`). Refuses another runtime before any reply.
Usage: python3 -I adapter.py --runtime cpython <version>
"""

import base64
import binascii
import json
import os
import re
import sys

HEX = re.compile(r"(?:[0-9a-f]{2})*")


def answer(line: bytes) -> dict[str, object]:
    try:
        req = json.loads(line)
    except ValueError:
        return {"invalid": "not JSON"}
    if not isinstance(req, dict) or set(req) != {"op", "args"} or not isinstance(req["op"], str) \
            or not isinstance(req["args"], list):
        return {"invalid": "not a request"}
    op, args = req["op"], req["args"]
    if op not in ("b64encode", "urlsafe_b64encode", "b64decode_validate"):
        return {"invalid": f"unknown op {op}"}
    if len(args) != 1 or not isinstance(args[0], str) or not HEX.fullmatch(args[0]):
        return {"invalid": "one bytes argument expected"}
    data = bytes.fromhex(args[0])
    if op == "b64encode":
        return {"ok": base64.b64encode(data).hex()}
    if op == "urlsafe_b64encode":
        return {"ok": base64.urlsafe_b64encode(data).hex()}
    try:
        return {"ok": base64.b64decode(data, validate=True).hex()}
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
    # The pinned tree (tools/trees.lock `cpython`, at .tools/cpython under the working directory) runs
    # this module + its base64: no other interpreter or module stands in.
    tree = os.path.realpath(os.path.join(os.getcwd(), ".tools", "cpython"))
    for path in (sys.executable, base64.__file__):
        if not os.path.realpath(path).startswith(tree + os.sep):
            print(f"runtime: {path} is outside the pinned tree {tree}", file=sys.stderr)
            return 3
    lines = sys.stdin.buffer.read().split(b"\n")
    if lines[-1] == b"":
        lines.pop()
    replies = [json.dumps(answer(line), separators=(",", ":")) for line in lines]
    if replies:
        sys.stdout.buffer.write(("\n".join(replies) + "\n").encode())
    return 0


if __name__ == "__main__":
    sys.exit(main())
