"""Adapter protocol v1 (docs/interface.md §8) over one fvdep base64 C library (argv[1]).

The library's module picks the one operation it serves; any other op = an unknown op (invalid), so a
differential run compares every request it sends. Run: python3 -I adapter.py <library>
"""

from __future__ import annotations

import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fvdep_base64 import Module  # noqa: E402

# library stem -> (protocol op, decoder?)
OPS = {"base64_encode": ("encode", False), "base64_decode": ("decode", True),
       "base64_encode_url": ("encodeUrl", False), "base64_decode_url": ("decodeUrl", True)}
HEX = re.compile(r"(?:[0-9a-f]{2})*")


def reply(mod: Module, op: str, decoder: bool, line: bytes) -> dict[str, object]:
    try:
        req = json.loads(line)
    except ValueError:
        return {"invalid": "not JSON"}
    if (not isinstance(req, dict) or set(req) != {"op", "args"} or not isinstance(req["op"], str)
            or not isinstance(req["args"], list)):
        return {"invalid": "not a request"}
    if req["op"] != op:
        return {"invalid": f"unknown op {req['op']}"}
    args = req["args"]
    if len(args) != 1 or not isinstance(args[0], str):
        return {"invalid": "arity or type"}
    if not decoder:
        # bytes = lowercase hex, even length; the result = the C bytes read as UTF-8 text
        if HEX.fullmatch(args[0]) is None:
            return {"invalid": "bytes are not lowercase hex"}
        out = mod.call(bytes.fromhex(args[0]))
        if out is None:
            raise SystemExit(f"adapter: {mod.stem} rejected bytes")
        return {"ok": out.decode("utf-8")}
    # text = Unicode scalar values (a lone surrogate = invalid) -> UTF-8 bytes -> the C call
    try:
        data = args[0].encode("utf-8")
    except UnicodeEncodeError:
        return {"invalid": "text holds a lone surrogate"}
    out = mod.call(data)
    return {"err": "rejected"} if out is None else {"ok": out.hex()}


def main() -> None:
    mod = Module(sys.argv[1])
    if mod.stem not in OPS:
        raise SystemExit(f"adapter: no base64 operation for {mod.stem}")
    op, decoder = OPS[mod.stem]
    for line in sys.stdin.buffer:
        sys.stdout.write(json.dumps(reply(mod, op, decoder, line.rstrip(b"\n"))) + "\n")
    sys.stdout.flush()


if __name__ == "__main__":
    main()
