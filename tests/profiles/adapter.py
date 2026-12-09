#!/usr/bin/env python3
"""Local protocol-v1 fixture adapter, not a package or a Lean oracle."""
from __future__ import annotations

import json
from pathlib import Path
import sys
from typing import Any

LIMIT = (1 << 53) - 1


def nat_value(value: int) -> int | str:
    return value if value <= LIMIT else str(value)


def reply(op: str, args: list[Any]) -> dict[str, Any]:
    if op == "step":
        n = int(args[0])
        return {"ok": nat_value({1: 11, 2: 22}.get(n, n))}
    if op == "combine":
        return {"ok": nat_value(int(args[0]) + 2 * int(args[1]))}
    if op == "read":
        return {"ok": "2a"} if args[0] == [65] else {"err": "package rejected this input"}
    if op in ("other", "one", "max", "zero", "tooMany"):
        return {"ok": args[0]}
    raise ValueError(op)


def expected_inputs(op: str) -> list[list[Any]]:
    if op == "step":
        return [[0], [2], [1], [9], [1], [2]]  # samples, then witnesses (in record order)
    if op == "combine":
        return [[1, 2], [4, 0], [0, 3]]
    if op == "read":
        return [[[65]], [[]], [[55296]], [[65533]], [[55357, 56832]]]
    if op == "other":
        return [[0], [2], [1], [9]]
    if op == "one":
        return [[5]]
    if op == "max":
        return [[0]] * 4096
    raise ValueError(op)


def send(value: dict[str, Any]) -> None:
    print(json.dumps(value, separators=(",", ":")), flush=True)


def main() -> int:
    mode, *tail = sys.argv[1:]
    if mode == "argv":
        assert tail == ["--project", "literal", "--check"]
        assert Path("cwd-marker").read_text() == "fixture\n"
    else:
        assert not tail
    if mode == "runtime":
        print("fixture runtime mismatch", file=sys.stderr)
        return 7
    requests = [json.loads(line) for line in sys.stdin]
    assert requests, "one nonempty batch per operation"
    op = requests[0]["op"]
    assert all(set(req) == {"op", "args"} and req["op"] == op for req in requests), requests[:3]
    assert [req["args"] for req in requests] == expected_inputs(op), "sample/witness order or census differs"
    if mode == "empty":
        return 0
    if mode == "next-fault" and op == "combine":
        print("fixture second operation stopped", file=sys.stderr)
        return 9
    for i, req in enumerate(requests):
        if i == 0 and mode == "invalid":
            send({"invalid": "fixture rejects the request"})
            continue
        if (i == 0 and mode == "malformed") or (i == 1 and mode == "later-fault" and op == "step"):
            print("not JSON", flush=True)
            continue
        if mode == "unsupported-all" or (mode == "unsupported-one" and op == "step" and i == 0):
            send({"unsupported": True})
            continue
        value = reply(op, req["args"])
        if op == "step" and mode in ("diff", "multi", "later-fault", "next-fault"):
            if i < 2:
                value = {"ok": 99}
        if op == "combine" and mode == "multi" and i == 0:
            value = {"ok": 98}
        if op == "read" and mode == "next-fault" and i == 0:
            value = {"ok": "ff"}  # would expose an operation run after the fault
        if op == "step" and mode == "foreign" and i == 0:
            value = {"ok": "not a nat"}
        send(value)
    if mode == "extra":
        send({"ok": 0})
    return 0


if __name__ == "__main__":
    sys.exit(main())
