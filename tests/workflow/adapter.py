"""Independent RFC 4648 encoder + C10 step observations; run only as a fixture."""

import base64
import errno
import json
import os
from pathlib import Path
import signal
import socket
import sys
import tempfile
import time

MIB = 1 << 20


def denied(path: str) -> None:
    try:
        # O_CREAT would permit a same-named file on the sandbox's private /tmp.
        with open(path, "r+b") as out:
            out.write(b"unexpected adapter write\n")
    except OSError as exc:
        assert exc.errno in {errno.EACCES, errno.ENOENT, errno.EPERM, errno.EROFS}, exc
    else:
        raise AssertionError(f"adapter wrote {path}")


def containment(args: list[str]) -> None:
    cwd, path_dir, host_file, cache_file, endpoint = args
    assert os.getcwd() == cwd
    assert Path("canary").read_bytes() == b"untouched"
    assert all(os.statvfs(path).f_flag & os.ST_RDONLY for path in (cwd, path_dir, "/usr"))
    for path in ("canary", str(Path(path_dir) / "canary"), host_file, cache_file):
        denied(path)
    with tempfile.TemporaryDirectory(dir="/tmp") as directory:
        probe = Path(directory) / "probe"
        probe.write_bytes(b"private tmpfs")
        assert probe.read_bytes() == b"private tmpfs"
    # Abstract Unix addresses (unlike filesystem sockets) are network-namespace scoped.
    with socket.socket(socket.AF_UNIX, socket.SOCK_STREAM) as conn:
        conn.settimeout(2)
        try:
            conn.connect("\0" + endpoint)
        except OSError as exc:
            assert exc.errno == errno.ECONNREFUSED, exc
        else:
            raise AssertionError("adapter reached the supervisor's abstract Unix socket")


def emit(mode: str, args: list[str], batch: list[bytes]) -> None:
    requests = [json.loads(line) for line in batch]
    assert all(set(r) == {"op", "args"} and r["op"] == "encode" and len(r["args"]) == 1 for r in requests)
    values = [bytes.fromhex(r["args"][0]) for r in requests]
    assert [r["args"][0] for r in requests] == [x.hex() for x in values]
    assert len(values) == len(set(values)), "C9 requests must be distinct"
    assert {bytes([x]) for x in range(256)} <= set(values)
    assert {0, 1, 2, 3, 4, 255} <= {len(x) for x in values}
    if mode == "containment":
        containment(args)
    if mode == "nonzero":
        raise SystemExit(7)
    if mode == "signal":
        os.kill(os.getpid(), signal.SIGTERM)
    if mode == "deadline":
        time.sleep(80)  # Without the 60 s deadline the adapter would match.

    replies = [json.dumps({"ok": base64.b64encode(x).decode("ascii")}).encode("ascii") for x in values]
    # Each single byte is guaranteed by C9; no fixture depends on its batch position.
    hit = values.index(b"\xa7")
    if mode == "non-json":
        replies[hit] = b"not JSON"
    elif mode == "invalid":
        replies[hit] = b'{"invalid":"deliberate protocol refusal"}'
    elif mode == "fewer":
        replies = replies[:hit]
    elif mode == "more":
        replies.append(b'{"ok":""}')
    elif mode in {"unsupported-all", "unsupported-one"}:
        for i in range(len(replies)) if mode == "unsupported-all" else (hit,):
            replies[i] = b'{"unsupported":true}'
    elif mode == "err":
        replies[hit] = b'{"err":"this text is not a value"}'
    elif mode == "long-reply":
        replies[hit] = b'{"ok":"' + b"X" * 98_304 + b'"}'
    elif mode in {"line-limit", "line-over"}:
        replies[hit] = replies[hit].ljust(MIB + (mode == "line-over"), b" ")
    elif mode in {"batch-limit", "batch-over"}:
        remaining = 8 * MIB + (mode == "batch-over") - sum(len(r) + 1 for r in replies)
        for i, reply in enumerate(replies):
            n = min(remaining, MIB - len(reply))
            replies[i] += b" " * n
            remaining -= n
            if not remaining:
                break
        assert remaining == 0
    elif mode == "kept-mismatch":
        replies[0] = b'{"ok":"not base64!"}'
        replies[1] = b'{"invalid":"deliberate second reply refusal"}'
    elif mode == "stdin-probe":
        pass  # Read + validate the complete C9 batch above; respond independently.
    elif mode not in {"containment", "digest", "changed", "ineligible", "deadline"}:
        raise AssertionError(f"unexpected fixture mode {mode}")
    sys.stdout.buffer.writelines(reply + b"\n" for reply in replies)


if __name__ == "__main__":
    emit(sys.argv[1], sys.argv[2:], sys.stdin.buffer.readlines())
