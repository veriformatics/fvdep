"""Positive controls for each F2 fault, without invoking fvdep."""

from collections.abc import Callable
import errno
import os
from pathlib import Path
import sys


def main(root: Path, cut: str) -> None:
    final = root / "fvdep.lock"
    temp = root / ".fvdep.lock.tmp-probe-0"

    def call(op: str, act: Callable[[], object]) -> None:
        try:
            act()
        except OSError as exc:
            assert op == cut and exc.errno == errno.EIO, (op, cut, exc)
            expected = b"new" if cut in {"rename-land", "dir-open", "dir-sync", "dir-close"} else b"old"
            assert final.read_bytes() == expected
            raise SystemExit(0) from None
        assert op != cut, f"fault did not fire at {op}"

    final.write_bytes(b"old")
    other = root / "unrelated"
    other.write_bytes(b"control")
    assert other.read_bytes() == b"control"  # Same filesystem, nonmatching basename passes.
    retained_dir = os.open(root, os.O_RDONLY | os.O_DIRECTORY)
    fd = -1

    def open_into(path: Path, flags: int) -> None:
        nonlocal fd
        fd = os.open(path, flags, 0o600)

    call("create", lambda: open_into(temp, os.O_WRONLY | os.O_CREAT | os.O_EXCL))
    call("write", lambda: os.write(fd, b"new"))
    call("sync", lambda: os.fsync(fd))
    call("close", lambda: os.close(fd))
    call("rename-land" if cut == "rename-land" else "rename", lambda: os.rename(temp, final))
    os.close(retained_dir)  # A directory held before rename is not F2's sync description.
    call("dir-open", lambda: open_into(root, os.O_RDONLY | os.O_DIRECTORY))
    call("dir-sync", lambda: os.fsync(fd))
    call("dir-close", lambda: os.close(fd))
    raise AssertionError(f"no fault was observed for {cut}")


if __name__ == "__main__":
    main(Path(sys.argv[1]), sys.argv[2])
