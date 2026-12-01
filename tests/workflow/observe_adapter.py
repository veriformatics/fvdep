"""Observe the published C10 staging boundary; exec bwrap with unchanged argv."""

import os
from pathlib import Path
import sys


def main(real: str, directory: str, *args: str) -> None:
    base = Path(directory)
    if "--" in args:
        end = args.index("--")
        body = args[end + 1:]
        if "workflow-python" in body:
            dest = Path(body[body.index("--stdin") + 1])
            assert "--stdout-file" in body
            # C10: the sandbox name is covered by a read-only bind, directly or by a parent.
            mounts = [(Path(args[i + 2]), Path(args[i + 1])) for i, flag in enumerate(args[:end])
                      if flag == "--ro-bind" and dest.is_relative_to(args[i + 2])]
            mount, host = max(mounts, key=lambda pair: len(pair[0].parts))
            source = (host / dest.relative_to(mount)).resolve(strict=True)
            assert source.is_relative_to(base), "only observe staging paths owned by the case"
            (base / "requests.ndjson").write_bytes(source.read_bytes())
            if body[-3:] == ("adapter.py", "changed", "inputs/probe"):
                leaf = base / "project/inputs/probe"
                assert leaf.is_file() and leaf.resolve(strict=True) == leaf
                leaf.write_bytes(b"changed by the test during the adapter step")
    os.execv(real, [real, *args])


if __name__ == "__main__":
    main(*sys.argv[1:])
