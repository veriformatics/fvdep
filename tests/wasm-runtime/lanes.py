"""The builds + runs of the lanes that run.py names, over one copy of c/wasm (run.py, mutants.py)."""

import json
import os
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
RUNTIME = ("head", "memory", "object", "array", "string", "digits", "number")
SEED = os.environ.get("FVDEP_TEST_SEED", "20270102")
RECIPE = ROOT / "tool/FvdepCore/Wasm/Build.lean"


def flags(name: str) -> list[str]:
    """The flags of one command of the product's recipe; the paths are the lanes' own, + the
    functions keep their names, which the lane `functions` reads."""
    body = RECIPE.read_text(encoding="utf-8").split(f"\ndef {name} ", 1)[1].split("\n\n", 1)[0]
    words = [w for w in re.findall(r'"([^"]*)"', body) if not w.startswith("/")]
    return [w for w in words if w not in ("-I", "-isystem", "-c", "-o", "--strip-all")]


COMPILE, LINK = flags("compile"), flags("link")
UNDEFINED = ["-fsanitize=undefined", "-fsanitize-trap=undefined", "-fno-sanitize=alignment"]
HANG = [1800]  # seconds after which a step has no end


class Red(Exception):
    """A step that failed, with its output."""


def step(command: list, **variables: str) -> str:
    """The output of a command; its failure = Red."""
    try:
        done = subprocess.run(
            [str(part) for part in command],
            cwd=ROOT,
            env={**os.environ, **variables},
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            errors="replace",
            timeout=HANG[0],
            check=False,
        )
    except subprocess.TimeoutExpired:
        raise Red(f"no end after {HANG[0]} s: {command[0]}") from None
    if done.returncode:
        raise Red(done.stdout[-6000:] or f"exit {done.returncode}: {command[0]}")
    return done.stdout


class Lanes:
    """The builds + runs over one copy of the runtime's sources."""

    def __init__(
        self, source: pathlib.Path, out: pathlib.Path, cases: int, base: pathlib.Path | None = None
    ):
        self.source, self.out, self.cases = source, out, cases
        self.base = base or out  # where the reference stands: it does not depend on the sources
        self.toolchain = pathlib.Path(step(["lean", "--print-prefix"]).strip())
        if not os.environ.get("FVDEP_NODE"):
            step(["bash", "tools/fetch-tools.sh", "node"])
        self.node = os.environ.get("FVDEP_NODE") or ROOT / ".tools/node/bin/node"
        out.mkdir(parents=True, exist_ok=True)

    def text(self, name: str, parts: list[str], head: str = "") -> pathlib.Path:
        """One C text that joins files of the runtime ("memory") + of this directory ("./driver")."""
        lines = [head] if head else []
        for part in parts:
            own = part.startswith("./")
            where = HERE / f"{part[2:]}.c" if own else self.source / f"{part}.c"
            lines.append(f'#include "{where}"\n')
        path = self.out / f"{name}.c"
        path.write_text("".join(lines), encoding="utf-8")
        return path

    def module(self, name: str, parts: list[str], *flags: str, head: str = "") -> pathlib.Path:
        """A WebAssembly module by the recipe of the product."""
        include = ["-I", self.toolchain / "include", "-isystem", self.toolchain / "include/clang"]
        made = self.out / f"{name}.o", self.out / f"{name}.wasm"
        found = ["-I", self.source, "-I", self.out]
        command = [self.toolchain / "bin/clang", *COMPILE, *include, *found, *flags]
        step([*command, "-c", self.text(name, parts, head), "-o", made[0]])
        step([self.toolchain / "bin/ld.lld", *LINK, made[0], "-o", made[1]])
        return made[1]

    def native(self) -> pathlib.Path:
        """The lane of this machine, with the runtime of `source`."""
        include = ["-I", self.toolchain / "include", "-I", self.source]
        flags = ["-std=gnu11", "-O1", "-g", "-Wall", "-Wextra", "-fno-strict-aliasing"]
        sanitize = ["-fsanitize=address,undefined", "-fno-sanitize-recover=all"]
        step(["gcc", *flags, *sanitize, *include, HERE / "lane.c", "-o", self.out / "lane"])
        return self.out / "lane"

    def reference(self) -> None:
        """Lean's own runtime behind the driver + the numbers of its transcripts."""
        library, reference = self.toolchain / "lib/lean", self.base / "reference.so"
        flags = ["-std=gnu11", "-O1", "-g", "-Wall", "-Wextra", "-fPIC", "-shared"]
        link = ["-L", library, "-lleanshared", f"-Wl,-rpath,{library}"]
        include = ["-I", self.toolchain / "include"]
        step(["gcc", *flags, *include, HERE / "reference.c", "-o", reference, *link])
        step([self.native(), reference, "hashes", SEED, self.cases, self.base / "numbers"])

    def lane(self) -> str:
        lane, reference = self.native(), self.base / "reference.so"
        inputs = sorted((ROOT / "tests/fuzz/wasm-runtime").glob("*"))
        quiet = {"ASAN_OPTIONS": "disable_coredump=0", "UBSAN_OPTIONS": "print_stacktrace=1"}
        found = step([lane, reference, "cases", SEED, self.cases // 5], **quiet)
        found += step([lane, reference, "files", *inputs], **quiet) if inputs else ""
        return found

    def inside(self, name: str, module: pathlib.Path) -> str:
        """Every case in a module, against the numbers that the lane of this machine wrote."""
        numbers, ran = self.base / "numbers", self.out / f"{name}.reached"
        command = [self.node, HERE / "lanes.mjs", SEED, self.cases, numbers, module]
        return step(command, FVDEP_WASM_REACHED=str(ran))

    def plain(self) -> str:
        parts = [*RUNTIME, "./driver", "./cases", "./inside"]
        return self.inside("plain", self.module("plain", parts))

    def checked(self) -> str:
        parts = ["head", "./check", *RUNTIME[2:], "./driver", "./cases", "./inside"]
        head = "#define LANE_CHECKED\n"
        return self.inside("checked", self.module("checked", parts, *UNDEFINED, head=head))

    def face(self) -> str:
        parts = [*RUNTIME, "./face", "entry", "./face-programs"]
        return step([self.node, HERE / "face.mjs", SEED, self.module("face", parts)])

    def functions(self, write: bool) -> str:
        names = json.loads(step([sys.executable, "-I", ROOT / "tools/wasm_names.py", self.source]))
        entries = (self.source / "digits.c").read_text(encoding="utf-8").split("Entries: ")[1]
        entries = {f"fv_num_{name}" for name in entries.split(". */")[0].replace(";", " ").split()}
        if entries != set(names["numbers"]):
            raise Red(f"digits.c names other entries: {sorted(entries ^ set(names['numbers']))}")
        rows = sorted({*names["runtime"], *names["callable"]})
        table = "".join(f"COVER_ROW({name})\n" for name in rows)
        (self.out / "cover-rows.h").write_text(table, encoding="utf-8")
        parts = [*RUNTIME, "./face", "entry", "./face-programs", "./driver", "./cases", "./inside"]
        flags = ["-finstrument-functions", "-Wno-unused-function"]
        module = self.module("cover", [*parts, "./cover"], *flags)
        found = self.inside("cover", module)
        ran = self.out / "face.reached"
        found += step([self.node, HERE / "face.mjs", SEED, module], FVDEP_WASM_REACHED=str(ran))
        reached = {*ran.read_text().split("\n"), *(self.out / "cover.reached").read_text().split("\n")}
        idle = [name for name in names["runtime"] if name not in reached]
        if idle:
            raise Red(f"no lane runs {', '.join(idle)}")
        own = {name for name in names["runtime"] if name.startswith("fv")}
        lines = [f"{name}\t\n" for name in rows if name in reached and name not in own]
        lines += [f"{name}\t{name}\n" for name in rows if name not in reached]
        lines += [f"{name}\t{behind}\n" for name, behind in names["missing"]]
        table = "".join(sorted(lines))
        path = self.source / "functions.tsv"
        if write:
            path.write_text(table, encoding="utf-8")
        elif not path.is_file() or path.read_text(encoding="utf-8") != table:
            raise Red(f"{path.name} is not what the lanes ran: run.py --write, then read its diff")
        return found
