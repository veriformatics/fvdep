"""The functions of fvdep's WebAssembly runtime (c/wasm) + of the toolchain's lean.h, read from
clang's own syntax tree at the target of the product (contract docs/contracts/U21-wasm.md S5, W7).

  wasm_names.py [<c/wasm>]      one JSON object:
    runtime    every function that c/wasm defines, the static ones too
    callable   the runtime's functions with external linkage + the inline functions of lean.h whose
               calls all lead to such functions
    missing    every other function of lean.h: [name, the first function behind it that nobody defines]
    numbers    the functions of digits.c that the rest of the runtime names, on both word sizes"""

import json
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
PARTS = ("head", "memory", "object", "array", "string", "digits", "number", "entry")
TARGETS = ("wasm32-unknown-unknown", "wasm64-unknown-unknown")


def prefix() -> pathlib.Path:
    found = subprocess.run(
        ["lean", "--print-prefix"], cwd=ROOT, capture_output=True, text=True, check=True
    )
    return pathlib.Path(found.stdout.strip())


def tree(toolchain: pathlib.Path, text: str, target: str = TARGETS[0]) -> list[dict]:
    """The top-level declarations of a C text."""
    command = [
        str(toolchain / "bin/clang"),
        *(f"--target={target}", "-std=gnu11", "-DNDEBUG", "-nostdlibinc"),
        *("-I", str(toolchain / "include"), "-isystem", str(toolchain / "include/clang")),
        *("-w", "-fsyntax-only", "-Xclang", "-ast-dump=json", "-x", "c", "-"),
    ]
    found = subprocess.run(command, input=text, cwd=ROOT, capture_output=True, text=True, check=False)
    if found.returncode:
        sys.exit(f"wasm_names: clang: {found.stderr[:2000]}")
    return json.loads(found.stdout)["inner"]


def calls(node: dict, into: set[str]) -> set[str]:
    """The functions that a piece of the tree names."""
    waiting = [node]
    while waiting:
        node = waiting.pop()
        if node.get("kind") == "DeclRefExpr":
            what = node.get("referencedDecl", {})
            if what.get("kind") == "FunctionDecl":
                into.add(what["name"])
        waiting.extend(node.get("inner", ()))
    return into


def functions(nodes: list[dict]) -> tuple[dict[str, set[str]], set[str], set[str]]:
    """Defined functions with what they call, the static ones among them, all declared ones."""
    defined: dict[str, set[str]] = {}
    static: set[str] = set()
    declared: set[str] = set()
    for node in nodes:
        if node.get("kind") != "FunctionDecl" or node.get("isImplicit"):
            continue
        name = node["name"]
        declared.add(name)
        if node.get("storageClass") == "static":
            static.add(name)
        bodies = [part for part in node.get("inner", ()) if part.get("kind") == "CompoundStmt"]
        if bodies:
            defined[name] = calls(bodies[0], set())
    return defined, static, declared


def names(toolchain: pathlib.Path, source: pathlib.Path) -> dict:
    head = (
        "#include <lean/config.h>\n#undef LEAN_MIMALLOC\n#undef __SIZEOF_INT128__\n"
        "#include <lean/lean.h>\n"
    )
    start = "static void fv_start_constants(void) {}\n"
    texts = [f'#include "{source / part}.c"\n' for part in PARTS]
    inline, _, declared = functions(tree(toolchain, head))
    text = "".join([*texts[:-1], start, texts[-1]])
    whole, static, _ = functions(tree(toolchain, text))
    numbers = [
        {
            called
            for name, called_there in functions(tree(toolchain, text, target))[0].items()
            if not name.startswith("fv_num_")
            for called in called_there
            if called.startswith("fv_num_")
        }
        for target in TARGETS
    ]
    if numbers[0] != numbers[1]:
        sys.exit(f"wasm_names: the word sizes differ: {sorted(numbers[0] ^ numbers[1])}")
    runtime = {name: whole[name] for name in whole if name not in inline}
    runtime.pop("fv_start_constants")
    outside = {name for name in runtime if name not in static}

    behind: dict[str, str | None] = {}

    def lacks(name: str, above: tuple[str, ...]) -> str | None:
        """The first function (by name) that nobody defines + that this one leads to."""
        if name in outside or name.startswith("__builtin_") or name in above:
            return None
        if name not in inline:
            return name
        if name not in behind:
            found = [lacks(called, (*above, name)) for called in sorted(inline[name])]
            behind[name] = min((one for one in found if one), default=None)
        return behind[name]

    offered = sorted(outside | set(inline) | declared)
    missing = [[name, lack] for name in offered if (lack := lacks(name, ()))]
    lost = {name for name, _ in missing}
    return {
        "runtime": sorted(runtime),
        "callable": [name for name in offered if name not in lost],
        "missing": missing,
        "numbers": sorted(numbers[0]),
    }


if __name__ == "__main__":
    print(json.dumps(names(prefix(), pathlib.Path(*sys.argv[1:2] or [ROOT / "c/wasm"])), indent=1))
