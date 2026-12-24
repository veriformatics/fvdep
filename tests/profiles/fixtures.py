"""Synthetic libraries from U10 A/R/P/I, with a separate JSON projection and H2/H3 digest oracle."""
from __future__ import annotations

from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from typing import Any

ALG = "Fvdep.Profile.V1_0_0"
TYPES = "Fvdep.Registry.ProfileTypes.V1"
REG = "Fvdep.Registry.Types.V1"
ARTIFACT = "sha256:" + hashlib.sha256(b"synthetic package").hexdigest()
TOOLCHAIN = (Path(__file__).resolve().parents[2] / "lean-toolchain").read_text().strip()
ID = "npm:@scope/fixture@2.3-beta#strict-mode"
VERSION = "1.0.0"
QNAME = chr(96) * 2


def canonical(value: Any) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).replace(
        "\x7f", "\\u007f").encode("utf-8")


def doc_bytes(value: Any) -> bytes:
    return canonical(value) + b"\n"


def quoted(value: str) -> str:
    return json.dumps(value, ensure_ascii=False)


def strings(xs: list[str]) -> str:
    return "[" + ", ".join(map(quoted, xs)) + "]"


def names(xs: list[str]) -> str:
    return "[" + ", ".join(xs) + "]"


def module_path(name: str) -> str:
    return name.replace(".", "/") + ".lean"


def write(root: Path, module: str, content: str) -> Path:
    path = root / module_path(module)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    return path


def imports(modules: list[str]) -> str:
    return "".join(f"import {module}\n" for module in dict.fromkeys(modules))


def namespace(module: str, body: str, modules: list[str]) -> str:
    return imports(modules) + f"\nnamespace {module}\n{body}\nend {module}\n"


def git(root: Path, *args: str) -> str:
    env = {key: value for key, value in os.environ.items() if not key.startswith("GIT_")}
    env.update(GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_SYSTEM="/dev/null")
    proc = subprocess.run(["git", "-c", "maintenance.auto=false", "-C", str(root), *args], env=env, capture_output=True,
                          timeout=60, check=False)
    assert proc.returncode == 0, f"fixture git {args}: {proc.stderr.decode(errors='replace')}"
    return proc.stdout.decode().strip()


def init_git(root: Path) -> None:
    git(root, "init", "-q", "-b", "main")
    git(root, "config", "user.name", "Profile fixture")
    git(root, "config", "user.email", "fixture@example.invalid")
    git(root, "config", "commit.gpgsign", "false")
    git(root, "config", "core.hooksPath", "/dev/null")


def commit(root: Path, value: dict[str, Any] | None = None, subject: str = "fixture") -> str:
    if value is not None:
        (root / "index.json").write_bytes(doc_bytes(value))
    git(root, "add", "-A")
    git(root, "commit", "-q", "--allow-empty", "-m", subject)
    return git(root, "rev-parse", "HEAD")


def field_bytes(data: bytes) -> bytes:
    return len(data).to_bytes(8, "big") + data


def entry_digest(root: Path, module: str) -> str:
    # This fixture writes plain import headers; follow only library edges, not the root registry.
    allowed = {"Fvdep", "FvdepPreview"} if module.startswith("FvdepPreview.") else {"Fvdep"}
    todo, files = [module], {}
    while todo:
        current = todo.pop()
        path = module_path(current)
        if current.split(".", 1)[0] not in allowed or path in files:
            continue
        data = (root / path).read_bytes()
        files[path] = data
        todo.extend(re.findall(r"(?m)^import ([A-Za-z0-9_.]+)\s*$", data.decode()))
    frame = field_bytes(b"fvdep/entry/1") + len(files).to_bytes(8, "big")
    for path, data in sorted(files.items(), key=lambda item: item[0].encode()):
        frame += field_bytes(path.encode()) + field_bytes(data)
    return hashlib.sha256(frame).hexdigest()


@dataclass(frozen=True)
class Contract:
    key: str
    ty: str
    body: str
    @property
    def id(self) -> str:
        return "trial." + self.key

    @property
    def spec_module(self) -> str:
        return f"Fvdep.Trial.{self.key.title()}.V1_0_0"

    @property
    def spec(self) -> str:
        return f"{self.spec_module}.{self.key}"

    @property
    def entry(self) -> str:
        return f"Fvdep.Registry.Trial.{self.key.title()}.V1_0_0"

    @property
    def proofs(self) -> str:
        return f"FvdepProofs.Registry.Trial.{self.key.title()}.V1_0_0"


CONTRACTS = {
    "step": Contract("step", "Nat → Nat", "fun x => x"),
    "mix": Contract("mix", "Nat → Nat → Nat", "fun a b => a + 2 * b"),
    "read": Contract("read", "List Char → Option (List UInt8)", "fun s => if s == ['A'] then some [42] else none"),
    "triple": Contract("triple", "Nat → Nat → Nat → Nat", "fun a b c => a + b + c"),
    "echo": Contract("echo", "List Char → List Char", "fun s => s"),
}


@dataclass
class Deviation:
    name: str
    guard: str
    behaviour: str
    witness: str
    says: str = "Named difference from the adapted contract."


def overlap() -> list[Deviation]:
    return [Deviation("first", "fun x => x == 1", "fun _ => 11", "1", "Unconvertible one."),
            Deviation("second", "fun x => x == 1 || x == 2", "fun _ => 22", "2", "Two, after the first guard.")]


def many(count: int) -> list[Deviation]:
    return [Deviation(f"d{i}", f"fun x => x == {i}", f"fun _ => {100+i}", str(i)) for i in range(count)]


@dataclass
class Operation:
    name: str = "step"
    kind: str = "step"
    deviations: list[Deviation] = field(default_factory=list)
    contract_override: str | None = None
    api: str = "call the fixture operation"
    model_says: str = "The synthetic model."
    domain_says: str = "All native inputs."
    adapter_says: str = "Identity conversions."
    model_body: str | None = None
    input_body: str | None = None
    samples_body: str | None = None
    domain_body: str = "fun _ => true"
    claim_form: str = "exact"
    witness_form: str = "exact"
    extra: str = ""
    refs: dict[str, str] = field(default_factory=dict)

    @property
    def contract(self) -> Contract:
        return CONTRACTS["step" if self.kind in ("overlap", "unsupported") else
                         "read" if self.kind == "native" else "echo" if self.kind in ("latin", "utf") else self.kind]

    def types(self) -> tuple[str, str, str, str, str, str, str, str]:
        # X, Y, A, B, model type, input, output, default samples (one value or a product).
        if self.kind == "mix":
            return ("Nat × Nat", "Nat", "Nat × Nat", "Nat", "Nat → Nat → Nat", "fun x => some x", "fun x => x",
                    "[(1, 2), (4, 0), (0, 3)]")
        if self.kind in ("read", "native"):
            return ("List UInt16", "Option (List UInt8)", "List Char", "Option (List UInt8)",
                    "List UInt16 → Option (List UInt8)", f"fun x => some ({ALG}.scalars x)", "fun x => x",
                    "[[65], [], [55296], [65533], [55357, 56832]]")
        if self.kind == "latin":
            return ("List UInt8", "List UInt8", "List Char", "List Char", "List UInt8 → List UInt8",
                    f"fun x => some ({ALG}.latin1 x)", f"{ALG}.ascii", "[[], [0, 127, 128, 255]]")
        if self.kind == "utf":
            return ("List UInt16", "List UInt16", "List Char", "List Char", "List UInt16 → List UInt16",
                    f"fun x => some ({ALG}.scalars x)", f"{ALG}.utf16", "[[], [55296], [65533]]")
        if self.kind == "unsupported":
            return ("Bool", "Nat", "Nat", "Nat", "Bool → Nat", "fun _ => some 0", "fun x => x", "[true]")
        return ("Nat", "Nat", "Nat", "Nat", "Nat → Nat", "fun x => some x", "fun x => x", "[0, 2, 1, 9]")

    def model(self) -> str:
        if self.model_body is not None:
            return self.model_body
        if self.kind == "mix":
            return "fun a b => a + 2 * b"
        if self.kind in ("read", "native"):
            return f"fun x => {self.contract.spec} ({ALG}.scalars x)"
        if self.kind == "latin":
            return f"fun x => {ALG}.ascii ({self.contract.spec} ({ALG}.latin1 x))"
        if self.kind == "utf":
            return f"fun x => {ALG}.utf16 ({self.contract.spec} ({ALG}.scalars x))"
        if self.kind == "unsupported":
            return "fun _ => 0"
        return "fun x => x"

    @staticmethod
    def dev_name(index: int, j: int, role: str) -> str:
        return f"o{index}D{j}{role}"

    def dev_term(self, index: int, j: int) -> str:
        x, y, *_ = self.types()
        guard = self.dev_name(index, j, "Guard")
        behaviour = self.dev_name(index, j, "Behaviour")
        return f"(@{ALG}.Deviation.mk ({x}) ({y}) {guard} {behaviour})"

    def exact_term(self, index: int, *, devs: list[str] | None = None, model: str | None = None) -> str:
        x, y, a, b, *_ = self.types()
        p = f"o{index}"
        model = model or (f"(@{ALG}.uncurry2 Nat Nat Nat {p}Model)" if self.kind == "mix" else p + "Model")
        spec = (f"(@{ALG}.uncurry2 Nat Nat Nat {self.contract.spec})" if self.kind == "mix" else self.contract.spec)
        if devs is None:
            devs = [self.dev_term(index, j) for j in range(len(self.deviations))]
        return (f"@{ALG}.Exact ({x}) ({y}) ({a}) ({b}) {model} {p}Domain\n"
                f"    {names(devs)} {p}Input {p}Output {spec}")

    def witness_term(self, index: int, j: int) -> str:
        x, y, a, b, *_ = self.types()
        p = f"o{index}"
        spec = (f"(@{ALG}.uncurry2 Nat Nat Nat {self.contract.spec})" if self.kind == "mix" else self.contract.spec)
        before = [self.dev_term(index, i) for i in range(j)]
        if self.witness_form == "omit-earlier" and j:
            before = []
        return (f"@{ALG}.Witness ({x}) ({y}) ({a}) ({b}) {p}Domain {names(before)}\n"
                f"    {self.dev_term(index, j)} {p}Input {p}Output {spec} {self.dev_name(index, j, 'Witness')}")

    def definitions(self, index: int) -> str:
        x, y, a, b, model_ty, input_body, output_body, samples = self.types()
        p = f"o{index}"
        body = [f"def {p}Model : {model_ty} := {self.model()}",
                f"def {p}Domain : ({x}) → Bool := {self.domain_body}",
                f"def {p}Input : ({x}) → Option ({a}) := {self.input_body or input_body}",
                f"def {p}Output : ({b}) → ({y}) := {output_body}",
                f"def {p}Samples : List ({x}) := {self.samples_body or samples}"]
        for j, dev in enumerate(self.deviations):
            d = f"{p}D{j}"
            body += [f"def {d}Guard : ({x}) → Bool := {dev.guard}",
                     f"def {d}Behaviour : ({x}) → ({y}) := {dev.behaviour}",
                     f"def {d}Witness : {x} := {dev.witness}"]
        term = self.exact_term(index)
        if self.claim_form == "holder":
            body.append(f"def {p}Holder : {ALG}.Deviation ({x}) ({y}) := {self.dev_term(index, 0)}")
            term = self.exact_term(index, devs=[p + "Holder", *[self.dev_term(index, j) for j in range(1, len(self.deviations))]])
        elif self.claim_form == "reversed":
            term = self.exact_term(index, devs=[self.dev_term(index, j) for j in reversed(range(len(self.deviations)))])
        elif self.claim_form == "wrong-uncurry":
            term = self.exact_term(index, model=f"(@{ALG}.uncurry2 Nat Nat Nat (fun a b => {p}Model b a))")
        elif self.claim_form == "let":
            term = f"let chosen := {p}Model\n  {self.exact_term(index, model='chosen')}"
        elif self.claim_form == "alias":
            body.append(f"def {p}Alias : Prop :=\n  {term}")
            term = p + "Alias"
        elif self.claim_form == "true":
            term = "True"
        body.append(f"def {p}Claim : Prop :=\n  {term}")
        body += [f"def {self.dev_name(index, j, 'Claim')} : Prop :=\n  {self.witness_term(index, j)}"
                 for j in range(len(self.deviations))]
        return "\n".join(body) + "\n" + self.extra

    def ref(self, module: str, index: int, role: str) -> str:
        # A reference override is a name in the same module (or an explicit qualified name).
        ref = self.refs.get(role, f"o{index}{role.title()}")
        return ref if "." in ref else module + "." + ref

    def literal(self, module: str, index: int) -> str:
        def ref(role: str) -> str:
            if self.refs.get(role) == "@anonymous":
                return "Lean.Name.anonymous"
            return QNAME + self.ref(module, index, role)
        devs = []
        for j, dev in enumerate(self.deviations):
            def dref(role: str, j: int = j) -> str:
                return QNAME + module + "." + self.dev_name(index, j, role)
            devs.append("{ name := " + quoted(dev.name) + ", says := " + quoted(dev.says)
                        + f", guard := {dref('Guard')}, behaviour := {dref('Behaviour')}, witness := {dref('Witness')}, claim := {dref('Claim')} }}")
        return ("{ name := " + quoted(self.name) + ", api := " + quoted(self.api)
                + ", contract := " + quoted(self.contract_override or self.contract.id + "@1.0.0")
                + f", model := {ref('model')}, modelSays := {quoted(self.model_says)}"
                + f", domain := {ref('domain')}, domainSays := {quoted(self.domain_says)}"
                + f", input := {ref('input')}, output := {ref('output')}, adapterSays := {quoted(self.adapter_says)}"
                + f", samples := {ref('samples')}, claim := {ref('claim')}, deviations := {names(devs)} }}")

    def claim_names(self, module: str, index: int) -> list[str]:
        return [self.ref(module, index, "claim"),
                *[module + "." + self.dev_name(index, j, "Claim") for j in range(len(self.deviations))]]

    def proof_terms(self, index: int) -> list[str]:
        if self.kind == "overlap":
            p = f"o{index}"
            proof = (f"by\n  intro x _\n  by_cases h1 : x = 1\n  · subst x\n    decide\n"
                     f"  · by_cases h2 : x = 2\n    · subst x\n      decide\n    · simp [{p}Model, {p}Input, {p}Output, {CONTRACTS['step'].spec},\n"
                     f"        {ALG}.expected, {ALG}.pick, {p}D0Guard, {p}D1Guard, h1, h2]")
        else:
            proof = "by\n  intro x _\n  rfl"
        witnesses = [f"by\n  unfold {self.dev_name(index, j, 'Claim')} {ALG}.Witness\n  decide"
                     for j in range(len(self.deviations))]
        return [proof, *witnesses]

    def projection(self, module: str, index: int, statuses: list[dict[str, Any]]) -> dict[str, Any]:
        return {"name": self.name, "api": self.api, "contract": self.contract_override or self.contract.id + "@1.0.0",
                "model": {"name": self.ref(module, index, "model"), "says": self.model_says},
                "domain": {"name": self.ref(module, index, "domain"), "says": self.domain_says},
                "adapters": {"input": self.ref(module, index, "input"), "output": self.ref(module, index, "output"),
                             "says": self.adapter_says},
                "exact": statuses[0], "deviations": [{"name": d.name, "says": d.says, "witness": s}
                                                    for d, s in zip(self.deviations, statuses[1:], strict=True)]}


def overlap_op(name: str = "step") -> Operation:
    return Operation(name=name, kind="overlap", deviations=overlap(),
                     model_body="fun x => if x == 1 then 11 else if x == 1 || x == 2 then 22 else x",
                     input_body="fun x => if x == 1 then none else some x",
                     adapter_says="Input one is unmapped; the first guard covers it.",
                     samples_body="[0, 2, 1, 9]")


def native_op(name: str = "read") -> Operation:
    return Operation(name=name, kind="read", adapter_says="Convert native UTF-16 code units to scalars.")


def status(claim: str, state: str = "open", axioms: list[str] | None = None) -> dict[str, Any]:
    return {"claim": claim, "status": state, "axioms": axioms or []}


@dataclass
class Profile:
    id: str = ID
    version: str = VERSION
    area: str = "published"
    pname: str = "Npm.Fixture"
    operations: list[Operation] = field(default_factory=lambda: [Operation()])
    uncovered: list[str] = field(default_factory=lambda: ["unmodelledCall"])
    artifact: str = ARTIFACT
    runtime: str = "python 3.14.0"
    options: list[str] = field(default_factory=lambda: ["mode=strict"])
    notes: list[str] = field(default_factory=lambda: ["Synthetic profile, not a real package."])
    proofs_mode: str = "all"
    proof_kinds: list[str] | None = None
    entry_override: str | None = None
    model_override: str | None = None
    model_imports: list[str] | None = None
    extra_imports: list[str] = field(default_factory=list)

    @property
    def prefix(self) -> str:
        return "Fvdep" if self.area == "published" else "FvdepPreview"

    @property
    def suffix(self) -> str:
        return "V" + self.version.replace(".", "_")

    @property
    def entry(self) -> str:
        return self.entry_override or f"{self.prefix}.Registry.Profiles.{self.pname}.{self.suffix}"

    @property
    def model_module(self) -> str:
        return self.model_override or f"{self.prefix}.Profiles.{self.pname}.{self.suffix}"

    @property
    def proof_module(self) -> str:
        middle = "" if self.area == "published" else ".Preview"
        return f"FvdepProofs{middle}.Registry.Profiles.{self.pname}.{self.suffix}"

    @property
    def subject(self) -> str:
        return f"{self.id}@{self.version}"

    def claims(self) -> list[str]:
        return [claim for i, op in enumerate(self.operations) for claim in op.claim_names(self.model_module, i)]

    def kinds(self) -> list[str]:
        if self.proof_kinds is not None:
            assert len(self.proof_kinds) == len(self.claims())
            return self.proof_kinds
        return ["good" if self.proofs_mode == "all" else "unmapped"] * len(self.claims())

    def model_source(self) -> str:
        deps = self.model_imports if self.model_imports is not None else [ALG, *[op.contract.spec_module for op in self.operations]]
        return namespace(self.model_module, "\n".join(op.definitions(i) for i, op in enumerate(self.operations)),
                         [*deps, *self.extra_imports])

    def entry_source(self) -> str:
        ops = names([op.literal(self.model_module, i) for i, op in enumerate(self.operations)])
        body = (f"def entry : {TYPES}.Profile := {{\n"
                f"  id := {quoted(self.id)}\n  version := {quoted(self.version)}\n"
                f"  artifact := {quoted(self.artifact)}\n  runtime := {quoted(self.runtime)}\n"
                f"  options := {strings(self.options)}\n  notes := {strings(self.notes)}\n"
                f"  operations := {ops}\n  uncovered := {strings(self.uncovered)}\n}}\n")
        return namespace(self.entry, body, [TYPES, self.model_module])

    def proof_source(self) -> str:
        proofs = [term for i, op in enumerate(self.operations) for term in op.proof_terms(i)]
        body, pairs = [f"open {self.model_module}"], []
        module = self.proof_module
        for i, (claim, kind, term) in enumerate(zip(self.claims(), self.kinds(), proofs, strict=True)):
            if kind == "unmapped":
                continue
            name = f"proof{i}"
            if kind == "wrong":
                body.append(f"theorem {name} : True := True.intro")
            elif kind == "sorry":
                body.append(f"set_option warningAsError false in\ntheorem {name} : {claim} := sorry")
            elif kind == "trusts":
                body += [f"axiom assumption{i} : {claim}", f"theorem {name} : {claim} := assumption{i}"]
            elif kind == "non-theorem":
                body.append(f"def {name} : {claim} := {term}")
            else:
                body.append(f"theorem {name} : {claim} := {term}")
            pairs.append(f"({QNAME}{claim}, {QNAME}{module}.{name})")
        if self.proofs_mode == "duplicate":
            # Two distinct ordinary proofs of one true proposition; both mapped to the same claim.
            claim = self.claims()[0]
            body += [f"theorem first : {claim} := {proofs[0]}", f"theorem second : {claim} := {proofs[0]}"]
            pairs += [f"({QNAME}{claim}, {QNAME}{module}.{name})" for name in ("first", "second")]
        if self.proofs_mode == "extra":
            body.append("theorem other : True := True.intro")
            pairs.append(f"({QNAME}{module}.other, {QNAME}{module}.other)")
        expr = names(pairs)
        if self.proofs_mode == "unreadable":
            expr = "List.reverse " + expr
        body.append(f"def proofs : {REG}.Proofs := {{ obligations := {expr}, compat := none }}")
        return namespace(module, "\n".join(body), [self.entry, REG, "Init", "Std"])

    def row(self, root: Path | None = None) -> dict[str, Any]:
        states = []
        for i, (claim, kind) in enumerate(zip(self.claims(), self.kinds(), strict=True)):
            if kind == "good":
                states.append(status(claim, "proven"))
            elif kind == "sorry":
                states.append(status(claim, "open", ["sorryAx"]))
            elif kind == "trusts":
                states.append(status(claim, "trusts", [f"{self.proof_module}.assumption{i}"]))
            else:
                states.append(status(claim))
        offset, operations = 0, []
        for i, op in enumerate(self.operations):
            end = offset + 1 + len(op.deviations)
            operations.append(op.projection(self.model_module, i, states[offset:end]))
            offset = end
        return {"area": self.area, "artifact": self.artifact, "digest": entry_digest(root, self.entry) if root else "a" * 64,
                "id": self.id, "module": self.entry, "notes": self.notes, "operations": operations, "options": self.options,
                "runtime": self.runtime, "uncovered": self.uncovered, "version": self.version}


def operation_row(key: str, root: Path | None = None) -> dict[str, Any]:
    c = CONTRACTS[key]
    return {"id": c.id, "version": VERSION, "digest": entry_digest(root, c.entry) if root else "b" * 64,
            "compat": None, "obligations": [{"name": "law", "status": "proven", "axioms": []}]}


def ver_key(text: str) -> tuple[int, ...]:
    return tuple(map(int, text.split(".")))


def index(profiles: list[dict[str, Any]], *, operations: list[dict[str, Any]] | None = None,
          schema: int = 2) -> dict[str, Any]:
    result = {"schema": schema, "toolchain": TOOLCHAIN, "notices": [], "removed": [],
              "operations": operations if operations is not None else [operation_row(key) for key in ("mix", "read", "step")]}
    if schema == 2:
        result["profiles"] = sorted(profiles, key=lambda r: (r["id"].encode(), ver_key(r["version"])))
    return result


class Library:
    def __init__(self, root: Path, repo: Path, api_root: Path, keys: tuple[str, ...] = ("step", "mix", "read")):
        self.root = root
        self.contracts = [CONTRACTS[key].id for key in keys]
        self.keys = keys
        self.profiles: list[Profile] = []
        self.listed: list[Profile] = []
        self.profile_modules: list[str] = []
        self.extra_roots: dict[str, list[str]] = {"Fvdep": [], "FvdepPreview": [], "FvdepProofs": []}
        root.mkdir(parents=True)
        # Copy the tree, then drop unrelated launch entries to bound repeated index/admission builds.
        for item in ("Fvdep", "FvdepPreview", "FvdepProofs"):
            if (repo / item).is_dir():
                shutil.copytree(repo / item, root / item)
        for item in ("lean-toolchain", "lakefile.lean", "Fvdep.lean", "FvdepPreview.lean", "FvdepProofs.lean"):
            shutil.copy2(repo / item, root / item)
        retained = {"Fvdep/Version.lean", "Fvdep/Semver/Version/V1_0_0.lean",
                    module_path(REG), module_path(TYPES), module_path(ALG)}
        for prefix in ("Fvdep", "FvdepPreview", "FvdepProofs"):
            target = root / prefix
            if target.exists():
                for path in target.rglob("*.lean"):
                    if path.relative_to(root).as_posix() not in retained:
                        path.unlink()
        # Baseline qualification may supply precisely the newer public API from a separate tree.
        for mod in (ALG, TYPES):
            rel = module_path(mod)
            if (api_root / rel).is_file():
                (root / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(api_root / rel, root / rel)
        (root / ".gitignore").write_text(".lake/\nlake-manifest.json\n")
        for key in keys:
            self.add_contract(CONTRACTS[key])
        for name, ty in (("Notices", "Notice"), ("Removed", "Removed")):
            write(root, f"Fvdep.Registry.{name}", namespace("Fvdep.Registry",
                  f"def {name.lower()} : List {REG}.{ty} := []", [REG]))

    def add_contract(self, c: Contract) -> None:
        write(self.root, c.spec_module, namespace(c.spec_module,
              f"def {c.key} : {c.ty} := {c.body}\ndef law : Prop := True", []))
        write(self.root, c.entry, namespace(c.entry,
              f"def entry : {REG}.Module := {{\n  id := {quoted(c.id)}\n  version := \"1.0.0\"\n  spec := {QNAME}{c.spec}\n"
              f"  obligations := [{QNAME}{c.spec_module}.law]\n  abi := none\n  compat := none\n}}", [REG, c.spec_module]))
        write(self.root, c.proofs, namespace(c.proofs,
              f"theorem lawProof : {c.spec_module}.law := True.intro\n"
              f"def proofs : {REG}.Proofs := {{ obligations := [({QNAME}{c.spec_module}.law, {QNAME}{c.proofs}.lawProof)], compat := none }}",
              [c.entry]))

    def add(self, p: Profile, *, listed: bool = True) -> Profile:
        write(self.root, p.model_module, p.model_source())
        write(self.root, p.entry, p.entry_source())
        self.profile_modules.extend([p.model_module, p.entry])
        if p.proofs_mode != "absent":
            write(self.root, p.proof_module, p.proof_source())
        self.profiles.append(p)
        if listed:
            self.listed.append(p)
        return p

    def finish(self, *, preview_registry: bool = True, published_expr: str | None = None,
               preview_expr: str | None = None, published_helpers: str = "", preview_helpers: str = "") -> None:
        pub = [p for p in self.listed if p.area == "published"]
        pre = [p for p in self.listed if p.area == "preview"]
        op_entries = [CONTRACTS[key].entry for key in self.keys]
        root = "Fvdep.Registry"
        body = (f"def modules : List {REG}.Module := {names([m + '.entry' for m in op_entries])}\n"
                f"{published_helpers}\n"
                f"def profiles : List {TYPES}.Profile := {published_expr or names([p.entry + '.entry' for p in pub])}")
        write(self.root, root, namespace(root, body, [REG, TYPES, *op_entries, *[p.entry for p in pub]]))
        preview = "FvdepPreview.Registry"
        if preview_registry:
            body = f"{preview_helpers}\ndef profiles : List {TYPES}.Profile := {preview_expr or names([p.entry + '.entry' for p in pre])}"
            write(self.root, preview, namespace(preview, body, [TYPES, *[p.entry for p in pre]]))
        pub_files = [p.entry for p in self.profiles if p.entry.startswith("Fvdep.")]
        pre_files = [p.entry for p in self.profiles if p.entry.startswith("FvdepPreview.")]
        (self.root / "Fvdep.lean").write_text(imports([root, "Fvdep.Registry.Notices", "Fvdep.Registry.Removed",
                                                     "Fvdep.Version", *pub_files, *self.extra_roots["Fvdep"]]))
        (self.root / "FvdepPreview.lean").write_text(imports(([preview] if preview_registry else [])
                                                           + pre_files + self.extra_roots["FvdepPreview"]) or "/- Empty preview. -/\n")
        (self.root / "FvdepProofs.lean").write_text(imports([*[CONTRACTS[k].proofs for k in self.keys],
            *[p.proof_module for p in self.profiles if p.proofs_mode != "absent"], *self.extra_roots["FvdepProofs"]])
            or "/- Empty proofs. -/\n")

    def document(self, schema: int = 2) -> dict[str, Any]:
        return index([p.row(self.root) for p in self.listed],
                     operations=[operation_row(key, self.root) for key in sorted(self.keys)], schema=schema)

    def publish(self, *, schema: int = 2, value: dict[str, Any] | None = None) -> str:
        if not (self.root / ".git").exists():
            init_git(self.root)
        return commit(self.root, value if value is not None else self.document(schema))


def large_library(root: Path, repo: Path, api_root: Path) -> Library:
    lib = Library(root, repo, api_root, keys=("step",))
    for i in range(8):
        # 512 distinct 256-byte names per row; each field inside its individual bound.
        uncovered = [f"{j:04d}" + "x" * 252 for j in range(512)]
        lib.add(Profile(id=f"npm:large{i}@1", pname=f"Npm.Large{i}", area="preview", proofs_mode="none", uncovered=uncovered))
    lib.finish()
    return lib
