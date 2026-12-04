import FvdepAudit.Json.Spec
import FvdepAudit.Protocol.Spec
import FvdepCore.CLib

/-! U9's pure core written apart (contract `docs/contracts/U9-clib.md` S7, Q, H2, P): the names as
S7 states them, Q2's lines + forms as byte layouts, Q3's choice, Q4's table, H2's object as
interface §6 lists it, P1 + P2's decisions as relations. -/

namespace FvdepAudit.CLib.Spec

open Lean FvdepCore FvdepCore.Ids FvdepCore.CLib FvdepCore.Json

/-! ## S7 -/

/-- S7: `<m>` = the module id's text with every `.` replaced by `_`. -/
def stemS (m : ModuleId) : String :=
  String.ofList ((toString m).toList.map fun c => if c = '.' then '_' else c)

/-! ## Q -/

/-- A text's UTF-8 bytes. -/
def utf8S (s : String) : List UInt8 := s.toUTF8.data.toList

/-- Q2's byte convention: `l` counts as a definition line of `s` — it begins `LEAN_EXPORT `,
ends `{`, and holds ` s(` (over the pinned emitter's output; no C declarator parse). -/
def NamesS (s l : List UInt8) : Prop :=
  utf8S "LEAN_EXPORT " <+: l ∧ [123] <:+ l ∧ (32 :: s ++ [40]) <:+: l

/-- `l` = the one line of `ls` with `P`. -/
def OnlyS (P : List UInt8 → Prop) (ls : List (List UInt8)) (l : List UInt8) : Prop :=
  ∃ a b, ls = a ++ l :: b ∧ P l ∧ ∀ x ∈ a ++ b, ¬P x

/-- A C identifier's first byte: an ASCII letter or `_`. -/
def StartS (b : UInt8) : Prop :=
  (65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨ b.toNat = 95

/-- Q2's parameter name: ASCII `[A-Za-z_][A-Za-z0-9_]*` (keywords not excluded). -/
def CIdentS (v : List UInt8) : Prop :=
  ∃ c cs, v = c :: cs ∧ StartS c ∧ ∀ x ∈ cs, StartS x ∨ (48 ≤ x.toNat ∧ x.toNat ≤ 57)

/-- Q2's direct + boxed form: `LEAN_EXPORT lean_object* <s>(lean_object* <v>){`. -/
def ObjFormS (s l : List UInt8) : Prop :=
  ∃ v,
    CIdentS v ∧
      l = utf8S "LEAN_EXPORT lean_object* " ++ s ++ utf8S "(lean_object* " ++ v ++ utf8S "){"

/-- Q2's initializer form: `LEAN_EXPORT lean_object* <s>(uint8_t builtin) {`. -/
def InitFormS (s l : List UInt8) : Prop :=
  l = utf8S "LEAN_EXPORT lean_object* " ++ s ++ utf8S "(uint8_t builtin) {"

/-- A C file's lines (LF-separated). -/
def linesS (b : ByteArray) : List (List UInt8) := FvdepAudit.Protocol.Spec.linesSpec b.data.toList

/-- Q2 + Q3 inside the declaring module `mod` (C lines `ls`): `b` names `mod` + its initializer
(the toolchain's name), `ls` defines the direct name (`impl`'s `l_` mangling) exactly once + the
initializer exactly once in the initializer form; the bound symbol = the boxed name (the toolchain's
routine over the direct name) defined exactly once in the object form, or — no line defining it —
the direct name, its one definition in the object form. -/
def QualifyInS (impl mod : Name) (ls : List (List UInt8)) (b : Binding) : Prop :=
  b.module = mod ∧
    b.init = mkModuleInitializationFunctionName mod ∧
    ∃ dl,
      OnlyS (NamesS (utf8S impl.mangle)) ls dl ∧
        (∃ il,
          OnlyS (NamesS (utf8S (mkModuleInitializationFunctionName mod))) ls il ∧
            InitFormS (utf8S (mkModuleInitializationFunctionName mod)) il) ∧
        ((∃ bl,
            OnlyS (NamesS (utf8S (mkMangledBoxedName impl.mangle))) ls bl ∧
              ObjFormS (utf8S (mkMangledBoxedName impl.mangle)) bl ∧
              b.symbol = mkMangledBoxedName impl.mangle ∧ b.form = .boxed) ∨
          (∀ l ∈ ls, ¬NamesS (utf8S (mkMangledBoxedName impl.mangle)) l) ∧
            ObjFormS (utf8S impl.mangle) dl ∧ b.symbol = impl.mangle ∧ b.form = .direct)

/-- Q1–Q3: `b` binds `impl` in `files` — exactly one file defines the direct name, and inside it
`QualifyInS` holds. -/
def QualifyS (impl : Name) (files : List (Name × ByteArray)) (b : Binding) : Prop :=
  ∃ pre c post,
    files = pre ++ (b.module, c) :: post ∧
      (∀ f ∈ pre ++ post, ∀ l ∈ linesS f.2, ¬NamesS (utf8S impl.mangle) l) ∧
      QualifyInS impl b.module (linesS c) b

/-- Q4's table: `encoder` → bytes, `decoder` → optional bytes, any other constant → none. -/
def ResultClassS (n : Name) : Option ResultClass → Prop
  | some .bytes => n = `Fvdep.Abi.V1_0_0.encoder
  | some .optBytes => n = `Fvdep.Abi.V1_0_0.decoder
  | none => n ≠ `Fvdep.Abi.V1_0_0.encoder ∧ n ≠ `Fvdep.Abi.V1_0_0.decoder

/-! ## H2 -/

/-- Interface §6's build record object: `built`, `header`, `library`, `module`, `receipt`,
`schema` 1, `shape`, `shim` = `fvdep/c-shim/1`, `verification_profile`, `version`. -/
def recordLayout (r : Record) : Value :=
  .obj
    [("built", .str r.built), ("header", .str r.header), ("library", .str r.library),
      ("module", .str r.module), ("receipt", .str r.receipt), ("schema", .int 1),
      ("shape", .str r.shape), ("shim", .str "fvdep/c-shim/1"),
      ("verification_profile", .str r.verificationProfile), ("version", .str r.version)]

/-- Every field within J's string cap. -/
def RecordFitsS (r : Record) : Prop :=
  ∀
    s ∈
      [r.built, r.header, r.library, r.module, r.receipt, r.shape, r.verificationProfile,
        r.version],
    s.utf8ByteSize ≤ FvdepAudit.Json.Spec.maxStringBytes

/-! ## P -/

/-- P2: every pinned file observed with its pin's digest, in pin order (same length). -/
def NativeOkS (pins : List NativeFile) (seen : List (Option String)) : Prop :=
  pins.length = seen.length ∧ ∀ x ∈ pins.zip seen, x.2 = some x.1.sha256

/-- P2: the first pin whose observation differs (or is missing) is `p`. -/
def NativeFirstS (pins : List NativeFile) (seen : List (Option String)) (p : String) : Prop :=
  ∃ (k : Nat) (w : NativeFile),
    pins[k]? = some w ∧
      seen[k]? ≠ some (some w.sha256) ∧
      p = w.path ∧ ∀ j < k, ∀ u : NativeFile, pins[j]? = some u → seen[j]? = some (some u.sha256)

end FvdepAudit.CLib.Spec
