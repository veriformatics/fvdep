import FvdepCore.Workflow.Check
import Tests.TransportT

/-! ## U11 T3 + T4: the transport stage (`transportWith`) + T5's `transported` -/

namespace TransportStageT

open FvdepCore FvdepCore.Ids FvdepCore.Workflow.Check FvdepCore.Lifecycle TransportT

/-- A run's effects + its value, each effect answered by `answer` (fuel-bounded). -/
def trace {α : Type} (answer : Eff → Response) : Nat → Plan α → List Eff × Option α
  | 0, _ => ([], none)
  | _ + 1, .pure a => ([], some a)
  | n + 1, .step e k =>
    let (es, r) := trace answer n (k (answer e))
    (e :: es, r)

def ctx : Ctx :=
  { dir := "/p"
    mf := ⟨cm, .required, []⟩
    lock := none
    snap := ⟨pin, "/t", none, .empty, .empty⟩
    index := idx
    entries := [] }

/-- The feed read answers `fo`; the discovery answers `cl`. -/
def answer (fo : FvdepCore.Project.FileObs) (cl : Except String (List FvdepCore.Oracle.Src)) :
    Eff → Response
  | .file _ _ _ => .file fo
  | .workflow (.closure _ _ _) => .workflow (.closure cl)
  | _ => .done

/-- The stage over one entry: its effects + its outcome (the transport's selected modules + its
descriptor's bytes, none, or the stop's code + detail). -/
def stage (e : FvdepCore.Manifest.Entry) (fo : FvdepCore.Project.FileObs)
    (cl : Except String (List FvdepCore.Oracle.Src)) : List String × String :=
  let (es, r) :=
    trace (answer fo cl) 8
      (transportWith ctx 3 e "s" (fun st => .pure (Except.error st)) fun tr => .pure (.ok tr))
  (es.map fun
      | .file d n c => s!"file {d} {n} {c}"
      | .workflow (.closure i t rs) => s!"closure {i} {t} {rs}"
      | _ => "other",
    match r with
    | some (.ok none) => "none"
    | some (.ok (some t)) =>
      ", ".intercalate (t.library.map (·.1)) ++ " | " ++ String.fromUTF8! t.descriptor.bytes
    | some (.error st) => st.code.spelling ++ ": " ++ st.detail
    | none => "fuel")

def forE (v u : String) : FvdepCore.Manifest.Entry := { entry v with proofFor := some (ver u) }

def found2 : List FvdepCore.Oracle.Src := found ++ [src (reg "1.2.0") b1 []]

def feedRead : String := s!"file /t lifecycle-v1.json {FvdepCore.Index.Command.feedCap}"

def cases : List (String × (Unit → Bool)) :=
  [("transport stage: no proof_for = no effect, no transport", fun _ =>
      stage (entry "1.2.0") .absent (.ok []) == ([], "none")),
    ("transport stage: an unlisted origin stops before any effect", fun _ =>
      stage (forE "1.2.0" "9.0.0") (.bytes (bytesOf feed)) (.ok found2) ==
        ([], s!"schema: base64.encode@9.0.0 is no operation of library commit {cm}")),
    ("transport stage: the feed's read, then its stop, no discovery", fun _ =>
      stage (forE "1.2.0" "1.1.0") .absent (.ok found2) ==
        ([feedRead],
          s!"schema: library commit {cm} holds no lifecycle-v1.json: proof_for needs it")),
    ("transport stage: the feed's read + one discovery over the steps' registry modules", fun _ =>
      stage (forE "1.2.0" "1.1.0") (.bytes (bytesOf feed)) (.ok found2) ==
        ([feedRead, s!"closure 3 /t {[reg "1.1.0", reg "1.2.0"]}"],
          ", ".intercalate [reg "1.1.0", helper, reg "1.2.0"] ++ " | " ++
            String.fromUTF8! (Descriptor.bytes d12))),
    ("transport stage: a failed discovery = io naming the subject", fun _ =>
      stage (forE "1.2.0" "1.1.0") (.bytes (bytesOf feed)) (.error "boom") ==
        ([feedRead, s!"closure 3 /t {[reg "1.1.0", reg "1.2.0"]}"], "io: s: the library: boom")),
    ("transport stage: the selection's stop after the discovery", fun _ =>
      (stage (forE "1.2.0" "1.1.0") (.bytes (bytesOf feed)) (.ok found)).2 ==
        s!"schema: library commit {cm} lacks {reg "1.2.0"}"),
    ("transported: none = the manifest's proof + no extra source", fun _ =>
      match
        transported none "Impl.encode" "Proof.encode_eq" `Fvdep.Base64.Encode.V1_2_0.encode
          none with
      | .ok (p, x) => p == "Proof.encode_eq" && x.isEmpty
      | .error _ => false),
    ("transported: a transport = FvdepTransport.proof + the library + T5's module", fun _ =>
      let lib := [(reg "1.1.0", b1)]
      match
        transported (some ⟨d12, lib⟩) "Impl.encode" "Proof.encode_eq"
          `Fvdep.Base64.Encode.V1_2_0.encode none with
      | .ok (p, x) =>
        p == "FvdepTransport.proof" && x.map (·.1) == [reg "1.1.0", "FvdepTransport"] &&
          x.getLast?.map (fun y => y.2.data) == some fnText.toUTF8.data
      | .error _ => false),
    ("transported: a spec or shape name that is no plain name = schema", fun _ =>
      let bad := Lean.Name.mkStr .anonymous "a b"
      let out (spec : Lean.Name) (shape : Option Lean.Name) : String :=
        match transported (some ⟨d12, []⟩) "Impl.encode" "Proof.encode_eq" spec shape with
        | .ok _ => "ok"
        | .error st => st.code.spelling ++ ": " ++ st.detail
      out bad none == "schema: «a b» is no plain name: proof_for cannot transport it" &&
        out `Fvdep.Base64.Encode.V1_2_0.encode (some bad) ==
          "schema: «a b» is no plain name: proof_for cannot transport it")]

end TransportStageT
