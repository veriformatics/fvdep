import FvdepCore.Index.Registry

/-! Compiled-code smoke for registry reading (contract U4 C2): the proofs cover the definitions,
these run the compiled C — a 10^6-element list (the loop: no stack per element), Lean's `have`
chunks of a long list literal, root-constant + entry-reference reads, refusals + their constant. -/

namespace Registry

open Lean FvdepCore.Index.Registry

def strE (s : String) : Expr := .lit (.strVal s)

def consE (T h t : Expr) : Expr := .app (.app (.app (.const ``List.cons [.zero]) T) h) t

def nilE (T : Expr) : Expr := .app (.const ``List.nil [.zero]) T

def strT : Expr := .const ``String []

def nameT : Expr := .const ``Lean.Name []

/-- A cons spine of `n` string literals, built in a loop. -/
def spineOf (n : Nat) : Expr := n.fold (fun _ _ acc => consE strT (strE "x") acc) (nilE strT)

/-- `Name.mkStrN s₁ … sₙ` (n ≤ 8), as Lean elaborates a double-backtick name. -/
def mkStrE (parts : List String) : Expr :=
  parts.foldl (fun acc s => .app acc (strE s))
    (.const (mkStrN.getD (parts.length - 1) .anonymous) [])

def moduleT : Expr := .const `Fvdep.Registry.Types.V1.Module []

def moduleMk (id ver : String) : Expr :=
  [strE id, strE ver, mkStrE ["Fvdep", "Base64", "Encode", "V1_0_0", "encode"],
        consE nameT (mkStrE ["Fvdep", "Base64", "Encode", "V1_0_0", "bits"]) (nilE nameT),
        .app (.const ``Option.none [.zero]) nameT, .app (.const ``Option.none [.zero]) strT].foldl
    .app (.const `Fvdep.Registry.Types.V1.Module.mk [])

def appendE (T xs ys : Expr) : Expr :=
  let l := .app (.const ``List [.zero]) T
  .app
    (.app
      (.app (.app (.app (.app (.const ``HAppend.hAppend [.zero, .zero, .zero]) l) l) l)
        (.app (.app (.const ``instHAppendOfAppend [.zero]) l)
          (.app (.const ``List.instAppend [.zero]) T)))
      xs)
    ys

def entryName : Name := `Fvdep.Registry.Base64.Encode.V1_0_0.entry

def decl (n m : Name) (v : Expr) : Decl :=
  ⟨n, m, .defn, some v, .sort .zero, [], .safe, false, false, false⟩

/-- A registry: `modules` = a root-module chunk constant `++ []`; the chunk = one entry
reference. -/
def facts (modules notices : Expr) (extra : List Decl := []) : Facts :=
  { decls :=
      [decl entryName `Fvdep.Registry.Base64.Encode.V1_0_0 (moduleMk "base64.encode" "1.0.0"),
          decl `Fvdep.Registry.part `Fvdep.Registry
            (consE moduleT (.const entryName []) (nilE moduleT)),
          decl `Fvdep.Registry.modules `Fvdep.Registry modules,
          decl `Fvdep.Registry.profiles `Fvdep.Registry (nilE (.const `P [])),
          decl `Fvdep.Registry.notices `Fvdep.Registry.Notices notices,
          decl `Fvdep.Registry.removed `Fvdep.Registry.Removed (nilE (.const `R []))] ++
        extra
    modules := []
    entryFiles := []
    abiType := []
    specDefeq := [] }

def okModules : Expr := appendE moduleT (.const `Fvdep.Registry.part []) (nilE moduleT)

def profileT : Expr := .const ``Fvdep.Registry.ProfileTypes.V1.Profile []

/-- A name literal as `Name.str` from `Name.anonymous` (the certificate's canonical form). -/
def nameE (parts : List String) : Expr :=
  parts.foldl (fun acc s => .app (.app (.const ``Name.str []) acc) (strE s))
    (.const ``Name.anonymous [])

def listE (T : Expr) (xs : List Expr) : Expr := xs.foldr (consE T) (nilE T)

/-- `Operation.mk` over R1's 13 fields (no deviation) + its decoded record. -/
def opMk : Expr :=
  mkAppN (.const ``Fvdep.Registry.ProfileTypes.V1.Operation.mk [])
    #[strE "fromByteArray", strE "fromByteArray(b)", strE "base64.encode@1.0.0", nameE ["M", "m"],
      strE "a port", nameE ["M", "d"], strE "all", nameE ["M", "i"], nameE ["M", "o"],
      strE "UTF-16", nameE ["M", "s"], nameE ["M", "c"],
      nilE (.const ``Fvdep.Registry.ProfileTypes.V1.Deviation [])]

def opRec : ProfileOp :=
  ⟨"fromByteArray", "fromByteArray(b)", "base64.encode@1.0.0", `M.m, "a port", `M.d, "all", `M.i,
    `M.o, "UTF-16", `M.s, `M.c, []⟩

/-- `Profile.mk` over R1's 8 fields. -/
def profileMk : Expr :=
  mkAppN (.const ``Fvdep.Registry.ProfileTypes.V1.Profile.mk [])
    #[strE "npm:x@1", strE "1.0.0", strE ("sha256:" ++ String.ofList (List.replicate 64 '0')),
      strE "node 26.14.0", listE strT [strE "k=v"], nilE strT,
      listE (.const ``Fvdep.Registry.ProfileTypes.V1.Operation []) [opMk],
      listE strT [strE "byteLength"]]

def okNotices : Expr := nilE (.const `N [])

def refused (F : Facts) :
    Option Name := match readRaw F with
  | .error n => some n
  | .ok _ => none

def cases : List (String × (Unit → Bool)) :=
  [("registry: a 10^6-element cons spine decodes in a loop", fun _ =>
      match
        decode ⟨[], [], [], [], [], [], none, .of _ _, .of _ _⟩ rootModule (.list .str)
          (spineOf 1000000) [] [`t] with
      | .ok v => v.elems.length == 1000000
      | .error _ => false),
    ("registry: Lean's `have` chunks of a long list literal (tail = a let-bound chunk)", fun _ =>
      let chunk := consE strT (strE "d") (consE strT (strE "e") (nilE strT))
      let body := consE strT (strE "a") (consE strT (strE "b") (.bvar 0))
      match
        decode ⟨[], [], [], [], [], [], none, .of _ _, .of _ _⟩ rootModule (.list .str)
          (.letE `y strT chunk body true) [] [`t] with
      | .ok v => v.elems.map Val.strD == ["a", "b", "d", "e"]
      | .error _ => false),
    ("registry: root-module chunk `++` + an entry reference → the entry + its module", fun _ =>
      match (readRaw (facts okModules okNotices)).map Lists.ofRaw with
      | .ok r =>
        r.entries.length == 1 && r.profiles.isEmpty && r.previews.isEmpty &&
          r.entries.all fun e =>
            e.module == `Fvdep.Registry.Base64.Encode.V1_0_0 && e.id == "base64.encode" &&
              e.version == "1.0.0" &&
              e.spec == `Fvdep.Base64.Encode.V1_0_0.encode &&
              e.obligations == [`Fvdep.Base64.Encode.V1_0_0.bits] &&
              e.abi.isNone &&
              e.compat.isNone
      | .error _ => false),
    ("registry: an inline record in `modules` → unreadable, naming `modules`", fun _ =>
      refused (facts (consE moduleT (moduleMk "base64.encode" "1.0.0") (nilE moduleT)) okNotices) ==
        some `Fvdep.Registry.modules),
    ("registry: a helper constant outside the root module → unreadable, naming the list", fun _ =>
      refused
          (facts okModules (.const `Fvdep.Registry.helper [])
            [decl `Fvdep.Registry.helper `Fvdep.Registry.Notices okNotices]) ==
        some `Fvdep.Registry.notices),
    ("registry: read order — `modules` before `notices`", fun _ =>
      refused (facts (strE "x") (strE "y")) == some `Fvdep.Registry.modules),
    ("registry: name literals (mkStr1, mkStr5, a 9-component `Name.str` chain); `Name.num` refused",
      fun _ =>
      let nine :=
        ["A", "B", "C", "D", "E", "F", "G", "H", "I"].foldl
          (fun acc s => .app (.app (.const ``Name.str []) acc) (strE s))
          (.const ``Name.anonymous [])
      nameLit? (mkStrE ["Nat"]) == some `Nat &&
        nameLit? (mkStrE ["Fvdep", "Base64", "Encode", "V1_0_0", "encode"]) ==
          some `Fvdep.Base64.Encode.V1_0_0.encode &&
        nameLit? nine == some `A.B.C.D.E.F.G.H.I &&
        nameLit?
            (.app (.app (.const ``Name.num []) (.const ``Name.anonymous [])) (.lit (.natVal 1))) ==
          none &&
        nameLit? (.app (.const ``Name.mkStr2 []) (strE "a")) == none &&
        nameLit? (.app (.const `Foo []) (strE "a")) == none),
    ("registry: a certificate list literal decodes back to the values written", fun _ =>
      let n (r : String) (repl : Val) : Val :=
        .app
          (.app
            (.app (.app (.const `Fvdep.Registry.Types.V1.Notice.mk) (.str "a.b")) (.str "1.0.0"))
            (.str r))
          repl
      let n₁ := n "r1" (.some (.str "1.0.1"))
      let n₂ := n "r2" .none
      match
        decode ⟨[], [], [], [], [], [], none, .of _ _, .of _ _⟩ rootModule (.list noticeForm)
          (listLiteral noticeForm [n₁, n₂]) [] [`t] with
      | .ok v => v == .cons n₁ (.cons n₂ .nil)
      | .error _ => false),
    ("registry: the certificate's lists (`modules` + `profiles` records without entry " ++
        "annotations) decode back from their literals",
      fun _ =>
      let F := facts okModules okNotices
      match readRaw F with
      | .ok r =>
        let cs := certificate r
        cs.map (·.1) == [modulesName, profilesName, noticesName, removedName] &&
          cs.all fun x =>
            (match decode F rootModule (.list x.2.1) (listLiteral x.2.1 x.2.2) [] [x.1] with
              | .ok v => v.elems == x.2.2
              | .error _ => false) &&
              x.2.2.all fun v =>
                match v with
                | .entry _ _ => false
                | _ => true
      | .error _ => false),
    ("registry: a `profiles` element that is no `<M>.entry` reference → C2's form refusal " ++
        "naming the list (U10 R4: the elements are read)",
      fun _ =>
      let F := facts okModules okNotices
      let ps := consE (.const `P []) (strE "p") (nilE (.const `P []))
      let F' :=
        { F with
          decls :=
            F.decls.map fun d => if d.name == profilesName then { d with value := some ps } else d
          declAt := .of _ _ }
      refused F' == some profilesName),
    ("registry: no `FvdepPreview.Registry` module → no preview list (its constant unread)", fun _ =>
      let F := facts okModules okNotices [decl previewProfilesName previewModule (strE "junk")]
      match readRaw F with
      | .ok r =>
        r.previews == none &&
          (certificate r).map (·.1) == [modulesName, profilesName, noticesName, removedName]
      | .error _ => false),
    ("registry: the preview list read through `FvdepPreview.Registry`'s helper → its records " ++
        "(R1's fields), certified; the same helper in `Fvdep.Registry` → refused",
      fun _ =>
      let pe : Name := `FvdepPreview.Registry.Profiles.Npm.X.V1_0_0.entry
      let part (m : Name) :=
        decl `FvdepPreview.Registry.part m (consE profileT (.const pe []) (nilE profileT))
      let base (m : Name) :=
        {
          facts okModules okNotices
            [decl pe `FvdepPreview.Registry.Profiles.Npm.X.V1_0_0 profileMk, part m,
              decl previewProfilesName previewModule
                (appendE profileT (.const `FvdepPreview.Registry.part [])
                  (nilE profileT))] with
          modules := [⟨previewModule, [], none⟩]
          modAt := .of _ _ }
      (match readRaw (base previewModule) with
        | .ok r =>
          (Lists.ofRaw r).previews ==
              [⟨`FvdepPreview.Registry.Profiles.Npm.X.V1_0_0, "npm:x@1", "1.0.0",
                  "sha256:" ++ String.ofList (List.replicate 64 '0'), "node 26.14.0", ["k=v"], [],
                  [opRec], ["byteLength"]⟩] &&
            (certificate r).map (·.1) ==
              [modulesName, profilesName, previewProfilesName, noticesName, removedName]
        | .error _ => false) &&
        refused (base rootModule) == some previewProfilesName)]

end Registry
