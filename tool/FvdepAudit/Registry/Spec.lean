import FvdepCore.Index.Registry

/-! Spec for registry reading (contract U4 C2 + C8 `RegistryDecodeExact`, `ReencodeExact`; U10 R4):
the accepted forms as an inductive relation, written apart from the walk; the registry records'
value layouts + canonical literals in `Fvdep.Registry.Types.V1`'s + `ProfileTypes.V1`'s field
order. -/

namespace FvdepAudit.Registry.Spec

open Lean FvdepCore.Index.Registry

/-- A string literal (metadata transparent). -/
inductive StrLit : Expr → String → Prop
  | lit {s : String} : StrLit (.lit (.strVal s)) s
  | mdata {m : MData} {e : Expr} {s : String} : StrLit e s → StrLit (.mdata m e) s

/-- `e` = the constant `c` applied to `args` (metadata transparent along the spine). -/
inductive AppOf (c : Name) : Expr → List Expr → Prop
  | const {us : List Level} : AppOf c (.const c us) []
  | app {f a : Expr} {args : List Expr} : AppOf c f args → AppOf c (.app f a) (args ++ [a])
  | mdata {m : MData} {e : Expr} {args : List Expr} : AppOf c e args → AppOf c (.mdata m e) args

/-- `Name.mkStr1 … mkStr8` (the head of a `k + 1`-component name literal). -/
def mkStrNames : List Name :=
  [``Name.mkStr1, ``Name.mkStr2, ``Name.mkStr3, ``Name.mkStr4, ``Name.mkStr5, ``Name.mkStr6,
    ``Name.mkStr7, ``Name.mkStr8]

/-- Each expression a string literal. -/
inductive StrLits : List Expr → List String → Prop
  | nil : StrLits [] []
  |
  cons {e : Expr} {es : List Expr} {s : String} {ss : List String} :
    StrLit e s → StrLits es ss → StrLits (e :: es) (s :: ss)

/-- A double-backtick name literal as Lean 4.35 elaborates it: `Name.mkStr1 … mkStr8` over string
literals, `Name.str`/`Name.mkStr` over a name literal + a string literal, `Name.anonymous`
(metadata transparent). -/
inductive NameLit : Expr → Name → Prop
  | mdata {m : MData} {e : Expr} {n : Name} : NameLit e n → NameLit (.mdata m e) n
  | anonymous {us : List Level} : NameLit (.const ``Name.anonymous us) .anonymous
  |
  str {c : Name} {us : List Level} {p s : Expr} {n : Name} {t : String} :
    (c = ``Name.str ∨ c = ``Name.mkStr) →
      NameLit p n → StrLit s t → NameLit (.app (.app (.const c us) p) s) (n.str t)
  |
  mkStrs {k : Nat} {c : Name} {e : Expr} {args : List Expr} {ts : List String} :
    mkStrNames[k]? = some c →
      AppOf c e args →
      args.length = k + 1 → StrLits args ts → NameLit e (ts.foldl Name.str .anonymous)

/-- A definition `c` of the registry module `reg` (unless being unfolded): its value. -/
def RootDef (F : Facts) (reg : Name) (p : List Name) (c : Name) (x : Expr) : Prop :=
  c ∉ p ∧
    ∃ d, F.decls.find? (·.name == c) = some d ∧ d.kind = .defn ∧ d.module = reg ∧ d.value = some x

/-- `<M>.entry` declared in `M` (unless being unfolded): its value. -/
def EntryDef (F : Facts) (p : List Name) (c m : Name) (x : Expr) : Prop :=
  c = .str m "entry" ∧
    c ∉ p ∧
    ∃ d, F.decls.find? (·.name == c) = some d ∧ d.kind = .defn ∧ d.module = m ∧ d.value = some x

/-- The bare constants a form's own rule reads (else a registry-module definition is unfolded). -/
def Owns (F : Facts) (p : List Name) : Form → Name → Prop
  | .name, c => c = ``Name.anonymous
  | .enum cs, c => c ∈ cs
  | .ctor c', c => c = c'
  | .entry _, c => ∃ m x, EntryDef F p c m x
  | _, _ => False

/-- `@instHAppendOfAppend (List _) (@List.instAppend _)`. -/
def StdAppend (i : Expr) : Prop :=
  ∃ u₁ u₂ A T,
    i = .app (.app (.const ``instHAppendOfAppend u₁) A) (.app (.const ``List.instAppend u₂) T)

/-- Two cons chains joined. -/
def vappend : Val → Val → Val
  | .cons h t, b => .cons h (vappend t b)
  | _, b => b

/-- C2: what `e` denotes as `f`, under `let` values `env`, unfolding the constants `p` + the
definitions of registry module `reg`. -/
inductive Denotes (F : Facts) (reg : Name) : Form → Expr → List Expr → List Name → Val → Prop
  | any {e : Expr} {env : List Expr} {p : List Name} : Denotes F reg .any e env p .unread
  |
  mdata {f : Form} {m : MData} {e : Expr} {env : List Expr} {p : List Name} {v : Val} :
    f ≠ .any → Denotes F reg f e env p v → Denotes F reg f (.mdata m e) env p v
  |
  letE {f : Form} {n : Name} {t x b : Expr} {nd : Bool} {env : List Expr} {p : List Name}
    {v : Val} :
    f ≠ .any → Denotes F reg f b (x :: env) p v → Denotes F reg f (.letE n t x b nd) env p v
  |
  bvar {f : Form} {i : Nat} {env : List Expr} {p : List Name} {x : Expr} {v : Val} :
    f ≠ .any →
      env[i]? = some x →
      Denotes F reg f x (env.drop (i + 1)) p v → Denotes F reg f (.bvar i) env p v
  |
  root {f : Form} {c : Name} {us : List Level} {env : List Expr} {p : List Name} {x : Expr}
    {v : Val} :
    f ≠ .any →
      ¬Owns F p f c →
      RootDef F reg p c x → Denotes F reg f x [] (c :: p) v → Denotes F reg f (.const c us) env p v
  |
  str {s : String} {env : List Expr} {p : List Name} :
    Denotes F reg .str (.lit (.strVal s)) env p (.str s)
  |
  anonymous {us : List Level} {env : List Expr} {p : List Name} :
    Denotes F reg .name (.const ``Name.anonymous us) env p (.name .anonymous)
  |
  name {e₁ e₂ : Expr} {env : List Expr} {p : List Name} {n : Name} :
    NameLit (.app e₁ e₂) n → Denotes F reg .name (.app e₁ e₂) env p (.name n)
  |
  enum {cs : List Name} {c : Name} {us : List Level} {env : List Expr} {p : List Name} :
    c ∈ cs → Denotes F reg (.enum cs) (.const c us) env p (.const c)
  |
  ctor {c : Name} {us : List Level} {env : List Expr} {p : List Name} :
    Denotes F reg (.ctor c) (.const c us) env p (.const c)
  |
  app {ff fa : Form} {e₁ e₂ : Expr} {env : List Expr} {p : List Name} {v₁ v₂ : Val} :
    Denotes F reg ff e₁ env p v₁ →
      Denotes F reg fa e₂ env p v₂ → Denotes F reg (.app ff fa) (.app e₁ e₂) env p (.app v₁ v₂)
  |
  none {f : Form} {us : List Level} {T : Expr} {env : List Expr} {p : List Name} :
    Denotes F reg (.opt f) (.app (.const ``Option.none us) T) env p .none
  |
  some {f : Form} {us : List Level} {T x : Expr} {env : List Expr} {p : List Name} {v : Val} :
    Denotes F reg f x env p v →
      Denotes F reg (.opt f) (.app (.app (.const ``Option.some us) T) x) env p (.some v)
  |
  entry {f : Form} {c m : Name} {us : List Level} {env : List Expr} {p : List Name} {x : Expr}
    {v : Val} :
    EntryDef F p c m x →
      Denotes F reg f x [] (c :: p) v → Denotes F reg (.entry f) (.const c us) env p (.entry m v)
  |
  nil {f : Form} {us : List Level} {T : Expr} {env : List Expr} {p : List Name} :
    Denotes F reg (.list f) (.app (.const ``List.nil us) T) env p .nil
  |
  cons {f : Form} {us : List Level} {T h t : Expr} {env : List Expr} {p : List Name} {x xs : Val} :
    Denotes F reg f h env p x →
      Denotes F reg (.list f) t env p xs →
      Denotes F reg (.list f) (.app (.app (.app (.const ``List.cons us) T) h) t) env p (.cons x xs)
  |
  append {f : Form} {us : List Level} {A B C i xs ys : Expr} {env : List Expr} {p : List Name}
    {a b : Val} :
    StdAppend i →
      Denotes F reg (.list f) xs env p a →
      Denotes F reg (.list f) ys env p b →
      Denotes F reg (.list f)
        (.app (.app (.app (.app (.app (.app (.const ``HAppend.hAppend us) A) B) C) i) xs) ys) env p
        (vappend a b)

/-! ## Values: shapes, the records' layouts, the registry's denotation -/

/-- A name built by `Name.str` alone (what a name literal reads to). -/
inductive StrOnly : Name → Prop
  | anonymous : StrOnly .anonymous
  | str {p : Name} {s : String} : StrOnly p → StrOnly (p.str s)

/-- The shape of a value read as `f`. -/
inductive Fits : Form → Val → Prop
  | str {s : String} : Fits .str (.str s)
  | name {n : Name} : StrOnly n → Fits .name (.name n)
  | enum {cs : List Name} {c : Name} : c ∈ cs → Fits (.enum cs) (.const c)
  | ctor {c : Name} : Fits (.ctor c) (.const c)
  | app {ff fa : Form} {v₁ v₂ : Val} : Fits ff v₁ → Fits fa v₂ → Fits (.app ff fa) (.app v₁ v₂)
  | none {f : Form} : Fits (.opt f) .none
  | some {f : Form} {v : Val} : Fits f v → Fits (.opt f) (.some v)
  | nil {f : Form} : Fits (.list f) .nil
  | cons {f : Form} {h t : Val} : Fits f h → Fits (.list f) t → Fits (.list f) (.cons h t)
  | entry {f : Form} {m : Name} {v : Val} : Fits f v → Fits (.entry f) (.entry m v)
  | any : Fits .any .unread

/-- A form without `entry` or `any`: its values can be written back as literals. -/
def Plain : Form → Prop
  | .entry _ => False
  | .any => False
  | .app ff fa => Plain ff ∧ Plain fa
  | .opt f => Plain f
  | .list f => Plain f
  | _ => True

def listVal : List Val → Val
  | [] => .nil
  | v :: vs => .cons v (listVal vs)

def optVal {α : Type} (f : α → Val) : Option α → Val
  | .some a => .some (f a)
  | .none => .none

/-- `Fvdep.Registry.Types.V1.Module.mk id version spec obligations abi compat`. -/
def moduleFormSpec : Form :=
  .app
    (.app
      (.app (.app (.app (.app (.ctor ``Fvdep.Registry.Types.V1.Module.mk) .str) .str) .name)
        (.list .name))
      (.opt .name))
    (.opt .str)

/-- `Proofs.mk obligations compat`; an obligation pair = `@Prod.mk _ _ obligation theorem`. -/
def proofsFormSpec : Form :=
  .app
    (.app (.ctor ``Fvdep.Registry.Types.V1.Proofs.mk)
      (.list (.app (.app (.app (.app (.ctor ``Prod.mk) .any) .any) .name) .name)))
    (.opt .name)

/-- `Notice.mk id version reason replacement`. -/
def noticeFormSpec : Form :=
  .app (.app (.app (.app (.ctor ``Fvdep.Registry.Types.V1.Notice.mk) .str) .str) .str) (.opt .str)

/-- `Removed.mk id version kind digest toolchain lastCommit`; `kind` = `operation` | `profile`. -/
def removedFormSpec : Form :=
  .app
    (.app
      (.app
        (.app (.app (.app (.ctor ``Fvdep.Registry.Types.V1.Removed.mk) .str) .str)
          (.enum
            [``Fvdep.Registry.Types.V1.Kind.operation, ``Fvdep.Registry.Types.V1.Kind.profile]))
        .str)
      .str)
    .str

/-- `Fvdep.Registry.ProfileTypes.V1.Deviation.mk name says guard behaviour witness claim`. -/
def deviationFormSpec : Form :=
  .app
    (.app
      (.app
        (.app (.app (.app (.ctor ``Fvdep.Registry.ProfileTypes.V1.Deviation.mk) .str) .str) .name)
        .name)
      .name)
    .name

/-- `Operation.mk name api contract model modelSays domain domainSays input output adapterSays
samples claim deviations`. -/
def operationFormSpec : Form :=
  .app
    (.app
      (.app
        (.app
          (.app
            (.app
              (.app
                (.app
                  (.app
                    (.app
                      (.app
                        (.app (.app (.ctor ``Fvdep.Registry.ProfileTypes.V1.Operation.mk) .str)
                          .str)
                        .str)
                      .name)
                    .str)
                  .name)
                .str)
              .name)
            .name)
          .str)
        .name)
      .name)
    (.list deviationFormSpec)

/-- `Profile.mk id version artifact runtime options notes operations uncovered`. -/
def profileFormSpec : Form :=
  .app
    (.app
      (.app
        (.app
          (.app
            (.app (.app (.app (.ctor ``Fvdep.Registry.ProfileTypes.V1.Profile.mk) .str) .str) .str)
            .str)
          (.list .str))
        (.list .str))
      (.list operationFormSpec))
    (.list .str)

/-- An entry's value: its entry module + its `Module.mk` application. -/
def entryVal (e : Entry) : Val :=
  .entry e.module
    (.app
      (.app
        (.app
          (.app
            (.app (.app (.const ``Fvdep.Registry.Types.V1.Module.mk) (.str e.id)) (.str e.version))
            (.name e.spec))
          (listVal (e.obligations.map .name)))
        (optVal .name e.abi))
      (optVal .str e.compat))

def noticeVal (n : Notice) : Val :=
  .app
    (.app (.app (.app (.const ``Fvdep.Registry.Types.V1.Notice.mk) (.str n.id)) (.str n.version))
      (.str n.reason))
    (optVal .str n.replacement)

def kindVal : Kind → Val
  | .operation => .const ``Fvdep.Registry.Types.V1.Kind.operation
  | .profile => .const ``Fvdep.Registry.Types.V1.Kind.profile

def removedVal (r : Removed) : Val :=
  .app
    (.app
      (.app
        (.app
          (.app (.app (.const ``Fvdep.Registry.Types.V1.Removed.mk) (.str r.id)) (.str r.version))
          (kindVal r.kind))
        (.str r.digest))
      (.str r.toolchain))
    (.str r.lastCommit)

def devVal (d : ProfileDev) : Val :=
  .app
    (.app
      (.app
        (.app
          (.app (.app (.const ``Fvdep.Registry.ProfileTypes.V1.Deviation.mk) (.str d.name))
            (.str d.says))
          (.name d.guard))
        (.name d.behaviour))
      (.name d.witness))
    (.name d.claim)

def opVal (o : ProfileOp) : Val :=
  .app
    (.app
      (.app
        (.app
          (.app
            (.app
              (.app
                (.app
                  (.app
                    (.app
                      (.app
                        (.app
                          (.app (.const ``Fvdep.Registry.ProfileTypes.V1.Operation.mk)
                            (.str o.name))
                          (.str o.api))
                        (.str o.contract))
                      (.name o.model))
                    (.str o.modelSays))
                  (.name o.domain))
                (.str o.domainSays))
              (.name o.input))
            (.name o.output))
          (.str o.adapterSays))
        (.name o.samples))
      (.name o.claim))
    (listVal (o.deviations.map devVal))

/-- A profile entry's value: its entry module + its `Profile.mk` application. -/
def profileVal (x : ProfileEntry) : Val :=
  .entry x.module
    (.app
      (.app
        (.app
          (.app
            (.app
              (.app
                (.app (.app (.const ``Fvdep.Registry.ProfileTypes.V1.Profile.mk) (.str x.id))
                  (.str x.version))
                (.str x.artifact))
              (.str x.runtime))
            (listVal (x.options.map .str)))
          (listVal (x.notes.map .str)))
        (listVal (x.operations.map opVal)))
      (listVal (x.uncovered.map .str)))

def pairVal (x : Name × Name) : Val :=
  .app (.app (.app (.app (.const ``Prod.mk) .unread) .unread) (.name x.1)) (.name x.2)

def proofsVal (pr : Proofs) : Val :=
  .app (.app (.const ``Fvdep.Registry.Types.V1.Proofs.mk) (listVal (pr.obligations.map pairVal)))
    (optVal .name pr.compat)

/-- The value of the constant `c` (from the observations), read as a list of `f` through registry
module `reg`, = `vs`. -/
def ListAt (F : Facts) (reg : Name) (f : Form) (c : Name) (vs : List Val) : Prop :=
  ∃ d e,
    F.decls.find? (·.name == c) = some d ∧
      d.kind = .defn ∧ d.value = some e ∧ Denotes F reg (.list f) e [] [c] (listVal vs)

/-- U10 R4: the preview registry module is among the observed modules. -/
def PreviewPresent (F : Facts) : Prop := ∃ m ∈ F.modules, m.name = `FvdepPreview.Registry

/-- C2 + U10 R4: the registry's lists = `r`, each read from its constant — `modules`, `profiles`,
`notices` + `removed` through `Fvdep.Registry`; the preview `profiles` through
`FvdepPreview.Registry` when that module is present, else none. -/
def RegistryDenotes (F : Facts) (r : Lists) : Prop :=
  ListAt F `Fvdep.Registry (.entry moduleFormSpec) `Fvdep.Registry.modules
      (r.entries.map entryVal) ∧
    ListAt F `Fvdep.Registry (.entry profileFormSpec) `Fvdep.Registry.profiles
      (r.profiles.map profileVal) ∧
    (PreviewPresent F ∧
        ListAt F `FvdepPreview.Registry (.entry profileFormSpec) `FvdepPreview.Registry.profiles
          (r.previews.map profileVal) ∨
      ¬PreviewPresent F ∧ r.previews = []) ∧
    ListAt F `Fvdep.Registry noticeFormSpec `Fvdep.Registry.notices (r.notices.map noticeVal) ∧
    ListAt F `Fvdep.Registry removedFormSpec `Fvdep.Registry.removed (r.removed.map removedVal)

/-- C5: the proof registry constant `c` denotes `pr` (read through `Fvdep.Registry`). -/
def ProofsAt (F : Facts) (c : Name) (pr : Proofs) : Prop :=
  ∃ d e,
    F.decls.find? (·.name == c) = some d ∧
      d.kind = .defn ∧
      d.value = some e ∧ Denotes F `Fvdep.Registry proofsFormSpec e [] [c] (proofsVal pr)

/-- An entry reference's record, its annotation dropped (written apart from `Val.payload`). -/
def payloadS : Val → Val
  | .entry _ v => v
  | v => v

/-- U10 R4 + U4 C-registry: the certificate's selection, written apart — the root `modules` +
`profiles` lists' records (entry annotations dropped), the preview `profiles` list's records exactly
when its module is observed (`previews = some`), `notices`, `removed`, in that order, each with its
list constant + element form. -/
def certificateS (r : RawLists) : List (Name × Form × List Val) :=
  [(`Fvdep.Registry.modules, moduleFormSpec, r.modules.map payloadS),
      (`Fvdep.Registry.profiles, profileFormSpec, r.profiles.map payloadS)] ++
    (match r.previews with
    | some vs => [(`FvdepPreview.Registry.profiles, profileFormSpec, vs.map payloadS)]
    | none => []) ++
    [(`Fvdep.Registry.notices, noticeFormSpec, r.notices),
      (`Fvdep.Registry.removed, removedFormSpec, r.removed)]

end FvdepAudit.Registry.Spec
