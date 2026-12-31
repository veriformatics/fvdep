import FvdepCore.Admit.Observe
import Tests.JudgeX

/-! ## U7 B4a: the observation documents, intake + join -/

namespace ObserveT

open Lean FvdepCore.Admit FvdepCore.Index.Registry FvdepCore.Index.Rules

def qs : Questions :=
  { names := [`Nat.add, .num `x 3, .str (.num .anonymous 7) "y", `«end».«def»]
    abi := [(`Fvdep.Abi.V1_0_0.encoder, `S.encode)]
    compat := [(`S2.f, `S1.f)]
    certificate := [(`Fvdep.Registry.notices, [.const `List.nil 1, .const `N 0, .app 0 1])]
    records := [`T.Module] }

def an : NameAnswer :=
  { module := `Init.Prelude
    kind := .defn
    safety := .safe
    implementedBy := false
    isExtern := true
    isNoncomputable := false
    companion := some (`M, .defn, .partial) }

def as (d : String := "ab") : Answers :=
  { request := d
    names := [some an, none, some { an with companion := none }, none]
    abi := [.bytes]
    compat := [some true]
    certificate := [false]
    records := [some ["id", "version"]] }

def bytesOf (s : String) : ByteArray := s.toUTF8

def cases : List (String × (Unit → Bool)) :=
  [("observe: the questions + answers read back exactly (numeric + keyword name components)",
      fun _ =>
      qs.ok && readQuestions (FvdepCore.Json.print qs.toJson) == some qs && (as).ok &&
        readAnswers (FvdepCore.Json.print (as).toJson) == some (as)),
    ("observe: another spelling, a member more or another format is refused", fun _ =>
      let t := String.fromUTF8! (FvdepCore.Json.print (as).toJson)
      readAnswers (bytesOf (" " ++ t)) == none &&
        readAnswers (bytesOf (t.replace "\"request\"" "\"zrequest\"")) == none &&
        readAnswers (bytesOf (t.replace "fvdep/observe/1" "fvdep/observe/2")) == none &&
        readAnswers (bytesOf (t.replace "\"defn\"" "\"def\"")) == none &&
        readQuestions (bytesOf (String.fromUTF8! (FvdepCore.Json.print qs.toJson) ++ "\n")) ==
          none &&
        nameOf (.arr [.str "a", .int (-1)]) == none &&
        nameOf (.arr [.null]) == none &&
        nameOf (.arr [.str "a", .int 3]) == some (.num `a 3)),
    ("observe: a certificate literal's table denotes it; a form outside the subset has none",
      fun _ =>
      let lit := listLiteral noticeForm []
      (match table lit with
        | some ns => literal ns == some lit
        | none => false) &&
        table (.bvar 0) == none &&
        table (.const `c [.succ .zero]) == none &&
        literal [.app 0 0] == none &&
        literal [] == none),
    ("observe: the intake binds the digest + one answer per question, in that order", fun _ =>
      let b := FvdepCore.Json.print (as).toJson
      (match observeRead qs "ab" b with
        | .ok a => a == as
        | .error _ => false) &&
        (match observeRead qs "cd" b with
        | .error .digest => true
        | _ => false) &&
        (match observeRead { qs with names := qs.names.take 3 } "ab" b with
        | .error (.count "name" 3 4) => true
        | _ => false) &&
        (match observeRead { qs with abi := [] } "ab" b with
        | .error (.count "ABI" 0 1) => true
        | _ => false) &&
        (match
          observeRead
            { qs with
              names := qs.names.take 3, abi := [] }
            "ab" b with
        | .error (.count "name" 3 4) => true
        | _ => false) &&
        (match observeRead qs "ab" (bytesOf "{}") with
        | .error .malformed => true
        | _ => false)),
    ("observe: V5's class by V5's own criterion + its facts slot", fun _ =>
      AbiType.classOf (some bytesFn) == .bytes && AbiType.classOf (some bytesOptFn) == .bytesOpt &&
        AbiType.classOf (some (.sort .zero)) == .other &&
        AbiType.classOf none == .illTyped &&
        AbiType.classOf
            (some (.forallE `x (.const ``ByteArray []) (.const ``ByteArray []) .implicit)) ==
          .bytes &&
        (AbiType.toFacts .other).isSome &&
        (AbiType.toFacts .illTyped).isNone),
    ("observe: the join — e1's types + values, O's origins + marks, a companion, the slots; a " ++
        "missing answer or another kind = the observation's fault",
      fun _ =>
      match JudgeX.tbl JudgeX.e1Fn with
      | none => false
      | some t =>
        let ns := e1Names t
        let ans (k : DKind) (c : Option (Name × DKind × DSafety)) : NameAnswer :=
          { an with
            kind := k, companion := c, module := `Fvdep.X }
        let q : Questions := { qs with names := ns }
        let a : Answers :=
          { as with
            names :=
              [some (ans .axiom none), some (ans .defn (some (`M, .defn, .partial))),
                some (ans .defn none)] }
        ns == [`T, `spec, `impl] &&
          (match observed t q a [] ["e"] with
          | .ok o =>
            o.facts.decls.map (·.name) == [`T, `spec, `impl, .str `spec "_unsafe_rec"] &&
              o.facts.decls.all (·.module != .anonymous) &&
              (o.facts.decls.find? (·.name == `spec)).any (·.value.isSome) &&
              o.facts.abiType.length == 1 &&
              o.facts.specDefeq.length == 1 &&
              o.fields == [(`T.Module, some ["id", "version"])] &&
              o.certified == [(`Fvdep.Registry.notices, false)] &&
              o.facts.entryFiles == ["e"]
          | .error _ => false) &&
          (match observed t q { a with compat := [none] } [] [] with
          | .ok o => o.facts.specDefeq.isEmpty
          | .error _ => false) &&
          (match observed t q { a with names := [none, none, none] } [] [] with
          | .error w => w.startsWith "the observation lacks T"
          | .ok _ => false) &&
          (match observed t q { a with names := [some (ans .defn none), none, none] } [] [] with
          | .error w => w == "the observation disagrees with the export on T's kind"
          | .ok _ => false)),
    ("observe: B5's join puts the real rows first + drops a synthetic companion a real row " ++
        "names (reviewer-26 J11-2)",
      fun _ =>
      let d (n m : Name) : FvdepCore.Index.Registry.Decl :=
        { name := n
          module := m
          kind := .defn
          value := none
          type := .sort .zero
          levelParams := []
          safety := .safe
          implementedBy := false
          isExtern := false
          isNoncomputable := false }
      let u : Name := .str `b "_unsafe_rec"
      (withCompanions [d `a `M, d u `M] [d u `S, d `c `S]).map (fun x => (x.name, x.module)) ==
        [(`a, `M), (u, `M), (`c, `S)])]

end ObserveT
