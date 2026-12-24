import FvdepAudit.Admit.Run.Spec

/-! The plan's pure helpers = their statements written apart (`FvdepAudit.Admit.Run.Spec`): B10's
overlap, B2's projections + digest, B4's guessed modules + countdowns + candidate roots + name
bound,
B5's declaration countdown + pipeline + the base's subjects, B6's statements + map, B7's key,
stages, first stop + verdicts, the texts. -/

namespace FvdepAudit.Admit.Run.Proof

open Lean FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepCore.Evidence FvdepCore.Judge
open FvdepCore.Export FvdepCore.Index FvdepCore.Index.Registry FvdepCore.Index.Rules
open FvdepCore.Index.Statuses FvdepAudit.Admit.Run.Spec
open FvdepCore.Index.Command (uncertified)
open FvdepCore.Index.Assemble (assemble)
open FvdepCore.Oracle (Cause)

/-! ## Texts -/

theorem lines_eq (ms : List String) :
    FvdepCore.Index.Command.lines ms = FvdepAudit.Index.Command.Spec.Out ms := rfl

theorem codeWord_eq : codeWord = word := by
  funext c
  cases c <;> rfl

theorem infraLine_eq (c : Code) (d : String) : infraLine c d = infraMsg c d := by
  unfold infraLine infraMsg
  rw [codeWord_eq]
  rfl

theorem causeLine_eq (c : Cause) : causeLine c = causeMsg c := by
  unfold causeLine causeMsg
  rw [infraLine_eq]

theorem infraStop_eq (c : Infra) (d : String) :
    FvdepCore.Workflow.Stop.infra (FvdepCore.Workflow.publicOf c) d = infraStopS c d := by
  cases c <;> rfl

theorem causeStop_eq (c : Cause) : causeStop c = causeStopS c := infraStop_eq _ _

theorem ioStop_eq (d : String) : ioStop d = ioStopS d := infraStop_eq .io d

theorem refusedLine_eq (s r : String) : refusedLine s r = refusedMsg s r := rfl

theorem internal_eq (what : String) : FvdepCore.Index.Command.internal what = kindMsg what := rfl

/-! ## B10 -/

theorem comps_eq (p : String) :
    (p.splitOn "/").filter (· != "") = FvdepAudit.Admit.Run.Spec.comps p := by
  unfold FvdepAudit.Admit.Run.Spec.comps
  congr 1

theorem inside_eq (a b : String) :
    inside a b =
      decide (FvdepAudit.Admit.Run.Spec.comps b <+: FvdepAudit.Admit.Run.Spec.comps a) := by
  simp only [inside, comps_eq]
  exact Bool.eq_iff_iff.mpr (by simp [List.isPrefixOf_iff_prefix])

theorem overlap_eq (d : Dest) : overlap d = overlapS d := by
  simp only [overlap, overlapS, inside_eq]

/-! ## B2 -/

theorem rootOf_eq (m : String) : rootOf m = firstComp m := by
  unfold rootOf firstComp
  rfl

theorem phase1_eq (ms : List (String × String × ByteArray)) : phase1 ms = proj1S ms := by
  simp only [phase1, proj1S, rootOf_eq]
  congr 1

theorem phase2_eq (ms : List (String × String × ByteArray)) : phase2 ms = proj2S ms := by
  simp only [phase2, proj2S, rootOf_eq]
  congr 1

theorem paths1_eq (ms : List (String × String × ByteArray)) : paths1 ms = paths1S ms := by
  simp only [paths1, paths1S, rootOf_eq]
  congr 1

theorem paths2_eq (ms : List (String × String × ByteArray)) : paths2 ms = paths2S ms := by
  simp only [paths2, paths2S, rootOf_eq]
  congr 1

/-- U7 B2 `sigmaPreserves` (reviewer-27 A19): Σ's modules keep each captured (path, bytes) in path
order — the bytes every consumer's projection reads are the captured ones; each module's spelling =
`moduleOfPath` of its path (C1's grammar, shared with the code — reviewer-27 A19-2). -/
theorem sigma_preserves (s : Sigma) (ms : List (String × String × ByteArray))
    (h : sigmaModules s = .ok ms) :
    ms.map (fun x => (x.1, x.2.2)) = s.files ∧ ∀ x ∈ ms, moduleOfPath x.1 = some x.2.1 := by
  unfold sigmaModules at h
  generalize s.files = fs at h ⊢
  induction fs generalizing ms with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  | cons f fs ih =>
    simp only [List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases hm : moduleOfPath f.1 with
    | none => simp [hm] at h
    | some m =>
      simp only [hm] at h
      split at h
      · cases h
      · rename_i rest hr
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨h1, h2⟩ := ih rest hr
        refine ⟨by simp [h1], ?_⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hm
        · exact h2 x hx

theorem sigmaDigest_eq (h : ByteArray → String) (s : Sigma) : sigmaDigest h s = sigmaDigestS h s :=
  rfl

/-! ## B4 -/

theorem privateModule_eq : privateModule? = privateS := by
  funext n
  induction n with
  | anonymous => rfl
  | str _ _ ih => exact ih
  | num _ k _ => cases k <;> rfl

theorem guessedModule_eq : guessedModule = guessS := by
  funext es n
  unfold guessedModule guessS
  rw [privateModule_eq]
  rfl

theorem provisionalFacts_eq (t : Tables) (mods : List ModFacts) :
    provisionalFacts t mods = provisionalS t mods := by
  unfold provisionalFacts provisionalS
  rw [guessedModule_eq]

theorem find_overBudget (k : Nat) (F : Facts) (cs : List (Name × Name)) :
    ((cs.find? fun x => (defValue? F x.1).any fun v => (withinF F x.2 k v [] [x.1]).isNone).map
        (·.1)) =
      overBudget k F cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨c, reg⟩ := c
    simp only [List.find?_cons, overBudget]
    cases hv : defValue? F c with
    | none => simp [ih]
    | some v =>
      cases hw : withinF F reg k v [] [c] with
      | none => simp [hw]
      | some n => simp [hw, ih]

theorem budgetedRaw_eq (k : Nat) (F : Facts) : budgetedRaw k F = readS k F := by
  unfold budgetedRaw readS
  rw [show registryLists F = listsS F from rfl, ← find_overBudget]
  cases
    (listsS F).find? fun x =>
      (defValue? F x.1).any fun v => (withinF F x.2 k v [] [x.1]).isNone with
  | none => cases readRaw F <;> rfl
  | some c => rfl

/-- The first occurrences by key, recursively (the plan's `dedupRoots` + `dedupStr` shape). -/
def dedupK {α β : Type} [BEq β] (key : α → β) : List α → List α
  | [] => []
  | x :: xs => x :: (dedupK key xs).filter fun y => key y != key x

theorem dedupK_filter {α β : Type} [BEq β] [LawfulBEq β] (key : α → β) (q : β → Bool)
    (xs : List α) :
    dedupK key (xs.filter fun y => q (key y)) = (dedupK key xs).filter fun y => q (key y) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hq : q (key x) = true
    · simp only [List.filter_cons, hq, ↓reduceIte, dedupK, ih, List.filter_filter]
      congr 1
      apply List.filter_congr
      intro y _
      exact Bool.and_comm _ _
    · simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte, dedupK, ih,
        List.filter_filter]
      apply List.filter_congr
      intro y _
      by_cases hy : q (key y) = true
      · have hne : (key y != key x) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro he
          exact hq (he ▸ hy)
        simp [hy, hne]
      · simp [hy]

theorem fold_dedupK {α β : Type} [BEq β] [LawfulBEq β] (key : α → β) (xs acc : List α) :
    xs.foldl (fun acc x => if acc.any (fun y => key y == key x) then acc else acc ++ [x]) acc =
      acc ++ dedupK key (xs.filter fun y => !acc.any fun z => key z == key y) := by
  induction xs generalizing acc with
  | nil => simp [dedupK]
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases ha : acc.any (fun y => key y == key x) = true
    · simp only [ha, ↓reduceIte, ih, List.filter_cons, Bool.not_true, Bool.false_eq_true]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, ih, List.filter_cons, Bool.not_false, dedupK,
        List.append_assoc, List.cons_append, List.nil_append]
      congr 1
      congr 1
      have hq :
        (xs.filter fun y => !(acc ++ [x]).any fun z => key z == key y) =
          (xs.filter fun y => !acc.any fun z => key z == key y).filter fun y =>
            (fun b => b != key x) (key y) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro y _
        simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, Bool.not_or]
        by_cases h : key x = key y
        · have h1 : (key x == key y) = true := by
            rw [h]
            exact beq_self_eq_true _
          have h2 : (key y != key x) = false := by
            rw [h]
            simp
          simp [h1, h2]
        · have h1 : (key x == key y) = false := by simpa using h
          have h2 : (key y != key x) = true := by
            simp only [bne_iff_ne, ne_eq]
            exact fun e => h e.symm
          simp [h1, h2, Bool.and_comm]
      rw [hq, dedupK_filter key (fun b => b != key x)]

theorem dedupRoots_eq (xs : List (String × Name)) : dedupRoots xs = firstEach xs := by
  have hk : dedupRoots xs = dedupK (·.2) xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [dedupRoots, dedupK, ih]
  rw [hk]
  unfold firstEach
  rw [fold_dedupK (·.2) xs []]
  simp only [List.any_nil, Bool.not_false, List.nil_append]
  rw [List.filter_eq_self.mpr fun _ _ => rfl]

theorem contains_any (acc : List String) (x : String) :
    acc.contains x = acc.any fun y => id y == id x := by
  induction acc with
  | nil => rfl
  | cons a acc ih =>
    simp only [List.contains_cons, List.any_cons, id, ih]
    rw [show (x == a) = (a == x) from
        Bool.eq_iff_iff.mpr
          ⟨fun e => beq_iff_eq.mpr (beq_iff_eq.mp e).symm, fun e =>
            beq_iff_eq.mpr (beq_iff_eq.mp e).symm⟩]

theorem dedupStr_eq (xs : List String) : dedupStr xs = firstStr xs := by
  have hk : dedupStr xs = dedupK id xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [dedupStr, dedupK, ih, id]
  have hf :
    firstStr xs =
      xs.foldl (fun acc x => if acc.any (fun y => id y == id x) then acc else acc ++ [x]) [] := by
    unfold firstStr
    congr 1
    funext acc x
    rw [contains_any]
  rw [hk, hf, fold_dedupK id xs []]
  simp only [List.any_nil, Bool.not_false, List.nil_append]
  rw [List.filter_eq_self.mpr fun _ _ => rfl]

theorem candidateRoots_eq (r : RawLists) : candidateRoots r = candS r := by
  unfold candidateRoots candS
  rw [dedupRoots_eq]
  rfl

theorem firstBadName_eq (acc : Nat) (xs : List (String × Name)) :
    firstBadName acc xs = badS acc xs := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨s, n⟩ := x
    simp only [firstBadName, badS, argvOf, ih]
    by_cases hp : FvdepCore.Package.Grammar.isPlainName n = true
    · by_cases hb : acc + (dotted n).utf8ByteSize + 1 ≤ 1048576
      · have hn : ¬1048576 < acc + ((dotted n).utf8ByteSize + 1) := by omega
        simp [hp, hn, Nat.add_assoc]
      · have hn : 1048576 < acc + ((dotted n).utf8ByteSize + 1) := by omega
        simp [hp, hb, hn]
    · simp [Bool.eq_false_iff.mpr hp]

theorem missingRoot_eq : missingRoot = missingS := by
  funext is rs l
  unfold missingRoot missingS
  cases l.bind (FvdepCore.Phase.rootAt is rs) <;> rfl

theorem roots1_eq (cands : List Name) : roots1 cands = roots1S cands := by
  unfold roots1 roots1S
  rw [dedupStr_eq]
  rfl

theorem roots2_eq (ts : List Name) : roots2 ts = roots2S ts := by
  unfold roots2 roots2S
  rw [dedupStr_eq]

/-! ## B5 -/

theorem modFactsOf_eq (ms : List (String × String × ByteArray))
    (fmods : List (String × List String)) : modFactsOf ms fmods = modFactsS ms fmods := by
  simp only [modFactsOf, modFactsS, rootOf_eq]

/-- U10 B1: one profile operation's names = `opNamesS`. -/
theorem opRoots_eq (l : Lists) (o : ProfileOp) : opRoots l o = opNamesS l o := by
  unfold opRoots opNamesS opConsts
  simp only [List.map_append, List.map_cons, List.map_nil, List.flatMap_def, List.map_flatten,
    List.map_map, Function.comp_def, subject]
  cases l.entries.find? fun e => e.id ++ "@" ++ e.version == o.contract <;> rfl

/-- U10 B1: the profiles' candidate roots = `profileRootsS`. -/
theorem profileRoots_eq (r : RawLists) : profileRoots r = profileRootsS r := by
  have ho : opRoots (Lists.ofRaw r) = opNamesS (Lists.ofRaw r) := funext (opRoots_eq _)
  unfold profileRoots profileRootsS
  simp only [ho, subject]
  cases (Lists.ofRaw r).profiles ++ (Lists.ofRaw r).previews with
  | nil => rfl
  | cons p ps =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- U10 B1: e1's candidate roots = the spec's. -/
theorem cands_eq (prov : RawLists) (fmods : List (String × List String)) :
    dedupRoots
        (candidateRoots prov ++ (previewRoots fmods).map ("library", ·) ++ profileRoots prov) =
      cands1S prov fmods := by
  rw [dedupRoots_eq, candidateRoots_eq, profileRoots_eq]
  rfl

/-- U10-D: Facts₁'s profile observations from Σ = `withFilesS`. -/
theorem withFiles_eq (ms : List (String × String × ByteArray)) (o : Observed) :
    withFiles ms o = withFilesS ms o := by
  unfold withFiles withFilesS profileFilesOf algebraOf profileTrees
    FvdepCore.Package.Algebra.algebraPath
  simp only [List.any_cons, List.any_nil, Bool.or_false]
  cases ms.find? fun x => x.1 == "Fvdep/Profile/V1_0_0.lean" <;> rfl

theorem entryFilesOf_eq (ms : List (String × String × ByteArray)) :
    entryFilesOf ms = entryFilesS ms := rfl

theorem withinTree_eq (k : Nat) (e : Expr) :
    withinTree k e = if treeSize e ≤ k then some (k - treeSize e) else none := by
  induction e generalizing k with
  | app f a ihf iha =>
    cases k with
    | zero => simp [withinTree, treeSize]
    | succ k =>
      simp only [withinTree, treeSize, ihf]
      by_cases hf : treeSize f ≤ k
      · simp only [hf, ↓reduceIte, iha]
        by_cases ha : treeSize a ≤ k - treeSize f
        · have h3 : treeSize f + treeSize a + 1 ≤ k + 1 := by omega
          simp only [ha, h3, ↓reduceIte, Option.some.injEq]
          omega
        · have h3 : ¬treeSize f + treeSize a + 1 ≤ k + 1 := by omega
          simp only [ha, h3, ↓reduceIte]
      · have h3 : ¬treeSize f + treeSize a + 1 ≤ k + 1 := by omega
        simp only [hf, h3, ↓reduceIte]
  | lam _ f a _ ihf iha =>
    cases k with
    | zero => simp [withinTree, treeSize]
    | succ k =>
      simp only [withinTree, treeSize, ihf]
      by_cases hf : treeSize f ≤ k
      · simp only [hf, ↓reduceIte, iha]
        by_cases ha : treeSize a ≤ k - treeSize f
        · have h3 : treeSize f + treeSize a + 1 ≤ k + 1 := by omega
          simp only [ha, h3, ↓reduceIte, Option.some.injEq]
          omega
        · have h3 : ¬treeSize f + treeSize a + 1 ≤ k + 1 := by omega
          simp only [ha, h3, ↓reduceIte]
      · have h3 : ¬treeSize f + treeSize a + 1 ≤ k + 1 := by omega
        simp only [hf, h3, ↓reduceIte]
  | forallE _ f a _ ihf iha =>
    cases k with
    | zero => simp [withinTree, treeSize]
    | succ k =>
      simp only [withinTree, treeSize, ihf]
      by_cases hf : treeSize f ≤ k
      · simp only [hf, ↓reduceIte, iha]
        by_cases ha : treeSize a ≤ k - treeSize f
        · have h3 : treeSize f + treeSize a + 1 ≤ k + 1 := by omega
          simp only [ha, h3, ↓reduceIte, Option.some.injEq]
          omega
        · have h3 : ¬treeSize f + treeSize a + 1 ≤ k + 1 := by omega
          simp only [ha, h3, ↓reduceIte]
      · have h3 : ¬treeSize f + treeSize a + 1 ≤ k + 1 := by omega
        simp only [hf, h3, ↓reduceIte]
  | letE _ t v b _ iht ihv ihb =>
    cases k with
    | zero => simp [withinTree, treeSize]
    | succ k =>
      simp only [withinTree, treeSize, iht]
      by_cases ht : treeSize t ≤ k
      · simp only [ht, ↓reduceIte, ihv]
        by_cases hv : treeSize v ≤ k - treeSize t
        · simp only [hv, ↓reduceIte, ihb]
          by_cases hb : treeSize b ≤ k - treeSize t - treeSize v
          · have h3 : treeSize t + treeSize v + treeSize b + 1 ≤ k + 1 := by omega
            simp only [hb, h3, ↓reduceIte, Option.some.injEq]
            omega
          · have h3 : ¬treeSize t + treeSize v + treeSize b + 1 ≤ k + 1 := by omega
            simp only [hb, h3, ↓reduceIte]
        · have h3 : ¬treeSize t + treeSize v + treeSize b + 1 ≤ k + 1 := by omega
          simp only [hv, h3, ↓reduceIte]
      · have h3 : ¬treeSize t + treeSize v + treeSize b + 1 ≤ k + 1 := by omega
        simp only [ht, h3, ↓reduceIte]
  | mdata _ b ih =>
    cases k with
    | zero => simp [withinTree, treeSize]
    | succ k =>
      simp only [withinTree, treeSize, ih]
      by_cases hb : treeSize b ≤ k
      · have h3 : treeSize b + 1 ≤ k + 1 := by omega
        simp only [hb, h3, ↓reduceIte, Option.some.injEq]
        omega
      · have h3 : ¬treeSize b + 1 ≤ k + 1 := by omega
        simp only [hb, h3, ↓reduceIte]
  | proj _ _ b ih =>
    cases k with
    | zero => simp [withinTree, treeSize]
    | succ k =>
      simp only [withinTree, treeSize, ih]
      by_cases hb : treeSize b ≤ k
      · have h3 : treeSize b + 1 ≤ k + 1 := by omega
        simp only [hb, h3, ↓reduceIte, Option.some.injEq]
        omega
      · have h3 : ¬treeSize b + 1 ≤ k + 1 := by omega
        simp only [hb, h3, ↓reduceIte]
  | _ =>
    cases k with
    | zero => simp [withinTree, treeSize]
    | succ k => simp [withinTree, treeSize]

theorem withinTree_none (k : Nat) (e : Expr) :
    (withinTree k e).isNone = decide (k < treeSize e) := by
  rw [withinTree_eq]
  by_cases h : treeSize e ≤ k
  · simp [h, Nat.not_lt.mpr h]
  · simp [h, Nat.lt_of_not_le h]

theorem largeDecl_eq (k : Nat) (F : Facts) : largeDecl k F = largeS k F := by
  unfold largeDecl largeS
  congr 1
  congr 1
  funext d
  rw [withinTree_none]
  cases d.value with
  | none => simp
  | some v => simp [withinTree_none]

theorem foundStop_eq (f : Found) : foundStop f = foundS f := by
  obtain ⟨s, v⟩ := f
  cases v <;> rfl

theorem candidateIndex_eq (k : Nat) (h : ByteArray → String) (tc : String) (o : Observed)
    (prov : RawLists) :
    candidateIndex k h tc o prov =
      (largeS k o.facts).elim (candidateS k h tc o prov) fun c =>
        .error
          (.refused "library"
            (toString c ++ " passes its decode budget of " ++ toString k ++ " nodes")) := by
  rw [← largeDecl_eq]
  unfold candidateIndex candidateS
  rw [budgetedRaw_eq]
  cases largeDecl k o.facts with
  | some c => rfl
  | none =>
    simp only
    cases readS k o.facts with
    | error rf => cases rf <;> rfl
    | ok r =>
      simp only [sameRaw]
      by_cases hs :
        (r.modules == prov.modules && r.profiles == prov.profiles && r.previews == prov.previews &&
            r.notices == prov.notices &&
            r.removed == prov.removed) =
          true
      · simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases uncertified o r with
        | some c => rfl
        | none =>
          simp only
          cases validate o.facts (Lists.ofRaw r) with
          | some f => simp [foundStop_eq]
          | none =>
            simp only
            cases assemble o.facts o.axioms (Lists.ofRaw r) tc h with
            | error f => simp [foundStop_eq]
            | ok vw =>
              obtain ⟨v, w⟩ := vw
              simp only
              cases IndexFile.ofJson v with
              | error e => rfl
              | ok i =>
                simp only
                cases encodeIndex i with
                | error e => rfl
                | ok b =>
                  simp only [FvdepCore.Index.Command.indexCap, capText]
                  by_cases hb : b.size ≤ 1048576
                  · simp [hb]
                  · simp only [hb, ↓reduceIte]
                    rfl
      · simp only [Bool.not_eq_true] at hs
        simp only [hs, Bool.not_false, ↓reduceIte]
        rfl

theorem baseStops_eq (i : IndexFile) (oid : String) (bi : Option IndexFile) :
    baseStops i oid bi =
      (History.history (.ok (some i)) ⟨oid, bi.map .ok⟩ []).map fun l =>
        (subjectS l, l.render) := by
  unfold baseStops
  congr 1

/-! ## B6 + B7 -/

theorem statementsOf_eq (l : Lists) (e : Registry.Entry) : statementsOf l e = stmtsS l e := rfl

theorem theoremOf_eq (p : Proofs) (s : Stmt) : theoremOf p s = theoremS p s := by
  cases s with
  | prop o =>
    simp only [theoremOf, theoremS]
    cases p.obligations.filter (·.1 == o) with
    | nil => rfl
    | cons x xs => cases xs <;> rfl
  | compat _ _ => rfl

theorem theoremsOf_go (p : Proofs) :
    ∀ (ss : List Stmt) (used prior : List Name),
      (∀ x, x ∈ used ↔ x ∈ prior) → theoremsOf p ss used = theoremsS.go p prior ss := by
  intro ss
  induction ss with
  | nil =>
    intro _ _ _; rfl
  | cons s ss ih =>
    intro used prior hm
    cases s with
    | prop o =>
      simp only [theoremsOf, theoremsS.go, theoremOf_eq]
      cases theoremS p (.prop o) with
      | error m => rfl
      | ok t =>
        by_cases h : t ∈ prior
        · have hu : used.contains t = true := List.contains_iff_mem.mpr ((hm t).mpr h)
          simp only [hu, h, ↓reduceIte]
        · have hu : used.contains t = false := by
            cases hc : used.contains t with
            | false => rfl
            | true => exact absurd ((hm t).mp (List.contains_iff_mem.mp hc)) h
          have hm' : ∀ x, x ∈ t :: used ↔ x ∈ prior ++ [t] := fun x => by
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, hm]
            exact Or.comm
          simp only [hu, h, Bool.false_eq_true, ↓reduceIte, ih (t :: used) (prior ++ [t]) hm']
          cases theoremsS.go p (prior ++ [t]) ss <;> rfl
    | compat tg old =>
      simp only [theoremsOf, theoremsS.go, theoremOf_eq]
      cases theoremS p (.compat tg old) with
      | error m => rfl
      | ok t =>
        simp only [ih used prior hm]
        cases theoremsS.go p prior ss <;> rfl

theorem mapping_eq (k : Nat) (F : Facts) (P : Name) (ss : List Stmt) :
    mapping k F P ss = mappingS k F P ss := by
  unfold mapping mappingS
  cases defValue? F P with
  | none => rfl
  | some v =>
    simp only [Option.isNone_iff_eq_none]
    split
    · rfl
    · cases readProofs F P with
      | error _ => rfl
      | ok p =>
        simp only [theoremsOf_go p ss [] [] (fun _ => Iff.rfl), theoremsS]
        cases theoremsS.go p [] ss <;> rfl

theorem ignoredCompat_eq (s : String) (ss : List Stmt) (p : Proofs) :
    (ignoredCompat s ss p).toList = warnS s ss p := by
  unfold ignoredCompat warnS
  cases p.compat with
  | none => rfl
  | some t =>
    by_cases hc : ss.any Stmt.isCompat = true
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.toList_some]
      rfl

theorem keyOf_eq (h : ByteArray → String) (p : VProfile) (c : Ctx) (e : Registry.Entry)
    (sc : Digest) (t : Name) (st : Stmt) :
    ((keyBase h p c sc).bind fun b => keyOf h b e t (templateOf e.spec t st)) =
      keyS h p c e sc t st := by
  unfold keyBase keyOf keyS
  cases FvdepCore.Ids.Commit.parse (String.ofList (c.digest.toList.take 40)) with
  | none => rfl
  | some lib =>
    simp only [Option.bind, Bind.bind, paths1_eq, paths2_eq]
    cases FvdepCore.Ids.ModuleId.parse e.id with
    | none => rfl
    | some m =>
      cases FvdepCore.Ids.EntryVersion.parse e.version with
      | none => rfl
      | some v => cases st <;> rfl

theorem isInfra_eq : Admit.Outcome.isInfra = infraS := by
  funext o
  cases o <;> rfl

theorem isRefused_eq : Admit.Outcome.isRefused = refusedS := by
  funext o
  cases o <;> rfl

theorem kernelObs_eq : kernelObs = kernelObsS := by
  funext d2 k r
  cases r <;> rfl

theorem preOf_eq (p : VProfile) (d1 d2 : Digest) (w1 : View) (t2 : Except Export.Refusal Tables) :
    preOf p d1 d2 w1 (t2.map viewOf) = preS p d1 d2 w1 t2 := by
  funext r
  unfold preOf preS
  cases t2 <;> rfl

theorem preAll_eq (f : Request → Pre) (items : List Admit.Item) :
    preAll f items =
      ((items.map fun y => (y.1, f y.2)).find? fun y => !y.2.kernels).elim
        (.ok (items.map fun y => (y.1, f y.2))) .error := by
  induction items with
  | nil => rfl
  | cons x xs ih =>
    simp only [preAll, List.map_cons, List.find?_cons]
    by_cases hk : (f x.2).kernels = true
    · simp only [hk, ↓reduceIte, Bool.not_true, ih]
      cases (xs.map fun y => (y.1, f y.2)).find? fun y => !y.2.kernels <;> rfl
    · simp [hk]

theorem verdict_eq (s : String) (d1 d2 : Digest) (k : Option ChallengeKey) (pre : Pre)
    (ks : List (Kernel × KResult)) (extra : List Obs) (lines : List String) :
    verdict s d1 d2 k pre ks extra lines = outcomeS s k d1 d2 pre ks extra lines := by
  unfold verdict outcomeS
  cases k with
  | none => rfl
  | some
    key =>
    simp only [statementObs, judgeObs, obsS, outcomeOf, List.append_assoc, kernelObs_eq]
    cases result key _ <;> rfl

theorem judged_eq (s : String) (d1 d2 : Digest) (ps : List (Option ChallengeKey × Pre))
    (ks : List (Kernel × KResult)) (lines : List String) :
    judged s d1 d2 ps ks lines = verdictsS s d1 d2 ks lines ps := by
  unfold judged
  simp only [verdict_eq]
  induction ps with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findSome?_cons, verdictsS]
    cases houtcome : outcomeS s x.1 d1 d2 x.2 ks [] lines with
    | admitted _ =>
      simp only [Outcome.isAdmitted, ↓reduceIte]
      exact ih
    | refused _ _ _ => rfl
    | infra _ _ _ => rfl
    | preview _ _ _ => rfl
    | previewEmpty _ => rfl

theorem kresults_eq (ks : List (Kernel × Except (Infra × String) KernelStatus × String)) :
    kresults ks = kresS ks := by
  unfold kresults kresS
  congr 1
  funext x
  cases x.2.1 <;> rfl

theorem kernelLines_eq (ks : List (Kernel × Except (Infra × String) KernelStatus × String)) :
    kernelLines ks = klinesS ks := by
  unfold kernelLines klinesS
  induction ks with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    rcases x with ⟨k, r, l⟩
    cases r with
    | error e => simpa using ih
    | ok st => cases st <;> simp [ih]

/-! ## Profiles (U10 B1, B2) -/

theorem claimsOf_eq (pe : ProfileEntry) : FvdepCore.Admit.claimsOf pe = claimsS pe := by
  unfold FvdepCore.Admit.claimsOf claimsS opClaims
  rw [List.flatMap_def]

theorem carrier_eq (h : ByteArray → String) (pre : Bool) (pe : ProfileEntry) :
    carrier h pre pe = carrierS h pre pe := by
  unfold carrier carrierS FvdepCore.Index.Assemble.areaText
  rw [claimsOf_eq]

theorem previewRoot_eq : previewRoot = previewRootS := by
  funext n
  induction n with
  | anonymous => rfl
  | str p s ih =>
    cases p with
    | anonymous => rfl
    | str q t =>
      show Name.str (previewRoot (.str q t)) s = Name.str (previewRootS (.str q t)) s
      rw [ih]
    | num q k =>
      show Name.str (previewRoot (.num q k)) s = Name.str (previewRootS (.num q k)) s
      rw [ih]
  | num p k ih =>
    show Name.num (previewRoot p) k = Name.num (previewRootS p) k
    rw [ih]

theorem previewTheorems_go (p : Proofs) :
    ∀ (cs used prior : List Name),
      (∀ x, x ∈ used ↔ x ∈ prior) → previewTheorems p cs used = preTheoremsS.go p prior cs := by
  intro cs
  induction cs with
  | nil =>
    intro _ _ _; rfl
  | cons c cs ih =>
    intro used prior hm
    simp only [previewTheorems, preTheoremsS.go]
    cases hfl : p.obligations.filter (·.1 == c) with
    | nil =>
      simp only [ih used prior hm]
      cases preTheoremsS.go p prior cs <;> rfl
    | cons x rest =>
      cases rest with
      | nil =>
        simp only
        by_cases h : x.2 ∈ prior
        · have hu : used.contains x.2 = true := List.contains_iff_mem.mpr ((hm x.2).mpr h)
          simp only [hu, h, ↓reduceIte]
        · have hu : used.contains x.2 = false := by
            cases hc : used.contains x.2 with
            | false => rfl
            | true => exact absurd ((hm x.2).mp (List.contains_iff_mem.mp hc)) h
          have hm' : ∀ y, y ∈ x.2 :: used ↔ y ∈ prior ++ [x.2] := fun y => by
            simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, hm]
            exact Or.comm
          simp only [hu, h, Bool.false_eq_true, ↓reduceIte, ih (x.2 :: used) (prior ++ [x.2]) hm']
          cases preTheoremsS.go p (prior ++ [x.2]) cs <;> rfl
      | cons y ys => rfl

theorem previewMapping_eq (k : Nat) (F : Facts) (P : Name) (cs : List Name) :
    previewMapping k F P cs = preMappingS k F P cs := by
  unfold previewMapping preMappingS
  cases defValue? F P with
  | none => rfl
  | some v =>
    simp only [Option.isNone_iff_eq_none]
    split
    · rfl
    · cases readProofs F P with
      | error _ => rfl
      | ok p =>
        simp only [previewTheorems_go p cs [] [] (fun _ => Iff.rfl), preTheoremsS]
        cases preTheoremsS.go p [] cs <;> rfl

theorem claimResults_eq (f : Option ChallengeKey × Pre → Admit.Outcome) :
    ∀ ps : List (Name × Option (Option ChallengeKey × Pre)), claimResults f ps = resultsS f ps
  | [] => rfl
  | (c, none) :: rest => by
    simp only [claimResults, resultsS, claimResults_eq f rest]
    cases resultsS f rest <;> rfl
  | (c, some x) :: rest => by
    simp only [claimResults, resultsS, claimResults_eq f rest]
    cases f x with
    | admitted _ => cases resultsS f rest <;> rfl
    | refused _ _ _ => cases resultsS f rest <;> rfl
    | infra _ _ _ => rfl
    | preview _ _ _ => rfl
    | previewEmpty _ => rfl

theorem graphPassed_eq (os : List Obs) :
    os.any graphPassed = (os.filterMap graphS).contains true := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    cases o with
    | graph a b c => cases c <;> simp [graphPassed, graphS, ih]
    | _ => simpa [graphPassed, graphS] using ih

theorem stageReason_eq (pre : Pre) (o : Admit.Outcome) : stageReason pre o = reasonS pre o := by
  unfold stageReason reasonS
  cases o with
  | refused s r ds =>
    rw [graphPassed_eq]
    by_cases hc : (pre.obs.filterMap graphS).contains true = true
    · simp only [hc, ↓reduceIte]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      cases ds <;> rfl
  | _ => rfl

theorem withNegs_eq {α : Type} : @withNegs α = @keepNegsS α := by
  funext negs r
  rcases r with o | a
  · cases o <;> rfl
  · rfl

theorem negLine_eq : negLine = negS := by
  funext c o
  cases o <;> rfl

theorem publishWarnings_eq (l : Lists) (s : String) (pe : ProfileEntry) (proven : List Name) :
    publishWarnings l s pe proven = warnPubS l s pe proven := by
  unfold publishWarnings warnPubS currentPreS latestOf verLt opClaims
  rfl

theorem findSome_head {α β : Type} (f : α → Option β) :
    ∀ l : List α, l.findSome? f = (l.filterMap f).head?
  | [] => rfl
  | a :: l => by
    simp only [List.findSome?_cons, List.filterMap_cons]
    cases f a with
    | none => exact findSome_head f l
    | some b => rfl

theorem idle_eq (l : Lists) (t : Plan.Target) : t.idle l = idleS l t := by
  cases t with
  | op e =>
    simp only [Plan.Target.idle, idleS, statementsOf_eq, subject]
    by_cases h : stmtsS l e = [] <;> simp [h]
  | pub pe =>
    simp only [Plan.Target.idle, idleS, claimsOf_eq, subject]
    cases claimsS pe <;> rfl
  | pre pe =>
    simp only [Plan.Target.idle, idleS, subject]
    cases pe.operations <;> rfl

theorem targets_eq : Plan.targets = targetsS := rfl

/-- U10 B1 `profileKey`: a profile claim's key = `keyS` over the carrier + the entry's own C4
digest. -/
theorem profileKey_eq (h : ByteArray → String) (p : VProfile) (c : Ctx) (pre : Bool)
    (pe : ProfileEntry) (t cl : Name) :
    ((keyBase h p c (h (FvdepCore.Index.Assemble.profileFrame c.facts pe.module))).bind fun b =>
        keyOf h b (carrier h pre pe) t (templateOf (carrier h pre pe).spec t (.prop cl))) =
      keyS h p c (carrierS h pre pe) (profileDigestS h c pe) t (.prop cl) := by
  rw [carrier_eq]
  exact keyOf_eq h p c _ _ t (.prop cl)

end FvdepAudit.Admit.Run.Proof
