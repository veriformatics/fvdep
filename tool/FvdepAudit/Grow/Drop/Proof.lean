import FvdepAudit.Grow.Drop.Spec
import FvdepAudit.Grow.Overview.Proof

/-! R3's drop intake against its relations (contract `docs/contracts/U13-growth.md` R3, F3): the
checks (`judge` = `judgeS`, `check` = `checkS`), the commit's comparison + copies (`fresh` =
`freshS`, `recs` = `recsS`, `copies` = `copiesS`), a run of the intake = `DropS`, every
effect of it the listing of `drop/` + the reads of its files. -/

namespace FvdepAudit.Grow.Drop.Proof

open FvdepCore FvdepCore.Grow
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Overview.Spec FvdepAudit.Grow.Drop.Spec
  FvdepAudit.Grow.Run.Proof
open FvdepAudit.Grow.Overview.Proof (runs_out runs_listing only_listing)
open FvdepAudit.Index.Command.Proof (runs_fit)

/-! ## The checks -/

/-- R3: the shipped entries' judgment = `judgeS`. -/
theorem judge_eq (root : String) (n : Nat) : ∀ es, Drop.judge root n es = judgeS root n es
  | [] => rfl
  | ⟨name, kind, bytes⟩ :: es => by
    have ih := judge_eq root n es
    have ht : FvdepCore.Hash.text name = String.fromUTF8? ⟨name.toArray⟩ := rfl
    simp only [Drop.judge, judgeS, entryS, ht, ih]
    rcases hs : String.fromUTF8? ⟨name.toArray⟩ with _ | s
    · rfl
    · simp only [Drop.cause]
      by_cases hn : Text.isName s = true
      · by_cases hr : s = "admission.txt"
        · subst hr
          simp [hn, Drop.reserved]
        · have hr' : (s == Drop.reserved) = false := by simpa [Drop.reserved] using hr
          simp only [hn, hr, hr', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases kind
          case regular =>
            by_cases hb : 67108864 < bytes
            · simp [hb, Drop.fileCap]
            · simp only [Drop.fileCap, hb, ↓reduceIte]
              cases judgeS root n es <;> rfl
          all_goals rfl
      · have hn' : Text.isName s = false := by simpa using hn
        simp [hn']

/-- R3: the shipped check over `drop/`'s entries = `checkS`. -/
theorem check_eq (root : String) (n : Nat) (es : List DirEntry) :
    Drop.check root n es = checkS root n es := by
  simp only [Drop.check, checkS, judge_eq, Drop.countCap, Drop.batchCap]
  rcases judgeS root n (es.mergeSort fun x y => decide (x.name ≤ y.name)) with l | names <;> rfl

/-! ## The commit -/

theorem find_name (fs : List Rec) (i : Drop.Item) :
    fs.find? (·.name == i.name) = fs.find? fun r => decide (r.name = i.name) := by congr 1

/-- R3 at the commit: the shipped comparison with the recorded files = `freshS`. -/
theorem fresh_eq (fs : List Rec) : ∀ is, Drop.fresh fs is = freshS fs is
  | [] => rfl
  | i :: is => by
    have ih := fresh_eq fs is
    simp only [Drop.fresh, freshS, find_name, ih]
    cases fs.find? fun r => decide (r.name = i.name) with
    | none =>
      dsimp only
      cases freshS fs is <;> rfl
    | some r =>
      dsimp only
      by_cases h1 : r.bytes = i.bytes.size <;> by_cases h2 : r.sha256 = i.sha <;> simp [h1, h2]

/-- S4: the shipped `files` entries of the new items = `recsS`. -/
theorem recs_eq (is : List Drop.Item) : Drop.recs is = recsS is := rfl

/-- R3 at the commit: the shipped copies = `copiesS`. -/
theorem copies_eq (n : Nat) (is : List Drop.Item) : Drop.copies n is = copiesS n is := by
  cases is <;> rfl

/-! ## The intake -/

/-- R3's reads = `ReadsS`. -/
theorem runs_reads (sha : ByteArray → String) (root : String) (n : Nat)
    (k : List Drop.Item → Plan Outcome) (res : Outcome) (P : List Drop.Item → Evs → Prop)
    (hk : ∀ items rest, Plan.Runs (k items) rest (some res) ↔ P items rest) :
    ∀ names total acc evs,
      Plan.Runs (Drop.reads sha root n k names total acc) evs (some res) ↔
        ReadsS sha root n res P names total acc evs
  | [], _, acc, evs => by
    simp only [Drop.reads, ReadsS]
    exact hk _ evs
  | name :: rest, total, acc, evs => by
    simp only [Drop.reads, ReadsS]
    rw [runs_fit (fits_file _ _ _)]
    refine exists_congr fun o => exists_congr fun evs2 => and_congr_right fun _ => ?_
    cases o with
    | bytes b =>
      dsimp only
      by_cases hb : 268435456 < total + b.size
      · simp only [Drop.batchCap, hb, ↓reduceIte]
        exact runs_out _ evs2 res
      · simp only [Drop.batchCap, hb, ↓reduceIte]
        exact runs_reads sha root n k res P hk rest (total + b.size) _ evs2
    | absent => exact runs_out _ evs2 res
    | nonregular k' => exact runs_out _ evs2 res
    | tooLarge => exact runs_out _ evs2 res
    | fault why => exact runs_out _ evs2 res

/-- R3's intake = `DropS`: `drop/` listed, `checkS`, `ReadsS`, then `k`. -/
theorem runs_intake (sha : ByteArray → String) (root : String) (n : Nat)
    (k : List Drop.Item → Plan Outcome) (evs : Evs) (res : Outcome)
    (P : List Drop.Item → Evs → Prop)
    (hk : ∀ items rest, Plan.Runs (k items) rest (some res) ↔ P items rest) :
    Plan.Runs (Drop.intake sha root n k) evs (some res) ↔ DropS sha root n evs res P := by
  unfold Drop.intake DropS
  refine runs_listing _ _ _ _ evs res _ fun l rest => ?_
  cases l with
  | absent => exact hk [] rest
  | notDir => exact runs_out _ rest res
  | entries es =>
    dsimp only
    rw [check_eq]
    cases checkS root n es with
    | error m => exact runs_out _ rest res
    | ok names => exact runs_reads sha root n k res P hk names 0 [] rest

/-! ## The effects -/

theorem only_reads {P : FvdepCore.Eff → Prop} (sha : ByteArray → String) (root : String) (n : Nat)
    (k : List Drop.Item → Plan Outcome)
    (hr : ∀ x, P (.file (Overview.pathOf root (Drop.dropRel n)) x Drop.fileCap))
    (hk : ∀ items, Only P (k items)) :
    ∀ names total acc, Only P (Drop.reads sha root n k names total acc)
  | [], _, _ => by
    simp only [Drop.reads]
    exact hk _
  | name :: rest, total, acc => by
    simp only [Drop.reads]
    refine .step _ _ (hr name) fun r _ => ?_
    split
    · split
      · exact .pure _
      · exact only_reads sha root n k hr hk rest _ _
    · exact .pure _
    · exact .pure _

/-- Every effect of R3's intake: `drop/`'s listing (4,096 entries), its files' reads (64 MiB),
then `k`'s. -/
theorem only_intake {P : FvdepCore.Eff → Prop} (sha : ByteArray → String) (root : String) (n : Nat)
    (k : List Drop.Item → Plan Outcome)
    (hl : P (.grow (.list root (Drop.dropRel n) Overview.dirCap)))
    (hr : ∀ x, P (.file (Overview.pathOf root (Drop.dropRel n)) x Drop.fileCap))
    (hk : ∀ items, Only P (k items)) : Only P (Drop.intake sha root n k) := by
  unfold Drop.intake
  refine only_listing _ _ _ _ hl fun l => ?_
  cases l with
  | absent => exact hk _
  | notDir => exact .pure _
  | entries es =>
    dsimp only
    split
    · exact .pure _
    · exact only_reads sha root n k hr hk _ _ _

end FvdepAudit.Grow.Drop.Proof
