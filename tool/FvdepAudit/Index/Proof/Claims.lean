import FvdepAudit.Index.Proof.Profiles
import FvdepAudit.Index.Proof.Valid
import FvdepAudit.Json.Proof.Corollaries

/-! `index.json` (contracts U4 C6 + C8, U11 B1–B4): extraction inverts the layout (a notice: under
its id's class), the relational check = its written-apart violation list, the walk + the relations
give every node's well-formedness, and the document + byte claims. -/

namespace FvdepAudit.Index.Proof

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Index
open FvdepAudit.Doc.Spec FvdepAudit.Doc.Proof FvdepAudit.Index.Spec
open FvdepAudit.Json.Spec (keysAscend keysAscendMembers keysAscendList)

/-! ## Extraction inverts the layout (every record but a notice: no premise) -/

theorem strsAt_names (xs : List String) : strsAt (some (namesLayout xs)) = xs := by
  simp [strsAt, namesLayout, strsOf_map]

theorem statusOf_text (s : Status) : statusOf (statusText s) = s := by cases s <;> rfl

theorem map_extract {α : Type} (lay : α → Value) (ext : Value → α) (h : ∀ x, ext (lay x) = x) :
    ∀ xs : List α, (xs.map lay).map ext = xs
  | [] => rfl
  | x :: xs => by simp [h, map_extract lay ext h xs]

theorem obligation_extract (o : Obligation) : obligationOfValue (obligationLayout o) = o := by
  rcases o with ⟨n, s, axs⟩
  simp [obligationOfValue, obligationLayout, membersOf, member?, textOf, statusOf_text,
    strsAt_names]

theorem compat_extract (c : Option Compat) : compatOfValue (some (compatLayout c)) = c := by
  cases c with
  | none => rfl
  | some c =>
    rcases c with ⟨x, s, axs⟩
    simp [compatOfValue, compatLayout, member?, textOf, versionAt, EntryVersion.parse_toString,
      statusOf_text, strsAt_names]

theorem operation_extract (o : Operation) : operationOfValue (operationLayout o) = o := by
  rcases o with ⟨m, x, d, obs, c⟩
  simp [operationOfValue, operationLayout, membersOf, member?, textOf, moduleAt, versionAt,
    ModuleId.parse_toString, EntryVersion.parse_toString,
    map_extract obligationLayout obligationOfValue obligation_extract, compat_extract]

theorem map_extract_on {α : Type} (lay : α → Value) (ext : Value → α) (P : α → Prop)
    (h : ∀ x, P x → ext (lay x) = x) : ∀ xs : List α, (∀ x ∈ xs, P x) → (xs.map lay).map ext = xs
  | [], _ => rfl
  | x :: xs, hx => by
    simp only [List.map_cons, h x (hx x (by simp)),
      map_extract_on lay ext P h xs fun y hy => hx y (by simp [hy])]

/-- U11 B1: a notice's id is read back by its grammar, so a well-formed id alone returns. -/
theorem notice_extract (n : Notice) (h : IdWF n.id) : noticeOfValue (noticeLayout n) = n := by
  rcases n with ⟨id, x, r, rep⟩
  have hid : entryIdOf (idText id) = id := entryIdOf_text h
  cases rep <;>
    simp [noticeOfValue, noticeLayout, replacementLayout, membersOf, member?, textOf, textOpt,
      versionAt, EntryVersion.parse_toString, hid]

/-- Unconditional extraction: a notice's id read back by its grammar (`entryIdOf`), every other
part exactly. -/
theorem notice_extract' (n : Notice) :
    noticeOfValue (noticeLayout n) = { n with id := entryIdOf (idText n.id) } := by
  rcases n with ⟨id, x, r, rep⟩
  cases rep <;>
    simp [noticeOfValue, noticeLayout, replacementLayout, membersOf, member?, textOf, textOpt,
      versionAt, EntryVersion.parse_toString]

theorem idText_entryIdOf (s : String) : idText (entryIdOf s) = s := by
  unfold entryIdOf
  cases h : ModuleId.parse s with
  | none => rfl
  | some m => exact ModuleId.toString_parse h

theorem idText_fits {id : EntryId} (h : IdWF id) : SpellingFits (idText id) := by
  cases id with
  | operation m => exact h
  | profile q => exact Nat.le_trans h.1 (by decide)

/-- B1: `kind` selects the id's grammar, so a removed record returns whatever its id. -/
theorem removed_extract (r : Removed) : removedOfValue (removedLayout r) = r := by
  rcases r with ⟨id, x, d, c, t⟩
  cases id <;>
    simp [removedOfValue, removedLayout, idText, kindText, membersOf, member?, textOf, moduleAt,
      versionAt, ModuleId.parse_toString, EntryVersion.parse_toString, Commit.parse_toString]

theorem claim_extract (c : ClaimStatus) : claimOfValue (some (claimLayout c)) = c := by
  rcases c with ⟨n, s, axs⟩
  simp [claimOfValue, claimLayout, membersOf, member?, textOf, statusOf_text, strsAt_names]

theorem dev_extract (d : DevRow) : devRowOfValue (devLayout d) = d := by
  rcases d with ⟨n, s, w⟩
  simp [devRowOfValue, devLayout, membersOf, member?, textOf, claim_extract]

theorem contract_extract (c : ModuleId × EntryVersion) :
    contractAt (some (.str (contractSpelling c))) = c := by
  simp [contractAt, textOf, contractSpelling, ModuleRef.parse_toString]

theorem opRow_extract (o : OpRow) : opRowOfValue (opRowLayout o) = o := by
  rcases o with
    ⟨name, api, contract, model, modelSays, domain, domainSays, input, output, adapterSays, exact,
      devs⟩
  simp [opRowOfValue, opRowLayout, membersOf, member?, textOf, arrAt, contract_extract,
    claim_extract, map_extract devLayout devRowOfValue dev_extract]

theorem area_extract (a : Area) : areaOf (areaText a) = a := by cases a <;> rfl

theorem row_extract (r : ProfileRow) : profileRowOfValue (profileRowLayout r) = r := by
  rcases r with
    ⟨area, id, version, module, digest, artifact, runtime, options, notes, ops, uncovered⟩
  simp [profileRowOfValue, profileRowLayout, membersOf, member?, textOf, arrAt, area_extract,
    versionAt, EntryVersion.parse_toString, strsAt_names,
    map_extract opRowLayout opRowOfValue opRow_extract]

theorem index_extract (i : IndexFile) (h : ∀ n ∈ i.notices, IdWF n.id) :
    indexOfValue (indexLayout i) = i := by
  rcases i with ⟨tc, ops, ns, rs, ps⟩
  cases ps <;>
    simp [indexOfValue, indexLayout, membersOf, member?, textOf, arrAt,
      map_extract operationLayout operationOfValue operation_extract,
      map_extract_on noticeLayout noticeOfValue (fun n => IdWF n.id) notice_extract ns h,
      map_extract removedLayout removedOfValue removed_extract,
      map_extract profileRowLayout profileRowOfValue row_extract]

theorem index_extract_parts (i : IndexFile) :
    indexOfValue (indexLayout i) =
      ⟨i.toolchain, i.operations, (i.notices.map noticeLayout).map noticeOfValue, i.removed,
        i.profiles⟩ := by
  rcases i with ⟨tc, ops, ns, rs, ps⟩
  cases ps <;>
    simp [indexOfValue, indexLayout, membersOf, member?, textOf, arrAt,
      map_extract operationLayout operationOfValue operation_extract,
      map_extract removedLayout removedOfValue removed_extract,
      map_extract profileRowLayout profileRowOfValue row_extract]

theorem node_ids {i : IndexFile} (h : IndexNodeWF i) : ∀ n ∈ i.notices, IdWF n.id := fun n hn =>
  (h.2.2.2.1 n hn).1

/-- Two well-formed node trees with one layout are one index. -/
theorem layout_injective {i i' : IndexFile} (hi : IndexNodeWF i) (hi' : IndexNodeWF i')
    (h : indexLayout i = indexLayout i') : i = i' := by
  rw [← index_extract i (node_ids hi), h, index_extract i' (node_ids hi')]

theorem notice_encode (n : Notice) : n.toJson = noticeLayout n := by
  rcases n with ⟨id, x, r, rep⟩
  cases id <;> cases rep <;> rfl

theorem removed_encode (r : Removed) : r.toJson = removedLayout r := by
  rcases r with ⟨id, x, d, c, t⟩
  cases id <;> rfl

/-! ## The relational clauses -/

theorem listedIn_iff (i : IndexFile) (id : EntryId) (v : EntryVersion) :
    listedIn i id v = true ↔ Listed i id v := by cases id <;> simp [listedIn, Listed]

theorem knownIn_iff (i : IndexFile) (id : EntryId) (v : EntryVersion) :
    knownIn i id v = true ↔ Known i id v := by simp [knownIn, Known, listedIn_iff]

theorem listedIn_false (i : IndexFile) (id : EntryId) (v : EntryVersion) :
    listedIn i id v = false ↔ ¬Listed i id v := by
  rw [← listedIn_iff]
  cases listedIn i id v <;> simp

theorem noticeOk_iff (i : IndexFile) (n : Notice) : noticeOk i n = true ↔ NoticeRel i n := by
  rcases n with ⟨id, x, r, rep⟩
  cases rep <;> simp [noticeOk, NoticeRel, knownIn_iff]

theorem removedOk_iff (i : IndexFile) (earlier : List Removed) (r : Removed) :
    removedOk i earlier r = true ↔ RemovedRel i earlier r := by
  simp [removedOk, RemovedRel, listedIn_false, and_assoc]

theorem firstNotice_eq (i : IndexFile) :
    ∀ (k : Nat) (ns : List Notice), firstNotice i k ns = (noticeViolations i k ns).head?
  | _, [] => rfl
  | k, n :: ns => by
    by_cases h : NoticeRel i n
    · simp [firstNotice, noticeViolations, (noticeOk_iff i n).mpr h, h, firstNotice_eq i (k + 1) ns]
    · have h' : noticeOk i n = false := by
        cases hh : noticeOk i n
        · rfl
        · exact absurd ((noticeOk_iff i n).mp hh) h
      simp [firstNotice, noticeViolations, h', h, notice_encode]

theorem firstRemoved_eq (i : IndexFile) :
    ∀ (k : Nat) (earlier rs : List Removed),
      firstRemoved i k earlier rs = (removedViolations i k earlier rs).head?
  | _, _, [] => rfl
  | k, earlier, r :: rs => by
    by_cases h : RemovedRel i earlier r
    · simp [firstRemoved, removedViolations, (removedOk_iff i earlier r).mpr h, h,
        firstRemoved_eq i (k + 1) (earlier ++ [r]) rs]
    · have h' : removedOk i earlier r = false := by
        cases hh : removedOk i earlier r
        · rfl
        · exact absurd ((removedOk_iff i earlier r).mp hh) h
      simp [firstRemoved, removedViolations, h', h, removed_encode]

/-! ## U10 I3: a profile row's relational clauses (under its node well-formedness) -/

open FvdepAudit.Package.Grammar.Spec FvdepAudit.Package.Grammar.Proof

theorem not_isEmpty_iff {α : Type} (l : List α) : (!l.isEmpty) = true ↔ l ≠ [] := by
  cases l <;> simp

/-- A capitalized lowercase ecosystem holds no `.`. -/
theorem cap_free {e : Char} {eco : List Char} (he : Lower e) (heco : ∀ c ∈ eco, LowerAlnum c) :
    '.' ∉ FvdepCore.Package.Grammar.capitalized (e :: eco) := by
  simp only [FvdepCore.Package.Grammar.capitalized, List.mem_cons, not_or]
  refine ⟨fun h => ?_, fun hm => ?_⟩
  · have h1 : ('a' : Char).toNat ≤ e.toNat := he.1
    have h2 : e.toNat ≤ ('z' : Char).toNat := he.2
    have ha : ('a' : Char).toNat = 97 := rfl
    have hz : ('z' : Char).toNat = 122 := rfl
    have hd : ('.' : Char).toNat = 46 := rfl
    rw [ha] at h1
    rw [hz] at h2
    have hval : (e.toNat - 32).isValidChar := Or.inl (by omega)
    have h3 : (Char.ofNat (e.toNat - 32)).toNat = e.toNat - 32 := by
      simp only [Char.ofNat, hval, ↓reduceDIte]
      rfl
    have h4 := congrArg Char.toNat h
    rw [h3, hd] at h4
    omega
  · have := heco '.' hm
    simp [LowerAlnum, Lower, Dig, Char.le_def] at this

theorem moduleOk_iff (r : ProfileRow) (hw : ProfileRowWF r) : moduleOk r = true ↔ ModuleRel r := by
  obtain ⟨-, -, hid, hmod, -⟩ := hw
  obtain ⟨-, lib, mid, v, hs, hlib, hlen, hmid⟩ := hmod
  obtain ⟨-, e, eco, scope, pkg, ver, var, hidl, hel, heco, -⟩ := hid
  have hcolon : ':' ∉ e :: eco := by
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · subst he
      simp [Lower, Char.le_def] at hel
    · have := heco _ hm
      simp [LowerAlnum, Lower, Dig, Char.le_def] at this
  have hecoOf : FvdepCore.Package.Grammar.ecoOf r.id = e :: eco := by
    simp only [FvdepCore.Package.Grammar.ecoOf, hidl, brk_append ':' (e :: eco) _ hcolon]
  have hecoText : ecoText r.id = e :: eco := by
    rw [ecoText, ← brk_fst_takeWhile]
    exact hecoOf
  obtain ⟨m1, m2, ms, rfl⟩ : ∃ m1 m2 ms, mid = m1 :: m2 :: ms := by
    match mid, hlen with
    | m1 :: m2 :: ms, _ => exact ⟨m1, m2, ms, rfl⟩
  have hlibfree : '.' ∉ lib := by rcases hlib with rfl | rfl <;> decide
  have hmidfree : ∀ m ∈ m1 :: m2 :: ms, '.' ∉ m := fun m hm => dot_not_mem_upper (hmid m hm)
  have hcut :
    cut '.' r.module.toList =
      lib ::
        ['R', 'e', 'g', 'i', 's', 't', 'r', 'y'] ::
        ['P', 'r', 'o', 'f', 'i', 'l', 'e', 's'] :: m1 :: m2 :: (ms ++ [vPart v]) := by
    rw [hs]
    refine (cut_join '.' _ (by simp) fun p hp => ?_).trans (by simp)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ((rfl | rfl | rfl) | hp) | rfl
    · exact hlibfree
    · decide
    · decide
    · exact hmidfree p (by simpa using hp)
    · exact dot_not_mem_vPart v
  unfold moduleOk ModuleRel
  rw [hcut, hecoOf, hecoText]
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨hl, hm1⟩, hv⟩
    have hgl : (m2 :: (ms ++ [vPart v])).getLast? = some (vPart v) :=
      List.getLast?_eq_some_iff.mpr ⟨m2 :: ms, by simp⟩
    rw [hgl, Option.some.injEq] at hv
    refine
      ⟨['R', 'e', 'g', 'i', 's', 't', 'r', 'y'], ['P', 'r', 'o', 'f', 'i', 'l', 'e', 's'], m2 :: ms,
        by decide, by decide, fun m hm => hmidfree m (List.mem_cons_of_mem _ hm), ?_⟩
    rw [hs, ← hm1, ← hv]
    have hla : lib = libChars r.area := by
      rw [hl]
      cases r.area <;> rfl
    rw [hla]
    simp
  · rintro ⟨x, y, mid', hx, hy, hmid', hs'⟩
    have hcapfree := cap_free hel heco
    have hL :
      lib ::
          ['R', 'e', 'g', 'i', 's', 't', 'r', 'y'] ::
          ['P', 'r', 'o', 'f', 'i', 'l', 'e', 's'] :: m1 :: m2 :: (ms ++ [vPart v]) =
        [libChars r.area, x, y, FvdepCore.Package.Grammar.capitalized (e :: eco)] ++ mid' ++
          [vPart r.version] := by
      rw [← hcut, hs']
      refine cut_join '.' _ (by simp) fun p hp => ?_
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with ((rfl | rfl | rfl | rfl) | hp) | rfl
      · cases r.area <;> decide
      · exact hx
      · exact hy
      · exact hcapfree
      · exact hmid' p hp
      · exact dot_not_mem_vPart _
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hL
    obtain ⟨hl, -, -, hm1, hrest⟩ := hL
    refine ⟨⟨?_, hm1⟩, ?_⟩
    · rw [hl]
      cases r.area <;> rfl
    · rw [hrest, List.getLast?_concat]

theorem opCountOk_iff (ps : List ProfileRow) (r : ProfileRow) :
    opCountOk ps r = true ↔ CountRel ps r := by simp [opCountOk, CountRel, cmp_lt_iff, and_assoc]

theorem contractsOk_iff (i : IndexFile) (r : ProfileRow) :
    contractsOk i r = true ↔ ContractsRel i r := by simp [contractsOk, ContractsRel]

theorem uncoveredOk_iff (r : ProfileRow) : uncoveredOk r = true ↔ UncoveredRel r := by
  simp [uncoveredOk, UncoveredRel]

theorem claimsOk_iff (r : ProfileRow) : claimsOk r = true ↔ ClaimsRel r := by
  unfold claimsOk ClaimsRel claimsOf
  exact decide_eq_true_iff

theorem latestIn_iff (ps : List ProfileRow) (a : Area) (x : ProfileRow) :
    latestIn ps a x = true ↔ LatestIn ps a x := by simp [latestIn, LatestIn, cmp_lt_iff]

theorem sameSet_iff (A B : List String) :
    (A.all B.contains && B.all A.contains) = true ↔ ∀ n, n ∈ A ↔ n ∈ B := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨h1, h2⟩ n
    exact ⟨h1 n, h2 n⟩
  · intro h
    exact ⟨fun n hn => (h n).mp hn, fun n hn => (h n).mpr hn⟩

theorem disjointOps_iff (pub r : ProfileRow) :
    disjointOps pub r = true ↔ ∀ o ∈ r.operations, ∀ q ∈ pub.operations, q.name ≠ o.name := by
  simp [disjointOps]

theorem sameIdentity_iff (pub r : ProfileRow) :
    sameIdentity pub r = true ↔
      pub.artifact = r.artifact ∧ pub.runtime = r.runtime ∧ pub.options = r.options := by
  simp [sameIdentity, and_assoc]

theorem check4_iff (pub r : ProfileRow) :
    (disjointOps pub r && sameInventory pub r && sameIdentity pub r) = true ↔
      (∀ o ∈ r.operations, ∀ q ∈ pub.operations, q.name ≠ o.name) ∧
        (∀ n,
          n ∈ pub.operations.map (·.name) ++ pub.uncovered ↔
            n ∈ r.operations.map (·.name) ++ r.uncovered) ∧
        pub.artifact = r.artifact ∧ pub.runtime = r.runtime ∧ pub.options = r.options := by
  rw [Bool.and_eq_true, Bool.and_eq_true, disjointOps_iff, sameIdentity_iff]
  have hs := sameSet_iff (inventory pub) (inventory r)
  unfold sameInventory
  rw [hs]
  simp only [inventory, and_assoc]

theorem current_pre_iff (ps : List ProfileRow) (r : ProfileRow) :
    (r.area == .preview && !r.operations.isEmpty && latestIn ps .preview r) = true ↔
      r.area = .preview ∧ r.operations ≠ [] ∧ LatestIn ps .preview r := by
  simp only [Bool.and_eq_true, beq_iff_eq, not_isEmpty_iff, latestIn_iff, and_assoc]

theorem current_pub_iff (ps : List ProfileRow) (r pub : ProfileRow) :
    (pub.area == .published && pub.id == r.id && latestIn ps .published pub) = true ↔
      pub.area = .published ∧ pub.id = r.id ∧ LatestIn ps .published pub := by
  simp only [Bool.and_eq_true, beq_iff_eq, latestIn_iff, and_assoc]

theorem currentOk_iff (ps : List ProfileRow) (r : ProfileRow) :
    currentOk ps r = true ↔ CurrentRel ps r := by
  unfold currentOk CurrentRel
  by_cases hX : (r.area == .preview && !r.operations.isEmpty && latestIn ps .preview r) = true
  · obtain ⟨ha, hne, hlat⟩ := (current_pre_iff ps r).mp hX
    rw [hX]
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true]
    constructor
    · intro h _ _ _ pub hpub hpa hpid hplat
      have hp := (current_pub_iff ps r pub).mpr ⟨hpa, hpid, hplat⟩
      have := h pub hpub
      rw [hp, Bool.not_true, Bool.false_or] at this
      exact (check4_iff pub r).mp this
    · intro h pub hpub
      by_cases hP : (pub.area == .published && pub.id == r.id && latestIn ps .published pub) = true
      · obtain ⟨hpa, hpid, hplat⟩ := (current_pub_iff ps r pub).mp hP
        rw [hP, Bool.not_true, Bool.false_or]
        exact (check4_iff pub r).mpr (h ha hne hlat pub hpub hpa hpid hplat)
      · simp only [Bool.not_eq_true] at hP
        simp [hP]
  · simp only [Bool.not_eq_true] at hX
    simp only [hX, Bool.not_false, Bool.true_or, true_iff]
    intro ha hne hlat
    have := (current_pre_iff ps r).mpr ⟨ha, hne, hlat⟩
    rw [hX] at this
    exact absurd this (by decide)

theorem rowOk_iff (i : IndexFile) (ps : List ProfileRow) (r : ProfileRow) (hw : ProfileRowWF r) :
    rowOk i ps r = true ↔ RowRel i ps r := by
  simp only [rowOk, RowRel, Bool.and_eq_true, moduleOk_iff r hw, opCountOk_iff, contractsOk_iff,
    uncoveredOk_iff, claimsOk_iff, currentOk_iff, and_assoc]

theorem row_encode (r : ProfileRow) : r.toJson = profileRowLayout r := rfl

theorem firstProfile_eq (i : IndexFile) (ps : List ProfileRow) :
    ∀ (k : Nat) (rs : List ProfileRow),
      (∀ r ∈ rs, ProfileRowWF r) → firstProfile i ps k rs = (profileViolations i ps k rs).head?
  | _, [], _ => rfl
  | k, r :: rs, hw => by
    have ih := firstProfile_eq i ps (k + 1) rs fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hr := rowOk_iff i ps r (hw r List.mem_cons_self)
    by_cases h : RowRel i ps r
    · simp [firstProfile, profileViolations, hr.mpr h, h, ih]
    · have h' : rowOk i ps r = false := by
        cases hh : rowOk i ps r
        · rfl
        · exact absurd (hr.mp hh) h
      simp [firstProfile, profileViolations, h', h, row_encode]

theorem profiles_nil_iff (i : IndexFile) (ps : List ProfileRow) :
    ∀ (k : Nat) (rs : List ProfileRow), profileViolations i ps k rs = [] ↔ ∀ r ∈ rs, RowRel i ps r
  | _, [] => by simp [profileViolations]
  | k, r :: rs => by
    by_cases h : RowRel i ps r
    · simp [profileViolations, h, profiles_nil_iff i ps (k + 1) rs]
    · simp [profileViolations, h]

theorem rows_wf {i : IndexFile} (hn : IndexNodeWF i) :
    ∀ r ∈ i.profiles.getD [], ProfileRowWF r := by
  intro r hr
  cases hp : i.profiles with
  | none => simp [hp] at hr
  | some ps =>
    rw [hp] at hr
    exact (hn.2.2.2.2.2.1 ps hp).1 r hr

/-- The relational check = the head of its written-apart violation list, given well-formed profile
rows (a row's module + id are read by their node grammars). -/
theorem relational_eq_rows (i : IndexFile) (hw : ∀ r ∈ i.profiles.getD [], ProfileRowWF r) :
    relational i = (relationViolations i).head? := by
  simp only [relational, relationViolations, orElse_eq, head?_append', firstNotice_eq,
    firstRemoved_eq, firstProfile_eq i _ 0 _ hw, Option.or_assoc]

/-- The relational check = the head of its written-apart violation list, on a well-formed node
tree. -/
theorem relational_eq (i : IndexFile) (hn : IndexNodeWF i) :
    relational i = (relationViolations i).head? := relational_eq_rows i (rows_wf hn)

theorem notices_nil_iff (i : IndexFile) :
    ∀ (k : Nat) (ns : List Notice), noticeViolations i k ns = [] ↔ ∀ n ∈ ns, NoticeRel i n
  | _, [] => by simp [noticeViolations]
  | k, n :: ns => by
    by_cases h : NoticeRel i n
    · simp [noticeViolations, h, notices_nil_iff i (k + 1) ns]
    · simp [noticeViolations, h]

theorem removed_nil_iff (i : IndexFile) :
    ∀ (k : Nat) (earlier rs : List Removed),
      removedViolations i k earlier rs = [] ↔
        (∀ r ∈ rs,
            ¬Listed i r.id r.version ∧ ∃ n ∈ i.notices, n.id = r.id ∧ n.version = r.version) ∧
          (rs.map fun r => (r.id, r.version)).Nodup ∧
          ∀ r ∈ rs, ¬∃ e ∈ earlier, e.id = r.id ∧ e.version = r.version
  | _, _, [] => by simp [removedViolations]
  | k, earlier, r :: rs => by
    have ih := removed_nil_iff i (k + 1) (earlier ++ [r]) rs
    by_cases h : RemovedRel i earlier r
    · simp only [removedViolations, h, ite_true, List.nil_append, ih]
      obtain ⟨hop, hearly, hnamed⟩ := h
      constructor
      · rintro ⟨hall, hnd, hlater⟩
        refine ⟨?_, ?_, ?_⟩
        · intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact ⟨hop, hnamed⟩
          · exact hall r' hr'
        · refine List.nodup_cons.mpr ⟨?_, hnd⟩
          intro hm
          obtain ⟨r', hr', he⟩ := List.mem_map.mp hm
          exact hlater r' hr' ⟨r, by simp, (Prod.mk.inj he).1.symm, (Prod.mk.inj he).2.symm⟩
        · intro r' hr'
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact hearly
          · rintro ⟨e, he, h1, h2⟩
            exact hlater r' hr' ⟨e, by simp [he], h1, h2⟩
      · rintro ⟨hall, hnd, hlater⟩
        refine ⟨fun r' hr' => hall r' (List.mem_cons_of_mem _ hr'), (List.nodup_cons.mp hnd).2, ?_⟩
        intro r' hr'
        rintro ⟨e, he, h1, h2⟩
        rcases List.mem_append.mp he with he | he
        · exact hlater r' (List.mem_cons_of_mem _ hr') ⟨e, he, h1, h2⟩
        · simp only [List.mem_singleton] at he
          subst he
          exact (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨r', hr', by simp [h1, h2]⟩)
    · simp only [removedViolations, h, ite_false]
      simp only [List.cons_append, reduceCtorEq, false_iff]
      rintro ⟨hall, hnd, hlater⟩
      apply h
      refine ⟨(hall r (by simp)).1, hlater r (by simp), (hall r (by simp)).2⟩

theorem relations_nil_iff (i : IndexFile) :
    relationViolations i = [] ↔
      (∀ n ∈ i.notices, NoticeRel i n) ∧
        (∀ ps, i.profiles = some ps → ∀ r ∈ ps, RowRel i ps r) ∧
        ((i.removed.map fun r => (r.id, r.version)).Nodup ∧
          ∀ r ∈ i.removed,
            ¬Listed i r.id r.version ∧ ∃ n ∈ i.notices, n.id = r.id ∧ n.version = r.version) := by
  simp only [relationViolations, List.append_eq_nil_iff, notices_nil_iff, removed_nil_iff,
    profiles_nil_iff]
  have hp :
    (∀ r ∈ i.profiles.getD [], RowRel i (i.profiles.getD []) r) ↔
      ∀ ps, i.profiles = some ps → ∀ r ∈ ps, RowRel i ps r := by
    cases i.profiles <;> simp
  rw [hp]
  constructor
  · rintro ⟨⟨hn, hpr⟩, hall, hnd, -⟩
    exact ⟨hn, hpr, hnd, hall⟩
  · rintro ⟨hn, hpr, hnd, hall⟩
    exact ⟨⟨hn, hpr⟩, hall, hnd, by simp⟩

/-! ## The walk + the relations give every node (U11 B1) -/

/-- A walk-accepted layout's profile rows are well formed (rows extract exactly). -/
theorem rows_wf_of_walk {i : IndexFile}
    (hw : violations "" (indexTyOf (indexLayout i)) [] (indexLayout i) = []) :
    ∀ r ∈ i.profiles.getD [], ProfileRowWF r := by
  obtain ⟨i', hi', he⟩ := index_of_sel (index_keys i) hw
  have hx := congrArg indexOfValue he
  rw [index_extract_parts, index_extract_parts] at hx
  simp only [IndexFile.mk.injEq] at hx
  rw [hx.2.2.2.2]
  exact rows_wf hi'

/-- B1 under the walk + the relations: every node of `i` is well formed — a notice's profile id is
listed or removed as a profile, whose grammar the walk checked; under schema 1 no notice can name a
profile (none is listed or removed there), so every id is an operation's; an operation id's
spelling fits the document bound as the walk's text does. -/
theorem node_wf_of {i : IndexFile}
    (hw : violations "" (indexTyOf (indexLayout i)) [] (indexLayout i) = [])
    (hr : relationViolations i = []) : IndexNodeWF i := by
  obtain ⟨i', hi', he⟩ := index_of_sel (index_keys i) hw
  have hrows := rows_wf hi'
  obtain ⟨ht, hops, hasc, hns, hrs, hpro, hone⟩ := hi'
  have hx := congrArg indexOfValue he
  rw [index_extract_parts, index_extract_parts] at hx
  simp only [IndexFile.mk.injEq] at hx
  obtain ⟨htc, hops', hnot, hrs', hps'⟩ := hx
  obtain ⟨hnrel, -, -⟩ := (relations_nil_iff i).mp hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htc]
    exact ht
  · rw [hops']
    exact hops
  · rw [hops']
    exact hasc
  · intro n hn
    have hmem :
      noticeOfValue (noticeLayout n) ∈ (i'.notices.map noticeLayout).map noticeOfValue := by
      rw [← hnot]
      exact List.mem_map_of_mem (List.mem_map_of_mem hn)
    obtain ⟨v', hv', hv'e⟩ := List.mem_map.mp hmem
    obtain ⟨n', hn', rfl⟩ := List.mem_map.mp hv'
    rw [notice_extract', notice_extract'] at hv'e
    obtain ⟨hid', hver', hreason', hrep'⟩ := hns n' hn'
    have hrel := hnrel n hn
    rcases n with ⟨id, x, r, rep⟩
    rcases n' with ⟨id', x', r', rep'⟩
    simp only [Notice.mk.injEq] at hv'e
    obtain ⟨hide, rfl, rfl, rfl⟩ := hv'e
    refine ⟨?_, hver', hreason', hrep'⟩
    cases id with
    | operation m =>
      have he1 := congrArg idText hide
      rw [idText_entryIdOf, idText_entryIdOf] at he1
      have he2 := idText_fits hid'
      rw [he1] at he2
      exact he2
    | profile q =>
      obtain ⟨hk, -⟩ := hrel
      rcases hk with ⟨pr, hpr, hpid, -⟩ | ⟨rr, hrr, hrid, -⟩
      · rw [hps'] at hpr
        show FvdepAudit.Package.Grammar.Spec.PackageIdText q
        rw [← hpid]
        exact (hrows pr hpr).2.2.1
      · rw [hrs'] at hrr
        have he3 := (hrs rr hrr).1
        rw [hrid] at he3
        exact he3
  · rw [hrs']
    exact hrs
  · rw [hps']
    exact hpro
  · intro hp
    have hp' : i'.profiles = none := by
      rw [← hps']
      exact hp
    obtain ⟨-, hro'⟩ := hone hp'
    have hro : ∀ r ∈ i.removed, OpId r.id := by
      rw [hrs']
      exact hro'
    refine ⟨?_, hro⟩
    intro n hn
    obtain ⟨hk, -⟩ := hnrel n hn
    cases hid : n.id with
    | operation m => exact ⟨m, rfl⟩
    | profile q =>
      exfalso
      rw [hid] at hk
      rcases hk with ⟨pr, hpr, -, -⟩ | ⟨rr, hrr, hrid, -⟩
      · rw [hp] at hpr
        simp at hpr
      · obtain ⟨m', hm'⟩ := hro rr hrr
        rw [hm'] at hrid
        cases hrid

/-! ## The document claims -/

theorem index_encode (i : IndexFile) : i.toJson = indexLayout i := by
  have h1 : Notice.toJson = noticeLayout := funext notice_encode
  have h2 : Removed.toJson = removedLayout := funext removed_encode
  unfold IndexFile.toJson
  rw [h1, h2]
  rfl

theorem first_none_iff (t : Ty) (v : Value) :
    firstViolation t v = none ↔ violations "" t [] v = [] := by
  simp [firstViolation, List.head?_eq_none_iff]

/-- C8 `IndexSchemaExact` (U10 I4: under the selected schema): on a value whose keys ascend the walk
finds no violation exactly when the value is the layout of an index whose every node is well
formed. -/
theorem index_schema_exact (v : Value) (hk : FvdepAudit.Json.Spec.keysAscend v = true) :
    firstViolation (indexTyOf v) v = none ↔ ∃ i, IndexNodeWF i ∧ v = indexLayout i := by
  rw [first_none_iff]
  constructor
  · exact index_of_sel hk
  · rintro ⟨i, hi, rfl⟩
    exact index_layout_sel i hi

theorem index_wf_iff (i : IndexFile) : IndexWF i ↔ IndexNodeWF i ∧ relationViolations i = [] := by
  rw [relations_nil_iff]
  rfl

theorem index_ok (v : Value) (hk : FvdepAudit.Json.Spec.keysAscend v = true) (i : IndexFile) :
    IndexFile.ofJson v = .ok i ↔ IndexWF i ∧ v = indexLayout i := by
  unfold IndexFile.ofJson
  rw [walk_eq]
  cases hvi : violations "" (indexTyOf v) [] v with
  | cons e es =>
    simp only [List.head?_cons, reduceCtorEq, false_iff, not_and]
    rintro hwf rfl
    rw [index_layout_sel i hwf.1] at hvi
    exact absurd hvi (by simp)
  | nil =>
    obtain ⟨i0, hi0, rfl⟩ := index_of_sel hk hvi
    simp only [List.head?_nil, index_extract i0 (node_ids hi0), relational_eq i0 hi0]
    cases hr : (relationViolations i0).head? with
    | some e =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro hwf he
      obtain rfl := layout_injective hi0 hwf.1 he
      rw [((index_wf_iff i0).mp hwf).2] at hr
      exact absurd hr (by simp)
    | none =>
      have hnil : relationViolations i0 = [] := List.head?_eq_none_iff.mp hr
      simp only [Except.ok.injEq]
      constructor
      · rintro rfl
        exact ⟨(index_wf_iff i0).mpr ⟨hi0, hnil⟩, rfl⟩
      · rintro ⟨hwf, he⟩
        exact layout_injective hi0 hwf.1 he

/-- C8: `IndexFile.ofJson` refuses with the walk's first violation, else (the value then the
layout of a well-formed node tree) the first relational violation. -/
theorem index_error (v : Value) (hk : FvdepAudit.Json.Spec.keysAscend v = true) (e : DocError) :
    IndexFile.ofJson v = .error e ↔
      firstViolation (indexTyOf v) v = some e ∨
        ∃ i,
          IndexNodeWF i ∧
            firstViolation (indexTyOf v) v = none ∧
            v = indexLayout i ∧ (relationViolations i).head? = some e := by
  unfold IndexFile.ofJson firstViolation
  rw [walk_eq]
  cases hvi : violations "" (indexTyOf v) [] v with
  | cons e' es =>
    simp only [List.head?_cons, Except.error.injEq, Option.some.injEq, reduceCtorEq, false_and,
      and_false, exists_false, or_false]
  | nil =>
    obtain ⟨i0, hi0, rfl⟩ := index_of_sel hk hvi
    simp only [List.head?_nil, index_extract i0 (node_ids hi0), relational_eq i0 hi0, reduceCtorEq,
      false_or, true_and]
    constructor
    · intro h
      refine ⟨i0, hi0, rfl, ?_⟩
      cases hr : (relationViolations i0).head? with
      | none => simp [hr] at h
      | some e' =>
        simp only [hr, Except.error.injEq] at h
        rw [h]
    · rintro ⟨i, hi, he, hr⟩
      obtain rfl := layout_injective hi0 hi he
      simp [hr]

/-- U11 close: a walk violation under the selected schema = `IndexFile.ofJson`'s refusal, on every
value. -/
theorem index_walk (v : Value) (e : DocError) :
    firstViolation (indexTyOf v) v = some e → IndexFile.ofJson v = .error e := by
  unfold IndexFile.ofJson firstViolation
  rw [walk_eq]
  intro h
  simp [h]

/-- C8 `IndexWellFormed` as a check. -/
theorem index_check (i : IndexFile) : i.wellFormed = true ↔ IndexWF i := by
  unfold IndexFile.wellFormed
  rw [index_encode, walk_eq, index_wf_iff]
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.head?_eq_none_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [relational_eq_rows i (rows_wf_of_walk h1)] at h2
    have hrel := List.head?_eq_none_iff.mp h2
    exact ⟨node_wf_of h1 hrel, hrel⟩
  · rintro ⟨hn, hrel⟩
    refine ⟨index_layout_sel i hn, ?_⟩
    rw [relational_eq i hn, hrel]
    rfl

/-- C8 `IndexValid`: a well-formed index's JSON is a J1-valid value. -/
theorem index_valid (i : IndexFile) (h : IndexWF i) : FvdepAudit.Json.Spec.Valid i.toJson := by
  rw [index_encode]
  exact index_valid_layout i h.1

set_option maxRecDepth 8192 in
theorem index_kinds :
    kindTable "" [] indexTy = indexKinds ∧ kindTable "" [] indexTy2 = indexKinds2 :=
  ⟨by rfl, by rfl⟩

/-! ## Bytes (C8 `IndexBytes`) -/

/-- The shipped one-copy `dropFinalLF` = its byte-list description. -/
theorem dropFinalLF_eq (b : ByteArray) : dropFinalLF b = withoutFinalLF b := by
  rcases b with ⟨d⟩
  unfold dropFinalLF withoutFinalLF
  by_cases h : 0 < d.size
  · have hl : d.toList.getLast? = some d[d.size - 1] := by
      rw [List.getLast?_eq_getElem?]
      simp
    simp only [ByteArray.size, h, ↓reduceDIte, hl, Option.some.injEq,
      ByteArray.getElem_eq_getElem_data]
    by_cases hx : d[d.size - 1] = 10
    · simp only [hx, ↓reduceIte]
      apply ByteArray.ext
      rw [ByteArray.data_extract]
      show d.extract 0 (d.size - 1) = d.toList.dropLast.toArray
      rw [Array.extract_eq_pop rfl, ← Array.toList_pop, Array.toArray_toList]
    · simp only [hx, ↓reduceIte]
  · have : d = #[] := by simpa using h
    subst this
    simp [ByteArray.size]

theorem dropFinalLF_push (b : ByteArray) : dropFinalLF (b.push 0x0A) = b := by
  rw [dropFinalLF_eq]
  unfold withoutFinalLF
  simp [ByteArray.push, List.getLast?_append, List.dropLast_append_of_ne_nil]

/-- Encoding refuses an index outside its schema (1 or 2), else gives its canonical text + LF. -/
theorem encode_index_iff (i : IndexFile) (b : ByteArray) :
    encodeIndex i = .ok b ↔ IndexWF i ∧ b = (print (indexLayout i)).push 0x0A := by
  have hc := index_check i
  unfold IndexFile.wellFormed at hc
  unfold encodeIndex
  cases hw : walk "" (indexTyOf i.toJson) [] i.toJson with
  | some
    e =>
    simp only [hw, Option.isNone_some, Bool.false_and, Bool.false_eq_true, false_iff] at hc
    simp [hc]
  | none =>
    cases hr : relational i with
    | some
      e =>
      simp only [hw, hr, Option.isNone_none, Option.isNone_some, Bool.and_false, Bool.false_eq_true,
        false_iff] at hc
      simp [hc]
    | none =>
      simp only [hw, hr, Option.isNone_none, Bool.and_self, true_iff] at hc
      simp [hc, index_encode, eq_comm]

/-- Encoding refuses with the first violation of the index's layout: the walk's, else the first
relational one. -/
theorem encode_index_error (i : IndexFile) (e : DocError) :
    encodeIndex i = .error e ↔
      firstViolation (indexTyOf (indexLayout i)) (indexLayout i) = some e ∨
        firstViolation (indexTyOf (indexLayout i)) (indexLayout i) = none ∧
          (relationViolations i).head? = some e := by
  unfold encodeIndex firstViolation
  rw [index_encode, walk_eq]
  cases hv : violations "" (indexTyOf (indexLayout i)) [] (indexLayout i) with
  | cons e' es => simp
  | nil =>
    rw [relational_eq_rows i (rows_wf_of_walk hv)]
    cases (relationViolations _).head? <;> simp

/-- decode ∘ encode = id on well-formed indexes. -/
theorem index_bytes_encode (i : IndexFile) (h : IndexWF i) :
    decodeIndex ((print (indexLayout i)).push 0x0A) = .ok i := by
  unfold decodeIndex
  rw [dropFinalLF_push, FvdepAudit.Json.Proof.print_decode _ (index_valid_layout i h.1)]
  simp only
  rw [(index_ok _ (index_valid_layout i h.1).2.2.2 i).mpr ⟨h, rfl⟩]

/-- `decodeIndex` accepts exactly the bytes whose text (one final LF removed) J decodes to the
layout of a well-formed index, and returns that index. -/
theorem index_bytes_ok (b : ByteArray) (i : IndexFile) :
    decodeIndex b = .ok i ↔ decode (withoutFinalLF b) = .ok (indexLayout i) ∧ IndexWF i := by
  unfold decodeIndex
  rw [dropFinalLF_eq]
  cases hd : decode (withoutFinalLF b) with
  | error j => simp
  | ok v =>
    have hok := index_ok v (FvdepAudit.Json.Proof.decode_valid _ v hd).2.2.2 i
    simp only [Except.ok.injEq]
    cases ho : IndexFile.ofJson v with
    | ok i' =>
      rw [ho, Except.ok.injEq] at hok
      simp only [Except.ok.injEq, hok, and_comm]
    | error d =>
      rw [ho] at hok
      simp only [reduceCtorEq, false_iff] at hok ⊢
      exact fun ⟨h1, h2⟩ => hok ⟨h2, h1⟩

/-- A document refusal of `decodeIndex` = the first violation of the value J decodes from the
bytes (one final LF removed): the walk's, else the first relational one. -/
theorem index_bytes_doc (b : ByteArray) (e : DocError) :
    decodeIndex b = .error (.doc e) ↔
      ∃ v,
        decode (withoutFinalLF b) = .ok v ∧
          (firstViolation (indexTyOf v) v = some e ∨
            ∃ i,
              IndexNodeWF i ∧
                firstViolation (indexTyOf v) v = none ∧
                v = indexLayout i ∧ (relationViolations i).head? = some e) := by
  unfold decodeIndex
  rw [dropFinalLF_eq]
  cases hd : decode (withoutFinalLF b) with
  | error j => simp
  | ok v =>
    simp only [Except.ok.injEq, exists_eq_left']
    exact
      Iff.trans (by cases IndexFile.ofJson v <;> simp)
        (index_error v (FvdepAudit.Json.Proof.decode_valid _ v hd).2.2.2 e)

/-- A text refusal of `decodeIndex` = J's refusal of the bytes (one final LF removed). -/
theorem index_bytes_text (b : ByteArray) (j : DecodeError) :
    decodeIndex b = .error (.text j) ↔ decode (withoutFinalLF b) = .error j := by
  unfold decodeIndex
  rw [dropFinalLF_eq]
  cases decode (withoutFinalLF b) with
  | error j' => simp
  | ok v =>
    simp only [reduceCtorEq, iff_false]
    split <;> simp

end FvdepAudit.Index.Proof
