import FvdepAudit.Doc.Spec
import FvdepAudit.Grow.Text.Proof
import FvdepAudit.Package.Grammar.Proof

/-! Each shipped field check decides its D2 predicate (`Rule.check r v = true ↔ ruleHolds r v`). -/

namespace FvdepAudit.Doc.Proof

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepAudit.Doc.Spec

theorem digit_iff (c : Char) : c.isDigit = true ↔ Digit c := by
  simp [Char.isDigit, Digit, Char.le_def]

theorem isLowerHex_iff (c : Char) : isLowerHex c = true ↔ Digit c ∨ 'a' ≤ c ∧ c ≤ 'f' := by
  simp [isLowerHex, Digit]

theorem isDigest_iff (s : String) : isDigest s = true ↔ DigestText s := by
  simp [isDigest, DigestText, isLowerHex_iff, String.length_toList]

theorem twoDigits_eq (a b : Char) : twoDigits a b = num2 a b := rfl

theorem isUtc_iff (s : String) : isUtc s = true ↔ UtcText s := by
  unfold isUtc UtcText
  constructor
  · intro h
    split at h
    · rename_i y1 y2 y3 y4 o1 o2 d1 d2 h1 h2 m1 m2 s1 s2 heq
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      refine ⟨y1, y2, y3, y4, o1, o2, d1, d2, h1, h2, m1, m2, s1, s2, heq, ?_⟩
      obtain ⟨⟨⟨⟨⟨⟨⟨hd, ho1⟩, ho2⟩, hd1⟩, hd2⟩, hh⟩, hm⟩, hs⟩ := h
      exact ⟨fun c hc => (digit_iff c).mp (hd c hc), ho1, ho2, hd1, hd2, hh, hm, hs⟩
    · exact absurd h (by simp)
  · rintro
      ⟨y1, y2, y3, y4, o1, o2, d1, d2, h1, h2, m1, m2, s1, s2, heq, hd, ho1, ho2, hd1, hd2, hh, hm,
          hs⟩
    rw [heq]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨fun c hc => (digit_iff c).mpr (hd c hc), ho1⟩, ho2⟩, hd1⟩, hd2⟩, hh⟩, hm⟩, hs⟩

theorem isConstant_iff (s : String) : isConstant s = true ↔ ConstantText s := by
  simp only [isConstant, ConstantText, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun c hc => ⟨(h3 c hc).1, by simpa using (h3 c hc).2⟩⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun c hc => ⟨(h3 c hc).1, by simpa using (h3 c hc).2⟩⟩

theorem isProfileId_iff (s : String) : isProfileId s = true ↔ ProfileText s := by
  simp [isProfileId, ProfileText, Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower,
    Char.isDigit, Digit, Char.le_def, or_assoc, and_assoc]

theorem isArg_iff (first : Bool) (s : String) : isArg first s = true ↔ ArgText first s := by
  cases first <;> simp [isArg, ArgText, and_assoc]

theorem isText_iff (cap : Nat) (s : String) : isText cap s = true ↔ TextFits cap s := by
  simp [isText, TextFits, isControl, Control, and_assoc]

theorem ascendingStrs_iff : ∀ ns : List String, ascendingStrs ns = true ↔ Ascends ns
  | [] => by simp [ascendingStrs, Ascends]
  | [_] => by simp [ascendingStrs, Ascends]
  | a :: b :: rest => by simp [ascendingStrs, Ascends, ascendingStrs_iff (b :: rest)]

theorem statusAxiomsOk_iff (st : String) (ns : List String) :
    statusAxiomsOk st ns = true ↔ StatusAxioms st ns := by
  unfold statusAxiomsOk StatusAxioms
  split <;> simp_all [List.isEmpty_iff]

theorem strsOf_map : ∀ ns : List String, strsOf (ns.map .str) = some ns
  | [] => rfl
  | n :: ns => by simp [strsOf, strsOf_map ns]

theorem strsOf_some : ∀ {xs : List Value} {ns : List String}, strsOf xs = some ns → xs = ns.map .str
  | [], ns, h => by
    simp only [strsOf, Option.some.injEq] at h
    subst h
    rfl
  | .str s :: xs, ns, h => by
    simp only [strsOf, Option.map_eq_some_iff] at h
    obtain ⟨ns', h', rfl⟩ := h
    simp [strsOf_some h']
  | .null :: _, _, h | .bool _ :: _, _, h | .int _ :: _, _, h | .arr _ :: _, _, h | .obj _ :: _, _,
    h => by simp [strsOf] at h

theorem compatOk_iff (ms : List (String × Value)) :
    compatOk ms = true ↔
      ∃ (st : String) (ns : List String) (x : EntryVersion),
        ms = [("axioms", .arr (ns.map .str)), ("status", .str st), ("version", .str (toString x))] ∧
          (∀ n ∈ ns, TextFits 1024 n) ∧
          Ascends ns ∧ StatusAxioms st ns ∧ SpellingFits (toString x) := by
  constructor
  · intro h
    unfold compatOk at h
    split at h
    · rename_i axs st ver
      cases hs : strsOf axs with
      | none => simp [hs] at h
      | some ns =>
        simp only [hs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h4
        refine
          ⟨st, ns, x, ?_, fun n hn => (isText_iff 1024 n).mp (h1 n hn),
            (ascendingStrs_iff ns).mp h2, (statusAxiomsOk_iff st ns).mp h3, ?_⟩
        · rw [strsOf_some hs, EntryVersion.toString_parse hx]
        · unfold SpellingFits
          rw [EntryVersion.toString_parse hx]
          exact h5
    · simp at h
  · rintro ⟨st, ns, x, rfl, h1, h2, h3, h4⟩
    simp only [compatOk, strsOf_map, EntryVersion.parse_toString, Option.isSome_some,
      Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact
      ⟨⟨⟨⟨fun n hn => (isText_iff 1024 n).mpr (h1 n hn), (ascendingStrs_iff ns).mpr h2⟩,
            (statusAxiomsOk_iff st ns).mpr h3⟩,
          trivial⟩,
        h4⟩

open FvdepAudit.Package.Grammar.Proof in
/-- U10 P5: a canonical `<id>@<version>` within the document bound. -/
theorem contractRef_iff (s : String) :
    (ModuleRef.parse s).any (·.version.isSome) = true ∧ s.utf8ByteSize ≤ 65536 ↔
      ∃ (m : ModuleId) (x : EntryVersion),
        s = toString (ModuleRef.mk m (some x)) ∧
          SpellingFits (toString (ModuleRef.mk m (some x))) := by
  simp only [Option.any_eq_true, SpellingFits]
  constructor
  · rintro ⟨⟨r, hr, hv⟩, hb⟩
    obtain ⟨m, v⟩ := r
    cases v with
    | none => simp at hv
    | some x =>
      have := ModuleRef.toString_parse hr
      exact
        ⟨m, x, this.symm, by
          rw [this]; exact hb⟩
  · rintro ⟨m, x, rfl, hb⟩
    exact ⟨⟨_, ModuleRef.parse_toString _, rfl⟩, hb⟩

open FvdepAudit.Package.Grammar.Proof in
/-- U11 A1: the entry-id check decides `EntryIdText`. -/
theorem isEntryId_iff (s : String) : isEntryId s = true ↔ EntryIdText s := by
  unfold isEntryId EntryIdText
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, isPackageId_iff]
  constructor
  · rintro (⟨h, hb⟩ | h)
    · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
      exact
        Or.inl
          ⟨m, (ModuleId.toString_parse hm).symm, by
            rw [ModuleId.toString_parse hm]; exact hb⟩
    · exact Or.inr h
  · rintro (⟨m, rfl, hb⟩ | h)
    · exact Or.inl ⟨by simp [ModuleId.parse_toString], hb⟩
    · exact Or.inr h

open FvdepAudit.Package.Grammar.Proof in
theorem locatorOk_iff (t : Value) :
    locatorOk t = true ↔
      t = .null ∨ ∃ s, t = .str s ∧ FvdepAudit.Package.Grammar.Spec.PlainNameText s := by
  cases t <;> simp [locatorOk, isPlainText_iff]

/-- U11 A1: the lifecycle compat check decides `FeedCompatValue` on an object. -/
theorem feedCompatOk_iff (ms : List (String × Value)) :
    feedCompatOk ms = true ↔ FeedCompatValue (.obj ms) := by
  unfold FeedCompatValue
  constructor
  · intro h
    unfold feedCompatOk at h
    split at h
    · rename_i st t ver
      simp only [Bool.and_eq_true, List.contains_iff_mem, locatorOk_iff, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hst, ht⟩, hv⟩, hb⟩ := h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hv
      refine ⟨st, t, x, ?_, hst, ht, ?_⟩
      · rw [EntryVersion.toString_parse hx]
      · unfold SpellingFits
        rw [EntryVersion.toString_parse hx]
        exact hb
    · simp at h
  · rintro ⟨st, t, x, h, hst, ht, hx⟩
    simp only [Value.obj.injEq] at h
    subst h
    simp only [feedCompatOk, Bool.and_eq_true, List.contains_iff_mem, locatorOk_iff,
      EntryVersion.parse_toString, Option.isSome_some, decide_eq_true_eq]
    exact ⟨⟨⟨hst, ht⟩, trivial⟩, hx⟩

/-! ## U13 growth members -/

theorem inRange_iff (lo hi : Nat) (n : Int) :
    inRange lo hi n = true ↔ ∃ k : Nat, n = (k : Int) ∧ lo ≤ k ∧ k ≤ hi := by
  simp only [inRange, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨n.toNat, by omega, by omega, by omega⟩
  · rintro ⟨k, rfl, h1, h2⟩
    exact ⟨by omega, by omega⟩

theorem maxInt_eq : FvdepCore.Json.maxInt = 9007199254740991 := rfl

theorem maxTime_eq : FvdepCore.Grow.Text.maxTime = 253402300799 := rfl

theorem resultNames_iff (s : String) :
    FvdepCore.Grow.Text.resultNames.contains s = true ↔ ∃ r, s = resultTextS r := by
  simp only [FvdepCore.Grow.Text.resultNames, List.contains_iff_mem, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨.admitted, rfl⟩
    · exact ⟨.drafted, rfl⟩
    · exact ⟨.refused, rfl⟩
    · exact ⟨.declined, rfl⟩
    · exact ⟨.abandoned, rfl⟩
    · exact ⟨.superseded, rfl⟩
  · rintro ⟨r, rfl⟩
    cases r <;> simp [resultTextS]

open FvdepAudit.Grow.Text.Proof in
theorem growRecOk_iff (v : Value) : growRecOk v = true ↔ ∃ r, RecNodeWF r ∧ v = recLayout r := by
  constructor
  · intro h
    unfold growRecOk at h
    split at h
    · rename_i b n d
      simp only [Bool.and_eq_true, inRange_iff, isName_iff, isDigest_iff, maxInt_eq] at h
      obtain ⟨⟨⟨k, rfl, -, hk⟩, hn⟩, hd⟩ := h
      exact ⟨⟨k, n, d⟩, ⟨hk, hn, hd⟩, rfl⟩
    · simp at h
  · rintro ⟨⟨k, n, d⟩, ⟨hk, hn, hd⟩, rfl⟩
    simp only [recLayout, growRecOk, Bool.and_eq_true, inRange_iff, isName_iff, isDigest_iff,
      maxInt_eq]
    exact ⟨⟨⟨k, rfl, Nat.zero_le _, hk⟩, hn⟩, hd⟩

theorem recOrNullOk_iff (a : Value) :
    recOrNullOk a = true ↔
      ∃ o : Option FvdepCore.Grow.Rec,
        (∀ r, o = some r → RecNodeWF r) ∧ a = (o.map recLayout).getD .null := by
  constructor
  · intro h
    cases a
    case null => exact ⟨none, by simp, rfl⟩
    case obj ms =>
      obtain ⟨r, hr, he⟩ := (growRecOk_iff (.obj ms)).mp h
      exact ⟨some r, by simpa using hr, by simpa using he⟩
    all_goals simp [recOrNullOk] at h
  · rintro ⟨o, ho, rfl⟩
    cases o with
    | none => rfl
    | some r =>
      have := (growRecOk_iff (recLayout r)).mpr ⟨r, ho r rfl, rfl⟩
      simpa [recOrNullOk, recLayout] using this

theorem textOrNullOk_iff (v : Value) :
    textOrNullOk v = true ↔
      ∃ o : Option String, (∀ s, o = some s → TextFits 1024 s) ∧ v = (o.map .str).getD .null := by
  constructor
  · intro h
    cases v
    case null => exact ⟨none, by simp, rfl⟩
    case str s => exact ⟨some s, by simpa [textOrNullOk, isText_iff] using h, rfl⟩
    all_goals simp [textOrNullOk] at h
  · rintro ⟨o, ho, rfl⟩
    cases o with
    | none => rfl
    | some s => simpa [textOrNullOk, isText_iff] using ho s rfl

theorem oidOrNullOk_iff (v : Value) :
    oidOrNullOk v = true ↔
      ∃ o : Option Commit, v = (o.map fun c => .str (toString c)).getD .null := by
  constructor
  · intro h
    cases v
    case null => exact ⟨none, rfl⟩
    case str s =>
      simp only [oidOrNullOk] at h
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
      exact ⟨some c, by simp [(Commit.toString_parse hc)]⟩
    all_goals simp [oidOrNullOk] at h
  · rintro ⟨o, rfl⟩
    cases o with
    | none => rfl
    | some c => simp [oidOrNullOk, Commit.parse_toString]

open FvdepAudit.Grow.Text.Proof in
theorem urlOrNullOk_iff (v : Value) :
    urlOrNullOk v = true ↔
      ∃ o : Option String,
        (∀ x, o = some x → FvdepAudit.Grow.Text.Spec.UrlText x) ∧ v = (o.map .str).getD .null := by
  constructor
  · intro h
    cases v
    case null => exact ⟨none, by simp, rfl⟩
    case str s => exact ⟨some s, by simpa [urlOrNullOk, isUrl_iff] using h, rfl⟩
    all_goals simp [urlOrNullOk] at h
  · rintro ⟨o, ho, rfl⟩
    cases o with
    | none => rfl
    | some s => simpa [urlOrNullOk, isUrl_iff] using ho s rfl

theorem growEndOk_iff (ms : List (String × Value)) :
    growEndOk ms = true ↔ ∃ e, EndNodeWF e ∧ Value.obj ms = endLayout e := by
  constructor
  · intro h
    unfold growEndOk at h
    split at h
    · rename_i a t c r res tip
      simp only [Bool.and_eq_true, recOrNullOk_iff, inRange_iff, textOrNullOk_iff, resultNames_iff,
        oidOrNullOk_iff, maxTime_eq] at h
      obtain
        ⟨⟨⟨⟨⟨⟨o, ho, rfl⟩, ⟨kt, rfl, -, ht⟩⟩, ⟨kc, rfl, -, hc⟩⟩, ⟨orr, hor, rfl⟩⟩, ⟨res', rfl⟩⟩,
          ⟨ot, rfl⟩⟩ :=
        h
      exact ⟨⟨o, kt, kc, orr, res', ot⟩, ⟨ho, ht, hc, hor⟩, rfl⟩
    · simp at h
  · rintro ⟨⟨o, t, c, r, res, tip⟩, ⟨ho, ht, hc, hr⟩, he⟩
    simp only [endLayout, Value.obj.injEq] at he
    subst he
    simp only [growEndOk, Bool.and_eq_true, recOrNullOk_iff, inRange_iff, textOrNullOk_iff,
      resultNames_iff, oidOrNullOk_iff, maxTime_eq]
    exact
      ⟨⟨⟨⟨⟨⟨o, ho, rfl⟩, ⟨t, rfl, Nat.zero_le _, ht⟩⟩, ⟨c, rfl, Nat.zero_le _, hc⟩⟩, ⟨r, hr, rfl⟩⟩,
          ⟨res, rfl⟩⟩,
        ⟨tip, rfl⟩⟩

open FvdepAudit.Grow.Text.Proof in
theorem growInputOk_iff (ms : List (String × Value)) :
    growInputOk ms = true ↔ ∃ i, InputNodeWF i ∧ Value.obj ms = inputLayout i := by
  constructor
  · intro h
    unfold growInputOk at h
    split at h
    · rename_i t b n d u
      simp only [Bool.and_eq_true, inRange_iff, isName_iff, isDigest_iff, isUrl_iff, maxTime_eq,
        maxInt_eq] at h
      obtain ⟨⟨⟨⟨⟨kt, rfl, -, ht⟩, ⟨kb, rfl, -, hb⟩⟩, hn⟩, hd⟩, hu⟩ := h
      exact ⟨.stored kt kb n d u, ⟨ht, hb, hn, hd, hu⟩, rfl⟩
    · rename_i a t n u
      simp only [Bool.and_eq_true, isText_iff, inRange_iff, isName_iff, urlOrNullOk_iff,
        maxTime_eq] at h
      obtain ⟨⟨⟨ha, ⟨kt, rfl, -, ht⟩⟩, hn⟩, ⟨o, ho, rfl⟩⟩ := h
      exact ⟨.absent a kt n o, ⟨ha, ht, hn, ho⟩, rfl⟩
    · simp at h
  · rintro ⟨i, hi, he⟩
    cases i with
    | stored t b n d u =>
      obtain ⟨ht, hb, hn, hd, hu⟩ := hi
      simp only [inputLayout, Value.obj.injEq] at he
      subst he
      simp only [growInputOk, Bool.and_eq_true, inRange_iff, isName_iff, isDigest_iff, isUrl_iff,
        maxTime_eq, maxInt_eq]
      exact ⟨⟨⟨⟨⟨t, rfl, Nat.zero_le _, ht⟩, ⟨b, rfl, Nat.zero_le _, hb⟩⟩, hn⟩, hd⟩, hu⟩
    | absent a t n u =>
      obtain ⟨ha, ht, hn, hu⟩ := hi
      simp only [inputLayout, Value.obj.injEq] at he
      subst he
      simp only [growInputOk, Bool.and_eq_true, isText_iff, inRange_iff, isName_iff,
        urlOrNullOk_iff, maxTime_eq]
      exact ⟨⟨⟨ha, ⟨t, rfl, Nat.zero_le _, ht⟩⟩, hn⟩, ⟨u, hu, rfl⟩⟩

theorem check_range (lo hi : Nat) (v : Value) :
    (Rule.range lo hi).check v = true ↔ ruleHolds (.range lo hi) v := by
  cases v <;> simp [Rule.check, ruleHolds, inRange_iff]

theorem check_rangeOrNull (lo hi : Nat) (v : Value) :
    (Rule.rangeOrNull lo hi).check v = true ↔ ruleHolds (.rangeOrNull lo hi) v := by
  cases v <;> simp [Rule.check, ruleHolds, inRange_iff]

theorem check_digestOrNull (v : Value) :
    Rule.digestOrNull.check v = true ↔ ruleHolds .digestOrNull v := by
  cases v <;> simp [Rule.check, ruleHolds, isDigest_iff]

open FvdepAudit.Grow.Text.Proof in
theorem check_growName (v : Value) : Rule.growName.check v = true ↔ ruleHolds .growName v := by
  cases v <;> simp [Rule.check, ruleHolds, isName_iff]

open FvdepAudit.Grow.Text.Proof in
theorem check_growTarget (v : Value) :
    Rule.growTarget.check v = true ↔ ruleHolds .growTarget v := by
  cases v <;> simp [Rule.check, ruleHolds, isTarget_iff]

open FvdepAudit.Grow.Text.Proof in
theorem check_growPid (v : Value) : Rule.growPid.check v = true ↔ ruleHolds .growPid v := by
  cases v <;> simp [Rule.check, ruleHolds, isPid_iff]

open FvdepAudit.Grow.Text.Proof in
theorem check_growPkg (v : Value) : Rule.growPkg.check v = true ↔ ruleHolds .growPkg v := by
  cases v <;> simp [Rule.check, ruleHolds, isTransportName_iff]

open FvdepAudit.Grow.Text.Proof in
theorem check_date (v : Value) : Rule.date.check v = true ↔ ruleHolds .date v := by
  cases v <;> simp [Rule.check, ruleHolds, isDate_iff]

theorem check_growEnd (v : Value) : Rule.growEnd.check v = true ↔ ruleHolds .growEnd v := by
  cases v
  case obj ms => simpa [Rule.check, ruleHolds] using growEndOk_iff ms
  all_goals simp [Rule.check, ruleHolds, endLayout]

theorem check_growInput (v : Value) : Rule.growInput.check v = true ↔ ruleHolds .growInput v := by
  cases v
  case obj ms => simpa [Rule.check, ruleHolds] using growInputOk_iff ms
  all_goals
    simp only [Rule.check, ruleHolds, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro i _ he
    cases i <;> simp [inputLayout] at he

open FvdepAudit.Package.Grammar.Proof in
theorem check_iff (r : Rule) (v : Value) : r.check v = true ↔ ruleHolds r v := by
  cases r
  case range lo hi => exact check_range lo hi v
  case rangeOrNull lo hi => exact check_rangeOrNull lo hi v
  case digestOrNull => exact check_digestOrNull v
  case growName => exact check_growName v
  case growTarget => exact check_growTarget v
  case growPid => exact check_growPid v
  case growPkg => exact check_growPkg v
  case date => exact check_date v
  case growEnd => exact check_growEnd v
  case growInput => exact check_growInput v
  all_goals
    cases v <;>
      simp [Rule.check, ruleHolds, isPackageId_iff, isArtifact_iff, isRuntime_iff, isOption_iff,
        isOpName_iff, isDevName_iff, isPlainText_iff, isProfileModule_iff, isEntryId_iff,
        feedCompatOk_iff, FeedCompatValue]
  · constructor
    · intro h
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
      exact ⟨c, (Commit.toString_parse hc).symm⟩
    · rintro ⟨c, rfl⟩
      simp [Commit.parse_toString]
  · exact isDigest_iff _
  · exact isUtc_iff _
  · constructor
    · rintro ⟨h, hb⟩
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp h
      exact
        ⟨m, (ModuleId.toString_parse hm).symm, by
          rw [ModuleId.toString_parse hm]; exact hb⟩
    · rintro ⟨m, rfl, hb⟩
      exact ⟨by simp [ModuleId.parse_toString], hb⟩
  · constructor
    · rintro ⟨h, hb⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
      exact
        ⟨x, (EntryVersion.toString_parse hx).symm, by
          rw [EntryVersion.toString_parse hx]; exact hb⟩
    · rintro ⟨x, rfl, hb⟩
      exact ⟨by simp [EntryVersion.parse_toString], hb⟩
  · exact isConstant_iff _
  · exact isProfileId_iff _
  · exact isArg_iff _ _
  · exact isText_iff _ _
  · exact isText_iff _ _
  · constructor
    · rintro ⟨h, hb⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
      exact
        ⟨x, (EntryVersion.toString_parse hx).symm, by
          rw [EntryVersion.toString_parse hx]; exact hb⟩
    · rintro ⟨x, rfl, hb⟩
      exact ⟨by simp [EntryVersion.parse_toString], hb⟩
  · exact compatOk_iff _
  · simp [isControl, Control]
  · exact contractRef_iff _
  · exact isText_iff _ _

end FvdepAudit.Doc.Proof
