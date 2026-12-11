import FvdepAudit.Doc.Proof.Valid
import FvdepAudit.Index.Spec

/-! A well-formed index's layout is a J1-valid value (contract U4 C6 `IndexValid`). -/

namespace FvdepAudit.Index.Proof

open FvdepCore.Json (Value)
open FvdepCore.Ids FvdepCore.Doc FvdepCore.Index FvdepAudit.Doc.Spec FvdepAudit.Index.Spec
open FvdepAudit.Json.Spec
open FvdepAudit.Doc.Proof (strs_ints strs_keys strs_depth strs_fit digest_size commit_size
  spelling_size size_eq_sum size_le_length sum_utf8Size_le)

/-! ## J1 validity of a well-formed index's layout -/

theorem ints_map {α : Type} (f : α → Value) (h : ∀ x, intsFit (f x) = true) :
    ∀ xs : List α, intsFitList (xs.map f) = true
  | [] => rfl
  | x :: xs => by simp [intsFitList, h x, ints_map f h xs]

theorem keys_map {α : Type} (f : α → Value) (h : ∀ x, keysAscend (f x) = true) :
    ∀ xs : List α, keysAscendList (xs.map f) = true
  | [] => rfl
  | x :: xs => by simp [keysAscendList, h x, keys_map f h xs]

theorem depth_map {α : Type} (f : α → Value) (n : Nat) (h : ∀ x, depth (f x) ≤ n) :
    ∀ xs : List α, depthList (xs.map f) ≤ n
  | [] => Nat.zero_le _
  | x :: xs => by
    simp only [List.map_cons, depthList]
    exact Nat.max_le.mpr ⟨h x, depth_map f n h xs⟩

theorem strings_map {α : Type} (f : α → Value) (P : α → Prop)
    (h : ∀ x, P x → stringsFit (f x) = true) :
    ∀ xs : List α, (∀ x ∈ xs, P x) → stringsFitList (xs.map f) = true
  | [], _ => rfl
  | x :: xs, hx => by
    simp only [List.map_cons, stringsFitList, Bool.and_eq_true]
    exact ⟨h x (hx x (by simp)), strings_map f P h xs fun y hy => hx y (by simp [hy])⟩

theorem text_size {cap : Nat} {s : String} (h : TextFits cap s) (hc : cap ≤ maxStringBytes) :
    s.utf8ByteSize ≤ maxStringBytes := Nat.le_trans h.2.1 hc

theorem status_size (s : Status) : (statusText s).utf8ByteSize ≤ maxStringBytes := by
  cases s <;> decide

theorem names_fit {xs : List String} (h : ∀ a ∈ xs, TextFits 1024 a) :
    stringsFitList (xs.map .str) = true := strs_fit xs fun x hx => text_size (h x hx) (by decide)

theorem obligation_ints (o : Obligation) : intsFit (obligationLayout o) = true := by
  simp [obligationLayout, intsFit, intsFitMembers, namesLayout, strs_ints]

theorem obligation_keys (o : Obligation) : keysAscend (obligationLayout o) = true := by
  simp [obligationLayout, keysAscend, keysAscendMembers, namesLayout, strs_keys]

theorem obligation_depth (o : Obligation) : depth (obligationLayout o) ≤ 2 := by
  simp [obligationLayout, depth, depthMembers, namesLayout, strs_depth]

theorem obligation_fit (o : Obligation) (h : ObligationWF o) :
    stringsFit (obligationLayout o) = true := by
  obtain ⟨hn, hax, -, -⟩ := h
  simp +decide [obligationLayout, stringsFit, stringsFitMembers, namesLayout, names_fit hax,
    text_size hn (by decide), status_size]

theorem compat_ints (c : Option Compat) : intsFit (compatLayout c) = true := by
  cases c <;> simp [compatLayout, intsFit, intsFitMembers, namesLayout, strs_ints]

theorem compat_keys (c : Option Compat) : keysAscend (compatLayout c) = true := by
  cases c <;> simp [compatLayout, keysAscend, keysAscendMembers, namesLayout, strs_keys]

theorem compat_depth (c : Option Compat) : depth (compatLayout c) ≤ 2 := by
  cases c <;> simp [compatLayout, depth, depthMembers, namesLayout, strs_depth]

theorem compat_fit (c : Option Compat) (h : ∀ x, c = some x → CompatWF x) :
    stringsFit (compatLayout c) = true := by
  cases c with
  | none => rfl
  | some x =>
    obtain ⟨⟨hax, -, -⟩, hv⟩ := h x rfl
    simp +decide [compatLayout, stringsFit, stringsFitMembers, namesLayout, names_fit hax,
      status_size, spelling_size hv]

theorem operation_ints (o : Operation) : intsFit (operationLayout o) = true := by
  simp [operationLayout, intsFit, intsFitMembers, compat_ints,
    ints_map obligationLayout obligation_ints]

theorem operation_keys (o : Operation) : keysAscend (operationLayout o) = true := by
  simp [operationLayout, keysAscend, keysAscendMembers, compat_keys,
    keys_map obligationLayout obligation_keys]

theorem operation_depth (o : Operation) : depth (operationLayout o) ≤ 4 := by
  have h1 := compat_depth o.compat
  have h2 := depth_map obligationLayout 2 obligation_depth o.obligations
  simp only [operationLayout, depth, depthMembers]
  omega

theorem operation_fit (o : Operation) (h : OperationWF o) :
    stringsFit (operationLayout o) = true := by
  obtain ⟨hm, hv, hd, hobs, -, hc⟩ := h
  simp +decide [operationLayout, stringsFit, stringsFitMembers, compat_fit o.compat hc,
    strings_map obligationLayout ObligationWF obligation_fit o.obligations hobs, digest_size hd,
    spelling_size hm, spelling_size hv]

/-- U11 B1: an id's printed text within the J1 string bound. -/
theorem id_size {id : EntryId} (h : IdWF id) : (idText id).utf8ByteSize ≤ maxStringBytes := by
  cases id with
  | operation m => exact spelling_size h
  | profile q => exact Nat.le_trans h.1 (by decide)

theorem kind_size (id : EntryId) : (kindText id).utf8ByteSize ≤ maxStringBytes := by
  cases id
  · show ("operation" : String).utf8ByteSize ≤ maxStringBytes
    decide
  · show ("profile" : String).utf8ByteSize ≤ maxStringBytes
    decide

theorem notice_ints (n : Notice) : intsFit (noticeLayout n) = true := by
  rcases n with ⟨m, x, r, rep⟩
  cases rep <;> simp [noticeLayout, replacementLayout, intsFit, intsFitMembers]

theorem notice_keys (n : Notice) : keysAscend (noticeLayout n) = true := by
  rcases n with ⟨m, x, r, rep⟩
  cases rep <;> simp [noticeLayout, replacementLayout, keysAscend, keysAscendMembers]

theorem notice_depth (n : Notice) : depth (noticeLayout n) ≤ 1 := by
  rcases n with ⟨m, x, r, rep⟩
  cases rep <;> simp [noticeLayout, replacementLayout, depth, depthMembers]

theorem notice_fit (n : Notice) (h : NoticeNodeWF n) : stringsFit (noticeLayout n) = true := by
  rcases n with ⟨id, x, r, rep⟩
  obtain ⟨hid, hx, hr, hrep⟩ := h
  cases rep with
  | none =>
    simp +decide [noticeLayout, replacementLayout, stringsFit, stringsFitMembers, id_size hid,
      spelling_size hx, text_size hr (by decide)]
  | some y =>
    simp +decide [noticeLayout, replacementLayout, stringsFit, stringsFitMembers, id_size hid,
      spelling_size hx, text_size hr (by decide), spelling_size (hrep y rfl)]

theorem removed_ints (r : Removed) : intsFit (removedLayout r) = true := by
  simp [removedLayout, intsFit, intsFitMembers]

theorem removed_keys (r : Removed) : keysAscend (removedLayout r) = true := by
  simp [removedLayout, keysAscend, keysAscendMembers]

theorem removed_depth (r : Removed) : depth (removedLayout r) ≤ 1 := by
  simp [removedLayout, depth, depthMembers]

theorem removed_fit (r : Removed) (h : RemovedNodeWF r) : stringsFit (removedLayout r) = true := by
  obtain ⟨hid, hx, hd, ht⟩ := h
  simp +decide [removedLayout, stringsFit, stringsFitMembers, id_size hid, kind_size,
    spelling_size hx, digest_size hd, text_size ht (by decide), commit_size]

/-! ## U10 I3: profile rows -/

open FvdepAudit.Package.Grammar.Spec

theorem plain_size {s : String} (h : PlainNameText s) : s.utf8ByteSize ≤ maxStringBytes :=
  Nat.le_trans h.1 (by decide)

theorem artifact_size {s : String} (h : ArtifactText s) : s.utf8ByteSize ≤ maxStringBytes := by
  obtain ⟨x, hcases, -⟩ := h
  have hl : s.length ≤ 135 := by
    rw [← String.length_toList]
    rcases hcases with ⟨he, hl⟩ | ⟨he, hl⟩ <;> simp [he, hl]
  have := size_le_length s
  simp only [maxStringBytes]
  omega

theorem option_size {s : String} (h : OptionText s) : s.utf8ByteSize ≤ maxStringBytes := by
  obtain ⟨k, v, he, -, hk, -, hv⟩ := h
  rw [size_eq_sum, he]
  have h1 := sum_utf8Size_le k
  have h2 : (v.map Char.utf8Size).sum ≤ 256 := by
    have := size_eq_sum (String.ofList v)
    rw [String.toList_ofList] at this
    omega
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, maxStringBytes]
  have : '='.utf8Size = 1 := rfl
  omega

theorem area_size (a : Area) : (areaText a).utf8ByteSize ≤ maxStringBytes := by cases a <;> decide

theorem claim_ints (c : ClaimStatus) : intsFit (claimLayout c) = true := by
  simp [claimLayout, intsFit, intsFitMembers, namesLayout, strs_ints]

theorem claim_keys (c : ClaimStatus) : keysAscend (claimLayout c) = true := by
  simp [claimLayout, keysAscend, keysAscendMembers, namesLayout, strs_keys]

theorem claim_depth (c : ClaimStatus) : depth (claimLayout c) ≤ 2 := by
  simp [claimLayout, depth, depthMembers, namesLayout, strs_depth]

theorem claim_fit (c : ClaimStatus) (h : ClaimWF c) : stringsFit (claimLayout c) = true := by
  obtain ⟨hn, hax, -, -⟩ := h
  simp +decide [claimLayout, stringsFit, stringsFitMembers, namesLayout, names_fit hax,
    plain_size hn, status_size]

theorem dev_ints (d : DevRow) : intsFit (devLayout d) = true := by
  simp [devLayout, intsFit, intsFitMembers, claim_ints]

theorem dev_keys (d : DevRow) : keysAscend (devLayout d) = true := by
  simp [devLayout, keysAscend, keysAscendMembers, claim_keys]

theorem dev_depth (d : DevRow) : depth (devLayout d) ≤ 3 := by
  have := claim_depth d.witness
  simp only [devLayout, depth, depthMembers]
  omega

theorem dev_fit (d : DevRow) (h : DevWF d) : stringsFit (devLayout d) = true := by
  obtain ⟨hn, hs, hw⟩ := h
  simp +decide [devLayout, stringsFit, stringsFitMembers, claim_fit d.witness hw,
    Nat.le_trans hn.1 (by decide : 64 ≤ maxStringBytes), text_size hs (by decide)]

theorem opRow_ints (o : OpRow) : intsFit (opRowLayout o) = true := by
  simp [opRowLayout, intsFit, intsFitMembers, claim_ints, ints_map devLayout dev_ints]

theorem opRow_keys (o : OpRow) : keysAscend (opRowLayout o) = true := by
  simp [opRowLayout, keysAscend, keysAscendMembers, claim_keys, keys_map devLayout dev_keys]

theorem opRow_depth (o : OpRow) : depth (opRowLayout o) ≤ 5 := by
  have h1 := claim_depth o.exact
  have h2 := depth_map devLayout 3 dev_depth o.deviations
  simp only [opRowLayout, depth, depthMembers]
  omega

theorem opRow_fit (o : OpRow) (h : OpRowWF o) : stringsFit (opRowLayout o) = true := by
  obtain ⟨hname, hapi, hcon, hmodel, hms, hdom, hds, hin, hout, has, hex, hdevs, -, -⟩ := h
  simp +decide [opRowLayout, stringsFit, stringsFitMembers, claim_fit o.exact hex,
    strings_map devLayout DevWF dev_fit o.deviations hdevs,
    Nat.le_trans hname.1 (by decide : 256 ≤ maxStringBytes), text_size hapi (by decide),
    spelling_size hcon, plain_size hmodel, text_size hms (by decide), plain_size hdom,
    text_size hds (by decide), plain_size hin, plain_size hout, text_size has (by decide)]

theorem row_ints (r : ProfileRow) : intsFit (profileRowLayout r) = true := by
  simp [profileRowLayout, intsFit, intsFitMembers, namesLayout, strs_ints,
    ints_map opRowLayout opRow_ints]

theorem row_keys (r : ProfileRow) : keysAscend (profileRowLayout r) = true := by
  simp [profileRowLayout, keysAscend, keysAscendMembers, namesLayout, strs_keys,
    keys_map opRowLayout opRow_keys]

theorem row_depth (r : ProfileRow) : depth (profileRowLayout r) ≤ 7 := by
  have h1 := depth_map opRowLayout 5 opRow_depth r.operations
  simp only [profileRowLayout, depth, depthMembers, namesLayout, strs_depth]
  omega

theorem row_fit (r : ProfileRow) (h : ProfileRowWF r) : stringsFit (profileRowLayout r) = true := by
  obtain ⟨hart, hdig, hid, hmod, hnotes, -, hops, -, -, hopts, -, -, -, hrun, hunc, -, -, hver⟩ := h
  simp +decide [profileRowLayout, stringsFit, stringsFitMembers, namesLayout, area_size,
    artifact_size hart, digest_size hdig, Nat.le_trans hid.1 (by decide : 256 ≤ maxStringBytes),
    Nat.le_trans hmod.1 (by decide : 1024 ≤ maxStringBytes), names_fit hnotes,
    strings_map opRowLayout OpRowWF opRow_fit r.operations hops,
    strs_fit r.options fun o ho => option_size (hopts o ho).1,
    Nat.le_trans hrun.1 (by decide : 64 ≤ maxStringBytes),
    strs_fit r.uncovered fun u hu => text_size (hunc u hu) (by decide), spelling_size hver]

theorem index_keys (i : IndexFile) : keysAscend (indexLayout i) = true := by
  rcases i with ⟨tc, ops, ns, rs, ps⟩
  cases ps <;>
    simp [indexLayout, keysAscend, keysAscendMembers, keys_map noticeLayout notice_keys,
      keys_map operationLayout operation_keys, keys_map removedLayout removed_keys,
      keys_map profileRowLayout row_keys]

theorem index_valid_layout (i : IndexFile) (h : IndexNodeWF i) :
    FvdepAudit.Json.Spec.Valid (indexLayout i) := by
  rcases i with ⟨tc, ops, ns, rs, ps⟩
  obtain ⟨ht, hops, -, hns, hrs, hpro, -⟩ := h
  refine ⟨?_, ?_, ?_, index_keys _⟩
  · cases ps <;>
      simp [indexLayout, intsFit, intsFitMembers, ints_map noticeLayout notice_ints,
        ints_map operationLayout operation_ints, ints_map removedLayout removed_ints,
        ints_map profileRowLayout row_ints, FvdepAudit.Json.Spec.maxInt]
  · cases ps with
    | none =>
      simp +decide [indexLayout, stringsFit, stringsFitMembers,
        strings_map noticeLayout NoticeNodeWF notice_fit ns hns,
        strings_map operationLayout OperationWF operation_fit ops hops,
        strings_map removedLayout RemovedNodeWF removed_fit rs hrs, text_size ht (by decide)]
    | some ps =>
      obtain ⟨hrows, -⟩ := hpro ps rfl
      simp +decide [indexLayout, stringsFit, stringsFitMembers,
        strings_map noticeLayout NoticeNodeWF notice_fit ns hns,
        strings_map operationLayout OperationWF operation_fit ops hops,
        strings_map profileRowLayout ProfileRowWF row_fit ps hrows,
        strings_map removedLayout RemovedNodeWF removed_fit rs hrs, text_size ht (by decide)]
  · have h1 := depth_map noticeLayout 1 notice_depth ns
    have h2 := depth_map operationLayout 4 operation_depth ops
    have h3 := depth_map removedLayout 1 removed_depth rs
    cases ps with
    | none =>
      simp only [indexLayout, depth, depthMembers, maxDepth]
      omega
    | some ps =>
      have h4 := depth_map profileRowLayout 7 row_depth ps
      simp only [indexLayout, depth, depthMembers, maxDepth]
      omega

end FvdepAudit.Index.Proof
