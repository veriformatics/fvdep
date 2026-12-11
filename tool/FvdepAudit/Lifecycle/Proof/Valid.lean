import FvdepAudit.Index.Proof.Valid
import FvdepAudit.Lifecycle.Spec

/-! A well-formed feed's layout is a J1-valid value (contract U11 A1, `LifecycleValid`). -/

namespace FvdepAudit.Lifecycle.Proof

open FvdepCore.Json (Value)
open FvdepCore.Ids FvdepCore.Doc FvdepCore.Lifecycle FvdepAudit.Doc.Spec FvdepAudit.Lifecycle.Spec
open FvdepCore.Index (Status Area EntryId)
open FvdepAudit.Index.Spec (statusText areaText)
open FvdepAudit.Json.Spec
open FvdepAudit.Doc.Proof (commit_size spelling_size)
open FvdepAudit.Index.Proof (ints_map keys_map depth_map strings_map text_size status_size
  plain_size area_size)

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
  rcases n with ⟨id, x, r, rep⟩
  cases rep <;> simp [noticeLayout, optVersionLayout, intsFit, intsFitMembers]

theorem notice_keys (n : Notice) : keysAscend (noticeLayout n) = true := by
  rcases n with ⟨id, x, r, rep⟩
  cases rep <;> simp [noticeLayout, optVersionLayout, keysAscend, keysAscendMembers]

theorem notice_depth (n : Notice) : depth (noticeLayout n) ≤ 1 := by
  rcases n with ⟨id, x, r, rep⟩
  cases rep <;> simp [noticeLayout, optVersionLayout, depth, depthMembers]

theorem notice_fit (n : Notice) (h : NoticeNodeWF n) : stringsFit (noticeLayout n) = true := by
  rcases n with ⟨id, x, r, rep⟩
  obtain ⟨hid, hx, hr, hrep⟩ := h
  cases rep with
  | none =>
    simp +decide [noticeLayout, optVersionLayout, stringsFit, stringsFitMembers, id_size hid,
      spelling_size hx, text_size hr (by decide)]
  | some y =>
    simp +decide [noticeLayout, optVersionLayout, stringsFit, stringsFitMembers, id_size hid,
      spelling_size hx, text_size hr (by decide), spelling_size (hrep y rfl)]

theorem compat_ints (c : Option Compat) : intsFit (compatLayout c) = true := by
  rcases c with _ | ⟨x, s, l⟩
  · rfl
  · cases l <;> simp [compatLayout, locatorLayout, intsFit, intsFitMembers]

theorem compat_keys (c : Option Compat) : keysAscend (compatLayout c) = true := by
  rcases c with _ | ⟨x, s, l⟩
  · rfl
  · cases l <;> simp [compatLayout, locatorLayout, keysAscend, keysAscendMembers]

theorem compat_depth (c : Option Compat) : depth (compatLayout c) ≤ 1 := by
  rcases c with _ | ⟨x, s, l⟩
  · simp [compatLayout, depth]
  · cases l <;> simp [compatLayout, locatorLayout, depth, depthMembers]

theorem compat_fit (c : Option Compat) (h : ∀ x, c = some x → CompatWF x) :
    stringsFit (compatLayout c) = true := by
  rcases c with _ | ⟨x, s, l⟩
  · rfl
  · obtain ⟨hv, hl⟩ := h ⟨x, s, l⟩ rfl
    cases l with
    | none =>
      simp +decide [compatLayout, locatorLayout, stringsFit, stringsFitMembers, status_size,
        spelling_size hv]
    | some q =>
      simp +decide [compatLayout, locatorLayout, stringsFit, stringsFitMembers, status_size,
        spelling_size hv, plain_size (hl q rfl)]

theorem op_ints (o : Op) : intsFit (opLayout o) = true := by
  simp [opLayout, intsFit, intsFitMembers, compat_ints]

theorem op_keys (o : Op) : keysAscend (opLayout o) = true := by
  simp [opLayout, keysAscend, keysAscendMembers, compat_keys]

theorem op_depth (o : Op) : depth (opLayout o) ≤ 2 := by
  have := compat_depth o.compat
  simp only [opLayout, depth, depthMembers]
  omega

theorem op_fit (o : Op) (h : OpWF o) : stringsFit (opLayout o) = true := by
  obtain ⟨hm, hv, hc⟩ := h
  simp +decide [opLayout, stringsFit, stringsFitMembers, compat_fit o.compat hc, spelling_size hm,
    spelling_size hv]

theorem profile_ints (r : Profile) : intsFit (profileLayout r) = true := by
  simp [profileLayout, intsFit, intsFitMembers]

theorem profile_keys (r : Profile) : keysAscend (profileLayout r) = true := by
  simp [profileLayout, keysAscend, keysAscendMembers]

theorem profile_depth (r : Profile) : depth (profileLayout r) ≤ 1 := by
  simp [profileLayout, depth, depthMembers]

theorem profile_fit (r : Profile) (h : ProfileWF r) : stringsFit (profileLayout r) = true := by
  obtain ⟨hq, hv⟩ := h
  simp +decide [profileLayout, stringsFit, stringsFitMembers, area_size,
    Nat.le_trans hq.1 (by decide : 256 ≤ maxStringBytes), spelling_size hv]

theorem removed_ints (r : Removed) : intsFit (removedLayout r) = true := by
  simp [removedLayout, intsFit, intsFitMembers]

theorem removed_keys (r : Removed) : keysAscend (removedLayout r) = true := by
  simp [removedLayout, keysAscend, keysAscendMembers]

theorem removed_depth (r : Removed) : depth (removedLayout r) ≤ 1 := by
  simp [removedLayout, depth, depthMembers]

theorem removed_fit (r : Removed) (h : RemovedNodeWF r) : stringsFit (removedLayout r) = true := by
  obtain ⟨hid, hv, ht⟩ := h
  simp +decide [removedLayout, stringsFit, stringsFitMembers, id_size hid, kind_size, commit_size,
    text_size ht (by decide), spelling_size hv]

theorem feed_keys (f : Feed) : keysAscend (feedLayout f) = true := by
  simp [feedLayout, keysAscend, keysAscendMembers, keys_map noticeLayout notice_keys,
    keys_map opLayout op_keys, keys_map profileLayout profile_keys,
    keys_map removedLayout removed_keys]

theorem feed_valid_layout (f : Feed) (h : FeedNodeWF f) :
    FvdepAudit.Json.Spec.Valid (feedLayout f) := by
  rcases f with ⟨tc, ns, ops, ps, rs⟩
  obtain ⟨ht, hns, hops, -, hps, -, hrs⟩ := h
  refine ⟨?_, ?_, ?_, feed_keys _⟩
  · simp [feedLayout, intsFit, intsFitMembers, ints_map noticeLayout notice_ints,
      ints_map opLayout op_ints, ints_map profileLayout profile_ints,
      ints_map removedLayout removed_ints, FvdepAudit.Json.Spec.maxInt]
  · simp +decide [feedLayout, stringsFit, stringsFitMembers,
      strings_map noticeLayout NoticeNodeWF notice_fit ns hns,
      strings_map opLayout OpWF op_fit ops hops,
      strings_map profileLayout ProfileWF profile_fit ps hps,
      strings_map removedLayout RemovedNodeWF removed_fit rs hrs, text_size ht (by decide)]
  · have h1 := depth_map noticeLayout 1 notice_depth ns
    have h2 := depth_map opLayout 2 op_depth ops
    have h3 := depth_map profileLayout 1 profile_depth ps
    have h4 := depth_map removedLayout 1 removed_depth rs
    simp only [feedLayout, depth, depthMembers, maxDepth]
    omega

end FvdepAudit.Lifecycle.Proof
