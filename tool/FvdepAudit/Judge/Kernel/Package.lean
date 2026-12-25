import FvaRecheck.Proof
import FvdepAudit.Json.Proof.Text
import FvdepAudit.Judge.Kernel.Proof
import FvdepCore.Judge.Recheck

/-! Proofs: the shared package `fvaRecheck` inside K (contract `docs/contracts/U7-judge.md` K1–K3):
its classifier over `rulesOf` = K2's table, so `kernelStatus` meets K2's spec; what one of its
attempts answers = `kernelStatus`; the arguments + the config it renders = K1's + K3's. -/

namespace FvdepAudit.Judge.Proof

open FvdepCore.Evidence FvdepCore.Phase FvdepCore.Sandbox FvdepCore.Judge
  FvdepAudit.Judge.Kernel.Spec FvdepAudit.Judge.Kernel.Table

/-! ## Bytes -/

theorem toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
  fun_induction ByteArray.toList.loop b i r with
  | case1 i r h
    ih =>
    have h' : i < b.data.toList.length := by
      rw [Array.length_toList]
      exact h
    rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append,
      List.drop_eq_getElem_cons h', Array.getElem_toList]
    have e : b.get! i = b.data[i]'h := getElem!_pos b.data i h
    rw [e]
  | case2 i r
    h =>
    have h' : b.data.toList.length ≤ i := by
      rw [Array.length_toList]
      exact Nat.le_of_not_lt h
    rw [List.drop_of_length_le h', List.append_nil]

theorem toList_eq (b : ByteArray) : b.toList = b.data.toList := by
  rw [ByteArray.toList, toList_loop, List.reverse_nil, List.nil_append, List.drop_zero]

theorem kept_stream (b : List UInt8) (w : Bool) : (keptOf b w).stream = ⟨b, w⟩ := by
  simp only [FvaRecheck.Kept.stream, keptOf, toList_eq]

/-! ## con-leche's notes -/

theorem skipNotes_idem (xs : List UInt8) : skipNotes (skipNotes xs) = skipNotes xs := by
  fun_induction skipNotes xs with
  | case1 _ _ _ _ _ ih => exact ih
  | case2 xs h1 h2 =>
    rw [skipNotes, ite_eq_left h1]
    split
    · next hr =>
        rw [h2] at hr
        cases hr
    · rfl
  | case3 xs h => rw [skipNotes, ite_eq_right h]

theorem declineDetail_err (k : Kernel) (err : ByteArray) :
    declineDetail ⟨(pastNotes k err).toArray⟩ = declineDetail err := by
  cases k <;> simp [declineDetail, pastNotes, skipNotes_idem]

/-! ## The rules -/

theorem digits_eq (b : ByteArray) :
    FvaRecheck.isDigitsBetween (utf8 conAcceptHead) (utf8 conAcceptTail) b.data.toList =
      isConAccept b := by
  rw [Bool.eq_iff_iff, FvaRecheck.isDigitsBetween_iff, isConAccept_iff]
  constructor
  · rintro ⟨ds, h, hne, hd⟩
    exact ⟨ds, hne, hd, h⟩
  · rintro ⟨ds, hne, hd, h⟩
    exact ⟨ds, h, hne, hd⟩

theorem find2 {α β : Type} (p : α → Bool) (f : α → β) (d : β) (a b : α) :
    (([a, b].find? p).map f).getD d = if p a then f a else if p b then f b else d := by
  simp only [List.find?]
  cases p a <;> cases p b <;> rfl

theorem find3 {α β : Type} (p : α → Bool) (f : α → β) (d : β) (a b c : α) :
    (([a, b, c].find? p).map f).getD d =
      if p a then f a else if p b then f b else if p c then f c else d := by
  simp only [List.find?]
  cases p a <;> cases p b <;> cases p c <;> rfl

/-- `kernelTable` over the package's statuses (a decline's detail read apart). -/
def packageTable (k : Kernel) (code : Nat) (out err : ByteArray) (whole : Bool) :
    FvaRecheck.Status :=
  if whole && acceptsB k code out err then .accept
  else
    if rejectsB k code out err then .reject
    else if declinesB k code err then .decline "" else .crash

/-- The package's classifier over kernel `k`'s rules on a child that exited with `c`. -/
theorem classify_table (re : FvaRecheck.Search) (k : Kernel) (c : Nat) (out err : ByteArray)
    (whole : Bool) :
    FvaRecheck.classify re (rulesOf k)
        ⟨.exited c, ⟨out.data.toList, whole⟩, ⟨pastNotes k err, whole⟩⟩ =
      some (packageTable k c out err whole) := by
  have hd := digits_eq out
  simp only [utf8] at hd
  unfold FvaRecheck.classify packageTable
  simp only
  by_cases h : 128 < c
  · obtain ⟨n, rfl⟩ : ∃ n, c = n + 3 := ⟨c - 3, by omega⟩
    rw [ite_eq_left h]
    cases k <;> simp [acceptsB, rejectsB, declinesB]
  · rw [ite_eq_right h]
    cases k <;> simp only [rulesOf, find2, find3, ruleBytes] <;> rcases c with _ | _ | _ | c <;>
      simp [FvaRecheck.Rule.matches, FvaRecheck.Test.holds, FvaRecheck.Obs.stream,
        FvaRecheck.Select.run, acceptsB, rejectsB, declinesB, pastNotes, bytesAre, bytesStart, ← hd,
        FvaRecheck.Rule.result, FvaRecheck.Detail.render]

theorem result_exited (re : FvaRecheck.Search) (k : Kernel) (d c : Nat) (out err : ByteArray)
    (whole : Bool) (o : FvaRecheck.Observation) (he : o.end = .exited c)
    (hr : o.err.bytes = ⟨(pastNotes k err).toArray⟩) :
    resultOf d o
        (FvaRecheck.classify re (rulesOf k)
          ⟨.exited c, ⟨out.data.toList, whole⟩, ⟨pastNotes k err, whole⟩⟩) =
      .status (kernelTable k c out err whole) := by
  rw [classify_table]
  unfold resultOf packageTable kernelTable
  simp only [he, hr, declineDetail_err]
  cases whole && acceptsB k c out err <;> cases rejectsB k c out err <;> cases declinesB k c err <;>
    rfl

theorem table_high (k : Kernel) (n : Nat) (out err : ByteArray) (whole : Bool) :
    kernelTable k (128 + n) out err whole = .crash := by
  rw [show 128 + n = (125 + n) + 3 by omega]
  cases k <;> simp [kernelTable, acceptsB, rejectsB, declinesB]

/-! ## K2 -/

/-- The package's reading of a kernel run = K2's table, whatever the two measures. -/
theorem kernelStatus_table (k : Kernel) (r : KernelRun) (ms kib : Nat) :
    kernelStatus k r.deadline (observationOf k r ms kib) = tableStatus k r := by
  rcases r with ⟨outcome, frame, out, err, whole, dl⟩
  unfold kernelStatus
  rw [FvaRecheck.classifyWhy_fst]
  simp only [observationOf, kept_stream]
  cases outcome with
  | setupFailed d => simp [endOf, resultOf, tableStatus]
  | protocol => simp [endOf, resultOf, tableStatus]
  | timedOut => simp [endOf, resultOf, tableStatus, FvaRecheck.classify]
  | exited n =>
    cases frame with
    | invalid => simp [endOf, resultOf, tableStatus]
    | overflow => simp [endOf, resultOf, tableStatus]
    | ok child files full =>
      by_cases h1 : child.helperExit = n
      · by_cases h2 : files = 0
        · subst h2
          cases full
          · cases child with
            | notStarted w => simp [endOf, resultOf, tableStatus, h1]
            | signaled
              s =>
              have e :
                endOf ⟨.exited n, .ok (.signaled s) 0 false, out, err, whole, dl⟩ =
                  .exited (128 + s) := by
                simp [endOf, h1]
              have t :
                tableStatus k ⟨.exited n, .ok (.signaled s) 0 false, out, err, whole, dl⟩ =
                  .status .crash := by
                simp [tableStatus, h1]
              rw [e, t]
              rw [result_exited (k := k) (err := err) _ _ _ _ _ _ rfl rfl, table_high]
            | exited
              c =>
              have e :
                endOf ⟨.exited n, .ok (.exited c) 0 false, out, err, whole, dl⟩ = .exited c := by
                simp [endOf, h1]
              have t :
                tableStatus k ⟨.exited n, .ok (.exited c) 0 false, out, err, whole, dl⟩ =
                  .status (kernelTable k c out err whole) := by
                simp [tableStatus, h1]
              rw [e, t]
              rw [result_exited (k := k) (err := err) _ _ _ _ _ _ rfl rfl]
          · simp [endOf, resultOf, tableStatus, h1]
        · simp [endOf, resultOf, tableStatus, h1, h2]
      · simp [endOf, resultOf, tableStatus, h1]

/-- U7 K2 `kernelStatusExact`. -/
theorem kernelStatus_exact (k : Kernel) (r : KernelRun) (ms kib : Nat) :
    let s := (kernelStatus k r.deadline (observationOf k r ms kib)).shape
    (s = .accept ↔ ∃ c, Exited r c ∧ r.whole = true ∧ Accepts k c r.stdout r.stderr) ∧
      (s = .reject ↔ ∃ c, Exited r c ∧ Rejects k c r.stdout r.stderr) ∧
      (s = .decline ↔ ∃ c, Exited r c ∧ Declines k c r.stderr) ∧
      (∀ code, s = .infra code ↔ IsInfra r code) ∧
      ∀ t, s = .timeout t ↔ r.outcome = .timedOut ∧ t = r.deadline := by
  rw [kernelStatus_table]
  exact tableStatus_exact k r

/-- U7 K2 `attemptExact`. -/
theorem attempt_exact (k : Kernel) (inv : FvaRecheck.Invocation) (sha : String)
    (pins : List (String × String × String)) (deadline : Nat) (o : FvaRecheck.Observation)
    (h : inv.kernel.rules = rulesOf k) :
    attemptResult deadline (FvaRecheck.toAttempt inv sha pins (.ok o)) =
        some (kernelStatus k deadline o) ∧
      ∀ (ms : Nat) (records : ByteArray),
        kernelStatus k deadline
            { o with
              wallMs := ms, statusRecords := records } =
          kernelStatus k deadline o := by
  refine ⟨?_, fun _ _ => rfl⟩
  simp only [FvaRecheck.toAttempt, attemptResult, kernelStatus, h]

/-! ## K1 + K3 -/

theorem render_append (x c : String) (a b : List FvaRecheck.Piece) :
    FvaRecheck.render x c (a ++ b) = FvaRecheck.render x c a ++ FvaRecheck.render x c b := by
  simp [FvaRecheck.render, String.join_append]

theorem splitAt_eq (pat : List Char) :
    ∀ (xs : List Char) {a b : List Char}, splitAt? pat xs = some (a, b) → xs = a ++ pat ++ b
  | [], a, b, h => by
    unfold splitAt? at h
    split at h
    · next hp =>
        cases h
        simp [List.isEmpty_iff.1 hp]
    · cases h
  | c :: cs, a, b, h => by
    unfold splitAt? at h
    split at h
    · next hp =>
        cases h
        obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 hp
        rw [← ht, List.drop_left, List.nil_append]
    · cases hs : splitAt? pat cs with
      | none =>
        rw [hs] at h
        cases h
      | some x =>
        rw [hs] at h
        cases h
        rw [splitAt_eq pat cs hs]
        simp

/-- A template renders the text it was made from. -/
theorem render_template (t c : String) : FvaRecheck.render e2Path c (pieceTemplate t) = t := by
  unfold pieceTemplate
  split
  · next a b h =>
      apply String.toList_injective
      rw [splitAt_eq _ _ h]
      simp [FvaRecheck.render, String.join]
  · simp [FvaRecheck.render, String.join]

/-- U7 K1 `argvExact`. -/
theorem argv_exact (p : VProfile) (stub : Option (String × String)) (bin : String) (k : Kernel) :
    bin :: (packageKernel p stub k).argv.map (FvaRecheck.render e2Path nanodaPath) =
      kernelArgvAt bin (p.kernel k).threads k := by
  cases k <;> simp [packageKernel, piecesOf, kernelArgvAt, FvaRecheck.render, String.join]

theorem textOfBytes_utf8 (s : String) : FvdepCore.Index.Command.textOfBytes s.toUTF8 = s := by
  simp [FvdepCore.Index.Command.textOfBytes, String.fromUTF8?, String.fromUTF8, s.isValidUTF8]

/-- U7 K3 `configExact`. -/
theorem config_exact (p : VProfile) (k : Kernel) :
    (configOf p k).map (fun c => (FvaRecheck.render e2Path nanodaPath c).toUTF8) =
      if k = .nanoda then some (nanodaConfig p.allowlist p.nanoda.threads) else none := by
  cases k with
  | lean => rfl
  | conLeche => rfl
  | nanoda =>
    obtain ⟨s, hs⟩ := FvdepAudit.Json.Proof.print_text (nanodaValue p.allowlist p.nanoda.threads)
    simp only [configOf, Option.map_some, nanodaConfig, hs, textOfBytes_utf8, render_template,
      ↓reduceIte]

/-- U7 K1 + K3 `requestExact`. -/
theorem request_exact (p : VProfile) (sys work e2 digest : String)
    (stubs : List (Kernel × String × String)) (bin : String) (k : Kernel) :
    let q := request p sys work e2 digest stubs
    q.exportFile = some ⟨e2, digest⟩ ∧
      q.selected = kernels.map kernelId ∧
      q.policy = .fvdep ∧
      q.canaries = none ∧
      q.profile.proofJobs = 1 ∧
      q.mode = .full ∧
      q.profile.kernels.map (·.id) = q.selected ∧
      ∃ x ∈ q.profile.kernels,
        x.id = kernelId k ∧
          x.rules = rulesOf k ∧
          bin :: x.argv.map (FvaRecheck.render e2Path nanodaPath) =
            kernelArgvAt bin (p.kernel k).threads k ∧
          (x.config.map fun c => (FvaRecheck.render e2Path nanodaPath c).toUTF8) =
            (if k = .nanoda then some (nanodaConfig p.allowlist p.nanoda.threads) else none) ∧
          x.pins = [(x.exe, (x.pins.head?.map (·.2)).getD "")] ∧
          (stubs.lookup k = none →
            x.pins = [(.sysroot ("bin/" ++ kernelBin k), (p.kernel k).sha256)]) ∧
          ∀ path sha, stubs.lookup k = some (path, sha) → x.pins = [(.absolute path, sha)] := by
  refine
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, packageKernel p (stubs.lookup k) k, ?_, rfl, rfl,
      argv_exact p _ bin k, config_exact p k, rfl, fun h => ?_, fun path sha h => ?_⟩
  · exact List.mem_map.2 ⟨k, by cases k <;> simp [kernels], rfl⟩
  · rw [h]
    rfl
  · rw [h]
    rfl

/-- U7 K2 `classifierExact`. -/
theorem classifier_exact (re : FvaRecheck.Search) (rules : List FvaRecheck.Rule)
    (o : FvaRecheck.Obs) :
    FvaRecheck.Classify re rules o (FvaRecheck.classifyWhy re rules o).1 := by
  rw [FvaRecheck.classifyWhy_fst]
  exact FvaRecheck.classify_spec re rules o

/-- The package's own names for the staged export + NanoDa's config = K1's paths. -/
theorem paths_exact : FvaRecheck.paths (kernelId .nanoda) (some .full) = (e2Path, nanodaPath) := by
  decide +kernel

end FvdepAudit.Judge.Proof
