import FvdepAudit.Grow.State.Proof.Rel
import FvdepAudit.Index.Proof.Claims

/-! S4's nodes against `stateTy` (contract `docs/contracts/U13-growth.md` S4): the layout of a
well-formed node tree has no violation, a value with none (keys ascending) is such a layout,
extraction inverts the layout, and such a layout is a J1-valid value. -/

namespace FvdepAudit.Grow.State.Proof

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Grow FvdepAudit.Doc.Spec
  FvdepAudit.Doc.Proof FvdepAudit.Grow.Text.Spec FvdepAudit.Grow.State.Spec
open FvdepAudit.Index.Proof (keys_of_mem digest_ok elems_ok_of elems_inv_of)
open FvdepAudit.Json.Spec (keysAscend keysAscendMembers keysAscendList)

theorem maxId_eq : maxId = 2147483647 := rfl

theorem maxNext_eq : maxNext = 2147483648 := rfl

/-! ## Leaves -/

theorem leaf_ok {tag : String} {p : List PathSeg} {ks : List JKind} {r : Rule} {v : Value}
    (hk : kindOf v ∈ ks) (hr : ruleHolds r v) : violations tag (.scalar ks r) p v = [] := by
  rw [viol_scalar (t := .scalar ks r) rfl]
  simp [leafSpec, hk, hr]

theorem time_ok {tag : String} {p : List PathSeg} {t : Nat} (h : TimeOk t) :
    violations tag (.scalar [.int] (.range 0 Text.maxTime)) p (.int t) = [] :=
  leaf_ok (by simp [kindOf])
    ⟨t, rfl, Nat.zero_le _, by
      rw [maxTime_eq]; exact h⟩

theorem id_ok {tag : String} {p : List PathSeg} {n : Nat} (h : IdOk n) :
    violations tag (.scalar [.int] (.range 1 maxId)) p (.int n) = [] :=
  leaf_ok (by simp [kindOf])
    ⟨n, rfl, h.1, by
      rw [maxId_eq]; exact h.2⟩

theorem time_of {tag : String} {p : List PathSeg} {v : Value}
    (h : violations tag (.scalar [.int] (.range 0 Text.maxTime)) p v = []) :
    ∃ t : Nat, v = .int t ∧ TimeOk t := by
  obtain ⟨t, rfl, -, ht⟩ := scalar_ok (t := .scalar [.int] (.range 0 Text.maxTime)) rfl h
  rw [maxTime_eq] at ht
  exact ⟨t, rfl, ht⟩

theorem id_of {tag : String} {p : List PathSeg} {v : Value}
    (h : violations tag (.scalar [.int] (.range 1 maxId)) p v = []) :
    ∃ n : Nat, v = .int n ∧ IdOk n := by
  obtain ⟨n, rfl, h1, h2⟩ := scalar_ok (t := .scalar [.int] (.range 1 maxId)) rfl h
  rw [maxId_eq] at h2
  exact ⟨n, rfl, h1, h2⟩

/-! ## Records + stops + queue entries -/

theorem rec_ok (tag : String) (p : List PathSeg) (r : Rec) (h : RecNodeWF r) :
    violations tag recTy p (recLayout r) = [] := by
  obtain ⟨hb, hn, hd⟩ := h
  have e1 :
    violations tag (.scalar [.int] (.range 0 FvdepCore.Json.maxInt)) (p ++ [.key "bytes"])
        (.int r.bytes) =
      [] :=
    leaf_ok (by simp [kindOf])
      ⟨r.bytes, rfl, Nat.zero_le _, by
        rw [maxInt_eq]; exact hb⟩
  have e2 : violations tag (.scalar [.str] .growName) (p ++ [.key "name"]) (.str r.name) = [] :=
    leaf_ok (by simp [kindOf]) ⟨r.name, rfl, hn⟩
  have hmv :
    memberViolations tag
        [("bytes", .scalar [.int] (.range 0 FvdepCore.Json.maxInt)),
          ("name", .scalar [.str] .growName), ("sha256", .scalar [.str] .digest)]
        p [("bytes", .int r.bytes), ("name", .str r.name), ("sha256", .str r.sha256)] =
      [] := by
    simp [memberViolations, List.lookup, e1, e2, digest_ok hd]
  simp only [violations, recTy, resolveSpec, recLayout, discSpec]
  simp [unknownSpec, missingSpec, hmv]

theorem rec_of {tag : String} {p : List PathSeg} {v : Value} (hk : keysAscend v = true)
    (h : violations tag recTy p v = []) : ∃ r, RecNodeWF r ∧ v = recLayout r := by
  obtain ⟨ms, rfl, s, extra, hd, hunk, hmiss, hmem⟩ := viol_obj (t := recTy) rfl h
  simp only [discSpec, Except.ok.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  obtain ⟨hasc, -⟩ := keysAscend_obj hk
  have hkeys : ms.map (·.1) = ["bytes", "name", "sha256"] := by
    refine obj_keys (by simp) hunk hmiss _ (by decide) ?_ hasc
    intro k
    simp
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain rfl : r3 = [] := List.map_eq_nil_iff.mp h3
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3⟩ := hmem
  obtain ⟨b, rfl, -, hb⟩ := scalar_ok (t := .scalar [.int] (.range 0 FvdepCore.Json.maxInt)) rfl g1
  obtain ⟨n, rfl, hn⟩ := scalar_ok (t := .scalar [.str] .growName) rfl g2
  obtain ⟨d, rfl, hdg⟩ := scalar_ok (t := .scalar [.str] .digest) rfl g3
  rw [maxInt_eq] at hb
  exact ⟨⟨b, n, d⟩, ⟨hb, hn, hdg⟩, rfl⟩

theorem stop_ok (tag : String) (p : List PathSeg) (s : Stop) (h : StopNodeWF s) :
    violations tag stopTy p (stopLayout s) = [] := by
  obtain ⟨ht, hd⟩ := h
  have e2 : violations tag (.scalar [.str] .label) (p ++ [.key "detail"]) (.str s.detail) = [] :=
    leaf_ok (by simp [kindOf]) ⟨s.detail, rfl, hd⟩
  have e3 :
    violations tag (.scalar [.str] (.oneOf ["growth", "infrastructure"])) (p ++ [.key "kind"])
        (.str (kindTextS s.kind)) =
      [] :=
    leaf_ok (by simp [kindOf]) ⟨kindTextS s.kind, rfl, by cases s.kind <;> simp [kindTextS]⟩
  have e4 :
    violations tag (.scalar [.str] .commit) (p ++ [.key "tip"]) (.str (toString s.tip)) = [] :=
    leaf_ok (by simp [kindOf]) ⟨s.tip, rfl⟩
  have hmv :
    memberViolations tag
        [("at", .scalar [.int] (.range 0 Text.maxTime)), ("detail", .scalar [.str] .label),
          ("kind", .scalar [.str] (.oneOf ["growth", "infrastructure"])),
          ("tip", .scalar [.str] .commit)]
        p
        [("at", .int s.time), ("detail", .str s.detail), ("kind", .str (kindTextS s.kind)),
          ("tip", .str (toString s.tip))] =
      [] := by
    simp [memberViolations, List.lookup, time_ok ht, e2, e3, e4]
  simp only [violations, stopTy, resolveSpec, stopLayout, discSpec]
  simp [unknownSpec, missingSpec, hmv]

theorem stop_of {tag : String} {p : List PathSeg} {v : Value} (hk : keysAscend v = true)
    (h : violations tag stopTy p v = []) : ∃ s, StopNodeWF s ∧ v = stopLayout s := by
  obtain ⟨ms, rfl, s, extra, hd, hunk, hmiss, hmem⟩ := viol_obj (t := stopTy) rfl h
  simp only [discSpec, Except.ok.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  obtain ⟨hasc, -⟩ := keysAscend_obj hk
  have hkeys : ms.map (·.1) = ["at", "detail", "kind", "tip"] := by
    refine obj_keys (by simp) hunk hmiss _ (by decide) ?_ hasc
    intro k
    simp
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain ⟨a4, r4, rfl, h4⟩ := map_fst_cons h3
  obtain rfl : r4 = [] := List.map_eq_nil_iff.mp h4
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3, g4⟩ := hmem
  obtain ⟨t, rfl, ht⟩ := time_of g1
  obtain ⟨d, rfl, hd⟩ := scalar_ok (t := .scalar [.str] .label) rfl g2
  obtain ⟨k, rfl, hkk⟩ :=
    scalar_ok (t := .scalar [.str] (.oneOf ["growth", "infrastructure"])) rfl g3
  obtain ⟨c, rfl⟩ := scalar_ok (t := .scalar [.str] .commit) rfl g4
  have hk' : ∃ kind : StopKind, k = kindTextS kind := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkk
    rcases hkk with rfl | rfl
    · exact ⟨.growth, rfl⟩
    · exact ⟨.infrastructure, rfl⟩
  obtain ⟨kind, rfl⟩ := hk'
  exact ⟨⟨t, d, kind, c⟩, ⟨ht, hd⟩, rfl⟩

theorem qentry_ok (tag : String) (p : List PathSeg) (q : QEntry) (h : QEntryNodeWF q) :
    violations tag qentryTy p (qentryLayout q) = [] := by
  obtain ⟨ha, hi, ht⟩ := h
  have e3 :
    violations tag (.scalar [.str] .growTarget) (p ++ [.key "target"]) (.str q.target) = [] :=
    leaf_ok (by simp [kindOf]) ⟨q.target, rfl, ht⟩
  have hmv :
    memberViolations tag
        [("added", .scalar [.int] (.range 0 Text.maxTime)), ("id", .scalar [.int] (.range 1 maxId)),
          ("target", .scalar [.str] .growTarget)]
        p [("added", .int q.added), ("id", .int q.id), ("target", .str q.target)] =
      [] := by
    simp [memberViolations, List.lookup, time_ok ha, id_ok hi, e3]
  simp only [violations, qentryTy, resolveSpec, qentryLayout, discSpec]
  simp [unknownSpec, missingSpec, hmv]

theorem qentry_of {tag : String} {p : List PathSeg} {v : Value} (hk : keysAscend v = true)
    (h : violations tag qentryTy p v = []) : ∃ q, QEntryNodeWF q ∧ v = qentryLayout q := by
  obtain ⟨ms, rfl, s, extra, hd, hunk, hmiss, hmem⟩ := viol_obj (t := qentryTy) rfl h
  simp only [discSpec, Except.ok.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  obtain ⟨hasc, -⟩ := keysAscend_obj hk
  have hkeys : ms.map (·.1) = ["added", "id", "target"] := by
    refine obj_keys (by simp) hunk hmiss _ (by decide) ?_ hasc
    intro k
    simp
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain rfl : r3 = [] := List.map_eq_nil_iff.mp h3
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3⟩ := hmem
  obtain ⟨t, rfl, ht⟩ := time_of g1
  obtain ⟨n, rfl, hn⟩ := id_of g2
  obtain ⟨x, rfl, hx⟩ := scalar_ok (t := .scalar [.str] .growTarget) rfl g3
  exact ⟨⟨t, n, x⟩, ⟨ht, hn, hx⟩, rfl⟩

theorem input_ok (tag : String) (p : List PathSeg) (i : Input) (h : InputNodeWF i) :
    violations tag inputTy p (inputLayout i) = [] :=
  leaf_ok (by cases i <;> simp [inputLayout, kindOf]) ⟨i, h, rfl⟩

theorem input_of {tag : String} {p : List PathSeg} {v : Value}
    (h : violations tag inputTy p v = []) :
    ∃ i, InputNodeWF i ∧ v = inputLayout i := scalar_ok (t := inputTy) rfl h

/-! ## Attempts -/

theorem attempt_ok (tag : String) (p : List PathSeg) (a : Attempt) (h : AttemptNodeWF a) :
    violations tag attemptTy p (attemptLayout a) = [] := by
  obtain ⟨hend, hfiles, hinputs, hlease, hn, hq, hr, hres, hstarted, hstops, htarget⟩ := h
  have e1 :
    violations tag (.scalar [.str] .commit) (p ++ [.key "base"]) (.str (toString a.base)) = [] :=
    leaf_ok (by simp [kindOf]) ⟨a.base, rfl⟩
  have e2 :
    violations tag (.scalar [.null, .obj] .growEnd) (p ++ [.key "end"]) (optV endLayout a.ended) =
      [] := by
    cases he : a.ended with
    | none => exact leaf_ok (by simp [optV, kindOf]) (.inl (by simp [optV]))
    | some e =>
      exact leaf_ok (by simp [optV, endLayout, kindOf]) (.inr ⟨e, hend e he, by simp [optV]⟩)
  have e3 :
    violations tag (.arr [.arr] recTy recTy .any) (p ++ [.key "files"])
        (.arr (a.files.map recLayout)) =
      [] := by
    simp [violations, resolveSpec, orderSpec,
      elems_ok_of recTy recLayout RecNodeWF (fun _ _ r hr => rec_ok _ _ r hr) tag _ 0 a.files
          hfiles]
  have e4 :
    violations tag (.arr [.arr] inputTy inputTy .any) (p ++ [.key "inputs"])
        (.arr (a.inputs.map inputLayout)) =
      [] := by
    simp [violations, resolveSpec, orderSpec,
      elems_ok_of inputTy inputLayout InputNodeWF (fun _ _ i hi => input_ok _ _ i hi) tag _ 0
          a.inputs hinputs]
  have e7 :
    violations tag (.scalar [.null, .int] (.rangeOrNull 1 maxId)) (p ++ [.key "queued"])
        (optV (fun (q : Nat) => .int q) a.queued) =
      [] := by
    cases hqq : a.queued with
    | none => exact leaf_ok (by simp [optV, kindOf]) (.inl (by simp [optV]))
    | some q =>
      have hq' := hq q hqq
      exact
        leaf_ok (by simp [optV, kindOf])
          (.inr
            ⟨q, by simp [optV], hq'.1, by
              rw [maxId_eq]; exact hq'.2⟩)
  have e8 :
    violations tag (.scalar [.null, .str] .digestOrNull) (p ++ [.key "ranking"])
        (optV .str a.ranking) =
      [] := by
    cases hrr : a.ranking with
    | none => exact leaf_ok (by simp [optV, kindOf]) (.inl (by simp [optV]))
    | some r => exact leaf_ok (by simp [optV, kindOf]) (.inr ⟨r, by simp [optV], hr r hrr⟩)
  have e9 :
    violations tag (.scalar [.int] (.range 0 1440)) (p ++ [.key "reserved"]) (.int a.reserved) =
      [] :=
    leaf_ok (by simp [kindOf]) ⟨a.reserved, rfl, Nat.zero_le _, hres⟩
  have e10 :
    violations tag (.scalar [.str] (.oneOf ["queue", "ranking"])) (p ++ [.key "source"])
        (.str (sourceTextS a.source)) =
      [] :=
    leaf_ok (by simp [kindOf]) ⟨sourceTextS a.source, rfl, by cases a.source <;> simp [sourceTextS]⟩
  have e12 :
    violations tag (.arr [.arr] stopTy stopTy .any) (p ++ [.key "stops"])
        (.arr (a.stops.map stopLayout)) =
      [] := by
    simp [violations, resolveSpec, orderSpec,
      elems_ok_of stopTy stopLayout StopNodeWF (fun _ _ s hs => stop_ok _ _ s hs) tag _ 0 a.stops
          hstops]
  have e13 : violations tag (.scalar [.str] .growPid) (p ++ [.key "target"]) (.str a.target) = [] :=
    leaf_ok (by simp [kindOf]) ⟨a.target, rfl, htarget⟩
  simp only [violations, attemptTy, resolveSpec, attemptLayout, discSpec]
  simp [unknownSpec, missingSpec, memberViolations, List.lookup, e1, e2, e3, e4, time_ok hlease,
    id_ok hn, e7, e8, e9, e10, time_ok hstarted, e12, e13]

theorem attempt_of {tag : String} {p : List PathSeg} {v : Value} (hk : keysAscend v = true)
    (h : violations tag attemptTy p v = []) : ∃ a, AttemptNodeWF a ∧ v = attemptLayout a := by
  obtain ⟨ms, rfl, s, extra, hd, hunk, hmiss, hmem⟩ := viol_obj (t := attemptTy) rfl h
  simp only [discSpec, Except.ok.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  obtain ⟨hasc, hkm⟩ := keysAscend_obj hk
  have hkeys :
    ms.map (·.1) =
      ["base", "end", "files", "inputs", "lease", "n", "queued", "ranking", "reserved", "source",
        "started", "stops", "target"] := by
    refine obj_keys (by simp) hunk hmiss _ (by decide) ?_ hasc
    intro k
    simp
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain ⟨a4, r4, rfl, h4⟩ := map_fst_cons h3
  obtain ⟨a5, r5, rfl, h5⟩ := map_fst_cons h4
  obtain ⟨a6, r6, rfl, h6⟩ := map_fst_cons h5
  obtain ⟨a7, r7, rfl, h7⟩ := map_fst_cons h6
  obtain ⟨a8, r8, rfl, h8⟩ := map_fst_cons h7
  obtain ⟨a9, r9, rfl, h9⟩ := map_fst_cons h8
  obtain ⟨a10, r10, rfl, h10⟩ := map_fst_cons h9
  obtain ⟨a11, r11, rfl, h11⟩ := map_fst_cons h10
  obtain ⟨a12, r12, rfl, h12⟩ := map_fst_cons h11
  obtain ⟨a13, r13, rfl, h13⟩ := map_fst_cons h12
  obtain rfl : r13 = [] := List.map_eq_nil_iff.mp h13
  have k3 := keys_of_mem hkm (k := "files") (v := a3) (by simp)
  have k4 := keys_of_mem hkm (k := "inputs") (v := a4) (by simp)
  have k12 := keys_of_mem hkm (k := "stops") (v := a12) (by simp)
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := hmem
  obtain ⟨base, rfl⟩ := scalar_ok (t := .scalar [.str] .commit) rfl g1
  have c2 := scalar_ok (t := .scalar [.null, .obj] .growEnd) rfl g2
  obtain ⟨ended, hended, rfl⟩ :
    ∃ o : Option End, (∀ e, o = some e → EndNodeWF e) ∧ a2 = optV endLayout o := by
    rcases c2 with rfl | ⟨e, he, rfl⟩
    · exact ⟨none, by simp, rfl⟩
    · exact ⟨some e, by simpa using he, rfl⟩
  obtain ⟨xs3, rfl, hel3, -⟩ := viol_arr (t := .arr [.arr] recTy recTy .any) rfl g3
  obtain ⟨files, rfl, hfiles⟩ :=
    elems_inv_of recTy recLayout RecNodeWF (fun _ _ _ hk h => rec_of hk h) _ _ 0 xs3
      (by simpa [keysAscend] using k3) hel3
  obtain ⟨xs4, rfl, hel4, -⟩ := viol_arr (t := .arr [.arr] inputTy inputTy .any) rfl g4
  obtain ⟨inputs, rfl, hinputs⟩ :=
    elems_inv_of inputTy inputLayout InputNodeWF (fun _ _ _ _ h => input_of h) _ _ 0 xs4
      (by simpa [keysAscend] using k4) hel4
  obtain ⟨lease, rfl, hlease⟩ := time_of g5
  obtain ⟨n, rfl, hn⟩ := id_of g6
  have c7 := scalar_ok (t := .scalar [.null, .int] (.rangeOrNull 1 maxId)) rfl g7
  obtain ⟨queued, hq, rfl⟩ :
    ∃ o : Option Nat, (∀ q, o = some q → IdOk q) ∧ a7 = optV (fun (q : Nat) => .int q) o := by
    rcases c7 with rfl | ⟨q, rfl, hq1, hq2⟩
    · exact ⟨none, by simp, rfl⟩
    · rw [maxId_eq] at hq2
      exact
        ⟨some q, fun x hx => by
          cases hx; exact ⟨hq1, hq2⟩, rfl⟩
  have c8 := scalar_ok (t := .scalar [.null, .str] .digestOrNull) rfl g8
  obtain ⟨ranking, hr, rfl⟩ :
    ∃ o : Option String, (∀ r, o = some r → DigestText r) ∧ a8 = optV .str o := by
    rcases c8 with rfl | ⟨r, rfl, hr⟩
    · exact ⟨none, by simp, rfl⟩
    · exact
        ⟨some r, fun x hx => by
          cases hx; exact hr, rfl⟩
  obtain ⟨reserved, rfl, -, hres⟩ := scalar_ok (t := .scalar [.int] (.range 0 1440)) rfl g9
  obtain ⟨src, rfl, hsrc⟩ := scalar_ok (t := .scalar [.str] (.oneOf ["queue", "ranking"])) rfl g10
  have hs : ∃ source : Source, src = sourceTextS source := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsrc
    rcases hsrc with rfl | rfl
    · exact ⟨.queue, rfl⟩
    · exact ⟨.ranking, rfl⟩
  obtain ⟨source, rfl⟩ := hs
  obtain ⟨started, rfl, hstarted⟩ := time_of g11
  obtain ⟨xs12, rfl, hel12, -⟩ := viol_arr (t := .arr [.arr] stopTy stopTy .any) rfl g12
  obtain ⟨stops, rfl, hstops⟩ :=
    elems_inv_of stopTy stopLayout StopNodeWF (fun _ _ _ hk h => stop_of hk h) _ _ 0 xs12
      (by simpa [keysAscend] using k12) hel12
  obtain ⟨target, rfl, htarget⟩ := scalar_ok (t := .scalar [.str] .growPid) rfl g13
  exact
    ⟨⟨base, ended, files, inputs, lease, n, queued, ranking, reserved, source, started, stops,
        target⟩,
      ⟨hended, hfiles, hinputs, hlease, hn, hq, hr, hres, hstarted, hstops, htarget⟩, rfl⟩

/-! ## The state root -/

theorem state_layout_ok (s : State) (h : StateNodeWF s) :
    violations "" stateTy [] (stateLayout s) = [] := by
  obtain ⟨hatt, hn1, hn2, hq1, hq2, hqueue, hr⟩ := h
  have e1 :
    violations "" (.arr [.arr] attemptTy attemptTy .any) [.key "attempts"]
        (.arr (s.attempts.map attemptLayout)) =
      [] := by
    simp [violations, resolveSpec, orderSpec,
      elems_ok_of attemptTy attemptLayout AttemptNodeWF (fun _ _ a ha => attempt_ok _ _ a ha) "" _ 0
          s.attempts hatt]
  have e2 : violations "" (.scalar [.int] (.range 1 maxNext)) [.key "next"] (.int s.next) = [] :=
    leaf_ok (by simp [kindOf])
      ⟨s.next, rfl, hn1, by
        rw [maxNext_eq]; exact hn2⟩
  have e3 : violations "" (.scalar [.int] (.range 1 maxNext)) [.key "qnext"] (.int s.qnext) = [] :=
    leaf_ok (by simp [kindOf])
      ⟨s.qnext, rfl, hq1, by
        rw [maxNext_eq]; exact hq2⟩
  have e4 :
    violations "" (.arr [.arr] qentryTy qentryTy .any) [.key "queue"]
        (.arr (s.queue.map qentryLayout)) =
      [] := by
    simp [violations, resolveSpec, orderSpec,
      elems_ok_of qentryTy qentryLayout QEntryNodeWF (fun _ _ q hq => qentry_ok _ _ q hq) "" _ 0
          s.queue hqueue]
  have e5 :
    violations "" (.scalar [.null, .str] .digestOrNull) [.key "ranking"] (optV .str s.ranking) =
      [] := by
    cases hrr : s.ranking with
    | none => exact leaf_ok (by simp [optV, kindOf]) (.inl (by simp [optV]))
    | some r => exact leaf_ok (by simp [optV, kindOf]) (.inr ⟨r, by simp [optV], hr r hrr⟩)
  simp only [violations, stateTy, resolveSpec, stateLayout, discSpec, List.lookup]
  simp [kindOf, unknownSpec, missingSpec, memberViolations, List.lookup, e1, e2, e3, e4, e5]

theorem state_of_ok {v : Value} (hk : keysAscend v = true) (h : violations "" stateTy [] v = []) :
    ∃ s, StateNodeWF s ∧ v = stateLayout s := by
  obtain ⟨ms, rfl, s, extra, hd, hunk, hmiss, hmem⟩ := viol_obj (t := stateTy) rfl h
  obtain ⟨hsch, rfl, rfl⟩ := disc_ok_int hd
  obtain ⟨hasc, hkm⟩ := keysAscend_obj hk
  have hkeys : ms.map (·.1) = ["attempts", "next", "qnext", "queue", "ranking", "schema"] := by
    refine obj_keys ?_ hunk hmiss _ (by decide) ?_ hasc
    · intro k hk'
      simp only [List.mem_singleton] at hk'
      subst hk'
      simp [hsch]
    · intro k
      simp only [List.map, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
      constructor <;> intro hk' <;> rcases hk' with h' | h' | h' | h' | h' | h' <;> subst h' <;>
        simp
  clear hunk hmiss hasc
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain ⟨a4, r4, rfl, h4⟩ := map_fst_cons h3
  obtain ⟨a5, r5, rfl, h5⟩ := map_fst_cons h4
  obtain ⟨a6, r6, rfl, h6⟩ := map_fst_cons h5
  obtain rfl : r6 = [] := List.map_eq_nil_iff.mp h6
  simp [List.lookup] at hsch
  subst hsch
  have k1 := keys_of_mem hkm (k := "attempts") (v := a1) (by simp)
  have k4 := keys_of_mem hkm (k := "queue") (v := a4) (by simp)
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3, g4, g5⟩ := hmem
  obtain ⟨xs1, rfl, hel1, -⟩ := viol_arr (t := .arr [.arr] attemptTy attemptTy .any) rfl g1
  obtain ⟨attempts, rfl, hatt⟩ :=
    elems_inv_of attemptTy attemptLayout AttemptNodeWF (fun _ _ _ hk h => attempt_of hk h) _ _ 0 xs1
      (by simpa [keysAscend] using k1) hel1
  obtain ⟨next, rfl, hn1, hn2⟩ := scalar_ok (t := .scalar [.int] (.range 1 maxNext)) rfl g2
  obtain ⟨qnext, rfl, hq1, hq2⟩ := scalar_ok (t := .scalar [.int] (.range 1 maxNext)) rfl g3
  obtain ⟨xs4, rfl, hel4, -⟩ := viol_arr (t := .arr [.arr] qentryTy qentryTy .any) rfl g4
  obtain ⟨queue, rfl, hqueue⟩ :=
    elems_inv_of qentryTy qentryLayout QEntryNodeWF (fun _ _ _ hk h => qentry_of hk h) _ _ 0 xs4
      (by simpa [keysAscend] using k4) hel4
  have c5 := scalar_ok (t := .scalar [.null, .str] .digestOrNull) rfl g5
  obtain ⟨ranking, hr, rfl⟩ :
    ∃ o : Option String, (∀ r, o = some r → DigestText r) ∧ a5 = optV .str o := by
    rcases c5 with rfl | ⟨r, rfl, hr⟩
    · exact ⟨none, by simp, rfl⟩
    · exact
        ⟨some r, fun x hx => by
          cases hx; exact hr, rfl⟩
  rw [maxNext_eq] at hn2 hq2
  exact ⟨⟨attempts, next, qnext, queue, ranking⟩, ⟨hatt, hn1, hn2, hq1, hq2, hqueue, hr⟩, rfl⟩

end FvdepAudit.Grow.State.Proof
