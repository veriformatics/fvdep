import FvdepAudit.Index.Proof.Nodes

/-! Schema 2's profile rows against their schema data (contract U10 I3): each layout of a
well-formed row has no violation, and a value with none is such a layout (claims, deviations,
operations, rows, the row array's order). -/

namespace FvdepAudit.Index.Proof

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Index
open FvdepAudit.Doc.Spec FvdepAudit.Doc.Proof FvdepAudit.Index.Spec
open FvdepAudit.Json.Spec (keysAscend keysAscendMembers keysAscendList)
open FvdepAudit.Package.Grammar.Spec

/-! ## String arrays under one scalar rule -/

theorem strs_elems_ok {r : Rule} {P : String → Prop} (hr : ∀ s, P s → ruleHolds r (.str s))
    (tag : String) (p : List PathSeg) :
    ∀ (i : Nat) (xs : List String),
      (∀ a ∈ xs, P a) →
        elemViolations tag (.scalar [.str] r) (.scalar [.str] r) p i (xs.map .str) = []
  | _, [], _ => rfl
  | i, a :: xs, h => by
    simp only [List.map_cons, elemViolations, ite_self, List.append_eq_nil_iff]
    refine ⟨?_, strs_elems_ok hr tag p (i + 1) xs fun x hx => h x (by simp [hx])⟩
    simp [violations, resolveSpec, leafSpec, kindOf, hr a (h a (by simp))]

theorem strs_elems_of_ok {r : Rule} {P : String → Prop}
    (hr : ∀ v, ruleHolds r v → ∃ s, v = .str s ∧ P s) (tag : String) (p : List PathSeg) :
    ∀ (i : Nat) (xs : List Value),
      elemViolations tag (.scalar [.str] r) (.scalar [.str] r) p i xs = [] →
        ∃ ns : List String, xs = ns.map .str ∧ ∀ a ∈ ns, P a
  | _, [], _ => ⟨[], rfl, by simp⟩
  | i, x :: xs, h => by
    simp only [elemViolations, ite_self, List.append_eq_nil_iff] at h
    obtain ⟨a, rfl, ha⟩ := hr _ (scalar_ok (t := .scalar [.str] r) rfl h.1)
    obtain ⟨ns, rfl, hns⟩ := strs_elems_of_ok hr tag p (i + 1) xs h.2
    exact ⟨a :: ns, rfl, by simpa [ha] using hns⟩

theorem over_nil {p : List PathSeg} {xs : List Value} {n : Nat} :
    overSpec p xs n = [] ↔ xs.length ≤ n := by
  unfold overSpec
  by_cases h : n < xs.length <;> simp [h]
  omega

/-- Repeats at a key path of each element's layout ↔ the keys repeat. -/
theorem repeats_iff_of {α : Type} (lay : α → Value) (key : α → String) (path : List String)
    (hat : ∀ a, atPath path (lay a) = some (.str (key a))) (p : List PathSeg) :
    ∀ (i : Nat) (seen : List String) (xs : List α),
      nameRepeatsSpec p path i seen (xs.map lay) = [] ↔
        (xs.map key).Nodup ∧ ∀ n ∈ xs.map key, n ∉ seen
  | _, _, [] => by simp [nameRepeatsSpec]
  | i, seen, o :: obs => by
    have ih := repeats_iff_of lay key path hat p (i + 1) (key o :: seen) obs
    simp only [List.map_cons, nameRepeatsSpec, hat]
    by_cases h : key o ∈ seen
    · simp [h]
    · simp only [h, ite_false, List.nil_append, ih, List.nodup_cons]
      constructor
      · rintro ⟨hnd, hall⟩
        refine ⟨⟨fun hm => hall _ hm List.mem_cons_self, hnd⟩, ?_⟩
        intro n hn hs
        rcases List.mem_cons.mp hn with rfl | hn
        · exact h hs
        · exact hall n hn (List.mem_cons_of_mem _ hs)
      · rintro ⟨⟨hno, hnd⟩, hall⟩
        refine ⟨hnd, fun n hn hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hs
        · exact hno hn
        · exact hall n (List.mem_cons_of_mem _ hn) hs

/-- Option keys repeat ↔ the spec's keys repeat. -/
theorem keyRepeats_iff (p : List PathSeg) :
    ∀ (i : Nat) (seen : List (List Char)) (os : List String),
      keyRepeatsSpec p i seen (os.map .str) = [] ↔
        (os.map optKey).Nodup ∧ ∀ k ∈ os.map optKey, k ∉ seen
  | _, _, [] => by simp [keyRepeatsSpec]
  | i, seen, o :: os => by
    have ih := keyRepeats_iff p (i + 1) (optKey o :: seen) os
    simp only [List.map_cons, keyRepeatsSpec]
    by_cases h : optKey o ∈ seen
    · simp [h]
    · simp only [h, ite_false, List.nil_append, ih, List.nodup_cons]
      constructor
      · rintro ⟨hnd, hall⟩
        refine ⟨⟨fun hm => hall _ hm List.mem_cons_self, hnd⟩, ?_⟩
        intro n hn hs
        rcases List.mem_cons.mp hn with rfl | hn
        · exact h hs
        · exact hall n hn (List.mem_cons_of_mem _ hs)
      · rintro ⟨⟨hno, hnd⟩, hall⟩
        refine ⟨hnd, fun n hn hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hs
        · exact hno hn
        · exact hall n (List.mem_cons_of_mem _ hn) hs

/-! ## Claims -/

theorem plain_ok {tag : String} {p : List PathSeg} {s : String} (h : PlainNameText s) :
    violations tag plainTy p (.str s) = [] := by
  have hr : ruleHolds .plainName (.str s) := ⟨s, rfl, h⟩
  simp [violations, plainTy, resolveSpec, leafSpec, kindOf, hr]

theorem plain_of_ok {tag : String} {p : List PathSeg} {v : Value}
    (h : violations tag plainTy p v = []) : ∃ s, v = .str s ∧ PlainNameText s := by
  have hr := scalar_ok (t := plainTy) rfl h
  simpa only [ruleHolds] using hr

theorem claim_layout_ok {tag : String} {p : List PathSeg} (c : ClaimStatus) (h : ClaimWF c) :
    violations tag claimTy p (claimLayout c) = [] := by
  rcases c with ⟨name, s, axs⟩
  obtain ⟨hn, hax, hasc, hst⟩ := h
  have hord := (status_order_iff (p ++ [.key "axioms"]) s axs).mpr ⟨hasc, hst⟩
  have hel := names_elems_ok (statusText s) (p ++ [.key "axioms"]) 0 axs hax
  have hres := resolve_axioms s
  have hsm := status_mem s
  have e1 : violations (statusText s) axiomsTy (p ++ [.key "axioms"]) (namesLayout axs) = [] := by
    simp only [namesLayout, violations, hres, hel, hord, List.append_nil]
  have e2 := plain_ok (tag := statusText s) (p := p ++ [.key "claim"]) hn
  have hm :
    memberViolations (statusText s) [("axioms", axiomsTy), ("claim", plainTy)] p
        [("axioms", namesLayout axs), ("claim", .str name), ("status", .str (statusText s))] =
      [] := by
    simp [memberViolations, List.lookup, e1, e2]
  simp [violations, claimTy, resolveSpec, claimLayout, discSpec, List.lookup, hsm, unknownSpec,
    missingSpec, hm]

theorem claim_of_ok {tag : String} {p : List PathSeg} {v : Value} (hk : keysAscend v = true)
    (h : violations tag claimTy p v = []) : ∃ c, ClaimWF c ∧ v = claimLayout c := by
  obtain ⟨ms, rfl, st, extra, hd, hunk, hmiss, hmem⟩ := viol_obj (t := claimTy) rfl h
  obtain ⟨hst, hstm, rfl⟩ := disc_ok_str hd
  obtain ⟨hasc, -⟩ := keysAscend_obj hk
  have hkeys : ms.map (·.1) = ["axioms", "claim", "status"] := by
    refine obj_keys ?_ hunk hmiss _ (by decide) ?_ hasc
    · intro k hk'
      simp only [List.mem_singleton] at hk'
      subst hk'
      simp [hst]
    · intro k
      simp only [List.map, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
      constructor <;> intro hk' <;> rcases hk' with h' | h' | h' <;> subst h' <;> simp
  clear hunk hmiss hd hasc
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain rfl : r3 = [] := List.map_eq_nil_iff.mp h3
  simp [List.lookup] at hst
  subst hst
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2⟩ := hmem
  have hs : ∃ s : Status, statusText s = st := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hstm
    rcases hstm with rfl | rfl | rfl
    · exact ⟨.«open», rfl⟩
    · exact ⟨.proven, rfl⟩
    · exact ⟨.trusts, rfl⟩
  obtain ⟨s, rfl⟩ := hs
  obtain ⟨xs, rfl, hel, hord⟩ := viol_arr (resolve_axioms s) g1
  obtain ⟨ns, rfl, hns⟩ := names_elems_of_ok _ _ 0 xs hel
  obtain ⟨hA, hS⟩ := (status_order_iff _ s ns).mp hord
  obtain ⟨n, rfl, hn⟩ := plain_of_ok g2
  exact ⟨⟨n, s, ns⟩, ⟨hn, hns, hA, hS⟩, rfl⟩

/-! ## Deviations -/

theorem text_ok {tag : String} {p : List PathSeg} {t : String} (cap : Nat) (h : TextFits cap t) :
    violations tag (.scalar [.str] (.text cap)) p (.str t) = [] := by
  have hr : ruleHolds (.text cap) (.str t) := ⟨t, rfl, h⟩
  simp [violations, resolveSpec, leafSpec, kindOf, hr]

theorem dev_layout_ok {tag : String} {p : List PathSeg} (d : DevRow) (h : DevWF d) :
    violations tag deviationTy p (devLayout d) = [] := by
  rcases d with ⟨n, says, w⟩
  obtain ⟨hn, hs, hw⟩ := h
  have e1 : violations tag (.scalar [.str] .devName) (p ++ [.key "name"]) (.str n) = [] := by
    have hr : ruleHolds .devName (.str n) := ⟨n, rfl, hn⟩
    simp [violations, resolveSpec, leafSpec, kindOf, hr]
  have e3 := claim_layout_ok (tag := tag) (p := p ++ [.key "witness"]) w hw
  have hmv :
    memberViolations tag
        [("name", .scalar [.str] .devName), ("says", labelTy), ("witness", claimTy)] p
        [("name", .str n), ("says", .str says), ("witness", claimLayout w)] =
      [] := by
    simp [memberViolations, List.lookup, e1, label_ok hs, e3]
  simp [violations, deviationTy, resolveSpec, devLayout, discSpec, unknownSpec, missingSpec, hmv]

theorem dev_of_ok {tag : String} {p : List PathSeg} {v : Value} (hk : keysAscend v = true)
    (h : violations tag deviationTy p v = []) : ∃ d, DevWF d ∧ v = devLayout d := by
  obtain ⟨ms, rfl, hkeys, hmem, hkm⟩ := obj_plain hk (by decide) h
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain rfl : r3 = [] := List.map_eq_nil_iff.mp h3
  have k3 := keys_of_mem hkm (k := "witness") (v := a3) (by simp)
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3⟩ := hmem
  have c1 := scalar_ok (t := .scalar [.str] .devName) rfl g1
  simp only [ruleHolds] at c1
  obtain ⟨n, rfl, hn⟩ := c1
  have c2 := scalar_ok (t := labelTy) rfl g2
  simp only [ruleHolds] at c2
  obtain ⟨s, rfl, hs⟩ := c2
  obtain ⟨w, hw, rfl⟩ := claim_of_ok k3 g3
  exact ⟨⟨n, s, w⟩, ⟨hn, hs, hw⟩, rfl⟩

/-! ## Operation rows -/

theorem named_layout_ok {tag : String} {p : List PathSeg} {n s : String} (hn : PlainNameText n)
    (hs : TextFits 1024 s) :
    violations tag namedTy p (.obj [("name", .str n), ("says", .str s)]) = [] := by
  have hmv :
    memberViolations tag [("name", plainTy), ("says", labelTy)] p
        [("name", .str n), ("says", .str s)] =
      [] := by
    simp [memberViolations, List.lookup, plain_ok hn, label_ok hs]
  simp [violations, namedTy, resolveSpec, discSpec, unknownSpec, missingSpec, hmv]

theorem named_of_ok {tag : String} {p : List PathSeg} {v : Value} (hk : keysAscend v = true)
    (h : violations tag namedTy p v = []) :
    ∃ n s, PlainNameText n ∧ TextFits 1024 s ∧ v = .obj [("name", .str n), ("says", .str s)] := by
  obtain ⟨ms, rfl, hkeys, hmem, -⟩ := obj_plain hk (by decide) h
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain rfl : r2 = [] := List.map_eq_nil_iff.mp h2
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2⟩ := hmem
  obtain ⟨n, rfl, hn⟩ := plain_of_ok g1
  have c2 := scalar_ok (t := labelTy) rfl g2
  simp only [ruleHolds] at c2
  obtain ⟨s, rfl, hs⟩ := c2
  exact ⟨n, s, hn, hs, rfl⟩

theorem adapters_layout_ok {tag : String} {p : List PathSeg} {i o s : String} (hi : PlainNameText i)
    (ho : PlainNameText o) (hs : TextFits 1024 s) :
    violations tag adaptersTy p (.obj [("input", .str i), ("output", .str o), ("says", .str s)]) =
      [] := by
  have hmv :
    memberViolations tag [("input", plainTy), ("output", plainTy), ("says", labelTy)] p
        [("input", .str i), ("output", .str o), ("says", .str s)] =
      [] := by
    simp [memberViolations, List.lookup, plain_ok hi, plain_ok ho, label_ok hs]
  simp [violations, adaptersTy, resolveSpec, discSpec, unknownSpec, missingSpec, hmv]

theorem adapters_of_ok {tag : String} {p : List PathSeg} {v : Value} (hk : keysAscend v = true)
    (h : violations tag adaptersTy p v = []) :
    ∃ i o s,
      PlainNameText i ∧
        PlainNameText o ∧
        TextFits 1024 s ∧ v = .obj [("input", .str i), ("output", .str o), ("says", .str s)] := by
  obtain ⟨ms, rfl, hkeys, hmem, -⟩ := obj_plain hk (by decide) h
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain rfl : r3 = [] := List.map_eq_nil_iff.mp h3
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3⟩ := hmem
  obtain ⟨i, rfl, hi⟩ := plain_of_ok g1
  obtain ⟨o, rfl, ho⟩ := plain_of_ok g2
  have c3 := scalar_ok (t := labelTy) rfl g3
  simp only [ruleHolds] at c3
  obtain ⟨s, rfl, hs⟩ := c3
  exact ⟨i, o, s, hi, ho, hs, rfl⟩

theorem contract_ok {tag : String} {p : List PathSeg} {c : ModuleId × EntryVersion}
    (h : SpellingFits (contractSpelling c)) :
    violations tag (.scalar [.str] .contractRef) p (.str (contractSpelling c)) = [] := by
  have hr : ruleHolds .contractRef (.str (contractSpelling c)) := ⟨c.1, c.2, rfl, h⟩
  simp [violations, resolveSpec, leafSpec, kindOf, hr]

theorem atPath_devName (d : DevRow) : atPath ["name"] (devLayout d) = some (.str d.name) := by
  simp [atPath, devLayout, List.lookup]

theorem atPath_opName (o : OpRow) : atPath ["name"] (opRowLayout o) = some (.str o.name) := by
  simp [atPath, opRowLayout, List.lookup]

theorem devs_order_iff (p : List PathSeg) (ds : List DevRow) :
    orderSpec p (ds.map devLayout) (.uniqueAtMost 31 ["name"]) = [] ↔
      ds.length ≤ 31 ∧ (ds.map (·.name)).Nodup := by
  simp only [orderSpec, List.append_eq_nil_iff, over_nil, List.length_map,
    repeats_iff_of devLayout (·.name) ["name"] atPath_devName p 0 [] ds]
  simp

theorem opRow_layout_ok {tag : String} {p : List PathSeg} (o : OpRow) (h : OpRowWF o) :
    violations tag opRowTy p (opRowLayout o) = [] := by
  rcases o with
    ⟨name, api, contract, model, modelSays, domain, domainSays, input, output, adapterSays, exact,
      devs⟩
  obtain ⟨hname, hapi, hcon, hmodel, hms, hdom, hds, hin, hout, has, hex, hdevs, hlen, hnd⟩ := h
  have eD :
    violations tag (.arr [.arr] deviationTy deviationTy (.uniqueAtMost 31 ["name"]))
        (p ++ [.key "deviations"]) (.arr (devs.map devLayout)) =
      [] := by
    have e1 :=
      elems_ok_of deviationTy devLayout DevWF (fun _ _ d hd => dev_layout_ok d hd) tag
        (p ++ [.key "deviations"]) 0 devs hdevs
    have e2 := (devs_order_iff (p ++ [.key "deviations"]) devs).mpr ⟨hlen, hnd⟩
    simp [violations, resolveSpec, e1, e2]
  have eN : violations tag (.scalar [.str] .opName) (p ++ [.key "name"]) (.str name) = [] := by
    have hr : ruleHolds .opName (.str name) := ⟨name, rfl, hname⟩
    simp [violations, resolveSpec, leafSpec, kindOf, hr]
  have hmv :
    memberViolations tag
        [("adapters", adaptersTy), ("api", labelTy), ("contract", .scalar [.str] .contractRef),
          ("deviations", .arr [.arr] deviationTy deviationTy (.uniqueAtMost 31 ["name"])),
          ("domain", namedTy), ("exact", claimTy), ("model", namedTy),
          ("name", .scalar [.str] .opName)]
        p
        [("adapters",
            .obj [("input", .str input), ("output", .str output), ("says", .str adapterSays)]),
          ("api", .str api), ("contract", .str (contractSpelling contract)),
          ("deviations", .arr (devs.map devLayout)),
          ("domain", .obj [("name", .str domain), ("says", .str domainSays)]),
          ("exact", claimLayout exact),
          ("model", .obj [("name", .str model), ("says", .str modelSays)]), ("name", .str name)] =
      [] := by
    simp [memberViolations, List.lookup, adapters_layout_ok hin hout has, label_ok hapi,
      contract_ok hcon, eD, named_layout_ok hdom hds, claim_layout_ok exact hex,
      named_layout_ok hmodel hms, eN]
  simp [violations, opRowTy, resolveSpec, opRowLayout, discSpec, unknownSpec, missingSpec, hmv]

theorem opRow_of_ok {tag : String} {p : List PathSeg} {v : Value} (hk : keysAscend v = true)
    (h : violations tag opRowTy p v = []) : ∃ o, OpRowWF o ∧ v = opRowLayout o := by
  obtain ⟨ms, rfl, hkeys, hmem, hkm⟩ := obj_plain hk (by decide) h
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain ⟨a4, r4, rfl, h4⟩ := map_fst_cons h3
  obtain ⟨a5, r5, rfl, h5⟩ := map_fst_cons h4
  obtain ⟨a6, r6, rfl, h6⟩ := map_fst_cons h5
  obtain ⟨a7, r7, rfl, h7⟩ := map_fst_cons h6
  obtain ⟨a8, r8, rfl, h8⟩ := map_fst_cons h7
  obtain rfl : r8 = [] := List.map_eq_nil_iff.mp h8
  have k1 := keys_of_mem hkm (k := "adapters") (v := a1) (by simp)
  have k4 := keys_of_mem hkm (k := "deviations") (v := a4) (by simp)
  have k5 := keys_of_mem hkm (k := "domain") (v := a5) (by simp)
  have k6 := keys_of_mem hkm (k := "exact") (v := a6) (by simp)
  have k7 := keys_of_mem hkm (k := "model") (v := a7) (by simp)
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hmem
  obtain ⟨input, output, adapterSays, hin, hout, has, rfl⟩ := adapters_of_ok k1 g1
  have c2 := scalar_ok (t := labelTy) rfl g2
  simp only [ruleHolds] at c2
  obtain ⟨api, rfl, hapi⟩ := c2
  have c3 := scalar_ok (t := .scalar [.str] .contractRef) rfl g3
  simp only [ruleHolds] at c3
  obtain ⟨m, x, rfl, hcon⟩ := c3
  obtain ⟨xs, rfl, hel, hord⟩ :=
    viol_arr (t := .arr [.arr] deviationTy deviationTy (.uniqueAtMost 31 ["name"])) rfl g4
  obtain ⟨devs, rfl, hdevs⟩ :=
    elems_inv_of deviationTy devLayout DevWF (fun _ _ v hk h => dev_of_ok hk h) _ _ 0 xs
      (by simpa [keysAscend] using k4) hel
  obtain ⟨hlen, hnd⟩ := (devs_order_iff _ devs).mp hord
  obtain ⟨domain, domainSays, hdom, hds, rfl⟩ := named_of_ok k5 g5
  obtain ⟨exact, hex, rfl⟩ := claim_of_ok k6 g6
  obtain ⟨model, modelSays, hmodel, hms, rfl⟩ := named_of_ok k7 g7
  have c8 := scalar_ok (t := .scalar [.str] .opName) rfl g8
  simp only [ruleHolds] at c8
  obtain ⟨name, rfl, hname⟩ := c8
  exact
    ⟨⟨name, api, (m, x), model, modelSays, domain, domainSays, input, output, adapterSays, exact,
        devs⟩,
      ⟨hname, hapi, hcon, hmodel, hms, hdom, hds, hin, hout, has, hex, hdevs, hlen, hnd⟩, rfl⟩

/-! ## Profile rows -/

theorem ops_order_iff (p : List PathSeg) (os : List OpRow) :
    orderSpec p (os.map opRowLayout) (.uniqueAtMost 64 ["name"]) = [] ↔
      os.length ≤ 64 ∧ (os.map (·.name)).Nodup := by
  simp only [orderSpec, List.append_eq_nil_iff, over_nil, List.length_map,
    repeats_iff_of opRowLayout (·.name) ["name"] atPath_opName p 0 [] os]
  simp

theorem notes_order_iff (p : List PathSeg) (ns : List String) :
    orderSpec p (ns.map .str) (.atMost 16) = [] ↔ ns.length ≤ 16 := by simp [orderSpec, over_nil]

theorem uncovered_order_iff (p : List PathSeg) (us : List String) :
    orderSpec p (us.map .str) (.uniqueAtMost 1024 []) = [] ↔ us.length ≤ 1024 ∧ us.Nodup := by
  simp only [orderSpec, List.append_eq_nil_iff, over_nil, List.length_map,
    repeats_iff_of Value.str id [] (fun _ => rfl) p 0 [] us]
  simp

theorem options_order_iff (p : List PathSeg) (os : List String) :
    orderSpec p (os.map .str) (.optionsAtMost 32) = [] ↔
      os.length ≤ 32 ∧ (os.map optKey).Nodup ∧ Ascends os := by
  simp only [orderSpec, List.append_eq_nil_iff, over_nil, List.length_map, keyRepeats_iff p 0 [] os,
    names_descents_iff p 1 os]
  simp [and_assoc]

theorem area_mem (a : Area) : areaText a ∈ ["preview", "published"] := by cases a <;> decide

def optionWF (s : String) : Prop := OptionText s ∧ ∀ c ∈ s.toList, ¬Control c

theorem profileRow_layout_ok {tag : String} {p : List PathSeg} (r : ProfileRow)
    (h : ProfileRowWF r) : violations tag profileRowTy p (profileRowLayout r) = [] := by
  rcases r with
    ⟨area, id, version, module, digest, artifact, runtime, options, notes, ops, uncovered⟩
  obtain
    ⟨hart, hdig, hid, hmod, hnotes, hnl, hops, hol, hond, hopts, hosl, hokn, hoasc, hrun, hunc, hul,
      hund, hver⟩ :=
    h
  have eArea :
    violations tag (.scalar [.str] (.oneOf ["preview", "published"])) (p ++ [.key "area"])
        (.str (areaText area)) =
      [] := by
    have hr : ruleHolds (.oneOf ["preview", "published"]) (.str (areaText area)) :=
      ⟨_, rfl, area_mem area⟩
    simp [violations, resolveSpec, leafSpec, kindOf, hr]
  have eArt :
    violations tag (.scalar [.str] .artifact) (p ++ [.key "artifact"]) (.str artifact) = [] := by
    have hr : ruleHolds .artifact (.str artifact) := ⟨artifact, rfl, hart⟩
    simp [violations, resolveSpec, leafSpec, kindOf, hr]
  have eId : violations tag (.scalar [.str] .packageId) (p ++ [.key "id"]) (.str id) = [] := by
    have hr : ruleHolds .packageId (.str id) := ⟨id, rfl, hid⟩
    simp [violations, resolveSpec, leafSpec, kindOf, hr]
  have eMod :
    violations tag (.scalar [.str] .profileModule) (p ++ [.key "module"]) (.str module) = [] := by
    have hr : ruleHolds .profileModule (.str module) := ⟨module, rfl, hmod⟩
    simp [violations, resolveSpec, leafSpec, kindOf, hr]
  have eNotes :
    violations tag (.arr [.arr] labelTy labelTy (.atMost 16)) (p ++ [.key "notes"])
        (namesLayout notes) =
      [] := by
    have e1 := names_elems_ok tag (p ++ [.key "notes"]) 0 notes hnotes
    have e2 := (notes_order_iff (p ++ [.key "notes"]) notes).mpr hnl
    simp [namesLayout, violations, resolveSpec, e1, e2]
  have eOps :
    violations tag (.arr [.arr] opRowTy opRowTy (.uniqueAtMost 64 ["name"]))
        (p ++ [.key "operations"]) (.arr (ops.map opRowLayout)) =
      [] := by
    have e1 :=
      elems_ok_of opRowTy opRowLayout OpRowWF (fun _ _ o ho => opRow_layout_ok o ho) tag
        (p ++ [.key "operations"]) 0 ops hops
    have e2 := (ops_order_iff (p ++ [.key "operations"]) ops).mpr ⟨hol, hond⟩
    simp [violations, resolveSpec, e1, e2]
  have eOpts :
    violations tag (.arr [.arr] optionTy optionTy (.optionsAtMost 32)) (p ++ [.key "options"])
        (namesLayout options) =
      [] := by
    have e1 :=
      strs_elems_ok (r := .option) (P := optionWF) (fun s hs => ⟨s, rfl, hs.1, hs.2⟩) tag
        (p ++ [.key "options"]) 0 options hopts
    have e2 := (options_order_iff (p ++ [.key "options"]) options).mpr ⟨hosl, hokn, hoasc⟩
    simp [namesLayout, optionTy, violations, resolveSpec, e1, e2]
  have eRun :
    violations tag (.scalar [.str] .runtime) (p ++ [.key "runtime"]) (.str runtime) = [] := by
    have hr : ruleHolds .runtime (.str runtime) := ⟨runtime, rfl, hrun⟩
    simp [violations, resolveSpec, leafSpec, kindOf, hr]
  have eUnc :
    violations tag (.arr [.arr] uncoveredTy uncoveredTy (.uniqueAtMost 1024 []))
        (p ++ [.key "uncovered"]) (namesLayout uncovered) =
      [] := by
    have e1 :=
      strs_elems_ok (r := .text 256) (P := TextFits 256) (fun s hs => ⟨s, rfl, hs⟩) tag
        (p ++ [.key "uncovered"]) 0 uncovered hunc
    have e2 := (uncovered_order_iff (p ++ [.key "uncovered"]) uncovered).mpr ⟨hul, hund⟩
    simp [namesLayout, uncoveredTy, violations, resolveSpec, e1, e2]
  have hmv :
    memberViolations tag
        [("area", .scalar [.str] (.oneOf ["preview", "published"])),
          ("artifact", .scalar [.str] .artifact), ("digest", .scalar [.str] .digest),
          ("id", .scalar [.str] .packageId), ("module", .scalar [.str] .profileModule),
          ("notes", .arr [.arr] labelTy labelTy (.atMost 16)),
          ("operations", .arr [.arr] opRowTy opRowTy (.uniqueAtMost 64 ["name"])),
          ("options", .arr [.arr] optionTy optionTy (.optionsAtMost 32)),
          ("runtime", .scalar [.str] .runtime),
          ("uncovered", .arr [.arr] uncoveredTy uncoveredTy (.uniqueAtMost 1024 [])),
          ("version", .scalar [.str] .version)]
        p
        [("area", .str (areaText area)), ("artifact", .str artifact), ("digest", .str digest),
          ("id", .str id), ("module", .str module), ("notes", namesLayout notes),
          ("operations", .arr (ops.map opRowLayout)), ("options", namesLayout options),
          ("runtime", .str runtime), ("uncovered", namesLayout uncovered),
          ("version", .str (toString version))] =
      [] := by
    simp [memberViolations, List.lookup, eArea, eArt, digest_ok hdig, eId, eMod, eNotes, eOps,
      eOpts, eRun, eUnc, version_ok hver]
  simp [violations, profileRowTy, resolveSpec, profileRowLayout, discSpec, unknownSpec, missingSpec,
    hmv]

theorem profileRow_of_ok {tag : String} {p : List PathSeg} {v : Value} (hk : keysAscend v = true)
    (h : violations tag profileRowTy p v = []) : ∃ r, ProfileRowWF r ∧ v = profileRowLayout r := by
  obtain ⟨ms, rfl, hkeys, hmem, hkm⟩ := obj_plain hk (by decide) h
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
  obtain rfl : r11 = [] := List.map_eq_nil_iff.mp h11
  have k7 := keys_of_mem hkm (k := "operations") (v := a7) (by simp)
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := hmem
  have c1 := scalar_ok (t := .scalar [.str] (.oneOf ["preview", "published"])) rfl g1
  simp only [ruleHolds] at c1
  obtain ⟨st, rfl, hst⟩ := c1
  obtain ⟨area, rfl⟩ : ∃ a : Area, areaText a = st := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hst
    rcases hst with rfl | rfl
    · exact ⟨.preview, rfl⟩
    · exact ⟨.published, rfl⟩
  have c2 := scalar_ok (t := .scalar [.str] .artifact) rfl g2
  simp only [ruleHolds] at c2
  obtain ⟨artifact, rfl, hart⟩ := c2
  have c3 := scalar_ok (t := .scalar [.str] .digest) rfl g3
  simp only [ruleHolds] at c3
  obtain ⟨digest, rfl, hdig⟩ := c3
  have c4 := scalar_ok (t := .scalar [.str] .packageId) rfl g4
  simp only [ruleHolds] at c4
  obtain ⟨id, rfl, hid⟩ := c4
  have c5 := scalar_ok (t := .scalar [.str] .profileModule) rfl g5
  simp only [ruleHolds] at c5
  obtain ⟨module, rfl, hmod⟩ := c5
  obtain ⟨xs6, rfl, hel6, hord6⟩ := viol_arr (t := .arr [.arr] labelTy labelTy (.atMost 16)) rfl g6
  obtain ⟨notes, rfl, hnotes⟩ := names_elems_of_ok _ _ 0 xs6 hel6
  have hnl := (notes_order_iff _ notes).mp hord6
  obtain ⟨xs7, rfl, hel7, hord7⟩ :=
    viol_arr (t := .arr [.arr] opRowTy opRowTy (.uniqueAtMost 64 ["name"])) rfl g7
  obtain ⟨ops, rfl, hops⟩ :=
    elems_inv_of opRowTy opRowLayout OpRowWF (fun _ _ v hk h => opRow_of_ok hk h) _ _ 0 xs7
      (by simpa [keysAscend] using k7) hel7
  obtain ⟨hol, hond⟩ := (ops_order_iff _ ops).mp hord7
  obtain ⟨xs8, rfl, hel8, hord8⟩ :=
    viol_arr (t := .arr [.arr] optionTy optionTy (.optionsAtMost 32)) rfl g8
  obtain ⟨options, rfl, hopts⟩ :=
    strs_elems_of_ok (r := .option) (P := optionWF)
      (fun v hv => by
        obtain ⟨s, rfl, h1, h2⟩ := hv
        exact ⟨s, rfl, h1, h2⟩)
      _ _ 0 xs8 hel8
  obtain ⟨hosl, hokn, hoasc⟩ := (options_order_iff _ options).mp hord8
  have c9 := scalar_ok (t := .scalar [.str] .runtime) rfl g9
  simp only [ruleHolds] at c9
  obtain ⟨runtime, rfl, hrun⟩ := c9
  obtain ⟨xs10, rfl, hel10, hord10⟩ :=
    viol_arr (t := .arr [.arr] uncoveredTy uncoveredTy (.uniqueAtMost 1024 [])) rfl g10
  obtain ⟨uncovered, rfl, hunc⟩ :=
    strs_elems_of_ok (r := .text 256) (P := TextFits 256)
      (fun v hv => by
        obtain ⟨s, rfl, h1⟩ := hv
        exact ⟨s, rfl, h1⟩)
      _ _ 0 xs10 hel10
  obtain ⟨hul, hund⟩ := (uncovered_order_iff _ uncovered).mp hord10
  have c11 := scalar_ok (t := .scalar [.str] .version) rfl g11
  simp only [ruleHolds] at c11
  obtain ⟨version, rfl, hver⟩ := c11
  exact
    ⟨⟨area, id, version, module, digest, artifact, runtime, options, notes, ops, uncovered⟩,
      ⟨hart, hdig, hid, hmod, hnotes, hnl, hops, hol, hond, hopts, hosl, hokn, hoasc, hrun, hunc,
        hul, hund, hver⟩,
      rfl⟩

/-! ## The row array (P3: strictly ascending by (id, version)) -/

theorem keys_row (a b : ProfileRow) :
    keysSpec (profileRowLayout a) (profileRowLayout b) =
      some (a.id, toString a.version, b.id, toString b.version) := by
  simp [keysSpec, strAtSpec, atPath, profileRowLayout, List.lookup]

theorem rows_misorders_iff (p : List PathSeg) :
    ∀ (i : Nat) (rs : List ProfileRow),
      misordersSpec p i (rs.map profileRowLayout) = [] ↔ RowsAscend rs
  | _, [] => by simp [misordersSpec, RowsAscend]
  | _, [_] => by simp [misordersSpec, RowsAscend]
  | i, a :: b :: rest => by
    have ih := rows_misorders_iff p (i + 1) (b :: rest)
    simp only [List.map_cons] at ih
    by_cases h : IdVersionBefore a.id (toString a.version) b.id (toString b.version)
    · simp [misordersSpec, keys_row, RowsAscend, h, ih]
    · simp [misordersSpec, keys_row, RowsAscend, h]

/-! ## The schema-2 root -/

/-- `IndexSchemaExact`'s layout half (schema 2). -/
theorem index2_layout_ok (i : IndexFile) (ps : List ProfileRow) (h : IndexNodeWF i)
    (hp : i.profiles = some ps) : violations "" indexTy2 [] (indexLayout i) = [] := by
  rcases i with ⟨tc, ops, ns, rs, ps'⟩
  simp only at hp
  subst hp
  obtain ⟨ht, hops, hasc, hns, hrs, hpro, -⟩ := h
  obtain ⟨hrows, hrasc⟩ := hpro ps rfl
  have e1 :
    violations "" (.arr [.arr] noticeTy2 noticeTy2 .any) [.key "notices"]
        (.arr (ns.map noticeLayout)) =
      [] := by
    simp [violations, resolveSpec, orderSpec,
      elems_ok_of noticeTy2 noticeLayout NoticeNodeWF (fun _ _ n hn => notice2_layout_ok n hn) "" _
          0 ns hns]
  have e2 :
    violations "" (.arr [.arr] operationTy operationTy .idVersion) [.key "operations"]
        (.arr (ops.map operationLayout)) =
      [] := by
    simp [violations, resolveSpec, orderSpec, (misorders_iff _ 1 ops).mpr hasc,
      elems_ok_of operationTy operationLayout OperationWF (fun _ _ o ho => operation_layout_ok o ho)
          "" _ 0 ops hops]
  have e3 :
    violations "" (.arr [.arr] profileRowTy profileRowTy .idVersion) [.key "profiles"]
        (.arr (ps.map profileRowLayout)) =
      [] := by
    simp [violations, resolveSpec, orderSpec, (rows_misorders_iff _ 1 ps).mpr hrasc,
      elems_ok_of profileRowTy profileRowLayout ProfileRowWF
          (fun _ _ r hr => profileRow_layout_ok r hr) "" _ 0 ps hrows]
  have e4 :
    violations "" (.arr [.arr] removedTy2 removedTy2 .any) [.key "removed"]
        (.arr (rs.map removedLayout)) =
      [] := by
    simp [violations, resolveSpec, orderSpec,
      elems_ok_of removedTy2 removedLayout RemovedNodeWF (fun _ _ r hr => removed2_layout_ok r hr)
          "" _ 0 rs hrs]
  have hmv :
    memberViolations ""
        [("notices", .arr [.arr] noticeTy2 noticeTy2 .any),
          ("operations", .arr [.arr] operationTy operationTy .idVersion),
          ("profiles", .arr [.arr] profileRowTy profileRowTy .idVersion),
          ("removed", .arr [.arr] removedTy2 removedTy2 .any), ("toolchain", labelTy)]
        []
        [("notices", .arr (ns.map noticeLayout)), ("operations", .arr (ops.map operationLayout)),
          ("profiles", .arr (ps.map profileRowLayout)), ("removed", .arr (rs.map removedLayout)),
          ("schema", .int 2), ("toolchain", .str tc)] =
      [] := by
    simp [memberViolations, List.lookup, e1, e2, e3, e4, label_ok ht]
  simp only [violations, indexTy2, resolveSpec, indexLayout, discSpec, List.lookup]
  simp [kindOf, unknownSpec, missingSpec, hmv]

/-- `IndexSchemaExact`'s hard half (schema 2). -/
theorem index2_of_ok {v : Value} (hk : keysAscend v = true) (h : violations "" indexTy2 [] v = []) :
    ∃ i, IndexNodeWF i ∧ i.profiles ≠ none ∧ v = indexLayout i := by
  obtain ⟨ms, rfl, s, extra, hd, hunk, hmiss, hmem⟩ := viol_obj (t := indexTy2) rfl h
  obtain ⟨hsch, rfl, rfl⟩ := disc_ok_int hd
  obtain ⟨hasc, hkm⟩ := keysAscend_obj hk
  have hkeys :
    ms.map (·.1) = ["notices", "operations", "profiles", "removed", "schema", "toolchain"] := by
    refine obj_keys ?_ hunk hmiss _ (by decide) ?_ hasc
    · intro k hk'
      simp only [List.mem_singleton] at hk'
      subst hk'
      simp [hsch]
    · intro k
      simp only [List.map, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
      constructor <;> intro hk' <;> rcases hk' with h' | h' | h' | h' | h' | h' <;> subst h' <;>
        simp
  clear hunk hmiss hd hasc
  obtain ⟨a1, r1, rfl, h1⟩ := map_fst_cons hkeys
  obtain ⟨a2, r2, rfl, h2⟩ := map_fst_cons h1
  obtain ⟨a3, r3, rfl, h3⟩ := map_fst_cons h2
  obtain ⟨a4, r4, rfl, h4⟩ := map_fst_cons h3
  obtain ⟨a5, r5, rfl, h5⟩ := map_fst_cons h4
  obtain ⟨a6, r6, rfl, h6⟩ := map_fst_cons h5
  obtain rfl : r6 = [] := List.map_eq_nil_iff.mp h6
  simp [List.lookup] at hsch
  subst hsch
  have k1 := keys_of_mem hkm (k := "notices") (v := a1) (by simp)
  have k2 := keys_of_mem hkm (k := "operations") (v := a2) (by simp)
  have k3 := keys_of_mem hkm (k := "profiles") (v := a3) (by simp)
  have k4 := keys_of_mem hkm (k := "removed") (v := a4) (by simp)
  simp [memberViolations, List.lookup] at hmem
  obtain ⟨g1, g2, g3, g4, g6⟩ := hmem
  obtain ⟨xs1, rfl, hel1, -⟩ := viol_arr (t := .arr [.arr] noticeTy2 noticeTy2 .any) rfl g1
  obtain ⟨ns, rfl, hns⟩ :=
    elems_inv_of noticeTy2 noticeLayout NoticeNodeWF (fun _ _ v hk h => notice2_of_ok hk h) _ _ 0
      xs1 (by simpa [keysAscend] using k1) hel1
  obtain ⟨xs2, rfl, hel2, hord2⟩ :=
    viol_arr (t := .arr [.arr] operationTy operationTy .idVersion) rfl g2
  obtain ⟨ops, rfl, hops⟩ :=
    elems_inv_of operationTy operationLayout OperationWF (fun _ _ v hk h => operation_of_ok hk h) _
      _ 0 xs2 (by simpa [keysAscend] using k2) hel2
  have hasc := (misorders_iff _ 1 ops).mp (by simpa [orderSpec] using hord2)
  obtain ⟨xs3, rfl, hel3, hord3⟩ :=
    viol_arr (t := .arr [.arr] profileRowTy profileRowTy .idVersion) rfl g3
  obtain ⟨ps, rfl, hps⟩ :=
    elems_inv_of profileRowTy profileRowLayout ProfileRowWF
      (fun _ _ v hk h => profileRow_of_ok hk h) _ _ 0 xs3 (by simpa [keysAscend] using k3) hel3
  have hrasc := (rows_misorders_iff _ 1 ps).mp (by simpa [orderSpec] using hord3)
  obtain ⟨xs4, rfl, hel4, -⟩ := viol_arr (t := .arr [.arr] removedTy2 removedTy2 .any) rfl g4
  obtain ⟨rs, rfl, hrs⟩ :=
    elems_inv_of removedTy2 removedLayout RemovedNodeWF (fun _ _ v hk h => removed2_of_ok hk h) _ _
      0 xs4 (by simpa [keysAscend] using k4) hel4
  have c6 := scalar_ok (t := labelTy) rfl g6
  simp only [ruleHolds] at c6
  obtain ⟨tc, rfl, ht⟩ := c6
  refine ⟨⟨tc, ops, ns, rs, some ps⟩, ⟨ht, hops, hasc, hns, hrs, ?_, by simp⟩, by simp, rfl⟩
  intro ps' hp
  simp only [Option.some.injEq] at hp
  subst hp
  exact ⟨hps, hrasc⟩

/-! ## The schema selector -/

theorem indexTyOf_layout (i : IndexFile) :
    indexTyOf (indexLayout i) = (if i.profiles = none then indexTy else indexTy2) := by
  rcases i with ⟨tc, ops, ns, rs, ps⟩
  cases ps <;> simp [indexTyOf, indexLayout, member_eq, List.lookup]

/-- `IndexSchemaExact`'s layout half under the selected schema. -/
theorem index_layout_sel (i : IndexFile) (h : IndexNodeWF i) :
    violations "" (indexTyOf (indexLayout i)) [] (indexLayout i) = [] := by
  rw [indexTyOf_layout]
  cases hp : i.profiles with
  | none => simpa using index_layout_ok i h hp
  | some ps => simpa using index2_layout_ok i ps h hp

theorem indexTyOf_cases (v : Value) : indexTyOf v = indexTy ∨ indexTyOf v = indexTy2 := by
  unfold indexTyOf
  split
  · split
    · split <;> simp
    · simp
  · simp

/-- U10 I4: the selector = `SchemaTwo` (written apart): schema 2 exactly for a root object whose
`schema` member is the integer 2, schema 1's discriminator for every other value. -/
theorem indexTyOf_exact (v : Value) :
    (SchemaTwo v → indexTyOf v = indexTy2) ∧ (¬SchemaTwo v → indexTyOf v = indexTy) := by
  cases v with
  | obj ms =>
    simp only [SchemaTwo, indexTyOf, member_eq]
    cases hl : ms.lookup "schema" with
    | none => simp
    | some x =>
      cases x with
      | int n =>
        by_cases hn : n = 2
        · subst hn
          simp
        · have hne : (Value.int n) ≠ Value.int 2 := fun e => hn (Value.int.inj e)
          simp [hn, hne]
      | _ => simp
  | _ => simp [SchemaTwo, indexTyOf]

/-- `IndexSchemaExact`'s hard half under the selected schema. -/
theorem index_of_sel {v : Value} (hk : keysAscend v = true)
    (h : violations "" (indexTyOf v) [] v = []) : ∃ i, IndexNodeWF i ∧ v = indexLayout i := by
  rcases indexTyOf_cases v with h1 | h1 <;> rw [h1] at h
  · obtain ⟨i, hi, -, rfl⟩ := index_of_ok hk h
    exact ⟨i, hi, rfl⟩
  · obtain ⟨i, hi, -, rfl⟩ := index2_of_ok hk h
    exact ⟨i, hi, rfl⟩

end FvdepAudit.Index.Proof
