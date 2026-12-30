import FvdepAudit.Workflow.BuildWasm.Proof.Run
import FvdepAudit.Workflow.Deliver.Proof.Trace

/-! The trace claims over `fvdep build-wasm`'s plan (contract `docs/contracts/U21-wasm.md` B3, O2,
E): every effect of every run is one `BuildWasmAllowed` names; every text write = escaped lines; an
effect under `--out` comes after the C step answered built, its module read for the calls of the
line's ids, + the clock answered in UTC; exit 0 = O5's lines after the record's replace, 1 = the
`NOT BUILT` line with nothing under `--out`, 2 = a stderr write last. Each from the run written
apart (`buildWasm_exact`, `buildWasm_prefix`) through the shared stages' lemmas. -/

namespace FvdepAudit.Workflow.BuildWasm.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Ctx Limits)
open FvdepCore.Workflow.BuildWasm (Args Part Build Held union)
open FvdepCore.Workflow.Deliver (Delivered Bound Tools byId)
open FvdepCore.Wasm
open FvdepAudit.Workflow.BuildWasm.Spec
open FvdepAudit.Workflow.Deliver.Spec
open FvdepAudit.Workflow.Deliver.Proof
open FvdepAudit.Workflow.Check.Spec (Evs requestedS)
open FvdepAudit.Index.Command.Spec (Out)

/-- `build-wasm` for the build `name` of the modules `ids`. -/
def command (name : String) (ids : List ModuleId) : Rules where
  allowed := BuildWasmAllowed
  built pre := ids ≠ [] → BuiltBefore name ids pre
  record := name ++ ".wasm.json"
  front _ h := .inl h
  out s := by simp [BuildWasmAllowed]
  write e h := by simp [BuildWasmAllowed, h]

variable {name : String} {ids : List ModuleId}

theorem stopped_good {ps : List Part} {st : Slice.Stop} {L : Evs} {code : UInt32}
    (h : StoppedS ps st L code) : Good (command name ids) L code := by
  unfold StoppedS at h
  cases st with
  | missed n => exact good_halted h
  | form path what => exact good_halted h
  | clash id other n => exact good_refused h
  | lacks id n => exact good_refused h

/-- The modules of the build = the line's ids. -/
def Same (ids : List ModuleId) (ms : List ModuleId) : Prop := ∀ m, m ∈ ms ↔ m ∈ ids

theorem stamp_good (h : ByteArray → String) (b : Build) (wasm : ByteArray) (i : Nat) (v : String)
    (fs : List (String × ByteArray)) (cs : List (List String)) (r : CBuilt)
    (hm : ids ≠ [] → Same ids (b.parts.map (·.job.e.decl.module)))
    (hv : FvdepCore.Wasm.Build.verdict (b.name ++ ".wasm") (r.framed.map (·.1)) r.result = none)
    (hl : r.framed.lookup (b.name ++ ".wasm") = some wasm)
    (hw : Module.stop (b.parts.map fun p => callS p.job.e.decl.module) wasm.data.toList = none)
    (L : Evs) (code : UInt32) (hs : StampRun h b wasm L code) :
    Good (command b.name ids) ((.workflow (.cbuild i v fs cs), .workflow (.cbuild (.ok r))) :: L)
      code := by
  have hb : Ev (command b.name ids) (.workflow (.cbuild i v fs cs), .workflow (.cbuild (.ok r))) :=
    ev_wf _ _ (by simp [command, BuildWasmAllowed])
  have hn : ¬OutWrite (FvdepCore.Eff.workflow (.cbuild i v fs cs)) := by simp [OutWrite]
  obtain ⟨t, rest, rfl, hr⟩ := hs
  have hclk : Ev (command b.name ids) (.workflow .clock, .workflow (.clock t)) :=
    ev_wf _ _ (by simp [command, BuildWasmAllowed])
  rcases hr with ⟨hU, hr⟩ | ⟨-, hr⟩
  · refine
      good_built hb hclk hn (by simp [OutWrite]) (fun P Q hne => ?_)
        (publish_pub _ _ _ _ _ _ _ _ _ hr)
    have hm := hm hne
    refine ⟨⟨i, v, fs, cs, r, wasm, _, by simp, hv, hl, fun n => ?_, hw⟩, t, by simp, hU⟩
    constructor
    · intro hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact ⟨_, (hm _).mp (List.mem_map.mpr ⟨p, hp, rfl⟩), rfl⟩
    · rintro ⟨m, hx, rfl⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((hm m).mpr hx)
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · exact good_cons hb hn (good_cons hclk (by simp [OutWrite]) (good_halted hr))

theorem cStep_good (h : ByteArray → String) (b : Build) (view : String) (s : Slice.Cut)
    (hm : ids ≠ [] → Same ids (b.parts.map (·.job.e.decl.module))) (L : Evs) (code : UInt32)
    (hc : CStepRun h b view s L code) : Good (command b.name ids) L code := by
  unfold CStepRun at hc
  dsimp only at hc
  obtain ⟨cb, rest, rfl, hr⟩ := hc
  have hb (r : FvdepCore.Response) (i v fs cs) :
    Ev (command b.name ids) (.workflow (.cbuild i v fs cs), r) :=
    ev_wf _ _ (by simp [command, BuildWasmAllowed])
  have hn (i v fs cs) : ¬OutWrite (FvdepCore.Eff.workflow (.cbuild i v fs cs)) := by simp [OutWrite]
  cases cb with
  | error k => exact good_cons (hb ..) (hn _ _ _ _) (good_halted hr)
  | ok r =>
    simp only at hr
    split at hr
    · exact good_cons (hb ..) (hn _ _ _ _) (good_halted hr)
    · exact good_cons (hb ..) (hn _ _ _ _) (good_halted hr)
    · exact good_cons (hb ..) (hn _ _ _ _) (good_halted hr)
    · exact good_cons (hb ..) (hn _ _ _ _) (good_halted hr)
    · rename_i hv
      split at hr
      · exact good_cons (hb ..) (hn _ _ _ _) (good_halted hr)
      · rename_i wasm hl
        split at hr
        · exact good_cons (hb ..) (hn _ _ _ _) (good_halted hr)
        · rename_i hw
          exact stamp_good h b wasm _ _ _ _ r hm hv hl hw rest code hr

theorem emit_good (h : ByteArray → String) (b : Build) (view : String)
    (files : List (String × ByteArray))
    (hm : ids ≠ [] → Same ids (b.parts.map (·.job.e.decl.module)))
    (r : Except FvdepCore.Oracle.Cause ByteArray) (L : Evs) (code : UInt32)
    (hr : EmitRun h b view files r L code) : Good (command b.name ids) L code := by
  unfold EmitRun at hr
  split at hr
  · exact good_halted hr
  · split at hr
    · exact good_halted hr
    · exact good_halted hr
    · exact good_halted hr
    · dsimp only at hr
      split at hr
      · exact stopped_good hr
      · exact cStep_good h b view _ hm L code hr

theorem join_good (h : ByteArray → String) (b : Build) (view : String)
    (hm : ids ≠ [] → Same ids (b.parts.map (·.job.e.decl.module))) (L : Evs) (code : UInt32)
    (hr : JoinRun h b view L code) : Good (command b.name ids) L code := by
  unfold JoinRun at hr
  split at hr
  · exact good_halted hr
  · split at hr
    · exact stopped_good hr
    · obtain ⟨r, rest, rfl, hr⟩ := hr
      exact
        good_cons (ev_wf _ _ (by simp [command, BuildWasmAllowed])) (by simp [OutWrite])
          (emit_good h b view _ hm r rest code hr)

theorem deliveries_good {c : Rules} (h : ByteArray → String) (x : Ctx) :
    ∀ (es : List FvdepCore.Manifest.Entry) (i : Nat) {K : List Delivered → Evs → UInt32 → Prop},
      (∀ js L code, js.map (·.e) = es → K js L code → Good c L code) →
        ∀ L code, DeliveriesRun h x i es K L code → Good c L code
  | [], _, _, hK, L, code, hd => hK [] L code rfl hd
  | e :: es, i, _, hK, L, code, hd =>
    delivery_good h x i e
      (fun j L code hj h1 =>
        deliveries_good h x es (i + 1)
          (fun js L code hjs h2 => hK (j :: js) L code (by simp [hj, hjs]) h2) L code h1)
      L code hd

theorem rebuilds_good {c : Rules} (h : ByteArray → String) (lim : Limits) (fp : String) :
    ∀ (js : List Delivered) (i : Nat) {K : List Part → Evs → UInt32 → Prop},
      (∀ ps L code, ps.map (·.job) = js → K ps L code → Good c L code) →
        ∀ L code, RebuildsRun h lim fp i js K L code → Good c L code
  | [], _, _, hK, L, code, hd => hK [] L code rfl hd
  | j :: js, i, _, hK, L, code, hd =>
    barrier_good h lim formsS fp i j
      (fun x L code h1 =>
        rebuilds_good h lim fp js (i + 1)
          (fun ps L code hps h2 => hK (⟨j, x⟩ :: ps) L code (by simp [hps]) h2) L code h1)
      L code hd

/-- The entries that the preflight takes = those of the line's ids. -/
theorem requested_ids {mf : FvdepCore.Manifest.ManifestFile} {found : List FvdepCore.Manifest.Entry}
    (hne : ids ≠ []) (h : requestedS mf ids = .ok found) :
    Same ids (found.map (·.decl.module)) := by
  unfold requestedS at h
  split at h
  · cases h
  · rename_i hall
    simp only [hne, ↓reduceIte, Except.ok.injEq] at h
    subst h
    intro m
    constructor
    · intro hm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      rw [List.mem_filter] at he
      simpa using he.2
    · intro hm
      have hx := List.find?_eq_none.mp hall m hm
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.any_eq_true, beq_iff_eq] at hx
      obtain ⟨e, he, rfl⟩ := hx
      exact List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, by simpa using hm⟩, rfl⟩

theorem buildWasmRun_good (h : ByteArray → String) (lim : Limits) (a : Args) (L : Evs)
    (code : UInt32) (hr : BuildWasmRun h lim a L code) : Good (command a.name a.ids) L code := by
  refine front_good _ lim _ _ _ (fun mf found x out L code hreq h1 => ?_) L code hr
  refine deliveries_good h x _ 0 (fun js L code hjs h2 => ?_) L code h1
  refine pins_good (fun t L code h3 => ?_) L code h2
  refine rebuilds_good h lim t.fp js 0 (fun ps L code hps h4 => ?_) L code h3
  refine join_good h ⟨x, a.name, out, ps⟩ t.view (fun hne m => ?_) L code h4
  have h5 : ps.map (·.job.e.decl.module) = (byId found).map (·.decl.module) := by
    rw [← hjs, ← hps, List.map_map, List.map_map]
    rfl
  rw [h5, ((byId_exact found).1.map _).mem_iff]
  exact requested_ids hne hreq m

/-! ## The claims -/

theorem buildWasm_covered (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (r : Option UInt32) (hr : Plan.Runs (FvdepCore.Workflow.BuildWasm.plan h lim a) evs r) :
    ∃ rest code, BuildWasmRun h lim a (evs ++ rest) code := by
  cases r with
  | none => exact buildWasm_prefix h lim a evs hr
  | some code => exact ⟨[], code, by simpa using (buildWasm_exact h lim a evs code).mp hr⟩

/-- U21 B3 `buildWasmAllowed`: every effect of every run of `fvdep build-wasm`, completed or
interrupted, is of a kind `BuildWasmAllowed` names (a constructor whitelist; destinations +
arguments = `buildWasm_exact`'s). -/
theorem buildWasm_allowed (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.BuildWasm.plan h lim a) evs r →
      ∀ x ∈ evs, BuildWasmAllowed x.1 := by
  intro hr x hx
  obtain ⟨rest, code, hl⟩ := buildWasm_covered h lim a evs r hr
  exact ((buildWasmRun_good h lim a _ code hl).1 x (List.mem_append_left _ hx)).1

/-- Interface §1's line rule for `fvdep build-wasm`: every text write of every run (`out` + `err`)
= lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
theorem buildWasm_lines (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.BuildWasm.plan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, code, hl⟩ := buildWasm_covered h lim a evs r hr
  obtain ⟨ms, rfl⟩ := ((buildWasmRun_good h lim a _ code hl).1 x (List.mem_append_left _ hx)).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

/-- U21 B3 + O2 `buildWasmNoWriteBeforeBuilt`: in every run of `fvdep build-wasm` for at least one
id, completed or interrupted, the events before an O2 effect hold the C step answered built, its
module read for the calls of the line's ids alone, + the clock answered in UTC (`BuiltBefore`). -/
theorem buildWasm_noWriteBeforeBuilt (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (r : Option UInt32) :
    a.ids ≠ [] →
      Plan.Runs (FvdepCore.Workflow.BuildWasm.plan h lim a) evs r →
      ∀ pre x post, evs = pre ++ x :: post → OutWrite x.1 → BuiltBefore a.name a.ids pre := by
  intro hne hr pre x post he hw
  obtain ⟨rest, code, hl⟩ := buildWasm_covered h lim a evs r hr
  exact (buildWasmRun_good h lim a _ code hl).2.1 [] pre x (post ++ rest) (by simp [he]) hw hne

/-- U21 E `buildWasmExit`: a completed run of `fvdep build-wasm` exits 0, 1 or 2 — 0 = the record's
replace answered + a nonempty stdout write last; 1 = the `NOT BUILT` line last + no O2 effect;
2 = a nonempty stderr write last. -/
theorem buildWasm_exit (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.BuildWasm.plan h lim a) evs (some code) →
      (code = 2 ∧ ∃ pre l ls, evs = pre ++ [(.err (Out (l :: ls)), .done)]) ∨
        (code = 1 ∧
          (∀ x ∈ evs, ¬OutWrite x.1) ∧
          ∃ pre,
            ∃ s r : String,
              ∃ ds, evs = pre ++ [(.out (Out (s!"NOT BUILT {s}: {r}" :: ds)), .done)]) ∨
        code = 0 ∧
          (∃ o b,
            (.workflow (.outPut o (a.name ++ ".wasm.json") b), .workflow (.written (.ok ()))) ∈
              evs) ∧
          ∃ pre l ls, evs = pre ++ [(.out (Out (l :: ls)), .done)] := by
  intro hr
  exact (buildWasmRun_good h lim a evs code ((buildWasm_exact h lim a evs code).mp hr)).2.2

end FvdepAudit.Workflow.BuildWasm.Proof
