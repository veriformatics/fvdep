import FvdepAudit.Workflow.BuildLib.Proof.Run
import FvdepAudit.Workflow.Deliver.Proof.Trace

/-! The trace claims over `fvdep build-lib`'s plan (contract `docs/contracts/U9-clib.md` B2, O2,
E): every effect of every run is one `BuildLibAllowed` names; every text write = escaped lines; an
effect under `--out` comes after the C step answered built + the clock answered in UTC; exit 0 =
O5's lines after the record's replace, 1 = the `NOT BUILT` line with nothing under `--out`, 2 = a
stderr write last. Each from the run written apart (`buildLib_exact`, `buildLib_prefix`) through the
shared stages' lemmas (`FvdepAudit.Workflow.Deliver.Proof`). -/

namespace FvdepAudit.Workflow.BuildLib.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits)
open FvdepCore.Workflow.BuildLib (Args)
open FvdepCore.Workflow.Deliver (Delivered Bound Tools byId)
open FvdepCore.CLib
open FvdepAudit.Workflow.BuildLib.Spec
open FvdepAudit.Workflow.Deliver.Spec
open FvdepAudit.Workflow.Deliver.Proof
open FvdepAudit.Workflow.Check.Spec (Evs requestedS)
open FvdepAudit.Index.Command.Spec (Out)

/-- `build-lib` for the module `m`. -/
def command (m : ModuleId) : Rules where
  allowed := BuildLibAllowed
  built := BuiltBefore m
  record := "fvdep-build.json"
  front _ h := .inl h
  out s := by simp [BuildLibAllowed]
  write e h := by simp [BuildLibAllowed, h]

theorem stamp_good (h : ByteArray → String) (j : Delivered) (abi : Name) (out root : String)
    (lib helper : ByteArray) (v : String) (fs : List (String × ByteArray)) (cs : List (List String))
    (b : CBuilt)
    (hv : Recipe.verdict [helperS, libS j.e.decl.module] (b.framed.map (·.1)) b.result = none)
    (L : Evs) (code : UInt32) (hs : StampRun h j abi out root lib helper L code) :
    Good (command j.e.decl.module)
      ((.workflow (.cbuild 0 v fs cs), .workflow (.cbuild (.ok b))) :: L) code := by
  have hb :
    Ev (command j.e.decl.module) (.workflow (.cbuild 0 v fs cs), .workflow (.cbuild (.ok b))) :=
    ev_wf _ _ (by simp [command, BuildLibAllowed])
  have hn : ¬OutWrite (FvdepCore.Eff.workflow (.cbuild 0 v fs cs)) := by simp [OutWrite]
  obtain ⟨t, rest, rfl, hr⟩ := hs
  have hclk : Ev (command j.e.decl.module) (.workflow .clock, .workflow (.clock t)) :=
    ev_wf _ _ (by simp [command, BuildLibAllowed])
  rcases hr with ⟨hU, hr⟩ | ⟨-, hr⟩
  · refine
      good_built hb hclk hn (by simp [OutWrite]) (fun P Q => ?_) (publish_pub _ _ _ _ _ _ _ _ _ hr)
    exact ⟨⟨v, fs, cs, b, by simp, hv⟩, t, by simp, hU⟩
  · exact good_cons hb hn (good_cons hclk (by simp [OutWrite]) (good_halted hr))

theorem cStep_good (h : ByteArray → String) (j : Delivered) (out : String) (t : Tools)
    (x : Bound ResultClass) (L : Evs) (code : UInt32) (hc : CStepRun h j out t x L code) :
    Good (command j.e.decl.module) L code := by
  unfold CStepRun at hc
  dsimp only at hc
  obtain ⟨cb, rest, rfl, hr⟩ := hc
  have hb (r : FvdepCore.Response) (fs cs) :
    Ev (command j.e.decl.module) (.workflow (.cbuild 0 t.view fs cs), r) :=
    ev_wf _ _ (by simp [command, BuildLibAllowed])
  have hn (fs cs) : ¬OutWrite (FvdepCore.Eff.workflow (.cbuild 0 t.view fs cs)) := by
    simp [OutWrite]
  cases cb with
  | error k => exact good_cons (hb ..) (hn _ _) (good_halted hr)
  | ok b =>
    simp only at hr
    split at hr
    · exact good_cons (hb ..) (hn _ _) (good_halted hr)
    · exact good_cons (hb ..) (hn _ _) (good_halted hr)
    · exact good_cons (hb ..) (hn _ _) (good_halted hr)
    · exact good_cons (hb ..) (hn _ _) (good_halted hr)
    · rename_i hv
      split at hr
      · exact stamp_good h j x.abi out t.root _ _ _ _ _ b hv rest code hr
      · exact good_cons (hb ..) (hn _ _) (good_halted hr)

theorem requested_module (mf : FvdepCore.Manifest.ManifestFile) (m : ModuleId)
    (found : List FvdepCore.Manifest.Entry) (h : requestedS mf [m] = .ok found) :
    ∀ e ∈ found, e.decl.module = m := by
  unfold requestedS at h
  split at h
  · cases h
  · simp only [List.cons_ne_nil, ↓reduceIte, Except.ok.injEq] at h
    subst h
    intro e he
    rw [List.mem_filter] at he
    simpa using he.2

theorem buildLibRun_good (h : ByteArray → String) (lim : Limits) (a : Args) (L : Evs)
    (code : UInt32) (hr : BuildLibRun h lim a L code) : Good (command a.id) L code := by
  refine front_good _ lim _ _ _ (fun mf found x out L code hreq h1 => ?_) L code hr
  split at h1
  · rename_i e he
    have hm : e.decl.module = a.id := by
      refine requested_module mf a.id found hreq e ((byId_exact found).1.mem_iff.mp ?_)
      rw [he]
      exact List.mem_singleton_self e
    refine delivery_good h x 0 e (fun j L code hj h2 => ?_) L code h1
    refine pins_good (fun t L code h3 => ?_) L code h2
    refine barrier_good h lim _ _ 0 j (fun b L code h4 => ?_) L code h3
    have hg := cStep_good h j out t b L code h4
    rwa [hj, hm] at hg
  · exact good_halted h1

/-! ## The claims -/

theorem buildLib_covered (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (r : Option UInt32) (hr : Plan.Runs (FvdepCore.Workflow.BuildLib.plan h lim a) evs r) :
    ∃ rest code, BuildLibRun h lim a (evs ++ rest) code := by
  cases r with
  | none => exact buildLib_prefix h lim a evs hr
  | some code => exact ⟨[], code, by simpa using (buildLib_exact h lim a evs code).mp hr⟩

/-- U9 B2 `buildLibAllowed`: every effect of every run of `fvdep build-lib`, completed or
interrupted, is of a kind `BuildLibAllowed` names (a constructor whitelist; destinations +
arguments = `buildLib_exact`'s). -/
theorem buildLib_allowed (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.BuildLib.plan h lim a) evs r →
      ∀ x ∈ evs, BuildLibAllowed x.1 := by
  intro hr x hx
  obtain ⟨rest, code, hl⟩ := buildLib_covered h lim a evs r hr
  exact ((buildLibRun_good h lim a _ code hl).1 x (List.mem_append_left _ hx)).1

/-- Interface §1's line rule for `fvdep build-lib`: every text write of every run (`out` + `err`)
= lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
theorem buildLib_lines (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.BuildLib.plan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, code, hl⟩ := buildLib_covered h lim a evs r hr
  obtain ⟨ms, rfl⟩ := ((buildLibRun_good h lim a _ code hl).1 x (List.mem_append_left _ hx)).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

/-- U9 B2 + O2 `buildLibNoWriteBeforeBuilt`: in every run of `fvdep build-lib`, completed or
interrupted, the events before an O2 effect hold the C step of `a.id` answered built (C3's verdict
passes) + the clock answered in UTC (`BuiltBefore`). -/
theorem buildLib_noWriteBeforeBuilt (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.BuildLib.plan h lim a) evs r →
      ∀ pre x post, evs = pre ++ x :: post → OutWrite x.1 → BuiltBefore a.id pre := by
  intro hr pre x post he hw
  obtain ⟨rest, code, hl⟩ := buildLib_covered h lim a evs r hr
  exact (buildLibRun_good h lim a _ code hl).2.1 [] pre x (post ++ rest) (by simp [he]) hw

/-- U9 E `buildLibExit`: a completed run of `fvdep build-lib` exits 0, 1 or 2 — 0 = the record's
replace answered + a nonempty stdout write last; 1 = the `NOT BUILT` line last + no O2 effect;
2 = a nonempty stderr write last. -/
theorem buildLib_exit (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.BuildLib.plan h lim a) evs (some code) →
      (code = 2 ∧ ∃ pre l ls, evs = pre ++ [(.err (Out (l :: ls)), .done)]) ∨
        (code = 1 ∧
          (∀ x ∈ evs, ¬OutWrite x.1) ∧
          ∃ pre,
            ∃ s r : String,
              ∃ ds, evs = pre ++ [(.out (Out (s!"NOT BUILT {s}: {r}" :: ds)), .done)]) ∨
        code = 0 ∧
          (∃ o b,
            (.workflow (.outPut o "fvdep-build.json" b), .workflow (.written (.ok ()))) ∈ evs) ∧
          ∃ pre l ls, evs = pre ++ [(.out (Out (l :: ls)), .done)] := by
  intro hr
  exact (buildLibRun_good h lim a evs code ((buildLib_exact h lim a evs code).mp hr)).2.2

end FvdepAudit.Workflow.BuildLib.Proof
