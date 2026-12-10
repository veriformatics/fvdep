import FvdepAudit.Index.Command.Proof.Basic
import FvdepCore.Admit.Plan

/-! U7 Part B B·N's trace claims over `fvdep admit`'s plan (contract B2, B10, interface §1): which
effects a run performs, whatever the responses — the global stage + each entry only admission
effects, the results + every stop whole lines (`FvdepCore.Index.Command.lines`). -/

namespace FvdepAudit.Admit.Run.Proof

open FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan
open FvdepAudit.Index.Command.Proof (Every every_runs escapeControls_clean isControl_false)

/-- An admission effect (the interpreter's: never a project file). -/
def OnlyA (e : FvdepCore.Eff) : Prop := ∃ a, e = .admit a

theorem every_bind {α β : Type} {P : FvdepCore.Eff → Prop} {p : Plan α} {f : α → Plan β}
    (hp : Every P p) (hf : ∀ a, Every P (f a)) : Every P (p.bind f) := by
  induction p with
  | pure a => exact hf a
  | step e k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩

theorem every_ask {α β : Type} {P : FvdepCore.Eff → Prop} {e : Admit.Eff}
    {proj : Admit.Response → Option β} {other : Plan α} {k : β → Plan α} (he : P (.admit e))
    (ho : Every P other) (hk : ∀ b, Every P (k b)) : Every P (ask e proj other k) := by
  refine ⟨he, fun r => ?_⟩
  cases r with
  | admit a =>
    simp only
    split
    · exact hk _
    · exact ho
  | _ => exact ho

theorem every_gfail {P : FvdepCore.Eff → Prop} (s : GStop) : Every P (gfail s) := trivial

theorem onlyA_admit (e : Admit.Eff) : OnlyA (.admit e) := ⟨e, rfl⟩

/-- An admission effect that reads no frozen source + captures nothing: a roots check, an export,
an observation, the kernels (B2's consumers = the barrier, the fills, the proof build). -/
def Light (e : FvdepCore.Eff) : Prop :=
  OnlyA e ∧
    (∀ rb fs, e ≠ .admit (.barrier rb fs)) ∧
    (∀ fs, e ≠ .admit (.fill fs)) ∧
    (∀ v fs, e ≠ .admit (.compile v fs)) ∧ ∀ d, e ≠ .admit (.capture d)

theorem light_roots (v i r) : Light (.admit (.roots v i r)) :=
  ⟨onlyA_admit _, (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h),
    fun _ h => by cases h⟩

theorem light_leanexport (v i r) : Light (.admit (.leanexport v i r)) :=
  ⟨onlyA_admit _, (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h),
    fun _ h => by cases h⟩

theorem light_kernels (b d) : Light (.admit (.kernels b d)) :=
  ⟨onlyA_admit _, (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h),
    fun _ h => by cases h⟩

/-- An admission sub-plan's leaves: each `match` + `if` split first (an `if` over the toolchain text
must never reach `whnf`: deciding it evaluates `Lean.versionString`), then a stop, a result, each
`have` zeta-reduced (an `ask` left for its own lemma). -/
macro "every_leaves" : tactic =>
  `(tactic|
    repeat'
      (first
        | split
        | exact every_gfail _
        | exact trivial
        | dsimp only))

theorem every_onObserve (x : Run) (view : String) (b1 : ByteArray) (t1 : Export.Tables)
    (q : Questions) (rd : String) (prov : Index.Registry.RawLists)
    (fmods : List (String × List String)) (r : Except Oracle.Cause ByteArray) :
    Every OnlyA (onObserve x view b1 t1 q rd prov fmods r) := by
  unfold onObserve
  every_leaves

theorem every_onExport1 (x : Run) (view : String) (prov : Index.Registry.RawLists)
    (fmods : List (String × List String)) (r : Except Oracle.Cause (Except String ByteArray)) :
    Every OnlyA (onExport1 x view prov fmods r) := by
  unfold onExport1
  every_leaves
  all_goals
    exact every_ask (onlyA_admit _) (every_gfail _) fun b => every_onObserve _ _ _ _ _ _ _ _ b

theorem every_onRoots1 (x : Run) (view : String) (prov : Index.Registry.RawLists)
    (fmods : List (String × List String)) (cands : List (String × Lean.Name))
    (r : Except Oracle.Cause (Option (Option Nat))) :
    Every OnlyA (onRoots1 x view prov fmods cands r) := by
  unfold onRoots1
  every_leaves
  all_goals exact every_ask (onlyA_admit _) (every_gfail _) fun b => every_onExport1 _ _ _ _ b

theorem every_onExportA (x : Run) (view : String) (fmods : List (String × List String))
    (r : Except Oracle.Cause (Except String ByteArray)) :
    Every OnlyA (onExportA x view fmods r) := by
  unfold onExportA
  every_leaves
  all_goals exact every_ask (onlyA_admit _) (every_gfail _) fun b => every_onRoots1 _ _ _ _ _ b

theorem every_onRootsReg (x : Run) (view : String) (fmods : List (String × List String))
    (r : Except Oracle.Cause (Option (Option Nat))) : Every OnlyA (onRootsReg x view fmods r) := by
  unfold onRootsReg
  every_leaves
  all_goals exact every_ask (onlyA_admit _) (every_gfail _) fun b => every_onExportA _ _ _ b

theorem every_onFill (x : Run) (r) : Every OnlyA (onFill x r) := by
  unfold onFill
  every_leaves
  all_goals exact every_ask (onlyA_admit _) (every_gfail _) fun b => every_onRootsReg _ _ _ b

theorem every_onBarrier (x : Run) (req) (rd) (r) : Every OnlyA (onBarrier x req rd r) := by
  unfold onBarrier
  every_leaves
  all_goals exact every_ask (onlyA_admit _) (every_gfail _) fun b => every_onFill _ b

theorem every_onCapture (h) (lim) (base) (fp) (r) : Every OnlyA (onCapture h lim base fp r) := by
  unfold onCapture
  split
  · split
    · exact every_gfail _
    · dsimp only
      split
      · exact every_ask (onlyA_admit _) (every_gfail _) fun b => every_onBarrier _ _ _ b
      · exact every_gfail _
  · exact every_gfail _

theorem every_onTools (h) (lim) (dir) (base) (r) : Every OnlyA (onTools h lim dir base r) := by
  unfold onTools
  every_leaves
  all_goals exact every_ask (onlyA_admit _) (every_gfail _) fun b => every_onCapture _ _ _ _ b

theorem every_tools (h) (lim) (dir) (base) : Every OnlyA (tools h lim dir base) :=
  every_ask (onlyA_admit _) (every_gfail _) fun b => every_onTools _ _ _ _ b

theorem every_onBase (h) (lim) (dir) (r) : Every OnlyA (onBase h lim dir r) := by
  unfold onBase
  every_leaves
  all_goals exact every_tools _ _ _ _

theorem every_onDest (h) (lim) (dir) (rev) (r) : Every OnlyA (onDest h lim dir rev r) := by
  unfold onDest
  every_leaves
  all_goals
    first
    | exact every_ask (onlyA_admit _) (every_gfail _) fun b => every_onBase _ _ _ b
    | exact every_tools _ _ _ _

/-- The global stage performs admission effects alone (B10 → B5: no output, no project file). -/
theorem every_global (h) (lim) (dir) (rev) : Every OnlyA (global h lim dir rev) :=
  every_ask (onlyA_admit _) (every_gfail _) fun b => every_onDest _ _ _ _ b

/-! ## Each entry: light admission effects alone -/

theorem every_onKernels (j) (d2) (ps) (ws) (r) : Every Light (onKernels j d2 ps ws r) := by
  unfold onKernels
  split
  · exact trivial
  · split <;> exact trivial

theorem every_onExport2 (j) (items) (ws) (r) : Every Light (onExport2 j items ws r) := by
  unfold onExport2
  split
  · dsimp only
    split
    · exact trivial
    · exact every_ask (light_kernels _ _) trivial fun b => every_onKernels _ _ _ _ b
  · exact trivial
  · exact trivial

theorem every_onRootsT (j) (items) (ws) (r) : Every Light (onRootsT j items ws r) := by
  unfold onRootsT
  split
  · exact every_ask (light_leanexport _ _ _) trivial fun b => every_onExport2 _ _ _ b
  · exact trivial
  · exact trivial

theorem every_onProofs (j) (ss) (r) : Every Light (onProofs j ss r) := by
  unfold onProofs
  split
  · split
    · exact trivial
    · split
      · exact trivial
      · dsimp only
        split
        · exact trivial
        · exact every_ask (light_roots _ _ _) trivial fun b => every_onRootsT _ _ _ b
  · exact trivial
  · exact trivial

theorem every_onRootsP (j) (ss) (r) : Every Light (onRootsP j ss r) := by
  unfold onRootsP
  split
  · exact every_ask (light_leanexport _ _ _) trivial fun b => every_onProofs _ _ b
  · exact trivial
  · exact trivial

theorem every_registry (j) (k) (hk : ∀ b, Every Light (k b)) : Every Light (registry j k) := by
  unfold registry
  split
  all_goals
    first
    | exact trivial
    | exact every_ask (light_roots _ _ _) trivial hk

theorem every_entryWith (j) (ss) : Every Light (entryWith j ss) := by
  unfold entryWith
  split
  · exact trivial
  · exact every_registry _ _ fun b => every_onRootsP _ _ b

theorem every_entry (h) (lim) (p) (c) (cp) (e) : Every Light (entry h lim p c cp e) :=
  every_entryWith _ _

theorem every_publishedEntry (h) (lim) (p) (c) (cp) (pe) :
    Every Light (publishedEntry h lim p c cp pe) := every_entryWith _ _

theorem every_previewOut (j) (pe) (ws) (x) : Every Light (previewOut j pe ws x) := by
  unfold previewOut
  split <;> exact trivial

theorem every_onPreKernels (j) (pe) (d2) (ps) (ws) (r) :
    Every Light (onPreKernels j pe d2 ps ws r) := by
  unfold onPreKernels
  split
  · exact every_previewOut _ _ _ _
  · split <;> exact trivial

theorem every_onPreExport2 (j) (pe) (cs) (ws) (r) : Every Light (onPreExport2 j pe cs ws r) := by
  unfold onPreExport2
  split
  · dsimp only
    split
    · exact every_previewOut _ _ _ _
    · exact every_ask (light_kernels _ _) trivial fun b => every_onPreKernels _ _ _ _ _ b
  · exact trivial
  · exact trivial

theorem every_onPreRootsT (j) (pe) (cs) (ws) (r) : Every Light (onPreRootsT j pe cs ws r) := by
  unfold onPreRootsT
  split
  · exact every_ask (light_leanexport _ _ _) trivial fun b => every_onPreExport2 _ _ _ _ b
  · exact trivial
  · exact trivial

theorem every_onPreProofs (j) (pe) (cl) (r) : Every Light (onPreProofs j pe cl r) := by
  unfold onPreProofs
  split
  · split
    · exact trivial
    · split
      · exact trivial
      · dsimp only
        split
        · exact every_previewOut _ _ _ _
        · split
          · exact trivial
          · exact every_ask (light_roots _ _ _) trivial fun b => every_onPreRootsT _ _ _ _ b
  · exact trivial
  · exact trivial

theorem every_onPreRootsP (j) (pe) (cl) (r) : Every Light (onPreRootsP j pe cl r) := by
  unfold onPreRootsP
  split
  · exact every_ask (light_leanexport _ _ _) trivial fun b => every_onPreProofs _ _ _ b
  · exact trivial
  · exact trivial

theorem every_previewEntry (h) (lim) (p) (c) (cp) (pe) :
    Every Light (previewEntry h lim p c cp pe) := by
  unfold previewEntry
  split
  · exact trivial
  · exact every_registry _ _ fun b => every_onPreRootsP _ _ _ b

theorem every_targetRun (h) (lim) (p) (c) (cp) (t : Target) : Every Light (t.run h lim p c cp) := by
  cases t with
  | op e => exact every_entry _ _ _ _ _ _
  | pub pe => exact every_publishedEntry _ _ _ _ _ _
  | pre pe => exact every_previewEntry _ _ _ _ _ _

theorem every_loop (h) (lim) (p) (c) (cp) : ∀ ts, Every Light (loop h lim p c cp ts)
  | [] => trivial
  | t :: ts => by
    unfold loop
    exact
      every_bind (every_targetRun _ _ _ _ _ _) fun r => by
        split
        · exact trivial
        · exact every_bind (every_loop h lim p c cp ts) fun _ => trivial

/-! ## The results + the stops: whole lines -/

/-- What every effect of `fvdep admit` meets: an admission effect, or a write of whole lines. -/
def ASafe (e : FvdepCore.Eff) : Prop :=
  OnlyA e ∨ (∃ ms, e = .out (Index.Command.lines ms)) ∨ ∃ ms, e = .err (Index.Command.lines ms)

theorem every_mono {α : Type} {P Q : FvdepCore.Eff → Prop} (hpq : ∀ e, P e → Q e) {p : Plan α}
    (hp : Every P p) : Every Q p := by
  induction p with
  | pure a => exact trivial
  | step e k ih => exact ⟨hpq _ hp.1, fun r => ih r (hp.2 r)⟩

theorem every_stop (ms : List String) (code : UInt32) :
    Every ASafe (Index.Command.stop ms code) := by
  unfold Index.Command.stop
  split
  · exact trivial
  · exact ⟨.inr (.inr ⟨ms, rfl⟩), fun _ => trivial⟩

theorem every_finish (digest pid) (rs) : Every ASafe (finish digest pid rs) := by
  unfold finish
  dsimp only
  exact ⟨.inr (.inl ⟨_, rfl⟩), fun _ => ⟨.inr (.inr ⟨_, rfl⟩), fun _ => trivial⟩⟩

theorem every_gstop (g : GStop) : Every ASafe (gstop g) := by
  cases g with
  | refused ls => exact ⟨.inr (.inl ⟨ls, rfl⟩), fun _ => trivial⟩
  | fail l => exact every_stop _ _

theorem every_entries (h) (lim) (p) (c) : Every ASafe (entries h lim p c) := by
  unfold entries
  split
  · exact every_stop _ _
  · split
    · exact every_finish _ _ _
    · exact
        every_ask (.inl (onlyA_admit _)) (every_stop _ _) fun b => by
          cases b with
          | ok cp =>
            exact
              every_bind (every_mono (fun _ h => .inl h.1) (every_loop _ _ _ _ _ _)) fun _ =>
                every_finish _ _ _
          | error k => exact every_stop _ _

/-- Every effect of every `fvdep admit` run: an admission effect or a write of whole lines. -/
theorem every_plan (h) (lim) (p) (dir) (rev) : Every ASafe (plan h lim p dir rev) := by
  unfold plan
  exact
    every_bind (every_mono (fun _ h => .inl h) (every_global _ _ _ _)) fun g => by
      cases g with
      | error g => exact every_gstop g
      | ok c => exact every_entries _ _ _ _

/-! ## B2 (`frozenShared`): each consumer reads Σ's projection -/

/-- After the capture answered Σ (its modules `ms`): a barrier + a fill read Σ's phase-1
projection, a proof build its phase-2 projection, no capture runs again. -/
def Consumer (ms : List (String × String × ByteArray)) (e : FvdepCore.Eff) : Prop :=
  (∀ rb fs, e = .admit (.barrier rb fs) → fs = phase1 ms) ∧
    (∀ fs, e = .admit (.fill fs) → fs = phase1 ms) ∧
    (∀ v fs, e = .admit (.compile v fs) → fs = phase2 ms) ∧ ∀ d, e ≠ .admit (.capture d)

theorem consumer_light (ms) {e : FvdepCore.Eff} (h : Light e) : Consumer ms e :=
  ⟨fun rb fs he => absurd he (h.2.1 rb fs), fun fs he => absurd he (h.2.2.1 fs), fun v fs he =>
    absurd he (h.2.2.2.1 v fs), h.2.2.2.2⟩

theorem consumer_out (ms) (t : String) : Consumer ms (.out t) :=
  ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h), fun _ h => by
    cases h⟩

theorem consumer_err (ms) (t : String) : Consumer ms (.err t) :=
  ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h), fun _ h => by
    cases h⟩

/-- Every effect meets `P`, every result value `V`. -/
def EveryV {α : Type} (P : FvdepCore.Eff → Prop) (V : α → Prop) : Plan α → Prop
  | .pure a => V a
  | .step e k => P e ∧ ∀ r, EveryV P V (k r)

theorem everyV_every {α : Type} {P : FvdepCore.Eff → Prop} {V : α → Prop} {p : Plan α}
    (h : EveryV P V p) : Every P p := by
  induction p with
  | pure a => exact trivial
  | step e k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

theorem everyV_bind {α β : Type} {P : FvdepCore.Eff → Prop} {V : α → Prop} {W : β → Prop}
    {p : Plan α} {f : α → Plan β} (hp : EveryV P V p) (hf : ∀ a, V a → EveryV P W (f a)) :
    EveryV P W (p.bind f) := by
  induction p with
  | pure a => exact hf a hp
  | step e k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩

theorem everyV_ask {α β : Type} {P : FvdepCore.Eff → Prop} {V : α → Prop} {e : Admit.Eff}
    {proj : Admit.Response → Option β} {other : Plan α} {k : β → Plan α} (he : P (.admit e))
    (ho : EveryV P V other) (hk : ∀ b, EveryV P V (k b)) : EveryV P V (ask e proj other k) := by
  refine ⟨he, fun r => ?_⟩
  cases r with
  | admit a =>
    simp only
    split
    · exact hk _
    · exact ho
  | _ => exact ho

/-- A global stage's result carries Σ's modules. -/
def ResultMods (ms : List (String × String × ByteArray)) (v : Except GStop Ctx) : Prop :=
  ∀ c, v = .ok c → c.mods = ms

theorem everyV_gfail {P : FvdepCore.Eff → Prop} (ms) (g : GStop) :
    EveryV P (ResultMods ms) (gfail g) := fun _ h => by cases h

theorem everyV_pure_ok {P : FvdepCore.Eff → Prop} (ms) (c : Ctx) (hc : c.mods = ms) :
    EveryV P (ResultMods ms) (.pure (.ok c)) := fun _ h => by
  cases h; exact hc

macro "everyV_leaves" : tactic =>
  `(tactic|
    repeat'
      (first
        | split
        | exact everyV_gfail _ _
        | exact everyV_pure_ok _ _ rfl
        | dsimp only))

theorem consumer_lightA (ms) (e : Admit.Eff) (h : Light (.admit e)) : Consumer ms (.admit e) :=
  consumer_light ms h

theorem everyV_onObserve (x : Run) (view b1 t1 q rd prov fmods r) :
    EveryV (Consumer x.mods) (ResultMods x.mods) (onObserve x view b1 t1 q rd prov fmods r) := by
  unfold onObserve
  everyV_leaves

theorem light_observe (v d q s) : Light (.admit (.observe v d q s)) :=
  ⟨onlyA_admit _, (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h),
    fun _ h => by cases h⟩

theorem everyV_onExport1 (x : Run) (view prov fmods r) :
    EveryV (Consumer x.mods) (ResultMods x.mods) (onExport1 x view prov fmods r) := by
  unfold onExport1
  everyV_leaves
  all_goals
    exact
      everyV_ask (consumer_light _ (light_observe _ _ _ _)) (everyV_gfail _ _) fun b =>
        everyV_onObserve _ _ _ _ _ _ _ _ b

theorem everyV_onRoots1 (x : Run) (view prov fmods cands r) :
    EveryV (Consumer x.mods) (ResultMods x.mods) (onRoots1 x view prov fmods cands r) := by
  unfold onRoots1
  everyV_leaves
  all_goals
    exact
      everyV_ask (consumer_light _ (light_leanexport _ _ _)) (everyV_gfail _ _) fun b =>
        everyV_onExport1 _ _ _ _ b

theorem everyV_onExportA (x : Run) (view fmods r) :
    EveryV (Consumer x.mods) (ResultMods x.mods) (onExportA x view fmods r) := by
  unfold onExportA
  everyV_leaves
  all_goals
    exact
      everyV_ask (consumer_light _ (light_roots _ _ _)) (everyV_gfail _ _) fun b =>
        everyV_onRoots1 _ _ _ _ _ b

theorem everyV_onRootsReg (x : Run) (view fmods r) :
    EveryV (Consumer x.mods) (ResultMods x.mods) (onRootsReg x view fmods r) := by
  unfold onRootsReg
  everyV_leaves
  all_goals
    exact
      everyV_ask (consumer_light _ (light_leanexport _ _ _)) (everyV_gfail _ _) fun b =>
        everyV_onExportA _ _ _ b

theorem everyV_onFill (x : Run) (r) :
    EveryV (Consumer x.mods) (ResultMods x.mods) (onFill x r) := by
  unfold onFill
  everyV_leaves
  all_goals
    exact
      everyV_ask (consumer_light _ (light_roots _ _ _)) (everyV_gfail _ _) fun b =>
        everyV_onRootsReg _ _ _ b

theorem consumer_fill (ms) : Consumer ms (.admit (.fill (phase1 ms))) :=
  ⟨(fun _ _ h => by cases h),
    (fun fs h => by
      cases h; rfl),
    (fun _ _ h => by cases h), fun _ h => by cases h⟩

theorem everyV_onBarrier (x : Run) (req rd r) :
    EveryV (Consumer x.mods) (ResultMods x.mods) (onBarrier x req rd r) := by
  unfold onBarrier
  everyV_leaves
  all_goals exact everyV_ask (consumer_fill _) (everyV_gfail _ _) fun b => everyV_onFill _ b

theorem consumer_barrier (ms) (rb) : Consumer ms (.admit (.barrier rb (phase1 ms))) :=
  ⟨(fun _ fs h => by
      cases h; rfl),
    (fun _ h => by cases h), (fun _ _ h => by cases h), fun _ h => by cases h⟩

/-- After the capture answered Σ (modules `ms`): every effect reads `ms`' projection, every result
carries `ms`. -/
theorem everyV_onCapture_ok (h lim base fp) (σ : Sigma) (ms) (hm : sigmaModules σ = .ok ms) :
    EveryV (Consumer ms) (ResultMods ms) (onCapture h lim base fp (.ok σ)) := by
  unfold onCapture
  simp only [hm]
  split
  · exact
      everyV_ask (consumer_barrier _ _) (everyV_gfail _ _) fun b =>
        everyV_onBarrier ⟨h, lim, _, base, ms, _⟩ _ _ b
  · exact everyV_gfail _ _

theorem consumer_compile (ms) (v) : Consumer ms (.admit (.compile v (phase2 ms))) :=
  ⟨(fun _ _ h => by cases h), (fun _ h => by cases h),
    (fun _ fs h => by
      cases h; rfl),
    fun _ h => by cases h⟩

theorem every_stop_c (ms) (ls : List String) (code : UInt32) :
    Every (Consumer ms) (Index.Command.stop ls code) := by
  unfold Index.Command.stop
  split
  · exact trivial
  · exact ⟨consumer_err _ _, fun _ => trivial⟩

theorem every_finish_c (ms) (digest pid rs) : Every (Consumer ms) (finish digest pid rs) := by
  unfold finish
  dsimp only
  exact ⟨consumer_out _ _, fun _ => ⟨consumer_err _ _, fun _ => trivial⟩⟩

theorem every_gstop_c (ms) (g : GStop) : Every (Consumer ms) (gstop g) := by
  cases g with
  | refused ls => exact ⟨consumer_out _ _, fun _ => trivial⟩
  | fail l => exact every_stop_c _ _ _

/-- `entries` over a context whose modules are `ms`: the proof build reads `ms`' phase-2
projection, every other effect is light or an output. -/
theorem every_entries_consumer (h lim p) (c : Ctx) :
    Every (Consumer c.mods) (entries h lim p c) := by
  unfold entries
  split
  · exact every_stop_c _ _ _
  · split
    · exact every_finish_c _ _ _ _
    · exact
        every_ask (consumer_compile _ _) (every_stop_c _ _ _) fun b => by
          cases b with
          | ok cp =>
            exact
              every_bind (every_mono (fun _ h => consumer_light _ h) (every_loop _ _ _ _ _ _))
                fun _ => every_finish_c _ _ _ _
          | error k => exact every_stop_c _ _ _

/-- B2's reading of an effect: a barrier + a fill read `ms`' phase-1 projection, a proof build its
phase-2 projection. -/
def Proj (ms : List (String × String × ByteArray)) (e : FvdepCore.Eff) : Prop :=
  (∀ rb fs, e = .admit (.barrier rb fs) → fs = phase1 ms) ∧
    (∀ fs, e = .admit (.fill fs) → fs = phase1 ms) ∧
    ∀ v fs, e = .admit (.compile v fs) → fs = phase2 ms

/-- No capture. -/
def NoCap (e : FvdepCore.Eff) : Prop := ∀ d, e ≠ .admit (.capture d)

theorem proj_consumer {ms} {e : FvdepCore.Eff} (h : Consumer ms e) : Proj ms e :=
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem noCap_consumer {ms} {e : FvdepCore.Eff} (h : Consumer ms e) : NoCap e := h.2.2.2

theorem proj_light (ms) {e : FvdepCore.Eff} (h : Light e) : Proj ms e :=
  proj_consumer (consumer_light ms h)

/-- A plan's runs read Σ's projections: once a run's capture answered Σ (modules `ms`), every effect
of the run reads `ms`' projection. -/
def Frozen {α : Type} (p : Plan α) : Prop :=
  ∀ evs r,
    FvdepCore.Plan.Runs p evs r →
      ∀ d σ ms,
        (FvdepCore.Eff.admit (.capture d), FvdepCore.Response.admit (.capture (.ok σ))) ∈ evs →
          sigmaModules σ = .ok ms → ∀ x ∈ evs, Proj ms x.1

theorem frozen_noCap {α : Type} {p : Plan α} (h : Every NoCap p) : Frozen p := by
  intro evs r hr d σ ms hc _ x _
  exact absurd rfl (every_runs hr h _ hc d)

theorem frozen_step {α : Type} {e : FvdepCore.Eff} {k : FvdepCore.Response → Plan α} (he : Light e)
    (hk : ∀ r, Frozen (k r)) : Frozen (.step e k) := by
  intro evs r hr d σ ms hc hm x hx
  rcases (FvdepCore.Plan.runs_step_iff e k evs r).mp hr with ⟨rfl, _⟩ | ⟨resp, rest, rfl, _, hrest⟩
  · cases hx
  · rcases List.mem_cons.mp hc with hc | hc
    · exact absurd (congrArg Prod.fst hc).symm (he.2.2.2.2 d)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact proj_light ms he
      · exact hk resp rest r hrest d σ ms hc hm x hx

theorem frozen_capture {α : Type} {d0 : String} {k : FvdepCore.Response → Plan α}
    (hn : ∀ r, Every NoCap (k r))
    (hok : ∀ σ ms, sigmaModules σ = .ok ms → Every (Proj ms) (k (.admit (.capture (.ok σ))))) :
    Frozen (.step (.admit (.capture d0)) k) := by
  intro evs r hr d σ ms hc hm x hx
  rcases (FvdepCore.Plan.runs_step_iff _ k evs r).mp hr with ⟨rfl, _⟩ | ⟨resp, rest, rfl, _, hrest⟩
  · cases hx
  · rcases List.mem_cons.mp hc with hc | hc
    · have hresp : resp = .admit (.capture (.ok σ)) := (Prod.mk.inj hc).2.symm
      subst hresp
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨(fun _ _ h => by cases h), (fun _ h => by cases h), fun _ _ h => by cases h⟩
      · exact every_runs hrest (hok σ ms hm) x hx
    · exact absurd rfl (every_runs hrest (hn resp) _ hc d)

theorem light_tools : Light (.admit .tools) :=
  ⟨onlyA_admit _, (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h),
    fun _ h => by cases h⟩

theorem light_dest (d) : Light (.admit (.dest d)) :=
  ⟨onlyA_admit _, (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h),
    fun _ h => by cases h⟩

theorem light_base (d r) : Light (.admit (.base d r)) :=
  ⟨onlyA_admit _, (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h),
    fun _ h => by cases h⟩

theorem every_everyV {α : Type} {P : FvdepCore.Eff → Prop} {p : Plan α} (h : Every P p) :
    EveryV P (fun _ => True) p := by
  induction p with
  | pure a => exact trivial
  | step e k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩

section Chain

variable (f : Except GStop Ctx → Plan UInt32)
  (hf : ∀ ms a, ResultMods ms a → Every (Consumer ms) (f a)) (hfe : ∀ g, Every NoCap (f (.error g)))

include hf in
theorem consumer_onCapture_bind (h lim base fp) (σ : Sigma) (ms) (hm : sigmaModules σ = .ok ms) :
    Every (Consumer ms) ((onCapture h lim base fp (.ok σ)).bind f) :=
  everyV_every
    (everyV_bind (everyV_onCapture_ok h lim base fp σ ms hm) fun a ha => every_everyV (hf ms a ha))

include hf hfe in
theorem noCap_onCapture_bind (h lim base fp) (x : Except Oracle.Cause Sigma) :
    Every NoCap ((onCapture h lim base fp x).bind f) := by
  cases x with
  | error c => exact hfe _
  | ok σ =>
    cases hm : sigmaModules σ with
    | error q =>
      unfold onCapture
      simp only [hm]
      exact hfe _
    | ok ms =>
      exact
        every_mono (fun _ he => noCap_consumer he)
          (consumer_onCapture_bind f hf h lim base fp σ ms hm)

include hf hfe in
theorem frozen_onTools (h lim dir base) (r) : Frozen ((onTools h lim dir base r).bind f) := by
  unfold onTools
  split
  · refine frozen_capture (fun r => ?_) (fun σ ms hm => ?_)
    · cases r with
      | admit a =>
        simp only
        split
        · exact noCap_onCapture_bind f hf hfe _ _ _ _ _
        · exact hfe _
      | _ => exact hfe _
    · exact every_mono (fun _ he => proj_consumer he) (consumer_onCapture_bind f hf _ _ _ _ σ ms hm)
  · exact frozen_noCap (hfe _)

include hf hfe in
theorem frozen_tools (h lim dir base) : Frozen ((tools h lim dir base).bind f) := by
  refine frozen_step light_tools fun r => ?_
  cases r with
  | admit a =>
    simp only
    split
    · exact frozen_onTools f hf hfe _ _ _ _ _
    · exact frozen_noCap (hfe _)
  | _ => exact frozen_noCap (hfe _)

include hf hfe in
theorem frozen_onBase (h lim dir) (r) : Frozen ((onBase h lim dir r).bind f) := by
  unfold onBase
  split
  · exact frozen_tools f hf hfe _ _ _ _
  · split
    · exact frozen_noCap (hfe _)
    · exact frozen_tools f hf hfe _ _ _ _
  · exact frozen_noCap (hfe _)
  · exact frozen_noCap (hfe _)

include hf hfe in
theorem frozen_onDest (h lim dir rev) (r) : Frozen ((onDest h lim dir rev r).bind f) := by
  unfold onDest
  split
  · split
    · exact frozen_noCap (hfe _)
    · split
      · refine frozen_step (light_base _ _) fun r => ?_
        cases r with
        | admit a =>
          simp only
          split
          · exact frozen_onBase f hf hfe _ _ _ _
          · exact frozen_noCap (hfe _)
        | _ => exact frozen_noCap (hfe _)
      · exact frozen_tools f hf hfe _ _ _ _
  · exact frozen_noCap (hfe _)

include hf hfe in
theorem frozen_global (h lim dir rev) : Frozen ((global h lim dir rev).bind f) := by
  refine frozen_step (light_dest _) fun r => ?_
  cases r with
  | admit a =>
    simp only
    split
    · exact frozen_onDest f hf hfe _ _ _ _ _
    · exact frozen_noCap (hfe _)
  | _ => exact frozen_noCap (hfe _)

end Chain

/-- The plan's continuation after the global stage reads Σ's projections (its proof build) + never
captures. -/
theorem frozen_plan (h lim p dir rev) : Frozen (plan h lim p dir rev) := by
  unfold plan
  refine frozen_global _ (fun ms a ha => ?_) (fun g => ?_) h lim dir rev
  · cases a with
    | error g => exact every_gstop_c ms g
    | ok c =>
      have hc : c.mods = ms := ha c rfl
      have := every_entries_consumer h lim p c
      rw [hc] at this
      exact this
  · exact every_mono (fun _ he => noCap_consumer he) (every_gstop_c [] g)

/-! ## The claims -/

/-- B10 (`admitNoWrite`): every effect of every run of `fvdep admit` = an admission effect or an
output write — no project-file read or replace (the admission effects' writes = the interpreter's,
under fvdep's cache: tested residue). -/
theorem admit_no_write (h : ByteArray → String) (lim : Limits) (p : Judge.VProfile) (dir : String)
    (rev : Option String) (evs : List (FvdepCore.Eff × FvdepCore.Response)) (r : Option UInt32) :
    FvdepCore.Plan.Runs (plan h lim p dir rev) evs r →
      ∀ x ∈ evs, (∃ a, x.1 = .admit a) ∨ (∃ s, x.1 = .out s) ∨ ∃ s, x.1 = .err s := by
  intro hr x hx
  rcases every_runs hr (every_plan h lim p dir rev) x hx with ha | ⟨_, hm⟩ | ⟨_, hm⟩
  · exact .inl ha
  · exact .inr (.inl ⟨_, hm⟩)
  · exact .inr (.inr ⟨_, hm⟩)

/-- Interface §1's line rule for `fvdep admit`: every output write of every run = lines, each
ending in LF, with no Unicode `Cc` character inside a line. -/
theorem admit_lines (h : ByteArray → String) (lim : Limits) (p : Judge.VProfile) (dir : String)
    (rev : Option String) (evs : List (FvdepCore.Eff × FvdepCore.Response)) (r : Option UInt32) :
    FvdepCore.Plan.Runs (plan h lim p dir rev) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  have hw : ∃ ms, s = Index.Command.lines ms := by
    rcases every_runs hr (every_plan h lim p dir rev) x hx with ⟨_, ha⟩ | ⟨ms, hm⟩ | ⟨ms, hm⟩
    · rcases hs with hs | hs <;> rw [ha] at hs <;> cases hs
    · rcases hs with hs | hs <;> rw [hm] at hs <;> cases hs
      exact ⟨ms, rfl⟩
    · rcases hs with hs | hs <;> rw [hm] at hs <;> cases hs
      exact ⟨ms, rfl⟩
  obtain ⟨ms, rfl⟩ := hw
  refine ⟨ms.map Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl
    exact isControl_false.mp (escapeControls_clean m c hc)

/-- B2 (`frozenShared`): in every run of `fvdep admit`, once the capture answered Σ (its modules
`ms`), the barrier + the fills read exactly Σ's phase-1 projection and the proof build exactly its
phase-2 projection, byte for byte. -/
theorem admit_frozen_shared (h : ByteArray → String) (lim : Limits) (p : Judge.VProfile)
    (dir : String) (rev : Option String) (evs : List (FvdepCore.Eff × FvdepCore.Response))
    (r : Option UInt32) :
    FvdepCore.Plan.Runs (plan h lim p dir rev) evs r →
      ∀ (d : String) (σ : FvdepCore.Admit.Sigma) (ms : List (String × String × ByteArray)),
        (FvdepCore.Eff.admit (.capture d), FvdepCore.Response.admit (.capture (.ok σ))) ∈ evs →
          sigmaModules σ = .ok ms →
          ∀ x ∈ evs,
            (∀ rb fs, x.1 = .admit (.barrier rb fs) → fs = phase1 ms) ∧
              (∀ fs, x.1 = .admit (.fill fs) → fs = phase1 ms) ∧
              ∀ v fs, x.1 = .admit (.compile v fs) → fs = phase2 ms :=
  fun hr d σ ms hc hm x hx => frozen_plan h lim p dir rev evs r hr d σ ms hc hm x hx

end FvdepAudit.Admit.Run.Proof
