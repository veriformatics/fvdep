import FvdepAudit.Workflow.BuildLib.Proof.Run

/-! The trace claims over `fvdep build-lib`'s plan (contract `docs/contracts/U9-clib.md` B2, O2,
E): every effect of every run is one `BuildLibAllowed` names; every text write = escaped lines; an
effect under `--out` comes after the C step answered built + the clock answered in UTC; exit 0 =
O5's lines after the record's replace, 1 = the `NOT BUILT` line with nothing under `--out`, 2 = a
stderr write last. Each from the run written apart (`buildLib_exact`, `buildLib_prefix`). -/

namespace FvdepAudit.Workflow.BuildLib.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Ctx Limits Got)
open FvdepCore.Workflow.BuildLib (Args Job)
open FvdepCore.CLib
open FvdepAudit.Workflow.BuildLib.Spec
open FvdepAudit.Workflow.Check.Spec (Evs Asked Ends SnapRun ServedRun RecordRun LakeRun)
open FvdepAudit.Index.Command.Spec (Out)

/-- An event fit for a `build-lib` run: its effect allowed (B2), a text write = escaped lines. -/
def BEv (x : FvdepCore.Eff × FvdepCore.Response) : Prop :=
  BuildLibAllowed x.1 ∧
    ∀ s, x.1 = .out s ∨ x.1 = .err s → ∃ ms, s = FvdepCore.Index.Command.lines ms

/-- O2's order over a run's events: the events before each effect under `--out` hold the C step
answered built + the clock answered in UTC. -/
def Safe (m : ModuleId) (L : Evs) : Prop :=
  ∀ pre x post, L = pre ++ x :: post → OutWrite x.1 → BuiltBefore m pre

/-- E's exits over a run's events: 2 = a stderr write last; 1 = the `NOT BUILT` line last + nothing
under `--out`; 0 = the record's replace answered + a stdout write last. -/
def Exits (L : Evs) (code : UInt32) : Prop :=
  (code = 2 ∧ ∃ pre l ls, L = pre ++ [(.err (Out (l :: ls)), .done)]) ∨
    (code = 1 ∧
      (∀ x ∈ L, ¬OutWrite x.1) ∧
      ∃ pre,
        ∃ s r : String, ∃ ds, L = pre ++ [(.out (Out (s!"NOT BUILT {s}: {r}" :: ds)), .done)]) ∨
    code = 0 ∧
      (∃ o b, (.workflow (.outPut o "fvdep-build.json" b), .workflow (.written (.ok ()))) ∈ L) ∧
      ∃ pre l ls, L = pre ++ [(.out (Out (l :: ls)), .done)]

def Good (m : ModuleId) (L : Evs) (code : UInt32) : Prop :=
  (∀ x ∈ L, BEv x) ∧ Safe m L ∧ Exits L code

/-- O2's writes: every event fit, exit 2 or 0 (never 1), 0 after the record's replace. -/
def PubGood (L : Evs) (code : UInt32) : Prop :=
  (∀ x ∈ L, BEv x) ∧
    ((code = 2 ∧ ∃ pre l ls, L = pre ++ [(.err (Out (l :: ls)), .done)]) ∨
      code = 0 ∧
        (∃ o b, (.workflow (.outPut o "fvdep-build.json" b), .workflow (.written (.ok ()))) ∈ L) ∧
        ∃ pre l ls, L = pre ++ [(.out (Out (l :: ls)), .done)])

/-! ## Events -/

theorem bev_err (ms : List String) (r : FvdepCore.Response) : BEv (.err (Out ms), r) := by
  refine ⟨by simp [BuildLibAllowed], fun s hs => ?_⟩
  rcases hs with hs | hs
  · cases hs
  · cases hs
    exact ⟨ms, rfl⟩

theorem bev_out (ms : List String) (r : FvdepCore.Response) : BEv (.out (Out ms), r) := by
  refine ⟨by simp [BuildLibAllowed], fun s hs => ?_⟩
  rcases hs with hs | hs
  · cases hs
    exact ⟨ms, rfl⟩
  · cases hs

theorem bev_wf (w : Workflow.Eff) (r : FvdepCore.Response) (ha : BuildLibAllowed (.workflow w)) :
    BEv (.workflow w, r) := by
  refine ⟨ha, fun s hs => ?_⟩
  rcases hs with hs | hs <;> cases hs

theorem bev_quiet {e : FvdepCore.Eff} (r : FvdepCore.Response) (ha : BuildLibAllowed e)
    (ho : ∀ s, e ≠ .out s) (he : ∀ s, e ≠ .err s) : BEv (e, r) := by
  refine ⟨ha, fun s hs => ?_⟩
  rcases hs with hs | hs
  · exact absurd hs (ho s)
  · exact absurd hs (he s)

theorem notWrite_err (ms : List String) : ¬OutWrite (.err (Out ms)) := by simp [OutWrite]

theorem notWrite_out (ms : List String) : ¬OutWrite (.out (Out ms)) := by simp [OutWrite]

/-! ## The combinators -/

theorem safe_none {m : ModuleId} {L : Evs} (h : ∀ x ∈ L, ¬OutWrite x.1) : Safe m L := by
  intro pre x post he hw
  exact absurd hw (h x (by simp [he]))

theorem good_halted {m : ModuleId} {st : Stop} {ds : List String} {L : Evs} {code : UInt32}
    (h : Halted st ds L code) : Good m L code := by
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, safe_none ?_, Or.inl ⟨rfl, [], _, _, rfl⟩⟩
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact bev_err _ _
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact notWrite_err _

theorem good_refused {m : ModuleId} {s r : String} {ds : List String} {L : Evs} {code : UInt32}
    (h : Refused s r ds L code) : Good m L code := by
  obtain ⟨rfl, rfl⟩ := h
  have hn :
    ∀
      x ∈
        [((FvdepCore.Eff.out (Out (s!"NOT BUILT {s}: {r}" :: ds.map ("  detail: " ++ ·)))),
            FvdepCore.Response.done)],
      ¬OutWrite x.1 := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact notWrite_out _
  refine ⟨?_, safe_none hn, Or.inr (Or.inl ⟨rfl, hn, [], s, r, _, rfl⟩)⟩
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  exact bev_out _ _

theorem good_cons {m : ModuleId} {x : FvdepCore.Eff × FvdepCore.Response} {L : Evs} {code : UInt32}
    (hb : BEv x) (hn : ¬OutWrite x.1) (h : Good m L code) : Good m (x :: L) code := by
  obtain ⟨hev, hs, hx⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hb
    · exact hev y hy
  · intro pre y post he hw
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact absurd hw hn
    | cons z pre' =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, hL⟩ := he
      obtain ⟨⟨v, fs, cs, b, hm, hv⟩, t, ht, hu⟩ := hs pre' y post hL hw
      exact ⟨⟨v, fs, cs, b, List.mem_cons_of_mem _ hm, hv⟩, t, List.mem_cons_of_mem _ ht, hu⟩
  · rcases hx with ⟨hc, pre, l, ls, rfl⟩ | ⟨hc, hw, pre, s, r, ds, rfl⟩ |
      ⟨hc, ⟨o, b, hm⟩, pre, l, ls, rfl⟩
    · exact Or.inl ⟨hc, x :: pre, l, ls, rfl⟩
    · refine Or.inr (Or.inl ⟨hc, fun y hy => ?_, x :: pre, s, r, ds, rfl⟩)
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hn
      · exact hw y hy
    · exact Or.inr (Or.inr ⟨hc, ⟨o, b, List.mem_cons_of_mem _ hm⟩, x :: pre, l, ls, rfl⟩)

theorem good_asked {m : ModuleId} {β : Type} {e : Workflow.Eff} {inj : β → Workflow.Response}
    {L : Evs} {P : β → Evs → Prop} {code : UInt32} (ha : BuildLibAllowed (.workflow e))
    (hn : ¬OutWrite (.workflow e)) (hP : ∀ x rest, P x rest → Good m rest code)
    (h : Asked e inj L P) : Good m L code := by
  obtain ⟨x, rest, rfl, hr⟩ := h
  exact good_cons (bev_wf _ _ ha) hn (hP x rest hr)

theorem good_step {m : ModuleId} {e : FvdepCore.Eff} {r : FvdepCore.Response} {L : Evs}
    {code : UInt32} (ha : BuildLibAllowed e) (ho : ∀ s, e ≠ .out s) (he : ∀ s, e ≠ .err s)
    (hn : ¬OutWrite e) (h : Good m L code) : Good m ((e, r) :: L) code :=
  good_cons (bev_quiet r ha ho he) hn h

theorem pub_halted {st : Stop} {ds : List String} {L : Evs} {code : UInt32}
    (h : Halted st ds L code) : PubGood L code := by
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, Or.inl ⟨rfl, [], _, _, rfl⟩⟩
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  exact bev_err _ _

theorem pub_cons {x : FvdepCore.Eff × FvdepCore.Response} {L : Evs} {code : UInt32} (hb : BEv x)
    (h : PubGood L code) : PubGood (x :: L) code := by
  obtain ⟨hev, hx⟩ := h
  refine ⟨?_, ?_⟩
  · intro y hy
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hb
    · exact hev y hy
  · rcases hx with ⟨hc, pre, l, ls, rfl⟩ | ⟨hc, ⟨o, b, hm⟩, pre, l, ls, rfl⟩
    · exact Or.inl ⟨hc, x :: pre, l, ls, rfl⟩
    · exact Or.inr ⟨hc, ⟨o, b, List.mem_cons_of_mem _ hm⟩, x :: pre, l, ls, rfl⟩

theorem pub_asked {β : Type} {e : Workflow.Eff} {inj : β → Workflow.Response} {L : Evs}
    {P : β → Evs → Prop} {code : UInt32} (ha : BuildLibAllowed (.workflow e))
    (hP : ∀ x rest, P x rest → PubGood rest code) (h : Asked e inj L P) : PubGood L code := by
  obtain ⟨x, rest, rfl, hr⟩ := h
  exact pub_cons (bev_wf _ _ ha) (hP x rest hr)

/-! ## O2 + O5 -/

theorem put_pub (out name : String) (b : ByteArray) (K : Evs → UInt32 → Prop)
    (hK : ∀ L code, K L code → PubGood L code) (L : Evs) (code : UInt32)
    (h : PutRun out name b K L code) : PubGood L code := by
  unfold PutRun at h
  refine pub_asked (by simp [BuildLibAllowed]) (fun w rest hr => ?_) h
  cases w with
  | error why => exact pub_halted hr
  | ok u => exact hK rest code hr

theorem putRecord_pub (out : String) (b : ByteArray) (l : String) (ls : List String) (L : Evs)
    (code : UInt32)
    (h :
      PutRun out recordS b (fun evs code => evs = [(.out (Out (l :: ls)), .done)] ∧ code = 0) L
        code) :
    PubGood L code := by
  unfold PutRun at h
  obtain ⟨w, rest, rfl, hr⟩ := h
  cases w with
  | error why => exact pub_cons (bev_wf _ _ (by simp [BuildLibAllowed])) (pub_halted hr)
  | ok u =>
    cases u
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨?_, Or.inr ⟨rfl, ⟨out, b, List.mem_cons_self⟩, [_], l, ls, rfl⟩⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact bev_wf _ _ (by simp [BuildLibAllowed])
    · exact bev_out _ _

theorem publish_pub (j : Job) (shape root : String) (header lib helper record : ByteArray) (L : Evs)
    (code : UInt32) (h : PublishRun j shape root header lib helper record L code) :
    PubGood L code := by
  unfold PublishRun at h
  dsimp only at h
  refine pub_asked (by simp [BuildLibAllowed]) (fun w rest hr => ?_) h
  cases w with
  | error why => exact pub_halted hr
  | ok u =>
    refine pub_asked (by simp [BuildLibAllowed]) (fun g rest2 hr2 => ?_) hr
    cases g with
    | busy => exact pub_halted hr2
    | nonregular k => exact pub_halted hr2
    | fault r => exact pub_halted hr2
    | held =>
      refine pub_asked (by simp [BuildLibAllowed]) (fun rm rest3 hr3 => ?_) hr2
      cases rm with
      | error why => exact pub_halted hr3
      | ok u2 =>
        refine put_pub _ _ _ _ (fun L1 c1 h1 => ?_) _ _ hr3
        refine put_pub _ _ _ _ (fun L2 c2 h2 => ?_) _ _ h1
        refine put_pub _ _ _ _ (fun L3 c3 h3 => ?_) _ _ h2
        exact putRecord_pub _ _ _ _ _ _ h3

/-! ## C + the clock: the boundary O2 waits on -/

theorem stamp_good (h : ByteArray → String) (j : Job) (abi : Name) (root : String)
    (lib helper : ByteArray) (cb : FvdepCore.Eff × FvdepCore.Response) (hcb : BEv cb)
    (hcbn : ¬OutWrite cb.1)
    (hbuilt :
      ∃ v fs cs b,
        cb = (.workflow (.cbuild 0 v fs cs), .workflow (.cbuild (.ok b))) ∧
          Recipe.verdict [helperS, libS j.e.decl.module] (b.framed.map (·.1)) b.result = none)
    (L : Evs) (code : UInt32) (hs : StampRun h j abi root lib helper L code) :
    Good j.e.decl.module (cb :: L) code := by
  unfold StampRun at hs
  obtain ⟨t, rest, rfl, hr⟩ := hs
  have hclk : BEv (.workflow .clock, .workflow (.clock t)) := bev_wf _ _ (by simp [BuildLibAllowed])
  rcases hr with ⟨hU, hr⟩ | ⟨-, hr⟩
  · obtain ⟨hev, hx⟩ := publish_pub _ _ _ _ _ _ _ rest code hr
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      rw [List.mem_cons, List.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · exact hcb
      · exact hclk
      · exact hev y hy
    · intro pre y post he hw
      match pre, he with
      | [], he =>
        simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, -⟩ := he
        exact absurd hw hcbn
      | [_], he =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
        obtain ⟨-, rfl, -⟩ := he
        exact absurd hw (by simp [OutWrite])
      | z :: z' :: pre'', he =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl, -⟩ := he
        obtain ⟨v, fs, cs, b, rfl, hv⟩ := hbuilt
        exact ⟨⟨v, fs, cs, b, List.mem_cons_self, hv⟩, t, by simp, hU⟩
    · rcases hx with ⟨hc, pre, l, ls, rfl⟩ | ⟨hc, ⟨o, b, hm⟩, pre, l, ls, rfl⟩
      · exact Or.inl ⟨hc, cb :: (.workflow .clock, .workflow (.clock t)) :: pre, l, ls, rfl⟩
      · exact
          Or.inr
            (Or.inr
              ⟨hc, ⟨o, b, by simp [hm]⟩, cb :: (.workflow .clock, .workflow (.clock t)) :: pre, l,
                ls, rfl⟩)
  · exact good_cons hcb hcbn (good_cons hclk (by simp [OutWrite]) (good_halted hr))

theorem cStep_good (h : ByteArray → String) (j : Job) (abi : Name) (root view : String)
    (files : List (String × ByteArray)) (cmds : List (List String)) (L : Evs) (code : UInt32)
    (hc : CStepRun h j abi root view files cmds L code) : Good j.e.decl.module L code := by
  unfold CStepRun at hc
  dsimp only at hc
  obtain ⟨cb, rest, rfl, hr⟩ := hc
  have hb : BEv (.workflow (.cbuild 0 view files cmds), .workflow (.cbuild cb)) :=
    bev_wf _ _ (by simp [BuildLibAllowed])
  have hn : ¬OutWrite (FvdepCore.Eff.workflow (.cbuild 0 view files cmds)) := by simp [OutWrite]
  cases cb with
  | error k => exact good_cons hb hn (good_halted hr)
  | ok b =>
    simp only at hr
    split at hr
    · exact good_cons hb hn (good_halted hr)
    · exact good_cons hb hn (good_halted hr)
    · exact good_cons hb hn (good_halted hr)
    · exact good_cons hb hn (good_halted hr)
    · rename_i hv
      split at hr
      · exact stamp_good h j abi root _ _ _ hb hn ⟨view, files, cmds, b, rfl, hv⟩ rest code hr
      · exact good_cons hb hn (good_halted hr)

/-! ## R, C5, the barrier, P1 + P2 -/

theorem phase1_good (h : ByteArray → String) (j : Job) (implC : String) (abi : Name)
    (root view : String) (r : Except FvdepCore.Oracle.Cause Phase1Out) (L : Evs) (code : UInt32)
    (hp : Phase1Run h j implC abi root view r L code) : Good j.e.decl.module L code := by
  unfold Phase1Run at hp
  dsimp only at hp
  split at hp
  · exact good_halted hp
  · split at hp
    · split at hp
      · split at hp
        · exact good_refused hp
        · split at hp
          · exact good_halted hp
          · exact good_halted hp
          · split at hp
            · exact good_halted hp
            · exact cStep_good h j abi root view _ _ L code hp
      · exact good_refused hp
    · exact good_refused hp
    · exact good_halted hp
    · exact good_halted hp

theorem resolved_good (h : ByteArray → String) (j : Job) (root view : String) (spec : Name)
    (abi : Option (Name × Name)) (L : Evs) (code : UInt32)
    (hr : ResolvedRun h j root view spec abi L code) : Good j.e.decl.module L code := by
  unfold ResolvedRun at hr
  dsimp only at hr
  split at hr
  · split at hr
    · exact good_halted hr
    · split at hr
      · exact good_halted hr
      · exact
          good_asked (by simp [BuildLibAllowed]) (by simp [OutWrite])
            (fun r rest h2 => phase1_good h j _ _ root view r rest code h2) hr
  · exact good_halted hr
  · exact good_halted hr

theorem resolve_good (h : ByteArray → String) (lim : Limits) (j : Job) (root view : String)
    (L : Evs) (code : UInt32) (hr : ResolveRun h lim j root view L code) :
    Good j.e.decl.module L code := by
  unfold ResolveRun at hr
  dsimp only at hr
  refine good_asked (by simp [BuildLibAllowed]) (by simp [OutWrite]) (fun vw rest h1 => ?_) hr
  cases vw with
  | error k => exact good_halted h1
  | ok
    lv =>
    refine good_asked (by simp [BuildLibAllowed]) (by simp [OutWrite]) (fun ex rest2 h2 => ?_) h1
    cases ex with
    | error k => exact good_halted h2
    | ok b =>
      simp only at h2
      split at h2
      · exact good_halted h2
      · split at h2
        · exact resolved_good h j root view _ _ rest2 code h2
        · exact good_halted h2
        · exact good_halted h2

theorem barrier_good (h : ByteArray → String) (lim : Limits) (j : Job) (fp root view : String)
    (L : Evs) (code : UInt32) (hb : BarrierRun h lim j fp root view L code) :
    Good j.e.decl.module L code := by
  unfold BarrierRun at hb
  dsimp only at hb
  refine good_asked (by simp [BuildLibAllowed]) (by simp [OutWrite]) (fun rw rest h1 => ?_) hb
  cases rw with
  | error why => exact good_halted h1
  | ok
    rows =>
    refine good_asked (by simp [BuildLibAllowed]) (by simp [OutWrite]) (fun bv rest2 h2 => ?_) h1
    cases bv with
    | error kd => exact good_halted h2
    | ok b =>
      simp only at h2
      split at h2
      · exact resolve_good h lim j root view rest2 code h2
      · exact good_refused h2
      · exact good_halted h2

theorem pins_good (h : ByteArray → String) (lim : Limits) (j : Job) (L : Evs) (code : UInt32)
    (hp : PinsRun h lim j L code) : Good j.e.decl.module L code := by
  unfold PinsRun at hp
  refine good_asked (by simp [BuildLibAllowed]) (by simp [OutWrite]) (fun t rest h1 => ?_) hp
  cases t with
  | error k => exact good_halted h1
  | ok fp =>
    simp only at h1
    split at h1
    · exact good_halted h1
    · refine good_asked (by simp [BuildLibAllowed]) (by simp [OutWrite]) (fun nv rest2 h2 => ?_) h1
      cases nv with
      | error k => exact good_halted h2
      | ok ro =>
        simp only at h2
        split at h2
        · exact good_halted h2
        · refine
            good_asked (by simp [BuildLibAllowed]) (by simp [OutWrite]) (fun sv rest3 h3 => ?_) h2
          cases sv with
          | view v => exact barrier_good h lim j fp _ v rest3 code h3
          | toolchain d => exact good_halted h3
          | fault k => exact good_halted h3

/-! ## D2 -/

/-- U11 T3 + T4: the transport stage's events (the feed's read, one discovery) fit + write nothing
under `--out`; its stop + continuation keep `Good`. -/
theorem transport_good {c : Ctx} {i : Nat} {e : FvdepCore.Manifest.Entry} {s : String} {L : Evs}
    {S : Stop → Evs → Prop} {K : Option FvdepCore.Lifecycle.Transport → Evs → Prop} {m : ModuleId}
    {code : UInt32} (hr : FvdepAudit.Workflow.Check.Spec.TransportRun c i e s L S K)
    (hS : ∀ st L, S st L → Good m L code) (hK : ∀ tr L, K tr L → Good m L code) :
    Good m L code := by
  unfold FvdepAudit.Workflow.Check.Spec.TransportRun at hr
  split at hr
  · exact hK _ _ hr
  · split at hr
    · exact hS _ _ hr
    · obtain ⟨fo, rest, rfl, hr⟩ := hr
      refine
        good_cons
          (bev_quiet _ (by simp [BuildLibAllowed]) (fun _ h => by cases h) (fun _ h => by cases h))
          (by simp [OutWrite]) ?_
      split at hr
      · exact hS _ _ hr
      · refine
          good_asked (by simp [BuildLibAllowed]) (by simp [OutWrite]) (fun cl rest2 h1 => ?_) hr
        cases cl with
        | error why => exact hS _ _ h1
        | ok srcs =>
          simp only at h1
          split at h1
          · exact hS _ _ h1
          · exact hK _ _ h1

theorem found_good (h : ByteArray → String) (c : Ctx) (files : List (String × ByteArray)) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (S : Stop → Evs → Prop)
    (K : Inputs → List FvdepCore.Oracle.Src → List (String × ByteArray) → Evs → Prop) (m : ModuleId)
    (code : UInt32) (hS : ∀ st L, S st L → Good m L code)
    (hK : ∀ x srcs impl L, K x srcs impl L → Good m L code) (L : Evs)
    (hf : FoundRun h c files i e S K L) : Good m L code := by
  unfold FoundRun at hf
  dsimp only at hf
  split at hf
  · exact hS _ _ hf
  · refine transport_good hf hS fun tr evs0 h0 => ?_
    refine good_asked (by simp [BuildLibAllowed]) (by simp [OutWrite]) (fun cl rest h1 => ?_) h0
    cases cl with
    | error why => exact hS _ _ h1
    | ok srcs =>
      simp only at h1
      split at h1
      · exact hS _ _ h1
      · split at h1
        · exact hK _ _ _ _ h1
        · exact hS _ _ h1

theorem delivery_good (h : ByteArray → String) (lim : Limits) (c : Ctx) (out : String)
    (e : FvdepCore.Manifest.Entry) (L : Evs) (code : UInt32)
    (hd : DeliveryRun h lim c out e L code) : Good e.decl.module L code := by
  unfold DeliveryRun at hd
  dsimp only at hd
  split at hd
  · exact good_refused hd
  · split at hd
    · split at hd
      · refine good_asked (by simp [BuildLibAllowed]) (by simp [OutWrite]) (fun fs rest h1 => ?_) hd
        cases fs with
        | error d => exact good_halted h1
        | ok
          files =>
          refine
            found_good h c files 0 e _ _ _ code (fun st L2 h2 => good_halted h2)
              (fun x srcs impl L2 h2 => ?_) rest h1
          split at h2
          · exact good_refused h2
          · split at h2
            · have hg := pins_good h lim _ L2 code h2
              exact hg
            · exact good_halted h2
      · exact good_refused hd
    · exact good_refused hd

/-! ## Q5 + Q6 -/

theorem lake_good {m : ModuleId} (c : Ctx) (L₁ : Evs) (r : Except Stop Ctx) (L₂ : Evs)
    (code : UInt32) (hs : LakeRun (fun c evs r => Ends evs r (.ok c)) c L₁ r)
    (hk : ∀ c, r = .ok c → Good m L₂ code) : Good m (L₁ ++ L₂) code := by
  obtain ⟨o, rest, rfl, hr⟩ := hs
  refine
    good_step (by simp [BuildLibAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
      (by simp [OutWrite]) ?_
  split at hr
  · obtain ⟨rest2, rfl, rfl, rfl⟩ := hr
    exact good_cons (bev_err _ _) (notWrite_err _) (hk _ rfl)
  · obtain ⟨rfl, rfl⟩ := hr
    exact hk _ rfl

theorem record_good {m : ModuleId} (c : Ctx) (L₁ : Evs) (r : Except Stop Ctx) (L₂ : Evs)
    (code : UInt32) (hs : RecordRun (fun c evs r => Ends evs r (.ok c)) c L₁ r)
    (hk : ∀ c, r = .ok c → Good m L₂ code) (hst : ∀ st, r = .error st → Good m L₂ code) :
    Good m (L₁ ++ L₂) code := by
  unfold RecordRun Asked at hs
  obtain ⟨sid, rest, rfl, hr⟩ := hs
  refine
    good_step (by simp [BuildLibAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
      (by simp [OutWrite]) ?_
  split at hr
  · obtain ⟨rfl, rfl⟩ := hr
    exact hst _ rfl
  · obtain ⟨o, rest2, rfl, hr⟩ := hr
    refine
      good_step (by simp [BuildLibAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
        (by simp [OutWrite]) ?_
    split at hr
    · obtain ⟨rfl, rfl⟩ := hr
      exact hst _ rfl
    · exact lake_good _ _ r L₂ code hr hk
    · exact lake_good _ _ r L₂ code hr hk

theorem served_good {m : ModuleId} (g : Got) (s : FvdepCore.Oracle.Snap) (L₁ : Evs)
    (r : Except Stop Ctx) (L₂ : Evs) (code : UInt32)
    (hs : ServedRun (fun c evs r => Ends evs r (.ok c)) g s L₁ r)
    (hk : ∀ c, r = .ok c → Good m L₂ code) (hst : ∀ st, r = .error st → Good m L₂ code) :
    Good m (L₁ ++ L₂) code := by
  unfold ServedRun at hs
  split at hs
  · obtain ⟨rfl, rfl⟩ := hs
    exact hst _ rfl
  · exact record_good _ L₁ r L₂ code hs hk hst

theorem snap_good {m : ModuleId} (g : Got)
    (sr : Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap) (L₁ : Evs) (r : Except Stop Ctx)
    (L₂ : Evs) (code : UInt32) (hs : SnapRun (fun c evs r => Ends evs r (.ok c)) g sr L₁ r)
    (hk : ∀ c, r = .ok c → Good m L₂ code) (hst : ∀ st, r = .error st → Good m L₂ code) :
    Good m (L₁ ++ L₂) code := by
  unfold SnapRun at hs
  split at hs
  · obtain ⟨rfl, rfl⟩ := hs
    exact hst _ rfl
  · split at hs
    · obtain ⟨rest, rfl, hr⟩ := hs
      exact good_cons (bev_err _ _) (notWrite_err _) (served_good g _ rest r L₂ code hr hk hst)
    · exact served_good g _ L₁ r L₂ code hs hk hst

/-! ## The run -/

theorem requested_module (mf : FvdepCore.Manifest.ManifestFile) (m : ModuleId)
    (e : FvdepCore.Manifest.Entry)
    (h : FvdepAudit.Workflow.Check.Spec.requestedS mf [m] = .ok [e]) : e.decl.module = m := by
  unfold FvdepAudit.Workflow.Check.Spec.requestedS at h
  split at h
  · cases h
  · simp only [List.cons_ne_nil, ↓reduceIte, Except.ok.injEq] at h
    have he : e ∈ mf.modules.filter fun e => [m].contains e.decl.module := by
      rw [h]
      exact List.mem_singleton_self e
    rw [List.mem_filter] at he
    simpa using he.2

theorem buildLibRun_good (h : ByteArray → String) (lim : Limits) (a : Args) (L : Evs)
    (code : UInt32) (hr : BuildLibRun h lim a L code) : Good a.id L code := by
  obtain ⟨seen, rest, rfl, hr⟩ := hr
  refine
    good_step (by simp [BuildLibAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
      (by simp [OutWrite]) ?_
  split at hr
  · exact good_halted hr
  · obtain ⟨mo, rest2, rfl, hr⟩ := hr
    refine
      good_step (by simp [BuildLibAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
        (by simp [OutWrite]) ?_
    split at hr
    · exact good_halted hr
    · obtain ⟨pr, rest3, rfl, hr⟩ := hr
      refine
        good_step (by simp [BuildLibAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
          (by simp [OutWrite]) ?_
      split at hr
      · exact good_halted hr
      · rename_i mf _
        split at hr
        · exact good_halted hr
        · rename_i e hreq
          have hm := requested_module mf a.id e hreq
          split at hr
          · exact good_refused hr
          · obtain ⟨lo, rest4, rfl, hr⟩ := hr
            refine
              good_step (by simp [BuildLibAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
                (by simp [OutWrite]) ?_
            split at hr
            · exact good_halted hr
            · refine
                good_asked (by simp [BuildLibAllowed]) (by simp [OutWrite]) (fun d rest5 h5 => ?_)
                  hr
              cases d with
              | error why => exact good_halted h5
              | ok dd =>
                simp only at h5
                split at h5
                · exact good_halted h5
                · refine
                    good_asked (by simp [BuildLibAllowed]) (by simp [OutWrite])
                      (fun ob rest6 h6 => ?_) h5
                  cases ob with
                  | error f => cases f <;> exact good_halted h6
                  | ok o =>
                    simp only at h6
                    split at h6
                    · exact good_halted h6
                    · obtain ⟨sr, rest7, evs₁, evs₂, r, rfl, rfl, h7, h8⟩ := h6
                      refine
                        good_step (by simp [BuildLibAllowed]) (fun _ h => by cases h)
                          (fun _ h => by cases h) (by simp [OutWrite]) ?_
                      refine snap_good _ sr evs₁ r evs₂ code h7 (fun c hc => ?_) (fun st hst => ?_)
                      · subst hc
                        rw [← hm]
                        exact delivery_good h lim c _ e evs₂ code h8
                      · subst hst
                        exact good_halted h8
        · exact good_halted hr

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
  exact (buildLibRun_good h lim a _ code hl).2.1 pre x (post ++ rest) (by simp [he]) hw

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
