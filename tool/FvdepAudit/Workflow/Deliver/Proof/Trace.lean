import FvdepAudit.Workflow.Deliver.Spec

/-! The trace claims that `build-lib` + `build-wasm` share (contracts `docs/contracts/U9-clib.md`
B2, O2, E, `docs/contracts/U21-wasm.md` B3, O2, E): every effect of a run is one that the command
may issue; every text write = escaped lines; an effect under `--out` comes after what the command
must have built + the clock; exit 0 = a stdout write last, after the record's replace, 1 = the `NOT
BUILT` line with nothing under `--out`, 2 = a stderr write last. One lemma per shared stage: it
keeps `Good` where its continuation does. -/

namespace FvdepAudit.Workflow.Deliver.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Ctx Limits Got)
open FvdepCore.Workflow.Deliver (Delivered Bound Forms Tools byId)
open FvdepAudit.Workflow.Deliver.Spec
open FvdepAudit.Workflow.Check.Spec (Evs Asked Ends SnapRun ServedRun RecordRun LakeRun requestedS)
open FvdepAudit.Index.Command.Spec (Out)

/-- What tells the commands apart: the kinds of effect that one may issue, what must stand before
its first effect under `--out`, the name of its record. -/
structure Rules where
  allowed : FvdepCore.Eff → Prop
  built : Evs → Prop
  record : String
  front : ∀ e, FrontAllowed e → allowed e
  out : ∀ s, allowed (.out s)
  write : ∀ e, OutWrite e → allowed e

/-- An event fit for a run: its effect allowed, a text write = escaped lines. -/
def Ev (c : Rules) (x : FvdepCore.Eff × FvdepCore.Response) : Prop :=
  c.allowed x.1 ∧ ∀ s, x.1 = .out s ∨ x.1 = .err s → ∃ ms, s = FvdepCore.Index.Command.lines ms

/-- E's exits over a run's events: 2 = a stderr write last; 1 = the `NOT BUILT` line last + nothing
under `--out`; 0 = the record's replace answered + a stdout write last. -/
def Exits (record : String) (L : Evs) (code : UInt32) : Prop :=
  (code = 2 ∧ ∃ pre l ls, L = pre ++ [(.err (Out (l :: ls)), .done)]) ∨
    (code = 1 ∧
      (∀ x ∈ L, ¬OutWrite x.1) ∧
      ∃ pre,
        ∃ s r : String, ∃ ds, L = pre ++ [(.out (Out (s!"NOT BUILT {s}: {r}" :: ds)), .done)]) ∨
    code = 0 ∧
      (∃ o b, (.workflow (.outPut o record b), .workflow (.written (.ok ()))) ∈ L) ∧
      ∃ pre l ls, L = pre ++ [(.out (Out (l :: ls)), .done)]

/-- The rest `L` of a run after any events `P`: each event fit; those before each effect under
`--out`, `P` included, hold what the command must have built; its exit. -/
def Good (c : Rules) (L : Evs) (code : UInt32) : Prop :=
  (∀ x ∈ L, Ev c x) ∧
    (∀ P pre x post, L = pre ++ x :: post → OutWrite x.1 → c.built (P ++ pre)) ∧
    Exits c.record L code

/-- O2's writes: every event fit, exit 2 or 0 (never 1), 0 after the record's replace. -/
def Pub (c : Rules) (L : Evs) (code : UInt32) : Prop :=
  (∀ x ∈ L, Ev c x) ∧
    ((code = 2 ∧ ∃ pre l ls, L = pre ++ [(.err (Out (l :: ls)), .done)]) ∨
      code = 0 ∧
        (∃ o b, (.workflow (.outPut o c.record b), .workflow (.written (.ok ()))) ∈ L) ∧
        ∃ pre l ls, L = pre ++ [(.out (Out (l :: ls)), .done)])

variable {c : Rules}

/-! ## Events -/

theorem ev_err (ms : List String) (r : FvdepCore.Response) : Ev c (.err (Out ms), r) := by
  refine ⟨c.front _ (by simp [FrontAllowed]), fun s hs => ?_⟩
  rcases hs with hs | hs
  · cases hs
  · cases hs
    exact ⟨ms, rfl⟩

theorem ev_out (ms : List String) (r : FvdepCore.Response) : Ev c (.out (Out ms), r) := by
  refine ⟨c.out _, fun s hs => ?_⟩
  rcases hs with hs | hs
  · cases hs
    exact ⟨ms, rfl⟩
  · cases hs

theorem ev_wf (w : Workflow.Eff) (r : FvdepCore.Response) (ha : c.allowed (.workflow w)) :
    Ev c (.workflow w, r) := by
  refine ⟨ha, fun s hs => ?_⟩
  rcases hs with hs | hs <;> cases hs

theorem ev_front {e : FvdepCore.Eff} (r : FvdepCore.Response) (ha : FrontAllowed e)
    (he : ∀ s, e ≠ .err s) : Ev c (e, r) := by
  refine ⟨c.front _ ha, fun s hs => ?_⟩
  rcases hs with hs | hs
  · simp only at hs
    subst hs
    simp [FrontAllowed] at ha
  · exact absurd hs (he s)

theorem notWrite_front {e : FvdepCore.Eff} (ha : FrontAllowed e) : ¬OutWrite e := by
  rintro (⟨o, rfl⟩ | ⟨o, l, rfl⟩ | ⟨o, r, rfl⟩ | ⟨o, n, b, rfl⟩) <;> simp [FrontAllowed] at ha

theorem notWrite_out (s : String) : ¬OutWrite (.out s) := by simp [OutWrite]

theorem notWrite_err (s : String) : ¬OutWrite (.err s) := by simp [OutWrite]

/-! ## The combinators -/

theorem good_halted {st : Stop} {ds : List String} {L : Evs} {code : UInt32}
    (h : Halted st ds L code) : Good c L code := by
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, ?_, Or.inl ⟨rfl, [], _, _, rfl⟩⟩
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ev_err _ _
  · intro P pre x post he hw
    have hx : x ∈ [((FvdepCore.Eff.err (Out (st.line :: ds))), FvdepCore.Response.done)] := by
      rw [he]
      simp
    rw [List.mem_singleton] at hx
    subst hx
    exact absurd hw (notWrite_err _)

theorem good_refused {s r : String} {ds : List String} {L : Evs} {code : UInt32}
    (h : Refused s r ds L code) : Good c L code := by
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
  refine ⟨?_, ?_, Or.inr (Or.inl ⟨rfl, hn, [], s, r, _, rfl⟩)⟩
  · intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ev_out _ _
  · intro P pre x post he hw
    exact
      absurd hw
        (hn x
          (by
            rw [he]; simp))

theorem good_cons {x : FvdepCore.Eff × FvdepCore.Response} {L : Evs} {code : UInt32} (hb : Ev c x)
    (hn : ¬OutWrite x.1) (h : Good c L code) : Good c (x :: L) code := by
  obtain ⟨hev, hs, hx⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact hb
    · exact hev y hy
  · intro P pre y post he hw
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact absurd hw hn
    | cons z pre' =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, hL⟩ := he
      have hp := hs (P ++ [x]) pre' y post hL hw
      rwa [List.append_assoc] at hp
  · rcases hx with ⟨hc, pre, l, ls, rfl⟩ | ⟨hc, hw, pre, s, r, ds, rfl⟩ |
      ⟨hc, ⟨o, b, hm⟩, pre, l, ls, rfl⟩
    · exact Or.inl ⟨hc, x :: pre, l, ls, rfl⟩
    · refine Or.inr (Or.inl ⟨hc, fun y hy => ?_, x :: pre, s, r, ds, rfl⟩)
      rw [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hn
      · exact hw y hy
    · exact Or.inr (Or.inr ⟨hc, ⟨o, b, List.mem_cons_of_mem _ hm⟩, x :: pre, l, ls, rfl⟩)

theorem good_front {e : FvdepCore.Eff} {r : FvdepCore.Response} {L : Evs} {code : UInt32}
    (ha : FrontAllowed e) (he : ∀ s, e ≠ .err s) (h : Good c L code) : Good c ((e, r) :: L) code :=
  good_cons (ev_front r ha he) (notWrite_front ha) h

theorem good_warn {ms : List String} {r : FvdepCore.Response} {L : Evs} {code : UInt32}
    (h : Good c L code) : Good c ((.err (Out ms), r) :: L) code :=
  good_cons (ev_err ms r) (notWrite_err _) h

theorem good_asked {β : Type} {e : Workflow.Eff} {inj : β → Workflow.Response} {L : Evs}
    {P : β → Evs → Prop} {code : UInt32} (ha : FrontAllowed (.workflow e))
    (hP : ∀ x rest, P x rest → Good c rest code) (h : Asked e inj L P) : Good c L code := by
  obtain ⟨x, rest, rfl, hr⟩ := h
  exact good_front ha (fun _ h => by cases h) (hP x rest hr)

/-- The step that builds + the clock, then O2's writes. -/
theorem good_built {x y : FvdepCore.Eff × FvdepCore.Response} {L : Evs} {code : UInt32}
    (hx : Ev c x) (hy : Ev c y) (nx : ¬OutWrite x.1) (ny : ¬OutWrite y.1)
    (hb : ∀ P Q, c.built (P ++ x :: y :: Q)) (h : Pub c L code) : Good c (x :: y :: L) code := by
  obtain ⟨hev, he⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rw [List.mem_cons, List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact hx
    · exact hy
    · exact hev z hz
  · intro P pre z post he hw
    match pre, he with
    | [], he =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, -⟩ := he
      exact absurd hw nx
    | [_], he =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      obtain ⟨-, rfl, -⟩ := he
      exact absurd hw ny
    | a :: b :: pre', he =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl, -⟩ := he
      exact hb P pre'
  · rcases he with ⟨hc, pre, l, ls, rfl⟩ | ⟨hc, ⟨o, b, hm⟩, pre, l, ls, rfl⟩
    · exact Or.inl ⟨hc, x :: y :: pre, l, ls, rfl⟩
    · exact
        Or.inr
          (Or.inr
            ⟨hc, ⟨o, b, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)⟩, x :: y :: pre, l, ls,
              rfl⟩)

/-! ## O2 + O5 -/

theorem pub_halted {st : Stop} {ds : List String} {L : Evs} {code : UInt32}
    (h : Halted st ds L code) : Pub c L code := by
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, Or.inl ⟨rfl, [], _, _, rfl⟩⟩
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  exact ev_err _ _

theorem pub_cons {x : FvdepCore.Eff × FvdepCore.Response} {L : Evs} {code : UInt32} (hb : Ev c x)
    (h : Pub c L code) : Pub c (x :: L) code := by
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
    {P : β → Evs → Prop} {code : UInt32} (ha : OutWrite (.workflow e))
    (hP : ∀ x rest, P x rest → Pub c rest code) (h : Asked e inj L P) : Pub c L code := by
  obtain ⟨x, rest, rfl, hr⟩ := h
  exact pub_cons (ev_wf _ _ (c.write _ ha)) (hP x rest hr)

theorem put_pub (out name : String) (b : ByteArray) (K : Evs → UInt32 → Prop)
    (hK : ∀ L code, K L code → Pub c L code) (L : Evs) (code : UInt32)
    (h : PutRun out name b K L code) : Pub c L code := by
  unfold PutRun at h
  refine pub_asked (by simp [OutWrite]) (fun w rest hr => ?_) h
  cases w with
  | error why => exact pub_halted hr
  | ok u => exact hK rest code hr

theorem puts_pub (out : String) (K : Evs → UInt32 → Prop) (hK : ∀ L code, K L code → Pub c L code) :
    ∀ (fs : List (String × ByteArray)) (L : Evs) (code : UInt32),
      PutsRun out fs K L code → Pub c L code
  | [], L, code, h => hK L code h
  | f :: fs, L, code, h => put_pub out f.1 f.2 _ (puts_pub out K hK fs) L code h

theorem putRecord_pub (out : String) (b : ByteArray) (l : String) (ls : List String) (L : Evs)
    (code : UInt32)
    (h :
      PutRun out c.record b (fun evs code => evs = [(.out (Out (l :: ls)), .done)] ∧ code = 0) L
        code) :
    Pub c L code := by
  unfold PutRun at h
  obtain ⟨w, rest, rfl, hr⟩ := h
  have hw : Ev c (.workflow (.outPut out c.record b), .workflow (.written w)) :=
    ev_wf _ _ (c.write _ (by simp [OutWrite]))
  cases w with
  | error why => exact pub_cons hw (pub_halted hr)
  | ok u =>
    cases u
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨?_, Or.inr ⟨rfl, ⟨out, b, List.mem_cons_self⟩, [_], l, ls, rfl⟩⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hw
    · exact ev_out _ _

theorem publish_pub (word out lock : String) (files : List (String × ByteArray)) (b : ByteArray)
    (l : String) (ls : List String) (L : Evs) (code : UInt32)
    (h :
      PublishRun word out lock c.record files b
        (fun evs code => evs = [(.out (Out (l :: ls)), .done)] ∧ code = 0) L code) :
    Pub c L code := by
  unfold PublishRun at h
  refine pub_asked (by simp [OutWrite]) (fun w rest hr => ?_) h
  cases w with
  | error why => exact pub_halted hr
  | ok u =>
    refine pub_asked (by simp [OutWrite]) (fun g rest2 hr2 => ?_) hr
    cases g with
    | busy => exact pub_halted hr2
    | nonregular k => exact pub_halted hr2
    | fault r => exact pub_halted hr2
    | held =>
      refine pub_asked (by simp [OutWrite]) (fun rm rest3 hr3 => ?_) hr2
      cases rm with
      | error why => exact pub_halted hr3
      | ok u2 =>
        exact
          puts_pub out _ (fun L code h => putRecord_pub out b l ls L code h) files rest3 code hr3

/-! ## R, C5, the barrier, P1 + P2 -/

variable {α : Type}

theorem phase1_good (h : ByteArray → String) (F : Forms α) (j : Delivered) (implC : String)
    (abi : Name) {K : Bound α → Evs → UInt32 → Prop} (hK : ∀ x L code, K x L code → Good c L code)
    (r : Except FvdepCore.Oracle.Cause Phase1Out) (L : Evs) (code : UInt32)
    (hp : Phase1Run h F j implC abi K r L code) : Good c L code := by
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
            · exact hK _ L code hp
      · exact good_refused hp
    · exact good_refused hp
    · exact good_halted hp
    · exact good_halted hp

theorem resolved_good (h : ByteArray → String) (F : Forms α) (i : Nat) (j : Delivered) (spec : Name)
    (abi : Option (Name × Name)) {K : Bound α → Evs → UInt32 → Prop}
    (hK : ∀ x L code, K x L code → Good c L code) (L : Evs) (code : UInt32)
    (hr : ResolvedRun h F i j spec abi K L code) : Good c L code := by
  unfold ResolvedRun at hr
  dsimp only at hr
  split at hr
  · split at hr
    · exact good_halted hr
    · split at hr
      · exact good_halted hr
      · exact
          good_asked (by simp [FrontAllowed])
            (fun r rest h2 => phase1_good h F j _ _ hK r rest code h2) hr
  · exact good_halted hr
  · exact good_halted hr

theorem resolve_good (h : ByteArray → String) (lim : Limits) (F : Forms α) (i : Nat) (j : Delivered)
    {K : Bound α → Evs → UInt32 → Prop} (hK : ∀ x L code, K x L code → Good c L code) (L : Evs)
    (code : UInt32) (hr : ResolveRun h lim F i j K L code) : Good c L code := by
  unfold ResolveRun at hr
  dsimp only at hr
  refine good_asked (by simp [FrontAllowed]) (fun vw rest h1 => ?_) hr
  cases vw with
  | error k => exact good_halted h1
  | ok lv =>
    refine good_asked (by simp [FrontAllowed]) (fun ex rest2 h2 => ?_) h1
    cases ex with
    | error k => exact good_halted h2
    | ok b =>
      simp only at h2
      split at h2
      · exact good_halted h2
      · split at h2
        · exact resolved_good h F i j _ _ hK rest2 code h2
        · exact good_halted h2
        · exact good_halted h2

theorem barrier_good (h : ByteArray → String) (lim : Limits) (F : Forms α) (fp : String) (i : Nat)
    (j : Delivered) {K : Bound α → Evs → UInt32 → Prop}
    (hK : ∀ x L code, K x L code → Good c L code) (L : Evs) (code : UInt32)
    (hb : BarrierRun h lim F fp i j K L code) : Good c L code := by
  unfold BarrierRun at hb
  dsimp only at hb
  refine good_asked (by simp [FrontAllowed]) (fun rw rest h1 => ?_) hb
  cases rw with
  | error why => exact good_halted h1
  | ok rows =>
    refine good_asked (by simp [FrontAllowed]) (fun bv rest2 h2 => ?_) h1
    cases bv with
    | error kd => exact good_halted h2
    | ok b =>
      simp only at h2
      split at h2
      · exact resolve_good h lim F i j hK rest2 code h2
      · exact good_refused h2
      · exact good_halted h2

theorem pins_good {K : Tools → Evs → UInt32 → Prop} (hK : ∀ x L code, K x L code → Good c L code)
    (L : Evs) (code : UInt32) (hp : PinsRun K L code) : Good c L code := by
  unfold PinsRun at hp
  refine good_asked (by simp [FrontAllowed]) (fun t rest h1 => ?_) hp
  cases t with
  | error k => exact good_halted h1
  | ok fp =>
    simp only at h1
    split at h1
    · exact good_halted h1
    · refine good_asked (by simp [FrontAllowed]) (fun nv rest2 h2 => ?_) h1
      cases nv with
      | error k => exact good_halted h2
      | ok ro =>
        simp only at h2
        split at h2
        · exact good_halted h2
        · refine good_asked (by simp [FrontAllowed]) (fun sv rest3 h3 => ?_) h2
          cases sv with
          | view v => exact hK _ rest3 code h3
          | toolchain d => exact good_halted h3
          | fault k => exact good_halted h3

/-! ## D2 -/

/-- U11 T3 + T4: the transport stage's events (the feed's read, one discovery) fit; its stop +
continuation keep `Good`. -/
theorem transport_good {x : Ctx} {i : Nat} {e : FvdepCore.Manifest.Entry} {s : String} {L : Evs}
    {S : Stop → Evs → Prop} {K : Option FvdepCore.Lifecycle.Transport → Evs → Prop} {code : UInt32}
    (hr : FvdepAudit.Workflow.Check.Spec.TransportRun x i e s L S K)
    (hS : ∀ st L, S st L → Good c L code) (hK : ∀ tr L, K tr L → Good c L code) :
    Good c L code := by
  unfold FvdepAudit.Workflow.Check.Spec.TransportRun at hr
  split at hr
  · exact hK _ _ hr
  · split at hr
    · exact hS _ _ hr
    · obtain ⟨fo, rest, rfl, hr⟩ := hr
      refine good_front (by simp [FrontAllowed]) (fun _ h => by cases h) ?_
      split at hr
      · exact hS _ _ hr
      · refine good_asked (by simp [FrontAllowed]) (fun cl rest2 h1 => ?_) hr
        cases cl with
        | error why => exact hS _ _ h1
        | ok srcs =>
          simp only at h1
          split at h1
          · exact hS _ _ h1
          · exact hK _ _ h1

theorem found_good (h : ByteArray → String) (x : Ctx) (files : List (String × ByteArray)) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (S : Stop → Evs → Prop)
    (K : Inputs → List FvdepCore.Oracle.Src → List (String × ByteArray) → Evs → Prop)
    (code : UInt32) (hS : ∀ st L, S st L → Good c L code)
    (hK : ∀ x srcs impl L, K x srcs impl L → Good c L code) (L : Evs)
    (hf : FoundRun h x files i e S K L) : Good c L code := by
  unfold FoundRun at hf
  dsimp only at hf
  split at hf
  · exact hS _ _ hf
  · refine transport_good hf hS fun tr evs0 h0 => ?_
    refine good_asked (by simp [FrontAllowed]) (fun cl rest h1 => ?_) h0
    cases cl with
    | error why => exact hS _ _ h1
    | ok srcs =>
      simp only at h1
      split at h1
      · exact hS _ _ h1
      · split at h1
        · exact hK _ _ _ _ h1
        · exact hS _ _ h1

theorem delivery_good (h : ByteArray → String) (x : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    {K : Delivered → Evs → UInt32 → Prop} (hK : ∀ j L code, j.e = e → K j L code → Good c L code)
    (L : Evs) (code : UInt32) (hd : DeliveryRun h x i e K L code) : Good c L code := by
  unfold DeliveryRun at hd
  dsimp only at hd
  split at hd
  · exact good_refused hd
  · split at hd
    · split at hd
      · refine good_asked (by simp [FrontAllowed]) (fun fs rest h1 => ?_) hd
        cases fs with
        | error d => exact good_halted h1
        | ok
          files =>
          refine
            found_good h x files i e _ _ code (fun st L2 h2 => good_halted h2)
              (fun x srcs impl L2 h2 => ?_) rest h1
          split at h2
          · exact good_refused h2
          · split at h2
            · exact hK _ L2 code rfl h2
            · exact good_halted h2
      · exact good_refused hd
    · exact good_refused hd

/-! ## Q5 + Q6 -/

theorem lake_good (x : Ctx) (L₁ : Evs) (r : Except Stop Ctx) (L₂ : Evs) (code : UInt32)
    (hs : LakeRun (fun c evs r => Ends evs r (.ok c)) x L₁ r)
    (hk : ∀ x, r = .ok x → Good c L₂ code) : Good c (L₁ ++ L₂) code := by
  obtain ⟨o, rest, rfl, hr⟩ := hs
  refine good_front (by simp [FrontAllowed]) (fun _ h => by cases h) ?_
  split at hr
  · obtain ⟨rest2, rfl, rfl, rfl⟩ := hr
    exact good_warn (hk _ rfl)
  · obtain ⟨rfl, rfl⟩ := hr
    exact hk _ rfl

theorem record_good (x : Ctx) (L₁ : Evs) (r : Except Stop Ctx) (L₂ : Evs) (code : UInt32)
    (hs : RecordRun (fun c evs r => Ends evs r (.ok c)) x L₁ r)
    (hk : ∀ x, r = .ok x → Good c L₂ code) (hst : ∀ st, r = .error st → Good c L₂ code) :
    Good c (L₁ ++ L₂) code := by
  unfold RecordRun Asked at hs
  obtain ⟨sid, rest, rfl, hr⟩ := hs
  refine good_front (by simp [FrontAllowed]) (fun _ h => by cases h) ?_
  split at hr
  · obtain ⟨rfl, rfl⟩ := hr
    exact hst _ rfl
  · obtain ⟨o, rest2, rfl, hr⟩ := hr
    refine good_front (by simp [FrontAllowed]) (fun _ h => by cases h) ?_
    split at hr
    · obtain ⟨rfl, rfl⟩ := hr
      exact hst _ rfl
    · exact lake_good _ _ r L₂ code hr hk
    · exact lake_good _ _ r L₂ code hr hk

theorem served_good (g : Got) (s : FvdepCore.Oracle.Snap) (L₁ : Evs) (r : Except Stop Ctx)
    (L₂ : Evs) (code : UInt32) (hs : ServedRun (fun c evs r => Ends evs r (.ok c)) g s L₁ r)
    (hk : ∀ x, r = .ok x → Good c L₂ code) (hst : ∀ st, r = .error st → Good c L₂ code) :
    Good c (L₁ ++ L₂) code := by
  unfold ServedRun at hs
  split at hs
  · obtain ⟨rfl, rfl⟩ := hs
    exact hst _ rfl
  · exact record_good _ L₁ r L₂ code hs hk hst

theorem snap_good (g : Got) (sr : Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap) (L₁ : Evs)
    (r : Except Stop Ctx) (L₂ : Evs) (code : UInt32)
    (hs : SnapRun (fun c evs r => Ends evs r (.ok c)) g sr L₁ r)
    (hk : ∀ x, r = .ok x → Good c L₂ code) (hst : ∀ st, r = .error st → Good c L₂ code) :
    Good c (L₁ ++ L₂) code := by
  unfold SnapRun at hs
  split at hs
  · obtain ⟨rfl, rfl⟩ := hs
    exact hst _ rfl
  · split at hs
    · obtain ⟨rest, rfl, hr⟩ := hs
      exact good_warn (served_good g _ rest r L₂ code hr hk hst)
    · exact served_good g _ L₁ r L₂ code hs hk hst

/-! ## The preflight -/

theorem front_good (word : String) (lim : Limits) (ids : List ModuleId)
    (project out : Option String)
    {K : Ctx → List FvdepCore.Manifest.Entry → String → Evs → UInt32 → Prop}
    (hK :
      ∀ mf found x o L code,
        requestedS mf ids = .ok found → K x (byId found) o L code → Good c L code)
    (L : Evs) (code : UInt32) (hr : FrontRun word lim ids project out K L code) :
    Good c L code := by
  obtain ⟨seen, rest, rfl, hr⟩ := hr
  refine good_front (by simp [FrontAllowed]) (fun _ h => by cases h) ?_
  split at hr
  · exact good_halted hr
  · obtain ⟨mo, rest2, rfl, hr⟩ := hr
    refine good_front (by simp [FrontAllowed]) (fun _ h => by cases h) ?_
    split at hr
    · exact good_halted hr
    · obtain ⟨pr, rest3, rfl, hr⟩ := hr
      refine good_front (by simp [FrontAllowed]) (fun _ h => by cases h) ?_
      split at hr
      · exact good_halted hr
      · rename_i mf _
        split at hr
        · exact good_halted hr
        · rename_i found hreq
          dsimp only at hr
          split at hr
          · exact good_refused hr
          · obtain ⟨lo, rest4, rfl, hr⟩ := hr
            refine good_front (by simp [FrontAllowed]) (fun _ h => by cases h) ?_
            split at hr
            · exact good_halted hr
            · refine good_asked (by simp [FrontAllowed]) (fun d rest5 h5 => ?_) hr
              cases d with
              | error why => exact good_halted h5
              | ok dd =>
                simp only at h5
                split at h5
                · exact good_halted h5
                · refine good_asked (by simp [FrontAllowed]) (fun ob rest6 h6 => ?_) h5
                  cases ob with
                  | error f => cases f <;> exact good_halted h6
                  | ok o =>
                    simp only at h6
                    split at h6
                    · exact good_halted h6
                    · obtain ⟨sr, rest7, evs₁, evs₂, r, rfl, rfl, h7, h8⟩ := h6
                      refine good_front (by simp [FrontAllowed]) (fun _ h => by cases h) ?_
                      refine snap_good _ sr evs₁ r evs₂ code h7 (fun x hx => ?_) (fun st hst => ?_)
                      · subst hx
                        exact hK mf found x _ evs₂ code hreq h8
                      · subst hst
                        exact good_halted h8

end FvdepAudit.Workflow.Deliver.Proof
