import FvdepAudit.Workflow.Check.Proof.Trace

/-! The check plan's lineage (contract `docs/contracts/U8-workflow.md` C2–C4; reviewer-29 R7) over a
run written apart (`CheckRun`): no preflight event is a barrier or a phases request; after a
preflight that reached the context `c`, entry `i`'s barrier checks exactly `c`'s `i`-th requested
entry's implementation projection of the capture under the request printed from that projection,
and its phases request compiles that projection + builds its proof projection. A run of the plan =
a prefix of such a run (`check_exact`, `check_prefix`). The request's fields against their layout
written apart (`request_layout`). -/

namespace FvdepAudit.Workflow.Check.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Judge
open FvdepCore.Index FvdepCore.Workflow FvdepCore.Workflow.Check FvdepAudit.Workflow.Check.Spec

/-- Neither a barrier nor a phases request. -/
abbrev NoBP (ef : FvdepCore.Eff) : Prop :=
  (∀ i rb fs, ef ≠ .workflow (.barrier i rb fs)) ∧ ∀ i q, ef ≠ .workflow (.phases i q)

/-- Entry `e` (ordinal `i`): its barrier + phases request as the lineage reads them. -/
abbrev LinE (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (ef : FvdepCore.Eff) : Prop :=
  (∀ i' rb fs,
      ef = .workflow (.barrier i' rb fs) →
        i' = i ∧
          projS c.files e.implModules = some fs ∧
          rb =
            FvdepCore.Json.print
              (FvdepCore.Profile.requestOf .consumer c.rows lim.profile
                  (fs.map fun y => (y.1, h y.2)) c.fp).toJson) ∧
    ∀ i' q,
      ef = .workflow (.phases i' q) →
        i' = i ∧
          projS c.files e.implModules = some q.impl ∧
          ∃ p,
            projS c.files e.proofModules = some p ∧
              p <+: q.proof ∧ (e.proofFor = none → q.proof = p)

/-- An event after a preflight that reached `c`, as the claim reads it. -/
abbrev Lin (h : ByteArray → String) (lim : Limits) (c : Ctx) (ef : FvdepCore.Eff) : Prop :=
  (∀ i rb fs,
      ef = .workflow (.barrier i rb fs) →
        ∃ e,
          c.entries[i]? = some e ∧
            projS c.files e.implModules = some fs ∧
            rb =
              FvdepCore.Json.print
                (FvdepCore.Profile.requestOf .consumer c.rows lim.profile
                    (fs.map fun y => (y.1, h y.2)) c.fp).toJson) ∧
    ∀ i q,
      ef = .workflow (.phases i q) →
        ∃ e,
          c.entries[i]? = some e ∧
            projS c.files e.implModules = some q.impl ∧
            ∃ p,
              projS c.files e.proofModules = some p ∧
                p <+: q.proof ∧ (e.proofFor = none → q.proof = p)

/-- A phases request of ordinal `i` carrying `impl` + `proof` followed by extra sources, none
without a transport; never a barrier. -/
abbrev ResLin (i : Nat) (impl proof : List (String × ByteArray))
    (tr : Option FvdepCore.Lifecycle.Transport) (ef : FvdepCore.Eff) : Prop :=
  (∀ i' rb fs, ef ≠ .workflow (.barrier i' rb fs)) ∧
    ∀ i' q,
      ef = .workflow (.phases i' q) →
        i' = i ∧ q.impl = impl ∧ ∃ x, q.proof = proof ++ x ∧ (tr = none → x = [])

theorem nil_elim {Q P : Prop} {x : FvdepCore.Eff × FvdepCore.Response} {L : Evs} (hx : x ∈ L)
    (h : L = [] ∧ P) : Q := by
  rw [h.1] at hx
  cases hx

theorem cons_all {Q : FvdepCore.Eff → Prop} {e : FvdepCore.Eff} {r : FvdepCore.Response}
    {rest : Evs} (hh : Q e) (ht : ∀ x ∈ rest, Q x.1) : ∀ x ∈ (e, r) :: rest, Q x.1 := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hh
  · exact ht x hx

theorem asked_all {β : Type} {Q : FvdepCore.Eff → Prop} {w : Workflow.Eff}
    {inj : β → Workflow.Response} {L : Evs} {P : β → Evs → Prop} (hr : Asked w inj L P)
    (hh : Q (.workflow w)) (ht : ∀ y rest, P y rest → ∀ x ∈ rest, Q x.1) : ∀ x ∈ L, Q x.1 := by
  obtain ⟨y, rest, rfl, hp⟩ := hr
  exact cons_all hh (ht y rest hp)

theorem linE_of {h : ByteArray → String} {lim : Limits} {c : Ctx} {i : Nat}
    {e : FvdepCore.Manifest.Entry} {ef : FvdepCore.Eff} (hn : NoBP ef) : LinE h lim c i e ef :=
  ⟨fun i' rb fs he => absurd he (hn.1 i' rb fs), fun i' q he => absurd he (hn.2 i' q)⟩

theorem lin_of {h : ByteArray → String} {lim : Limits} {c : Ctx} {ef : FvdepCore.Eff}
    (hn : NoBP ef) : Lin h lim c ef :=
  ⟨fun i rb fs he => absurd he (hn.1 i rb fs), fun i q he => absurd he (hn.2 i q)⟩

/-! ## The preflight: no barrier, no phases request -/

theorem capture_noBP {c : Ctx} {L : Evs} {r : Except Stop Ctx} (hr : CaptureRun c L r) :
    ∀ x ∈ L, NoBP x.1 := by
  unfold CaptureRun at hr
  split at hr
  · refine
      asked_all (Q := NoBP) hr ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
        fun fs rest hp => ?_
    split at hp
    · exact fun x hx => nil_elim hx hp
    · refine
        asked_all (Q := NoBP) hp ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
          fun t rest2 hp => ?_
      split at hp
      · exact fun x hx => nil_elim hx hp
      · refine
          asked_all (Q := NoBP) hp ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
            fun rw rest3 hp => ?_
        split at hp
        · exact fun x hx => nil_elim hx hp
        · exact fun x hx => nil_elim hx hp
  · split at hr
    · exact fun x hx => nil_elim hx hr
    · refine
        asked_all (Q := NoBP) hr ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
          fun t rest hp => ?_
      split at hp
      · exact fun x hx => nil_elim hx hp
      · exact fun x hx => nil_elim hx hp

theorem lake_noBP {c : Ctx} {L : Evs} {r : Except Stop Ctx} (hr : LakeRun CaptureRun c L r) :
    ∀ x ∈ L, NoBP x.1 := by
  obtain ⟨o, rest, rfl, hr⟩ := hr
  refine cons_all (Q := NoBP) ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩ ?_
  split at hr
  · obtain ⟨rest2, rfl, hr⟩ := hr
    exact
      cons_all (Q := NoBP) ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
        (capture_noBP hr)
  · exact capture_noBP hr

theorem record_noBP {c : Ctx} {L : Evs} {r : Except Stop Ctx} (hr : RecordRun CaptureRun c L r) :
    ∀ x ∈ L, NoBP x.1 := by
  unfold RecordRun at hr
  refine
    asked_all (Q := NoBP) hr ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
      fun sid rest hp => ?_
  split at hp
  · exact fun x hx => nil_elim hx hp
  · obtain ⟨o, rest2, rfl, hp⟩ := hp
    refine cons_all (Q := NoBP) ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩ ?_
    split at hp
    · exact fun x hx => nil_elim hx hp
    · exact lake_noBP hp
    · exact lake_noBP hp

theorem served_noBP {g : Got} {s : FvdepCore.Oracle.Snap} {L : Evs} {r : Except Stop Ctx}
    (hr : ServedRun CaptureRun g s L r) : ∀ x ∈ L, NoBP x.1 := by
  unfold ServedRun at hr
  split at hr
  · exact fun x hx => nil_elim hx hr
  · exact record_noBP hr

theorem snap_noBP {g : Got} {sr : Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap} {L : Evs}
    {r : Except Stop Ctx} (hr : SnapRun CaptureRun g sr L r) : ∀ x ∈ L, NoBP x.1 := by
  unfold SnapRun at hr
  split at hr
  · exact fun x hx => nil_elim hx hr
  · split at hr
    · obtain ⟨rest, rfl, hr⟩ := hr
      exact
        cons_all (Q := NoBP) ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
          (served_noBP hr)
    · exact served_noBP hr

theorem dest_noBP {lim : Limits} {g : Got} {d : Except String FvdepCore.Admit.Dest} {L : Evs}
    {r : Except Stop Ctx} (hr : DestRun CaptureRun lim g d L r) : ∀ x ∈ L, NoBP x.1 := by
  unfold DestRun at hr
  split at hr
  · exact fun x hx => nil_elim hx hr
  · split at hr
    · exact fun x hx => nil_elim hx hr
    · obtain ⟨sr, rest, rfl, hr⟩ := hr
      exact
        cons_all (Q := NoBP) ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
          (snap_noBP hr)

theorem manifest_noBP {lim : Limits} {a : Args} {dir : String} {o : FvdepCore.Project.FileObs}
    {L : Evs} {r : Except Stop Ctx} (hr : ManifestRun lim a dir o L r) : ∀ x ∈ L, NoBP x.1 := by
  unfold ManifestRun ManifestRunWith at hr
  split at hr
  · exact fun x hx => nil_elim hx hr
  · obtain ⟨pr, rest, rfl, hr⟩ := hr
    refine cons_all (Q := NoBP) ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩ ?_
    split at hr
    · exact fun x hx => nil_elim hx hr
    · split at hr
      · exact fun x hx => nil_elim hx hr
      · obtain ⟨lo, rest2, rfl, hr⟩ := hr
        refine cons_all (Q := NoBP) ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩ ?_
        split at hr
        · exact fun x hx => nil_elim hx hr
        · exact
            asked_all (Q := NoBP) hr ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
              fun _ _ hp => dest_noBP hp

theorem preflight_noBP {lim : Limits} {a : Args} {L : Evs} {r : Except Stop Ctx}
    (hr : PreflightRun lim a L r) : ∀ x ∈ L, NoBP x.1 := by
  unfold PreflightRun PreflightRunWith at hr
  obtain ⟨seen, rest, rfl, hr⟩ := hr
  refine cons_all (Q := NoBP) ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩ ?_
  split at hr
  · exact fun x hx => nil_elim hx hr
  · obtain ⟨o, rest2, rfl, hr⟩ := hr
    exact
      cons_all (Q := NoBP) ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
        (manifest_noBP hr)

/-! ## Each entry -/

theorem judge_noBP {h : ByteArray → String} {key : ChallengeKey} {jr : FvdepCore.Judge.Request}
    {i : Nat} {s : String} {pr : Except FvdepCore.Oracle.Cause PhaseOut} {L : Evs} {o : ModOut}
    (hr : JudgeRun h key jr i s pr L o) : ∀ x ∈ L, NoBP x.1 := by
  unfold JudgeRun at hr
  simp only at hr
  split at hr
  · exact fun x hx => nil_elim hx hr
  · split at hr
    · split at hr
      · exact fun x hx => nil_elim hx hr
      · split at hr
        · exact
            asked_all (Q := NoBP) hr ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
              fun _ _ hp x hx => nil_elim hx hp
        · exact fun x hx => nil_elim hx hr
    · exact fun x hx => nil_elim hx hr
    · exact fun x hx => nil_elim hx hr

/-- A phases request answered, then `JudgeRun`: the request's ordinal + files (its proof files =
`proof` + `extra`, none without a transport); no barrier. -/
theorem res_asked {h : ByteArray → String} {key : ChallengeKey} {jr : FvdepCore.Judge.Request}
    {i : Nat} {s : String} {req : Workflow.PhaseReq} {L : Evs} {o : ModOut}
    {proof extra : List (String × ByteArray)} {tr : Option FvdepCore.Lifecycle.Transport}
    (hq : req.proof = proof ++ extra) (hx : tr = none → extra = [])
    (hr :
      Asked (.phases i req) Workflow.Response.phases L fun pr rest =>
        JudgeRun h key jr i s pr rest o) :
    ∀ x ∈ L, ResLin i req.impl proof tr x.1 :=
  asked_all (Q := ResLin i req.impl proof tr) hr
    ⟨(fun _ _ _ he => by cases he), fun i' q he => by
      cases he
      exact ⟨rfl, rfl, extra, hq, hx⟩⟩
    fun _ _ hp x hx' =>
    ⟨(judge_noBP hp x hx').1, fun i' q he => absurd he ((judge_noBP hp x hx').2 i' q)⟩

theorem resolved_lin {h : ByteArray → String} {c : Ctx} {i : Nat} {e : FvdepCore.Manifest.Entry}
    {s specClosure implD proofD : String} {impl proof : List (String × ByteArray)}
    {tr : Option FvdepCore.Lifecycle.Transport} {spec : Name} {abi : Option (Name × Name)} {L : Evs}
    {o : ModOut} (hr : ResolvedRun h c i e s specClosure implD proofD impl proof tr spec abi L o) :
    ∀ x ∈ L, ResLin i impl proof tr x.1 := by
  cases tr with
  | none =>
    unfold ResolvedRun at hr
    simp only [transportedS] at hr
    repeat' split at hr
    all_goals
      first
      | exact fun x hx => nil_elim hx hr
      | exact res_asked (extra := []) (by simp) (fun _ => rfl) hr
  | some t =>
    unfold ResolvedRun at hr
    simp only at hr
    repeat' split at hr
    all_goals
      first
      | exact fun x hx => nil_elim hx hr
      | exact res_asked (tr := some t) rfl (fun hn => nomatch hn) hr

/-- The transport stage's events: never a barrier or a phases request; its continuation gets none
exactly when the entry has no `proof_for`. -/
theorem transport_lin {c : Ctx} {i : Nat} {e : FvdepCore.Manifest.Entry} {s : String} {L : Evs}
    {S : Stop → Evs → Prop} {K : Option FvdepCore.Lifecycle.Transport → Evs → Prop}
    {Q : FvdepCore.Eff → Prop} (hr : TransportRun c i e s L S K) (hq : ∀ ef, NoBP ef → Q ef)
    (hs : ∀ st rest, S st rest → ∀ x ∈ rest, Q x.1)
    (hk : ∀ tr rest, K tr rest → (tr = none ↔ e.proofFor = none) → ∀ x ∈ rest, Q x.1) :
    ∀ x ∈ L, Q x.1 := by
  unfold TransportRun at hr
  split at hr
  · rename_i hpf
    exact hk none L hr ⟨fun _ => hpf, fun _ => rfl⟩
  · rename_i u hpf
    split at hr
    · exact hs _ L hr
    · obtain ⟨fo, rest, rfl, hr⟩ := hr
      refine cons_all (hq _ ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩) ?_
      split at hr
      · exact hs _ rest hr
      · refine
          asked_all (Q := Q) hr (hq _ ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩)
            fun cl rest2 hp => ?_
        split at hp
        · exact hs _ rest2 hp
        · split at hp
          · exact hs _ rest2 hp
          · refine hk _ rest2 hp ⟨(fun hn => nomatch hn), fun hn => ?_⟩
            rw [hpf] at hn
            cases hn

theorem proof_lin {h : ByteArray → String} {lim : Limits} {c : Ctx} {i : Nat}
    {e : FvdepCore.Manifest.Entry} {L : Evs} {o : ModOut} (hr : ProofRun h lim c i e L o) :
    ∀ x ∈ L, LinE h lim c i e x.1 := by
  unfold ProofRun at hr
  simp only at hr
  split at hr
  · exact fun x hx => nil_elim hx hr
  · refine
      transport_lin hr (fun ef hn => linE_of hn) (fun st rest hp x hx => nil_elim hx hp)
        fun tr evs0 hp htr => ?_
    refine
      asked_all (Q := LinE h lim c i e) hp
        (linE_of ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩) fun cl rest hp => ?_
    split at hp
    · exact fun x hx => nil_elim hx hp
    · split at hp
      · exact fun x hx => nil_elim hx hp
      · rcases hi : projS c.files e.implModules with _ | impl
        · simp only [hi] at hp
          exact fun x hx => nil_elim hx hp
        · rcases hq : projS c.files e.proofModules with _ | proof
          · simp only [hi, hq] at hp
            exact fun x hx => nil_elim hx hp
          · simp only [hi, hq] at hp
            refine
              asked_all (Q := LinE h lim c i e) hp
                ⟨fun i' rb fs he => ?_, (fun _ _ he => by cases he)⟩ fun bv rest2 hp => ?_
            · cases he
              exact ⟨rfl, hi, rfl⟩
            · split at hp
              · exact fun x hx => nil_elim hx hp
              · split at hp
                · exact fun x hx => nil_elim hx hp
                · exact fun x hx => nil_elim hx hp
                · refine
                    asked_all (Q := LinE h lim c i e) hp
                      (linE_of ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩)
                      fun vw rest3 hp => ?_
                  split at hp
                  · exact fun x hx => nil_elim hx hp
                  · refine
                      asked_all (Q := LinE h lim c i e) hp
                        (linE_of ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩)
                        fun ex rest4 hp => ?_
                    split at hp
                    · exact fun x hx => nil_elim hx hp
                    · split at hp
                      · exact fun x hx => nil_elim hx hp
                      · split at hp
                        · intro x hx
                          have hn := resolved_lin hp x hx
                          refine ⟨fun i' rb fs he => absurd he (hn.1 i' rb fs), fun i' q he => ?_⟩
                          obtain ⟨h1, h2, x', h3, h4⟩ := hn.2 i' q he
                          refine ⟨h1, ?_, proof, hq, ⟨x', h3.symm⟩, fun hpf => ?_⟩
                          · rw [h2]
                            exact hi
                          · rw [h3, h4 (htr.mpr hpf), List.append_nil]
                        · exact fun x hx => nil_elim hx hp
                        · exact fun x hx => nil_elim hx hp

/-! ## A differential entry (C7): no barrier, no phases request -/

theorem adapter_noBP {c : Ctx} {i : Nat} {e : FvdepCore.Manifest.Entry} {s specClosure : String}
    {argv : List String} {sig : FvdepCore.Protocol.Sig} {reqs : List (List FvdepCore.Protocol.Val)}
    {ws : List FvdepCore.Protocol.Reply} {lines : ByteArray} {L : Evs} {o : ModOut}
    (hr : AdapterRun c i e s specClosure argv sig reqs ws lines L o) : ∀ x ∈ L, NoBP x.1 := by
  unfold AdapterRun at hr
  exact
    asked_all (Q := NoBP) hr ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
      fun _ rest hp => fun x hx => nil_elim hx hp

theorem oracle_noBP {lim : Limits} {c : Ctx} {i : Nat} {e : FvdepCore.Manifest.Entry}
    {s specClosure : String} {argv : List String} {spec : Name} {view : String} {L : Evs}
    {o : ModOut} (hr : OracleRun lim c i e s specClosure argv spec view L o) :
    ∀ x ∈ L, NoBP x.1 := by
  unfold OracleRun at hr
  refine
    asked_all (Q := NoBP) hr ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
      fun sx rest hp => ?_
  split at hp
  · exact fun x hx => nil_elim hx hp
  · split at hp
    · exact fun x hx => nil_elim hx hp
    · split at hp
      · exact fun x hx => nil_elim hx hp
      · simp only at hp
        split at hp
        · exact fun x hx => nil_elim hx hp
        · refine
            asked_all (Q := NoBP) hp ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
              fun ev rest2 hp => ?_
          split at hp
          · exact fun x hx => nil_elim hx hp
          · split at hp
            · exact fun x hx => nil_elim hx hp
            · exact adapter_noBP hp

theorem diff_noBP {h : ByteArray → String} {lim : Limits} {c : Ctx} {i : Nat}
    {e : FvdepCore.Manifest.Entry} {L : Evs} {o : ModOut} (hr : DiffRun h lim c i e L o) :
    ∀ x ∈ L, NoBP x.1 := by
  unfold DiffRun at hr
  simp only at hr
  split at hr
  · exact fun x hx => nil_elim hx hr
  · exact fun x hx => nil_elim hx hr
  · refine
      asked_all (Q := NoBP) hr ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
        fun cl rest hp => ?_
    split at hp
    · exact fun x hx => nil_elim hx hp
    · split at hp
      · exact fun x hx => nil_elim hx hp
      · refine
          asked_all (Q := NoBP) hp ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
            fun vw rest2 hp => ?_
        split at hp
        · exact fun x hx => nil_elim hx hp
        · refine
            asked_all (Q := NoBP) hp ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩
              fun ex rest3 hp => ?_
          split at hp
          · exact fun x hx => nil_elim hx hp
          · split at hp
            · exact fun x hx => nil_elim hx hp
            · split at hp
              · exact fun x hx => nil_elim hx hp
              · exact oracle_noBP hp

theorem entry_lin {h : ByteArray → String} {lim : Limits} {c : Ctx} {i : Nat}
    {e : FvdepCore.Manifest.Entry} {L : Evs} {o : ModOut} (he : c.entries[i]? = some e)
    (hr : EntryRun h lim c i e L o) : ∀ x ∈ L, Lin h lim c x.1 := by
  unfold EntryRun at hr
  split at hr
  · intro x hx
    obtain ⟨hb, hp⟩ := proof_lin hr x hx
    refine ⟨fun i' rb fs hx' => ?_, fun i' q hx' => ?_⟩
    · obtain ⟨rfl, h2, h3⟩ := hb i' rb fs hx'
      exact ⟨e, he, h2, h3⟩
    · obtain ⟨rfl, h2, h3⟩ := hp i' q hx'
      exact ⟨e, he, h2, h3⟩
  · exact fun x hx => lin_of (diff_noBP hr x hx)

theorem loop_lin (h : ByteArray → String) (lim : Limits) (c : Ctx) (j : Nat)
    (es : List FvdepCore.Manifest.Entry) (L : Evs) (outs : List (FvdepCore.Manifest.Entry × ModOut))
    (hr : LoopRun h lim c j es L outs) (hes : ∀ k e, es[k]? = some e → c.entries[j + k]? = some e) :
    ∀ x ∈ L, Lin h lim c x.1 := by
  induction es generalizing j L outs with
  | nil =>
    simp only [LoopRun] at hr
    exact fun x hx => nil_elim hx hr
  | cons e es ih =>
    simp only [LoopRun] at hr
    obtain ⟨L₁, L₂, o, rest, rfl, h1, h2, -⟩ := hr
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact entry_lin (by simpa using hes 0 e (by simp)) h1 x hx
    · refine ih (j + 1) L₂ rest h2 (fun k e' hk => ?_) x hx
      have := hes (k + 1) e' (by simpa using hk)
      rwa [show j + (k + 1) = j + 1 + k by omega] at this

/-- An output write (text or `--json`'s envelope): no barrier, no phases request. -/
theorem out_noBP {ef : FvdepCore.Eff}
    (h : (∃ s, ef = .out s) ∨ (∃ s, ef = .err s) ∨ ∃ b, ef = .outBytes b) : NoBP ef := by
  rcases h with ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨b, rfl⟩ <;>
    exact ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩

/-- A stop's writes are outputs. -/
theorem stopped_noBP {json : Bool} {st : Stop} {evs : Evs} (hs : Stopped json st evs) :
    ∀ x ∈ evs, NoBP x.1 := by
  unfold Stopped at hs
  split at hs <;> subst hs <;> intro x hx <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl
    · exact out_noBP (.inr (.inl ⟨_, rfl⟩))
    · exact out_noBP (.inr (.inr ⟨_, rfl⟩))
  · subst hx
    exact out_noBP (.inr (.inl ⟨_, rfl⟩))

/-- The clock's refusal writes outputs alone. -/
theorem clockStopped_noBP {json : Bool} {errs : List Stop} {evs : Evs}
    (hs : ClockStopped json errs evs) : ∀ x ∈ evs, NoBP x.1 := by
  unfold ClockStopped at hs
  split at hs <;> subst hs <;> intro x hx <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl
    · exact out_noBP (.inr (.inl ⟨_, rfl⟩))
    · exact out_noBP (.inr (.inr ⟨_, rfl⟩))
  · subst hx
    exact out_noBP (.inr (.inl ⟨_, rfl⟩))

/-- C8's writes are outputs. -/
theorem finished_noBP {json : Bool} {c : Ctx} {t : String}
    {outs : List (FvdepCore.Manifest.Entry × ModOut)} {evs : Evs} {code : UInt32}
    (hf : Finished json c t outs evs code) : ∀ x ∈ evs, NoBP x.1 := by
  unfold Finished at hf
  simp only at hf
  rcases hf with ⟨-, hs, -⟩ | ⟨-, hf⟩
  · exact clockStopped_noBP hs
  have herr :
    ∀
      x ∈
        (if (present (report c t outs)).2.1 = [] then []
        else
          [((.err (FvdepAudit.Index.Command.Spec.Out (present (report c t outs)).2.1) :
                FvdepCore.Eff),
              FvdepCore.Response.done)]),
      NoBP x.1 := by
    intro x hx
    split at hx
    · cases hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact out_noBP (.inr (.inl ⟨_, rfl⟩))
  split at hf
  · obtain ⟨rfl, -⟩ := hf
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact herr x hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact out_noBP (.inr (.inr ⟨_, rfl⟩))
  · obtain ⟨rfl, -⟩ := hf
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact out_noBP (.inl ⟨_, rfl⟩)
    · exact herr x hx

/-- Over a run written apart: the preflight's events, then (its stop) none, or (its context `c`)
every later event read as `Lin c`. -/
theorem checkRun_lin {h : ByteArray → String} {lim : Limits} {a : Args} {T : Evs} {code : UInt32}
    (hr : CheckRun h lim a T code) :
    ∃ pre rest r,
      T = pre ++ rest ∧
        PreflightRun lim a pre r ∧
        (∀ x ∈ pre, NoBP x.1) ∧
        match r with
        | .error _ => ∀ x ∈ rest, NoBP x.1
        | .ok c => ∀ x ∈ rest, Lin h lim c x.1 := by
  obtain ⟨evs₁, evs₂, r, rfl, hp, hr⟩ := hr
  refine ⟨evs₁, evs₂, r, rfl, hp, preflight_noBP hp, ?_⟩
  cases r with
  | error st => exact stopped_noBP hr.1
  | ok c =>
    obtain ⟨evs₃, evs₄, outs, rfl, hl, t, rest, rfl, hf⟩ := hr
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact loop_lin h lim c 0 c.entries evs₃ outs hl (fun k e hk => by simpa using hk) x hx
    · exact
        cons_all (Q := Lin h lim c)
          (lin_of ⟨(fun _ _ _ he => by cases he), (fun _ _ he => by cases he)⟩)
          (fun y hy => lin_of (finished_noBP hf y hy)) x hx

/-- U8 C2 + C3 `captureLineage`: in every run of `fvdep check`, completed or interrupted, the
capture is issued at most once; and either no event is a barrier or a phases request, or the run
splits after its preflight (`PreflightRun` over the run's own answers, reaching `c`) such that
entry `i`'s barrier checks exactly `c`'s `i`-th requested entry's implementation projection of
the capture under the request printed from that projection's names + digests, `c`'s library rows,
the profile limits + T1's fingerprint, and its phases request compiles that same projection +
builds the entry's proof projection. -/
theorem capture_lineage (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (Check.plan h lim a) evs r →
      (∀ pre x post,
          evs = pre ++ x :: post →
            ∀ d ms,
              x.1 = .workflow (.capture d ms) →
                ∀ y ∈ pre, ∀ d' ms', y.1 ≠ .workflow (.capture d' ms')) ∧
        ((∀ x ∈ evs,
            (∀ i rb fs, x.1 ≠ .workflow (.barrier i rb fs)) ∧
              ∀ i q, x.1 ≠ .workflow (.phases i q)) ∨
          ∃ pre rest c,
            evs = pre ++ rest ∧
              PreflightRun lim a pre (.ok c) ∧
              ∀ x ∈ rest,
                (∀ i rb fs,
                    x.1 = .workflow (.barrier i rb fs) →
                      ∃ e,
                        c.entries[i]? = some e ∧
                          projS c.files e.implModules = some fs ∧
                          rb =
                            FvdepCore.Json.print
                              (FvdepCore.Profile.requestOf .consumer c.rows lim.profile
                                  (fs.map fun y => (y.1, h y.2)) c.fp).toJson) ∧
                  ∀ i q,
                    x.1 = .workflow (.phases i q) →
                      ∃ e,
                        c.entries[i]? = some e ∧
                          projS c.files e.implModules = some q.impl ∧
                          ∃ p,
                            projS c.files e.proofModules = some p ∧
                              p <+: q.proof ∧ (e.proofFor = none → q.proof = p)) := by
  intro hr
  refine ⟨fun pre x post he d ms hx y hy d' ms' hc => ?_, ?_⟩
  · have hs := (good_at h lim a evs r hr pre x post he).2.2.2.1 d ms hx
    have := (fold_seen h pre _ hs).2 y hy
    rw [hc] at this
    cases this
  · obtain ⟨ext, code, hc⟩ : ∃ ext code, CheckRun h lim a (evs ++ ext) code := by
      cases r with
      | none => exact check_prefix h lim a evs hr
      | some code =>
        refine ⟨[], code, ?_⟩
        rw [List.append_nil]
        exact (check_exact h lim a evs code).mp hr
    obtain ⟨pre, rest, r', hT, hp, hpre, hrest⟩ := checkRun_lin hc
    rcases List.append_eq_append_iff.mp hT with ⟨a', hpa, -⟩ | ⟨c', hec, hrc⟩
    · exact
        .inl fun x hx =>
          hpre x
            (by
              rw [hpa]; exact List.mem_append_left _ hx)
    · subst hec
      have hsub : ∀ x ∈ c', x ∈ rest := fun x hx => by
        rw [hrc]
        exact List.mem_append_left _ hx
      cases r' with
      | error st =>
        refine .inl fun x hx => ?_
        rcases List.mem_append.mp hx with hx | hx
        · exact hpre x hx
        · exact hrest x (hsub x hx)
      | ok c => exact .inr ⟨pre, c', c, rfl, hp, fun x hx => hrest x (hsub x hx)⟩

/-- U6 P5a (reviewer-29 R7.2): the request the barrier's bytes print, field by field against its
layout written apart — the library rows + the batch modules each a permutation of the given ones
ascending by module name, each module's path = its file (S2), its digest the one given beside its
name; the limits, profile id, role's recipe, role + fingerprint as given. -/
theorem request_layout (role : FvdepCore.Profile.Role) (library : List FvdepCore.Profile.LibModule)
    (limits : FvdepCore.Profile.Limits) (mods : List (String × String)) (toolchain : String) :
    (FvdepCore.Profile.requestOf role library limits mods toolchain).library.Perm library ∧
      ((FvdepCore.Profile.requestOf role library limits mods toolchain).library.map fun x =>
            x.module).Pairwise
        (· ≤ ·) ∧
      ((FvdepCore.Profile.requestOf role library limits mods toolchain).modules.map fun x =>
            (x.module, x.sha256)).Perm
        mods ∧
      ((FvdepCore.Profile.requestOf role library limits mods toolchain).modules.map fun x =>
            x.module).Pairwise
        (· ≤ ·) ∧
      (∀ x ∈ (FvdepCore.Profile.requestOf role library limits mods toolchain).modules,
        x.path = FvdepCore.Profile.modulePath x.module) ∧
      (FvdepCore.Profile.requestOf role library limits mods toolchain).limits = limits ∧
      (FvdepCore.Profile.requestOf role library limits mods toolchain).profile =
        FvdepCore.Profile.profileId ∧
      (FvdepCore.Profile.requestOf role library limits mods toolchain).recipe = role.recipe ∧
      (FvdepCore.Profile.requestOf role library limits mods toolchain).role = role ∧
      (FvdepCore.Profile.requestOf role library limits mods toolchain).toolchain = toolchain := by
  unfold FvdepCore.Profile.requestOf
  dsimp only
  have hm :
    ∀ l : List (String × String),
      ((l.map fun x =>
              (⟨x.1, FvdepCore.Profile.modulePath x.1, x.2⟩ : FvdepCore.Profile.ReqModule)).map
          fun x => (x.module, x.sha256)) =
        l := by
    intro l
    induction l with
    | nil => rfl
    | cons y l ih => exact congrArg (y :: ·) ih
  have hs :=
    List.pairwise_mergeSort (le := fun a b : String × String => decide (a.1 ≤ b.1))
      (fun a b c hab hbc => by
        simpa using Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
      (fun a b => by simpa using Std.le_total (a := a.1) (b := b.1)) mods
  refine ⟨List.mergeSort_perm _ _, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · have hl :=
      List.pairwise_mergeSort (le := fun a b : FvdepCore.Profile.LibModule =>
        decide (a.module ≤ b.module))
        (fun a b c hab hbc => by
          simpa using Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
        (fun a b => by simpa using Std.le_total (a := a.module) (b := b.module)) library
    rw [List.pairwise_map]
    exact hl.imp fun hab => of_decide_eq_true hab
  · rw [hm]
    exact List.mergeSort_perm _ _
  · rw [List.pairwise_map, List.pairwise_map]
    exact hs.imp fun hab => of_decide_eq_true hab
  · intro x hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    rfl

/-- C4's reason code (reviewer-29 R5.3): U6's typed refusal classed by its rule, as written apart
(the reason's text + the cause line = tested presentation). -/
theorem refusal_code (impl : List (String × ByteArray)) (f : FvdepCore.Profile.Refusal) :
    (refusedReason impl f).code = refusalCodeS f := by
  obtain ⟨m, l, col, rule, detail⟩ := f
  simp only [refusedReason, refusalCodeS]
  by_cases hr : rule = "header"
  · subst hr
    cases detail with
    | nil => simp
    | cons d ds =>
      by_cases hi : d = "import"
      · subst hi
        simp
      · by_cases hn : d = "name"
        · subst hn
          simp
        · simp [hi, hn]
  · simp [hr]

end FvdepAudit.Workflow.Check.Proof
