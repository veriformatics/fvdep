import FvdepAudit.Grow.Next.Proof.Sel

/-! Every effect of `fvdep-grow next` (contract `docs/contracts/U13-growth.md` C3, I7, N2), along
every path: the reads, the clock, G2's base read (`base`), the staging + its removal, the registry
requests into the staging + their answers' reads, the writes — each a hypothesis on `P`. -/

namespace FvdepAudit.Grow.Next.Proof

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Next FvdepCore.Index
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Rank.Spec FvdepAudit.Grow.Run.Proof

theorem only_fetchAnswer {P : FvdepCore.Eff → Prop} (dir : String) (r : Req)
    (hh : P (.grow (.http (Registry.url r) Registry.cap Registry.secs dir)))
    (hf : P (.file dir Rank.answerName Registry.cap)) : Only P (fetchAnswer dir r) := by
  unfold fetchAnswer
  refine only_ask _ _ _ _ hh (.pure _) fun o => ?_
  split
  · exact .pure _
  · refine .step _ _ hf fun _ _ => ?_
    split
    · split
      · exact .pure _
      · exact .pure _
    · exact .pure _

theorem only_drive {P : FvdepCore.Eff → Prop} (dir : String) (b : IndexFile)
    (hh : ∀ r, P (.grow (.http (Registry.url r) Registry.cap Registry.secs dir)))
    (hf : P (.file dir Rank.answerName Registry.cap)) :
    ∀ (s : Sel Registry.Doc) (acc : List (Req × Answer Registry.Doc)), Only P (drive dir b s acc)
  | .done _, _ => .pure _
  | .base k, acc => only_drive dir b hh hf (k b) acc
  | .ask r k, _ =>
    only_bind (only_fetchAnswer dir r (hh r) hf) fun a => only_drive dir b hh hf (k a) _

theorem only_requests {P : FvdepCore.Eff → Prop} (root : String) (b : IndexFile)
    (hs : P (.grow (.stage root)))
    (hu : ∀ u, PlainS u → P (.grow (.unstage (root ++ "/stage/" ++ u))))
    (hh :
      ∀ u,
        PlainS u →
          ∀ r,
            P (.grow (.http (Registry.url r) Registry.cap Registry.secs (root ++ "/stage/" ++ u))))
    (hf : ∀ u, PlainS u → P (.file (root ++ "/stage/" ++ u) Rank.answerName Registry.cap)) :
    ∀ s : Sel Registry.Doc, Only P (requests root b s) := by
  intro s
  unfold requests
  split
  · exact .pure _
  · refine only_ask _ _ _ _ hs (.pure _) fun x => ?_
    split
    · exact .pure _
    · rename_i u
      split
      · rename_i hp
        have hP := (plain_iff u).mp hp
        exact
          only_bind (only_drive _ b (hh u hP) (hf u hP) _ _) fun _ =>
            .step _ _ (hu u hP) fun _ _ => .pure _
      · exact .pure _

theorem only_selectRun {P : FvdepCore.Eff → Prop} (base : Plan (Except Outcome IndexFile))
    (root : String) (cfg : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (hb : Only P base) (hs : P (.grow (.stage root)))
    (hu : ∀ u, PlainS u → P (.grow (.unstage (root ++ "/stage/" ++ u))))
    (hh :
      ∀ u,
        PlainS u →
          ∀ r,
            P (.grow (.http (Registry.url r) Registry.cap Registry.secs (root ++ "/stage/" ++ u))))
    (hf : ∀ u, PlainS u → P (.file (root ++ "/stage/" ++ u) Rank.answerName Registry.cap)) :
    Only P (selectRun base root cfg st snap now) := by
  unfold selectRun
  split
  · exact .pure _
  · refine only_bind hb fun x => ?_
    split
    · exact .pure _
    · refine only_bind (only_requests root _ hs hu hh hf _) fun y => ?_
      split
      · exact .pure _
      · exact .pure _

theorem only_rooted_ro {P : FvdepCore.Eff → Prop} (hs : P (.grow .setting))
    (he : ∀ r, P (.grow (.examine r))) : Only P (rooted false) := by
  unfold rooted
  refine only_ask _ _ _ _ hs (.pure _) fun v => ?_
  dsimp only
  split
  · refine only_ask _ _ _ _ (he _) (.pure _) fun k => ?_
    split
    · exact .pure _
    · exact .pure _
    · exact .pure _
    · exact .pure _
  · exact .pure _

theorem only_atNow {P : FvdepCore.Eff → Prop} (base : Plan (Except Outcome IndexFile))
    (root : String) (cfg : Config) (st : State) (snap : Option Snapshot) (hn : P (.grow .now))
    (hb : Only P base) (hs : P (.grow (.stage root)))
    (hu : ∀ u, PlainS u → P (.grow (.unstage (root ++ "/stage/" ++ u))))
    (hh :
      ∀ u,
        PlainS u →
          ∀ r,
            P (.grow (.http (Registry.url r) Registry.cap Registry.secs (root ++ "/stage/" ++ u))))
    (hf : ∀ u, PlainS u → P (.file (root ++ "/stage/" ++ u) Rank.answerName Registry.cap)) :
    Only P (atNow base root cfg st snap) := by
  unfold atNow
  refine only_ask _ _ _ _ hn (.pure _) fun now => ?_
  split
  · exact .pure _
  · exact only_selectRun base root cfg st snap now hb hs hu hh hf

theorem only_withSnapshot {P : FvdepCore.Eff → Prop} (sha : ByteArray → String) (root : String)
    (st : State) (k : Option Snapshot → Plan Outcome)
    (hr : ∀ d, P (.file (root ++ "/rankings") (d ++ ".json") rankingCap)) (hk : ∀ s, Only P (k s)) :
    Only P (withSnapshot sha root st k) := by
  unfold withSnapshot
  split
  · exact hk _
  · refine .step _ _ (hr _) fun r _ => ?_
    split
    · split
      · exact hk _
      · exact .pure _
      · exact .pure _
    · exact .pure _

theorem only_run {P : FvdepCore.Eff → Prop} (sha : ByteArray → String)
    (base : String → Plan (Except Outcome IndexFile)) (root : String)
    (hst : P (.file root "state.json" stateCap)) (hc : P (.file root "config.toml" configCap))
    (hr : ∀ d, P (.file (root ++ "/rankings") (d ++ ".json") rankingCap)) (hn : P (.grow .now))
    (hb : Only P (base root)) (hs : P (.grow (.stage root)))
    (hu : ∀ u, PlainS u → P (.grow (.unstage (root ++ "/stage/" ++ u))))
    (hh :
      ∀ u,
        PlainS u →
          ∀ r,
            P (.grow (.http (Registry.url r) Registry.cap Registry.secs (root ++ "/stage/" ++ u))))
    (hf : ∀ u, PlainS u → P (.file (root ++ "/stage/" ++ u) Rank.answerName Registry.cap)) :
    Only P (run sha base root) := by
  unfold run
  refine .step _ _ hst fun o _ => ?_
  split
  · split
    · exact .pure _
    · exact
        only_withConfig root _ _ hc (fun _ => .pure _) fun _ =>
          only_withSnapshot sha root _ _ hr fun _ => only_atNow _ _ _ _ _ hn hb hs hu hh hf
    · exact
        only_withConfig root _ _ hc (fun _ => .pure _) fun _ =>
          only_withSnapshot sha root _ _ hr fun _ => only_atNow _ _ _ _ _ hn hb hs hu hh hf
  · exact .pure _

/-- Every effect of `next` over the base read `base` satisfies `P`, given each kind it may issue
(the base read's: `hb`). -/
theorem only_planWith {P : FvdepCore.Eff → Prop} (sha : ByteArray → String)
    (base : String → Plan (Except Outcome IndexFile)) (hset : P (.grow .setting))
    (hex : ∀ r, P (.grow (.examine r))) (hout : ∀ ms, P (.out (Index.Command.lines ms)))
    (herr : ∀ ms, P (.err (Index.Command.lines ms)))
    (hst : ∀ root, P (.file root "state.json" stateCap))
    (hc : ∀ root, P (.file root "config.toml" configCap))
    (hr : ∀ root d, P (.file (root ++ "/rankings") (d ++ ".json") rankingCap)) (hn : P (.grow .now))
    (hb : ∀ root, Only P (base root)) (hs : ∀ root, P (.grow (.stage root)))
    (hu : ∀ root u, PlainS u → P (.grow (.unstage (root ++ "/stage/" ++ u))))
    (hh :
      ∀ root u,
        PlainS u →
          ∀ r,
            P (.grow (.http (Registry.url r) Registry.cap Registry.secs (root ++ "/stage/" ++ u))))
    (hf : ∀ root u, PlainS u → P (.file (root ++ "/stage/" ++ u) Rank.answerName Registry.cap)) :
    Only P (Next.planWith sha base) := by
  unfold Next.planWith
  refine only_bind (only_rooted_ro hset hex) fun r => ?_
  split
  · rename_i root
    exact
      only_bind
        (only_run sha base root (hst root) (hc root) (hr root) hn (hb root) (hs root) (hu root)
          (hh root) (hf root))
        (only_emit hout herr)
  · rename_i root
    exact
      only_bind
        (only_atNow (base root) root _ _ _ hn (hb root) (hs root) (hu root) (hh root) (hf root))
        (only_emit hout herr)
  · exact only_emit hout herr _

end FvdepAudit.Grow.Next.Proof
