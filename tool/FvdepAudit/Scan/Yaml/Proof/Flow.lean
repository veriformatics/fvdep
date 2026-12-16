import FvdepAudit.Scan.Yaml.Proof.Key

/-! Y4's flow collections: the shipped flow reader (`flow`, `elems`, `members`, `fnode`) against
`FlowP`, `ElemsP`, `MembersP` + `FNodeP`, with B2's depth + Y4's unique keys as invariants: a reader
returns `.ok` exactly when its relation holds within the depth bound + with unique keys, given fuel
past three times the text's length. -/

namespace FvdepAudit.Scan.Yaml.Proof

open FvdepCore.Scan.Yaml hiding u16 hexValue hexNumber indent chomp Chomp digit sign hexd exponent
  infs nans coreInt coreFloat jsInt jsFloat digits12 blankC date timestamp literals
open FvdepAudit.Scan.Yaml.Spec

/-! ## Lengths -/

theorem plainP_length {flow : Bool} {p : List Char} (h : PlainP flow p) : 1 ≤ p.length := by
  obtain ⟨c, r, rfl, _⟩ := h.1
  simp

theorem quotedP_length {span s : List Char} (h : QuotedP span s) : 2 ≤ span.length :=
  qspan_length (quotedP_iff.1 h).1

theorem fkeyP_length {cs rest : List Char} {k : String} (h : FKeyP cs k rest) :
    rest.length < cs.length := by
  cases h with
  | quoted hQ _ =>
    have := quotedP_length hQ
    simp only [List.length_append]
    omega
  | plain hp _ _ =>
    have := plainP_length hp
    simp only [List.length_append]
    omega

mutual
theorem flowP_length : ∀ {cs rest : List Char} {v : Node}, FlowP cs v rest → rest.length < cs.length
  | _, _, _, .seqEmpty => by
    simp only [List.length_cons]
    omega
  | _, _, _, .seq _ he => by
    have := elemsP_length he
    simp only [List.length_cons]
    omega
  | _, _, _, .mapEmpty => by
    simp only [List.length_cons]
    omega
  | _, _, _, .map _ hm => by
    have := membersP_length hm
    simp only [List.length_cons]
    omega
theorem elemsP_length :
    ∀ {cs rest : List Char} {vs : List Node}, ElemsP cs vs rest → rest.length < cs.length
  | _, _, _, .last hn => by
    have := fnodeP_length hn
    simp only [List.length_cons] at this
    omega
  | _, _, _, .more hn _ he => by
    have h1 := fnodeP_length hn
    have h2 := elemsP_length he
    simp only [List.length_cons] at h1
    omega
theorem membersP_length :
    ∀ {cs rest : List Char} {kvs : List (String × Node)},
      MembersP cs kvs rest → rest.length < cs.length
  | _, _, _, .last hk _ hn => by
    have h1 := fkeyP_length hk
    have h2 := fnodeP_length hn
    simp only [List.length_cons] at h1 h2
    omega
  | _, _, _, .more hk _ hn _ hm => by
    have h1 := fkeyP_length hk
    have h2 := fnodeP_length hn
    have h3 := membersP_length hm
    simp only [List.length_cons] at h1 h2
    omega
theorem fnodeP_length :
    ∀ {cs rest : List Char} {v : Node}, FNodeP cs v rest → rest.length < cs.length
  | _, _, _, .flow hf => flowP_length hf
  | _, _, _, .quoted hQ => by
    have := quotedP_length hQ
    simp only [List.length_append]
    omega
  | _, _, _, .plain hp => by
    have := plainP_length hp
    simp only [List.length_append]
    omega
end

/-! ## First characters -/

theorem fkeyP_head {cs rest : List Char} {k : String} (h : FKeyP cs k rest) :
    ∃ c r, cs = c :: r ∧ (c = '\'' ∨ c = '"' ∨ ¬Indicator c) := by
  cases h with
  | quoted hQ _ =>
    obtain ⟨q, r, rfl, hq⟩ := qspan_head (quotedP_iff.1 hQ).1
    exact ⟨q, _, rfl, by rcases hq with h | h <;> simp [h]⟩
  | plain hp _ _ =>
    obtain ⟨c, r, rfl, hi⟩ := hp.1
    exact ⟨c, _, rfl, .inr (.inr hi)⟩

theorem fnodeP_head {cs rest : List Char} {v : Node} (h : FNodeP cs v rest) :
    ∃ c r, cs = c :: r ∧ (c = '[' ∨ c = '{' ∨ c = '\'' ∨ c = '"' ∨ ¬Indicator c) := by
  cases h with
  | flow hf =>
    cases hf with
    | seqEmpty => exact ⟨_, _, rfl, .inl rfl⟩
    | seq _ _ => exact ⟨_, _, rfl, .inl rfl⟩
    | mapEmpty => exact ⟨_, _, rfl, .inr (.inl rfl)⟩
    | map _ _ => exact ⟨_, _, rfl, .inr (.inl rfl)⟩
  | quoted hQ =>
    obtain ⟨q, r, rfl, hq⟩ := qspan_head (quotedP_iff.1 hQ).1
    exact ⟨q, _, rfl, by rcases hq with h | h <;> simp [h]⟩
  | plain hp =>
    obtain ⟨c, r, rfl, hi⟩ := hp.1
    exact ⟨c, _, rfl, .inr (.inr (.inr (.inr hi)))⟩

theorem elemsP_head {cs rest : List Char} {vs : List Node} (h : ElemsP cs vs rest) :
    ∃ c r, cs = c :: r ∧ (c = '[' ∨ c = '{' ∨ c = '\'' ∨ c = '"' ∨ ¬Indicator c) := by
  cases h with
  | last hn => exact fnodeP_head hn
  | more hn _ _ => exact fnodeP_head hn

theorem membersP_head {cs rest : List Char} {kvs : List (String × Node)}
    (h : MembersP cs kvs rest) : ∃ c r, cs = c :: r ∧ (c = '\'' ∨ c = '"' ∨ ¬Indicator c) := by
  cases h with
  | last hk _ _ => exact fkeyP_head hk
  | more hk _ _ _ _ => exact fkeyP_head hk

theorem head_not_close {c : Char} (h : c = '[' ∨ c = '{' ∨ c = '\'' ∨ c = '"' ∨ ¬Indicator c) :
    c ≠ ']' ∧ c ≠ '}' ∧ c ≠ ',' := by
  rcases h with rfl | rfl | rfl | rfl | hi
  · decide
  · decide
  · decide
  · decide
  · refine ⟨?_, ?_, ?_⟩ <;> intro e <;> subst e <;> exact hi (by simp [Indicator])

theorem notBracket {c : Char} (hi : ¬Indicator c) : (c == '[' || c == '{') = false := by
  have h1 : c ≠ '[' := fun e =>
    hi
      (by
        rw [e]; simp [Indicator])
  have h2 : c ≠ '{' := fun e =>
    hi
      (by
        rw [e]; simp [Indicator])
  simp [h1, h2]

/-! ## Separators -/

theorem cons_of_head {l : List Char} {c : Char} (h : l.head? = some c) : l = c :: l.tail := by
  cases l with
  | nil => simp at h
  | cons x t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rfl

theorem eq_cons_of_beq {l : List Char} {c : Char} (h : (l.head? == some c) = true) :
    ∃ t, l = c :: t := ⟨l.tail, cons_of_head (beq_iff_eq.1 h)⟩

theorem pair_eq {a b : Char} {r : List Char}
    (h : (r.head? == some a && r.tail.head? == some b) = true) : r = a :: b :: r.tail.tail := by
  rcases r with _ | ⟨c, _ | ⟨d, t⟩⟩
  · simp at h
  · simp at h
  · simp only [List.head?_cons, List.tail_cons, Bool.and_eq_true, beq_iff_eq,
      Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

theorem commaSp_comma (r : List Char) : commaSp (',' :: ' ' :: r) = true := rfl

theorem commaSp_close {c : Char} (r : List Char) (h : c ≠ ',') : commaSp (c :: r) = false := by
  simp [commaSp, h]

/-- The text after a flow node inside its collection: `,`, `]` or `}` first. -/
def NodeEnd (r : List Char) : Prop := ∃ c r', r = c :: r' ∧ (c = ',' ∨ c = ']' ∨ c = '}')

theorem nodeEnd_quote {r : List Char} (h : NodeEnd r) : r.head? ≠ some '\'' := by
  obtain ⟨c, r', rfl, hc⟩ := h
  rcases hc with rfl | rfl | rfl <;> simp only [List.head?_cons, ne_eq, Option.some.injEq] <;>
    decide

theorem nodeEnd_run {r : List Char} (h : NodeEnd r) :
    r = [] ∨ ∃ c r', r = c :: r' ∧ plainRun.flowEnd c = true := by
  obtain ⟨c, r', rfl, hc⟩ := h
  refine .inr ⟨c, r', rfl, ?_⟩
  rcases hc with rfl | rfl | rfl <;> rfl

/-! ## The seen-key set -/

theorem seen_insert {α : Type} {seen : Std.HashSet String} {acc : List (String × α)} {k : String}
    {v : α} (hs : ∀ x, seen.contains x = true ↔ x ∈ acc.map Prod.fst) :
    ∀ x, (seen.insert k).contains x = true ↔ x ∈ ((k, v) :: acc).map Prod.fst := by
  intro x
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, hs x, beq_iff_eq]
  simp [eq_comm]

theorem seen_empty {α : Type} :
    ∀ x,
      ({} : Std.HashSet String).contains x = true ↔ x ∈ ([] : List (String × α)).map Prod.fst := by
  intro x
  simp

theorem not_mem_of_nodup {α : Type} {acc kvs : List (String × α)} {k : String} {v : α}
    (h : ((acc.reverse ++ (k, v) :: kvs).map Prod.fst).Nodup) : k ∉ acc.map Prod.fst := by
  intro hk
  rw [List.map_append, List.nodup_append] at h
  exact h.2.2 k (by simpa using hk) k (by simp) rfl

theorem nodup_snoc {α : Type} {acc : List (String × α)} {k : String} {v : α}
    (hn : (acc.map Prod.fst).Nodup) (hnot : k ∉ acc.map Prod.fst) :
    ((acc.reverse ++ [(k, v)]).map Prod.fst).Nodup := by
  simp only [List.map_append, List.map_reverse, List.map_cons, List.map_nil]
  rw [List.nodup_append]
  refine
    ⟨List.pairwise_reverse.2 (List.Pairwise.imp (fun h => Ne.symm h) hn),
      List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
  intro a ha b hb
  simp only [List.mem_reverse] at ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  subst hb
  intro e
  subst e
  exact hnot ha

/-! ## Soundness -/

mutual
theorem flow_sound {fuel dep : Nat} {cs rest : List Char} {v : Node}
    (hc : cs.head? = some '[' ∨ cs.head? = some '{') (h : flow fuel dep cs = .ok (v, rest)) :
    FlowP cs v rest ∧ vdepth v + dep ≤ 65 ∧ KeysOK v := by
  cases fuel with
  | zero => simp [flow, stop] at h
  | succ fuel =>
    cases cs with
    | nil => simp [flow, stop] at h
    | cons c r =>
      by_cases hdep : maxDepth < dep
      · simp [flow, hdep, stop] at h
      · have hd : dep ≤ 64 := Nat.le_of_not_lt hdep
        by_cases hb : c = '['
        · subst hb
          by_cases he : (r.head? == some ']') = true
          · simp only [flow, hdep, ↓reduceIte, beq_self_eq_true, he, Except.ok.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨t, rfl⟩ := eq_cons_of_beq he
            refine ⟨.seqEmpty, ?_, ?_⟩
            · simp only [vdepth, vdepthList]
              omega
            · simp only [KeysOK, KeysOKList]
          · simp only [Bool.not_eq_true] at he
            by_cases hs : (r.head? == some ' ') = true
            · simp [flow, hdep, he, hs, stop] at h
            · simp only [Bool.not_eq_true] at hs
              simp only [flow, hdep, ↓reduceIte, beq_self_eq_true, he, hs, Bool.false_eq_true] at h
              obtain ⟨vs, rfl, hE, hvd, hk⟩ := elems_sound hd h
              simp only [List.reverse_nil, List.nil_append]
              refine ⟨.seq (by simpa using hs) hE, ?_, ?_⟩
              · simp only [vdepth]
                omega
              · simp only [KeysOK]
                exact hk
        · have hbr : c = '{' := by
            simp only [List.head?_cons, Option.some.injEq] at hc
            exact hc.resolve_left hb
          subst hbr
          have hb' : ('{' == '[') = false := by decide
          by_cases he : (r.head? == some '}') = true
          · simp only [flow, hdep, ↓reduceIte, hb', Bool.false_eq_true, he, Except.ok.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨t, rfl⟩ := eq_cons_of_beq he
            refine ⟨.mapEmpty, ?_, ?_⟩
            · simp only [vdepth, vdepthMembers]
              omega
            · simp only [KeysOK, KeysOKMembers, List.map_nil, List.nodup_nil, and_self]
          · simp only [Bool.not_eq_true] at he
            by_cases hs : (r.head? == some ' ') = true
            · simp [flow, hdep, hb', he, hs, stop] at h
            · simp only [Bool.not_eq_true] at hs
              simp only [flow, hdep, ↓reduceIte, hb', he, hs, Bool.false_eq_true] at h
              obtain ⟨kvs, rfl, hM, hvd, hk, hn⟩ := members_sound hd (by simp) seen_empty h
              simp only [List.reverse_nil, List.nil_append] at hn ⊢
              refine ⟨.map (by simpa using hs) hM, ?_, ?_⟩
              · simp only [vdepth]
                omega
              · simp only [KeysOK]
                exact ⟨hn, hk⟩
termination_by fuel
theorem elems_sound {fuel dep : Nat} {acc : List Node} {cs rest : List Char} {v : Node}
    (hd : dep ≤ 64) (h : elems fuel dep acc cs = .ok (v, rest)) :
    ∃ vs,
      v = .seq (acc.reverse ++ vs) ∧
        ElemsP cs vs rest ∧ vdepthList vs + dep ≤ 64 ∧ KeysOKList vs := by
  cases fuel with
  | zero => simp [elems, stop] at h
  | succ fuel =>
    cases hn : fnode fuel dep cs with
    | error e => simp [elems, hn] at h
    | ok p =>
      obtain ⟨w, r⟩ := p
      obtain ⟨hw, hwd, hwk⟩ := fnode_sound hd hn
      by_cases hcs : commaSp r = true
      · have e : r = ',' :: ' ' :: r.tail.tail := pair_eq hcs
        by_cases hsp : (r.tail.tail.head? == some ' ') = true
        · simp only [elems, hn, hcs, ↓reduceIte, hsp] at h
          simp [stop] at h
        · simp only [Bool.not_eq_true] at hsp
          simp only [elems, hn, hcs, ↓reduceIte, hsp, Bool.false_eq_true] at h
          obtain ⟨vs, rfl, hE, hvd, hk⟩ := elems_sound hd h
          rw [e] at hw
          refine ⟨w :: vs, by simp, .more hw (by simpa using hsp) hE, ?_, ?_⟩
          · simp only [vdepthList]
            omega
          · simp only [KeysOKList]
            exact ⟨hwk, hk⟩
      · simp only [Bool.not_eq_true] at hcs
        by_cases hcl : (r.head? == some ']') = true
        · simp only [elems, hn, hcs, Bool.false_eq_true, ↓reduceIte, hcl, Except.ok.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨t, rfl⟩ := eq_cons_of_beq hcl
          refine ⟨[w], by simp, .last hw, ?_, ?_⟩
          · simp only [vdepthList]
            omega
          · simp only [KeysOKList]
            exact ⟨hwk, trivial⟩
        · simp only [Bool.not_eq_true] at hcl
          simp [elems, hn, hcs, hcl, stop] at h
termination_by fuel
theorem members_sound {fuel dep : Nat} {seen : Std.HashSet String} {acc : List (String × Node)}
    {cs rest : List Char} {v : Node} (hd : dep ≤ 64) (hn : (acc.map Prod.fst).Nodup)
    (hs : ∀ x, seen.contains x = true ↔ x ∈ acc.map Prod.fst)
    (h : members fuel dep seen acc cs = .ok (v, rest)) :
    ∃ kvs,
      v = .map (acc.reverse ++ kvs) ∧
        MembersP cs kvs rest ∧
        vdepthMembers kvs + dep ≤ 64 ∧
        KeysOKMembers kvs ∧ ((acc.reverse ++ kvs).map Prod.fst).Nodup := by
  cases fuel with
  | zero => simp [members, stop] at h
  | succ fuel =>
    cases hk : flowKey cs with
    | error e => simp [members, hk] at h
    | ok p =>
      obtain ⟨k, r⟩ := p
      have hkp := flowKey_sound hk
      by_cases hcol : (r.head? == some ':' && r.tail.head? == some ' ') = true
      · have e : r = ':' :: ' ' :: r.tail.tail := pair_eq hcol
        by_cases hdup : seen.contains k = true
        · simp only [members, hk, hcol, ↓reduceIte, hdup] at h
          simp [stop] at h
        · simp only [Bool.not_eq_true] at hdup
          have hnot : k ∉ acc.map Prod.fst := fun m => by
            rw [← hs k, hdup] at m
            exact Bool.false_ne_true m
          by_cases hsp : (r.tail.tail.head? == some ' ') = true
          · simp only [members, hk, hcol, ↓reduceIte, hdup, Bool.false_eq_true, hsp] at h
            simp [stop] at h
          · simp only [Bool.not_eq_true] at hsp
            simp only [members, hk, hcol, ↓reduceIte, hdup, hsp, Bool.false_eq_true] at h
            cases hv : fnode fuel dep r.tail.tail with
            | error e => simp [hv] at h
            | ok q =>
              obtain ⟨w, r2⟩ := q
              obtain ⟨hw, hwd, hwk⟩ := fnode_sound hd hv
              simp only [hv] at h
              rw [e] at hkp
              by_cases hcs : commaSp r2 = true
              · have e2 : r2 = ',' :: ' ' :: r2.tail.tail := pair_eq hcs
                by_cases hsp2 : (r2.tail.tail.head? == some ' ') = true
                · simp only [hcs, ↓reduceIte, hsp2] at h
                  simp [stop] at h
                · simp only [Bool.not_eq_true] at hsp2
                  simp only [hcs, ↓reduceIte, hsp2, Bool.false_eq_true] at h
                  have hn' : (((k, w) :: acc).map Prod.fst).Nodup := by
                    simp only [List.map_cons]
                    exact List.nodup_cons.2 ⟨hnot, hn⟩
                  obtain ⟨kvs, rfl, hM, hvd, hkk, hnd⟩ := members_sound hd hn' (seen_insert hs) h
                  rw [e2] at hw
                  refine
                    ⟨(k, w) :: kvs, by simp,
                      .more hkp (by simpa using hsp) hw (by simpa using hsp2) hM, ?_, ?_, by
                      simpa using hnd⟩
                  · simp only [vdepthMembers]
                    omega
                  · simp only [KeysOKMembers]
                    exact ⟨hwk, hkk⟩
              · simp only [Bool.not_eq_true] at hcs
                by_cases hcl : (r2.head? == some '}') = true
                · simp only [hcs, Bool.false_eq_true, ↓reduceIte, hcl, Except.ok.injEq,
                    Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨t, rfl⟩ := eq_cons_of_beq hcl
                  refine
                    ⟨[(k, w)], by simp, .last hkp (by simpa using hsp) hw, ?_, ?_,
                      nodup_snoc hn hnot⟩
                  · simp only [vdepthMembers]
                    omega
                  · simp only [KeysOKMembers]
                    exact ⟨hwk, trivial⟩
                · simp only [Bool.not_eq_true] at hcl
                  simp [hcs, hcl, stop] at h
      · simp only [Bool.not_eq_true] at hcol
        simp only [members, hk, hcol, Bool.false_eq_true, ↓reduceIte] at h
        simp [stop] at h
termination_by fuel
theorem fnode_sound {fuel dep : Nat} {cs rest : List Char} {v : Node} (hd : dep ≤ 64)
    (h : fnode fuel dep cs = .ok (v, rest)) :
    FNodeP cs v rest ∧ vdepth v + dep ≤ 64 ∧ KeysOK v := by
  cases fuel with
  | zero => simp [fnode, stop] at h
  | succ fuel =>
    cases cs with
    | nil => simp [fnode, stop] at h
    | cons c r =>
      by_cases hb : (c == '[' || c == '{') = true
      · simp only [fnode, hb, ↓reduceIte] at h
        have hc : (c :: r).head? = some '[' ∨ (c :: r).head? = some '{' := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hb
          simpa using hb
        obtain ⟨hf, hfd, hfk⟩ := flow_sound hc h
        exact ⟨.flow hf, by omega, hfk⟩
      · simp only [Bool.not_eq_true] at hb
        by_cases hq : (c == '\'' || c == '"') = true
        · simp only [fnode, hb, Bool.false_eq_true, ↓reduceIte, hq] at h
          cases hqs : quoted (c :: r) with
          | error e => simp [hqs] at h
          | ok p =>
            obtain ⟨s, r'⟩ := p
            simp only [hqs, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨span, he, hQ⟩ := quoted_sound hqs
            rw [he]
            refine ⟨.quoted hQ, ?_, ?_⟩
            · simp only [vdepth]
              omega
            · simp only [KeysOK]
        · simp only [Bool.not_eq_true] at hq
          simp only [fnode, hb, Bool.false_eq_true, ↓reduceIte, hq] at h
          cases hpr : plainRun (c :: r) [] with
          | mk p r' =>
            simp only [hpr] at h
            cases hpl : plain true p r' with
            | error e => simp [hpl] at h
            | ok u =>
              cases u
              simp only [hpl, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨p0, hcs, hp⟩ := plainRun_sound _ _ hpr
              simp only [List.reverse_nil, List.nil_append] at hp
              rw [← hp] at hcs
              rw [hcs]
              refine ⟨.plain (plain_iff.1 hpl), ?_, ?_⟩
              · simp only [vdepth]
                omega
              · simp only [KeysOK]
termination_by fuel
end

/-! ## Completeness -/

mutual
theorem flow_complete {fuel dep : Nat} {cs rest : List Char} {v : Node} (h : FlowP cs v rest)
    (hv : vdepth v + dep ≤ 65) (hk : KeysOK v) (hf : 3 * cs.length + 1 ≤ fuel) :
    flow fuel dep cs = .ok (v, rest) := by
  cases fuel with
  | zero => omega
  | succ
    fuel =>
    have hdep : ¬maxDepth < dep := by
      have : 1 ≤ vdepth v := by cases h <;> simp only [vdepth] <;> omega
      show ¬64 < dep
      omega
    cases h with
    | seqEmpty =>
      simp only [flow, hdep, ↓reduceIte, beq_self_eq_true, List.head?_cons, List.tail_cons]
    | seq hs hE =>
      obtain ⟨c, t, rfl, hc⟩ := elemsP_head hE
      have h1 : ((c :: t).head? == some ']') = false := by simpa using (head_not_close hc).1
      have h2 : ((c :: t).head? == some ' ') = false := by simpa using hs
      simp only [vdepth] at hv
      simp only [KeysOK] at hk
      simp only [List.length_cons] at hf
      have he :=
        elems_complete (fuel := fuel) (dep := dep) hE (by omega) hk []
          (by
            simp only [List.length_cons]; omega)
      simp only [List.reverse_nil, List.nil_append] at he
      simp only [flow, hdep, ↓reduceIte, beq_self_eq_true, h1, h2, Bool.false_eq_true, he]
    | mapEmpty =>
      have hb' : ('{' == '[') = false := by decide
      simp only [flow, hdep, ↓reduceIte, hb', Bool.false_eq_true, beq_self_eq_true, List.head?_cons,
        List.tail_cons]
    | map hs hM =>
      obtain ⟨c, t, rfl, hc⟩ := membersP_head hM
      have h1 : ((c :: t).head? == some '}') = false := by
        simpa using (head_not_close (.inr (.inr hc))).2.1
      have h2 : ((c :: t).head? == some ' ') = false := by simpa using hs
      have hb' : ('{' == '[') = false := by decide
      simp only [vdepth] at hv
      simp only [KeysOK] at hk
      simp only [List.length_cons] at hf
      have hm :=
        members_complete (fuel := fuel) (dep := dep) hM (by omega) hk.2 [] {} seen_empty
          (by
            rw [List.reverse_nil, List.nil_append]; exact hk.1)
          (by
            simp only [List.length_cons]; omega)
      simp only [List.reverse_nil, List.nil_append] at hm
      simp only [flow, hdep, ↓reduceIte, hb', Bool.false_eq_true, h1, h2, hm]
termination_by fuel
theorem elems_complete {fuel dep : Nat} {cs rest : List Char} {vs : List Node}
    (h : ElemsP cs vs rest) (hv : vdepthList vs + dep ≤ 64) (hk : KeysOKList vs) (acc : List Node)
    (hf : 3 * cs.length + 3 ≤ fuel) :
    elems fuel dep acc cs = .ok (.seq (acc.reverse ++ vs), rest) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases h with
    | @last _ _ v hn =>
      simp only [vdepthList] at hv
      simp only [KeysOKList] at hk
      have hw :=
        fnode_complete (fuel := fuel) (dep := dep) hn ⟨']', _, rfl, .inr (.inl rfl)⟩ (by omega) hk.1
          (by omega)
      simp only [elems, hw, commaSp_close _ (by decide : (']' : Char) ≠ ','), Bool.false_eq_true,
        ↓reduceIte, List.head?_cons, beq_self_eq_true, List.tail_cons, List.reverse_cons]
    | @more _ r _ v vs' hn hs he =>
      simp only [vdepthList] at hv
      simp only [KeysOKList] at hk
      have hl1 := fnodeP_length hn
      have hl2 := elemsP_length he
      simp only [List.length_cons] at hl1
      have hw :=
        fnode_complete (fuel := fuel) (dep := dep) hn ⟨',', _, rfl, .inl rfl⟩ (by omega) hk.1
          (by omega)
      have hrec :=
        elems_complete (fuel := fuel) (dep := dep) he (by omega) hk.2 (v :: acc) (by omega)
      have h1 : (r.head? == some ' ') = false := by simpa using hs
      simp only [elems, hw, commaSp_comma, ↓reduceIte, List.tail_cons, h1, Bool.false_eq_true, hrec]
      simp
termination_by fuel
theorem members_complete {fuel dep : Nat} {cs rest : List Char} {kvs : List (String × Node)}
    (h : MembersP cs kvs rest) (hv : vdepthMembers kvs + dep ≤ 64) (hk : KeysOKMembers kvs)
    (acc : List (String × Node)) (seen : Std.HashSet String)
    (hs : ∀ x, seen.contains x = true ↔ x ∈ acc.map Prod.fst)
    (hn : ((acc.reverse ++ kvs).map Prod.fst).Nodup) (hf : 3 * cs.length + 3 ≤ fuel) :
    members fuel dep seen acc cs = .ok (.map (acc.reverse ++ kvs), rest) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases h with
    | @last _ r _ k v hkey hs1 hn1 =>
      simp only [vdepthMembers] at hv
      simp only [KeysOKMembers] at hk
      have hnot := not_mem_of_nodup hn
      have hdup : seen.contains k = false := Bool.eq_false_iff.mpr fun e => hnot ((hs k).1 e)
      have hl1 := fkeyP_length hkey
      have hl2 := fnodeP_length hn1
      simp only [List.length_cons] at hl1 hl2
      have hw :=
        fnode_complete (fuel := fuel) (dep := dep) hn1 ⟨'}', _, rfl, .inr (.inr rfl)⟩ (by omega)
          hk.1 (by omega)
      have h1 : (r.head? == some ' ') = false := by simpa using hs1
      simp only [members, flowKey_complete hkey, List.head?_cons, List.tail_cons, beq_self_eq_true,
        Bool.and_self, ↓reduceIte, hdup, Bool.false_eq_true, h1, hw,
        commaSp_close _ (by decide : ('}' : Char) ≠ ','), List.reverse_cons]
    | @more _ r r' _ k v kvs' hkey hs1 hn1 hs2
      hm =>
      simp only [vdepthMembers] at hv
      simp only [KeysOKMembers] at hk
      have hnot := not_mem_of_nodup hn
      have hdup : seen.contains k = false := Bool.eq_false_iff.mpr fun e => hnot ((hs k).1 e)
      have hl1 := fkeyP_length hkey
      have hl2 := fnodeP_length hn1
      have hl3 := membersP_length hm
      simp only [List.length_cons] at hl1 hl2
      have hw :=
        fnode_complete (fuel := fuel) (dep := dep) hn1 ⟨',', _, rfl, .inl rfl⟩ (by omega) hk.1
          (by omega)
      have h1 : (r.head? == some ' ') = false := by simpa using hs1
      have h2 : (r'.head? == some ' ') = false := by simpa using hs2
      have hn' : ((((k, v) :: acc).reverse ++ kvs').map Prod.fst).Nodup := by simpa using hn
      have hrec :=
        members_complete (fuel := fuel) (dep := dep) hm (by omega) hk.2 ((k, v) :: acc)
          (seen.insert k) (seen_insert hs) hn' (by omega)
      simp only [members, flowKey_complete hkey, List.head?_cons, List.tail_cons, beq_self_eq_true,
        Bool.and_self, ↓reduceIte, hdup, Bool.false_eq_true, h1, hw, commaSp_comma, h2, hrec]
      simp
termination_by fuel
theorem fnode_complete {fuel dep : Nat} {cs rest : List Char} {v : Node} (h : FNodeP cs v rest)
    (he : NodeEnd rest) (hv : vdepth v + dep ≤ 64) (hk : KeysOK v) (hf : 3 * cs.length + 2 ≤ fuel) :
    fnode fuel dep cs = .ok (v, rest) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases h with
    | flow
      hfl =>
      have hfc := flow_complete (fuel := fuel) (dep := dep + 1) hfl (by omega) hk (by omega)
      obtain ⟨c, t, rfl, hc⟩ : ∃ c t, cs = c :: t ∧ (c == '[' || c == '{') = true := by
        cases hfl <;> exact ⟨_, _, rfl, by decide⟩
      simp only [fnode, hc, ↓reduceIte, hfc]
    | quoted hQ =>
      obtain ⟨q, t, rfl, hq⟩ := qspan_head (quotedP_iff.1 hQ).1
      have hqt := quoted_complete hQ (nodeEnd_quote he)
      have hb : (q == '[' || q == '{') = false := by rcases hq with rfl | rfl <;> decide
      simp only [List.cons_append] at hqt
      simp only [List.cons_append, fnode, hb, Bool.false_eq_true, ↓reduceIte, isQuote hq, hqt]
    | plain hp =>
      obtain ⟨c, t, rfl, hi⟩ := hp.1
      have hch := plainP_true_chars hp
      have hpr : plainRun ((c :: t) ++ rest) [] = (c :: t, rest) := by
        simpa using
          plainRun_complete (nodeEnd_run he) (c :: t) []
            (fun x hx => flowEnd_false (hch x hx).1 (hch x hx).2.2.1 (hch x hx).2.2.2.2)
      have hpl : plain true (c :: t) rest = .ok () := plain_iff.2 hp
      simp only [List.cons_append] at hpr
      simp only [List.cons_append, fnode, notBracket hi, Bool.false_eq_true, ↓reduceIte,
        notQuote hi, hpr, hpl]
termination_by fuel
end

end FvdepAudit.Scan.Yaml.Proof
