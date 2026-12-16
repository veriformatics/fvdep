import FvdepAudit.Scan.Toml.Proof.Bound
import FvdepAudit.Scan.Yaml.Proof.Doc

/-! B2's bounds for Y: every node of a document's tree takes a character of its own — a scalar its
first, a flow collection its bracket, a block sequence its first `-`, a block or compact mapping its
first key's first character (or its `?`) —, so the documents' nodes are at most the bytes
(`yamlBound`); the depth bound is `Spec.Doc`'s. -/

namespace FvdepAudit.Scan.Yaml.Proof

open FvdepCore.Scan.Yaml hiding u16 hexValue hexNumber indent chomp Chomp digit sign hexd exponent
  infs nans coreInt coreFloat jsInt jsFloat digits12 blankC date timestamp literals
open FvdepAudit.Scan.Yaml.Spec

/-- The lines' characters. -/
def sz (ls : List Line) : Nat := (ls.map fun l => l.chars.length).sum

theorem sz_cons (l : Line) (ls : List Line) : sz (l :: ls) = l.chars.length + sz ls := by simp [sz]

theorem sz_append (a b : List Line) : sz (a ++ b) = sz a + sz b := by simp [sz]

theorem skipB_sz :
    ∀ {ls ls' : List Line} {l : Line}, skipB ls = l :: ls' → sz ls' + l.chars.length ≤ sz ls
  | [], _, _, h => by simp [skipB] at h
  | x :: xs, ls', l, h => by
    cases hx : blank x
    · simp [skipB, hx] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [sz_cons]
      omega
    · have h' : skipB xs = l :: ls' := by simpa [skipB, hx] using h
      have := skipB_sz h'
      rw [sz_cons]
      omega

theorem struct_len {l : Line} {n : Nat} {st : List Char} (h : Struct l n st) :
    l.chars.length = n + st.length := by rw [h.1, List.length_append, List.length_replicate]

theorem nodesMembers_cons (kv : String × Node) (kvs : List (String × Node)) :
    nodesMembers (kv :: kvs) = nodes kv.2 + nodesMembers kvs := by
  obtain ⟨k, v⟩ := kv
  simp only [nodesMembers]

/-! ## One line's values -/

mutual
theorem flowP_nodes :
    ∀ {cs rest : List Char} {v : Node}, FlowP cs v rest → nodes v + rest.length ≤ cs.length
  | _, _, _, .seqEmpty => by
    simp only [nodes, nodesList, List.length_cons]
    omega
  | _, _, _, .seq _ he => by
    have := elemsP_nodes he
    simp only [nodes, List.length_cons]
    omega
  | _, _, _, .mapEmpty => by
    simp only [nodes, nodesMembers, List.length_cons]
    omega
  | _, _, _, .map _ hm => by
    have := membersP_nodes hm
    simp only [nodes, List.length_cons]
    omega
theorem elemsP_nodes :
    ∀ {cs rest : List Char} {vs : List Node},
      ElemsP cs vs rest → nodesList vs + rest.length ≤ cs.length
  | _, _, _, .last hn => by
    have := fnodeP_nodes hn
    simp only [nodesList, List.length_cons] at this ⊢
    omega
  | _, _, _, .more hn _ he => by
    have h1 := fnodeP_nodes hn
    have h2 := elemsP_nodes he
    simp only [nodesList, List.length_cons] at h1 ⊢
    omega
theorem membersP_nodes :
    ∀ {cs rest : List Char} {kvs : List (String × Node)},
      MembersP cs kvs rest → nodesMembers kvs + rest.length ≤ cs.length
  | _, _, _, .last hk _ hn => by
    have h1 := fkeyP_length hk
    have h2 := fnodeP_nodes hn
    simp only [nodesMembers, List.length_cons] at h1 h2 ⊢
    omega
  | _, _, _, .more hk _ hn _ hm => by
    have h1 := fkeyP_length hk
    have h2 := fnodeP_nodes hn
    have h3 := membersP_nodes hm
    simp only [nodesMembers, List.length_cons] at h1 h2 ⊢
    omega
theorem fnodeP_nodes :
    ∀ {cs rest : List Char} {v : Node}, FNodeP cs v rest → nodes v + rest.length ≤ cs.length
  | _, _, _, .flow hf => flowP_nodes hf
  | _, _, _, .quoted hQ => by
    have := quotedP_length hQ
    simp only [nodes, List.length_append]
    omega
  | _, _, _, .plain hp => by
    have := plainP_length hp
    simp only [nodes, List.length_append]
    omega
end

theorem inlineP_nodes {vt : List Char} {v : Node} (h : InlineP vt v) : nodes v ≤ vt.length := by
  cases h with
  | flow hf => simpa using flowP_nodes hf
  | quoted hQ =>
    have := quotedP_length hQ
    simp only [nodes]
    omega
  | plain hp =>
    have := plainP_length hp
    simp only [nodes]
    omega

theorem blockP_sz {e : Nat} {ch : Chomp} {ls rest : List Line} {s : List Char}
    (h : BlockP e ch ls s rest) : sz rest ≤ sz ls := by
  cases h with
  | mk =>
    simp only [sz_append, sz_cons]
    omega

theorem valP_nodes {e : Nat} {vt : List Char} {ls rest : List Line} {v : Node}
    (h : ValP e vt ls v rest) : nodes v + sz rest ≤ sz ls + vt.length := by
  cases h with
  | block _ hB =>
    have := blockP_sz hB
    simp only [nodes, List.length_cons]
    omega
  | inline hI =>
    have := inlineP_nodes hI
    omega

theorem implicitKey_len {text after : List Char} {k : String} (h : ImplicitKeyP text k after) :
    after.length + 2 ≤ text.length := by
  cases h with
  | plain hp _ _ _ =>
    have := plainP_length hp
    simp only [List.length_append, List.length_cons]
    omega
  | quoted hQ _ _ =>
    have := quotedP_length hQ
    simp only [List.length_append, List.length_cons]
    omega

/-! ## Block collections -/

mutual
theorem mapP_nodes :
    ∀ {n : Nat} {ls rest : List Line} {kvs : List (String × Node)},
      MapP n ls kvs rest → 1 + nodesMembers kvs + sz rest ≤ sz ls
  | _, _, _, _, .mk hE hT => by
    have h1 := entryP_nodes hE
    have h2 := mapTailP_nodes hT
    rw [nodesMembers_cons]
    omega
theorem mapTailP_nodes :
    ∀ {n : Nat} {ls rest : List Line} {kvs : List (String × Node)},
      MapTailP n ls kvs rest → nodesMembers kvs + sz rest ≤ sz ls
  | _, _, _, _, .stop _ => by
    simp only [nodesMembers]
    omega
  | _, _, _, _, .more hE hT => by
    have h1 := entryP_nodes hE
    have h2 := mapTailP_nodes hT
    rw [nodesMembers_cons]
    omega
theorem entryP_nodes :
    ∀ {n : Nat} {ls rest : List Line} {kv : String × Node},
      EntryP n ls kv rest → nodes kv.2 + sz rest + 1 ≤ sz ls
  | _, _, _, _, .implicit hsb hst hK => by
    have h1 := keyedP_nodes hK
    have h2 := skipB_sz hsb
    have h3 := struct_len hst
    omega
  | _, _, _, _, .explicit hsb hst _ _ hsb2 hst2 _ hA => by
    have h1 := afterP_nodes hA
    have h2 := skipB_sz hsb
    have h3 := struct_len hst
    have h4 := skipB_sz hsb2
    have h5 := struct_len hst2
    simp only [List.length_cons] at h3 h5
    dsimp only
    omega
theorem keyedP_nodes :
    ∀ {c : Nat} {text : List Char} {ls rest : List Line} {kv : String × Node},
      KeyedP c text ls kv rest → nodes kv.2 + sz rest + 1 ≤ sz ls + text.length
  | _, _, _, _, _, .child hk hC => by
    have h1 := implicitKey_len hk
    have h2 := childP_nodes hC
    simp only [List.length_nil] at h1
    dsimp only
    omega
  | _, _, _, _, _, .value hk _ hV => by
    have h1 := implicitKey_len hk
    have h2 := valP_nodes hV
    simp only [List.length_cons] at h1
    dsimp only
    omega
theorem childP_nodes :
    ∀ {c : Nat} {ls rest : List Line} {v : Node}, ChildP c ls v rest → nodes v + sz rest ≤ sz ls
  | _, _, _, _, .seq _ _ hS => by
    have := seqP_nodes hS
    simp only [nodes]
    omega
  | _, _, _, _, .map _ _ hM => by
    have := mapP_nodes hM
    simp only [nodes]
    omega
theorem seqP_nodes :
    ∀ {m : Nat} {ls rest : List Line} {vs : List Node},
      SeqP m ls vs rest → 1 + nodesList vs + sz rest ≤ sz ls
  | _, _, _, _, .mk hI hT => by
    have h1 := itemP_nodes hI
    have h2 := seqTailP_nodes hT
    simp only [nodesList]
    omega
theorem seqTailP_nodes :
    ∀ {m : Nat} {ls rest : List Line} {vs : List Node},
      SeqTailP m ls vs rest → nodesList vs + sz rest ≤ sz ls
  | _, _, _, _, .stop _ => by
    simp only [nodesList]
    omega
  | _, _, _, _, .more hI hT => by
    have h1 := itemP_nodes hI
    have h2 := seqTailP_nodes hT
    simp only [nodesList]
    omega
theorem itemP_nodes :
    ∀ {m : Nat} {ls rest : List Line} {v : Node}, ItemP m ls v rest → nodes v + sz rest + 1 ≤ sz ls
  | _, _, _, _, .compact hsb hst _ hC => by
    have h1 := compactP_nodes hC
    have h2 := skipB_sz hsb
    have h3 := struct_len hst
    simp only [List.length_cons] at h3
    simp only [nodes]
    omega
  | _, _, _, _, .value hsb hst _ hV => by
    have h1 := valP_nodes hV
    have h2 := skipB_sz hsb
    have h3 := struct_len hst
    simp only [List.length_cons] at h3
    omega
theorem compactP_nodes :
    ∀ {c : Nat} {t : List Char} {ls rest : List Line} {kvs : List (String × Node)},
      CompactP c t ls kvs rest → 1 + nodesMembers kvs + sz rest ≤ sz ls + t.length
  | _, _, _, _, _, .mk hK hT => by
    have h1 := keyedP_nodes hK
    have h2 := mapTailP_nodes hT
    rw [nodesMembers_cons]
    omega
theorem afterP_nodes :
    ∀ {n : Nat} {vt : List Char} {ls rest : List Line} {v : Node},
      AfterP n vt ls v rest → nodes v + sz rest ≤ sz ls + vt.length
  | _, _, _, _, _, .compact hC => by
    have := compactP_nodes hC
    simp only [nodes]
    omega
  | _, _, _, _, _, .value hV => valP_nodes hV
end

/-! ## Documents, stream + lines -/

theorem docP_nodes {ls : List Line} {es : List (String × Node)} (h : DocP ls es) :
    nodes (.map es) ≤ sz ls := by
  obtain ⟨rest, hM⟩ := h
  have := mapP_nodes hM
  simp only [nodes]
  omega

theorem sum_docs :
    ∀ {dls : List (List Line)} {out : List (List (String × Node))},
      dls.length = out.length →
        (∀ p ∈ dls.zip out, DocP p.1 p.2) → (out.map fun d => nodes (.map d)).sum ≤ (dls.map sz).sum
  | [], [], _, _ => by simp
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | d :: ds, es :: rest, hl, hz => by
    have hD : DocP d es := hz (d, es) (by simp)
    have h1 := docP_nodes hD
    have h2 :=
      sum_docs (dls := ds) (out := rest) (by simpa using hl) (fun p hp => hz p (by simp [hp]))
    simp only [List.map_cons, List.sum_cons]
    omega

theorem streamP_sz {ls : List Line} {dls : List (List Line)} (h : StreamP ls dls) :
    (dls.map sz).sum ≤ sz ls := by
  cases h <;>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sz_append, sz_cons] <;>
    omega

theorem linesP_sz {k : Nat} {cs : List Char} {ls : List Line} (h : LinesP k cs ls) :
    sz ls ≤ cs.length := by
  induction h with
  | nil => simp [sz]
  | last => simp [sz]
  | lf _ _ ih =>
    simp only [sz_cons, List.length_append, List.length_cons]
    omega
  | crlf _ _ ih =>
    simp only [sz_cons, List.length_append, List.length_cons]
    omega

/-- Y + B2 (`yamlBound`): the documents' nodes are at most the bytes + 1; each document within B2's
64 nested collections. -/
theorem yamlBound :
    ∀ (b : ByteArray) (docs : List (List (String × Node))),
      FvdepCore.Scan.Yaml.read b = .ok docs →
        (docs.map fun d => nodes (.map d)).sum ≤ b.size + 1 ∧ ∀ d ∈ docs, vdepth (.map d) ≤ 64 := by
  intro b out h
  obtain ⟨cs, ls, dls, rfl, _, hL, hS, hlen, hz, hm⟩ := (yamlExact b out).1 h
  refine ⟨?_, fun d hd => (hm d hd).1⟩
  have h1 := sum_docs hlen hz
  have h2 := streamP_sz hS
  have h3 := linesP_sz hL
  have h4 := FvdepAudit.Scan.Toml.Proof.length_le_size cs
  omega

end FvdepAudit.Scan.Yaml.Proof
