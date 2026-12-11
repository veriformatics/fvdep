import FvdepAudit.Registry.Proof.Read

/-! The registry-reading claims (contract U4 C8 `RegistryDecodeExact`, `ReencodeExact` + the
certificate's lists; U10 R4: the profile records + the preview list), headers = the ledger
statements. -/

namespace FvdepAudit.Registry.Proof

open Lean FvdepCore.Index.Registry FvdepAudit.Registry.Spec

theorem registry_decode (F : Facts) (reg : Name) (f : Form) (e : Expr) (env : List Expr)
    (p : List Name) (v : Val) : decode F reg f e env p = .ok v ↔ Denotes F reg f e env p v :=
  decode_exact F reg f e env p v

theorem registry_read (F : Facts) (r : Lists) :
    (readRaw F).map Lists.ofRaw = .ok r ↔ RegistryDenotes F r := readRecords_exact F r

theorem registry_proofs (F : Facts) (c : Name) (pr : Proofs) :
    readProofs F c = .ok pr ↔ ProofsAt F c pr := readProofs_exact F c pr

theorem registry_forms :
    moduleForm = moduleFormSpec ∧
      noticeForm = noticeFormSpec ∧
      removedForm = removedFormSpec ∧
      proofsForm = proofsFormSpec ∧
      profileForm = profileFormSpec ∧
      operationForm = operationFormSpec ∧ deviationForm = deviationFormSpec := forms_eq

theorem payload_eq : Val.payload = payloadS := by
  funext v
  cases v <;> rfl

/-- U10 R4: the certificate's lists = `certificateS` (written apart). -/
theorem registry_certificate_select (r : RawLists) : certificate r = certificateS r := by
  obtain ⟨hm, hn, hr, _, hp, _, _⟩ := forms_eq
  unfold certificate certificateS
  rw [hm, hn, hr, hp, payload_eq]
  rcases r with ⟨ms, ps, pv, ns, rs⟩
  cases pv <;> rfl

theorem registry_reencode (F : Facts) (reg : Name) (f : Form) (vs : List Val) (env : List Expr)
    (p : List Name) (hp : Plain f) (hv : ∀ v ∈ vs, Fits f v) :
    decode F reg (.list f) (listLiteral f vs) env p = .ok (listVal vs) :=
  listLiteral_exact F reg f vs env p hp hv

theorem registry_certificate (F : Facts) (reg : Name) (r : RawLists) (env : List Expr)
    (p : List Name) (h : readRaw F = .ok r) (c : Name) (f : Form) (vs : List Val)
    (hc : (c, f, vs) ∈ certificate r) :
    decode F reg (.list f) (listLiteral f vs) env p = .ok (listVal vs) :=
  certificate_exact F reg r env p h c f vs hc

end FvdepAudit.Registry.Proof
