import Relocated.Encoder
import Launch.Proof.Base64

namespace RelocatedProof

theorem equal_spec : Alternate.Encoder.transcode_ =
    Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_0_0.encodeUrl := by
  simp only [Alternate.Encoder.transcode_, Launch.Proof.Base64.encodeUrl_eq]

end RelocatedProof
