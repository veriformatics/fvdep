import Fvdep.Abi.V1_0_0
import Launch.Base64

namespace Alternate.Encoder

def transcode_ : ByteArray → ByteArray := Fvdep.Abi.V1_0_0.encoder Launch.Base64.encodeUrl

end Alternate.Encoder
