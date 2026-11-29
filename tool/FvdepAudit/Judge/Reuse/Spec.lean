import FvdepCore.Judge.Kernel

/-! Spec: K5's recordable answers (contract `docs/contracts/U7-judge.md` Part B K5: a completed
status — accept, reject, crash, decline —, never infrastructure or a timeout), written apart from
`FvdepCore.Judge.recordable` (reviewer-26 J2). -/

namespace FvdepAudit.Judge.Reuse.Spec

open FvdepCore.Evidence FvdepCore.Judge

def recordableS : KResult → Bool
  | .status .accept => true
  | .status .reject => true
  | .status .crash => true
  | .status (.decline _) => true
  | .status (.timeout _) => false
  | .infra .. => false

end FvdepAudit.Judge.Reuse.Spec
