import FvdepIO.Grow

/-- `fvdep-grow` (contract `docs/contracts/U13-growth.md`) = `FvdepIO.Grow.main`. -/
def main : List String → IO UInt32 := FvdepIO.Grow.main
