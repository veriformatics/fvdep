import FvdepLedger.Check
import FvdepLedger.Source

/-! `fvdep-ledger` (contract U2 L8): `unsafe` for `enableInitializersExecution` (notation-aware
printing + the parser load the environment's extensions); a gate tool, outside every shipped
closure. -/

unsafe def main : List String → IO UInt32
  | "--source" :: root :: roots => FvdepLedger.Source.main ((root :: roots).map String.toName) []
  | "--source-files" :: file :: files => FvdepLedger.Source.main [] (file :: files)
  | args => FvdepLedger.Check.main args
