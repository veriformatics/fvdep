namespace FvdepLedgerFixtures.PrivateStep

private def step (value : Nat) : Nat := value

set_option genCtorIdx false in
inductive Kind where
  | mk (v : Nat := step 3)

end FvdepLedgerFixtures.PrivateStep
