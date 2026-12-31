/-! What more than one test module uses. -/

/-- `p` polled every 100 ms, at most `n` times + once more: a condition a loaded host reaches late.
-/
def within (n : Nat) (p : IO Bool) : IO Bool := do
  for _ in [0:n] do
    if ← p then
      return true
    IO.sleep 100
  p

/-- splitmix64: next output + next state. -/
def splitmix (s : UInt64) : UInt64 × UInt64 :=
  let s := s + 0x9E3779B97F4A7C15
  let z := (s ^^^ (s >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  (z ^^^ (z >>> 31), s)
