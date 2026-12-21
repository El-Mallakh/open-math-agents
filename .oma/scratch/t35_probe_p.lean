-- N'': 3-conjunct chain, literal prime. Finds the forcing threshold.
import GapCheckBase
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000
def strictTest6 (n : ℕ) : Bool :=
  let a : Bool := n == 1
  let r : Bool := true
  let b : Bool := decide (Nat.Prime 77779790927940557293)
  a && r && b
#eval strictTest6 0
#eval "P done"
