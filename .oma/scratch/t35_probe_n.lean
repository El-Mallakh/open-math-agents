-- K5: 4-conjunct chain, but b := decide (Nat.Prime LITERAL prime).
-- HANG -> chain shape forces; fast -> chain is innocent (J-consistent).
import GapCheckBase
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000
def strictTest4 (n : ℕ) : Bool :=
  let a : Bool := n == 1
  let r : Bool := true
  let b : Bool := decide (Nat.Prime 77779790927940557293)
  let w : Bool := true
  a && r && b && w
#eval strictTest4 0
#eval "N done"
