-- K4: J-shape (a && b) but b := decide (Nat.Prime x) with x LET-BOUND.
-- d = 2p-1 so x = (d+1)/2 = p = 77779790927940557293 (prime).
-- HANG -> decide-on-let-variable is forced; fast -> variable is innocent.
import GapCheckBase
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000
def strictTest3 (n d : ℕ) : Bool :=
  let a : Bool := n == 1
  let x : ℕ := (d + 1) / 2
  let b : Bool := decide (Nat.Prime x)
  a && b
#eval strictTest3 0 155559581855881114585
#eval "M done"
