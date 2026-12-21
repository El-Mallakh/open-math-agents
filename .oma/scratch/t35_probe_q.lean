-- N''': 4-chain but prime passed as a PARAMETER (no closed decide subterm).
-- HANG -> 4-chain forces at RUNTIME. Fast -> N's hang was elaboration-time
-- folding of the closed decide term (then J's fastness needs re-explaining).
import GapCheckBase
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000
def strictTest7 (n p : ℕ) : Bool :=
  let a : Bool := n == 1
  let r : Bool := true
  let b : Bool := decide (Nat.Prime p)
  let w : Bool := true
  a && r && b && w
#eval strictTest7 0 77779790927940557293
#eval "Q done"
