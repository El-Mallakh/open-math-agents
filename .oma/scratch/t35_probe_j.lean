-- t35_probe_j: REDO of the strictness test E with a KNOWN-PRIME x.
-- E was a false negative: its x had spf=10957 (fast either way).
-- x = 77779790927940557293 is prime; minFac runs to sqrt(x)~8.8e9.
-- If VM let is STRICT: HANG (150s). If lazy: instant false.
import GapCheckBase
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000
def strictTest2 (n : ℕ) : Bool :=
  let a : Bool := n == 1
  let b : Bool := decide (Nat.Prime 77779790927940557293)
  a && b
#eval strictTest2 0
#eval "J done"
