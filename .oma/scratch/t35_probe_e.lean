-- t35_probe_e: THE strictness test. If VM codegen evaluates let-bindings
-- strictly, `b` (a 64-bit minFac, ~2e9 trial divisions) runs even though
-- `a && b` short-circuits at a=false -> HANG. If lazy -> instant `false`.
import GapCheckBase
#eval "E0 start"
def strictTest (n : ℕ) : Bool :=
  let a : Bool := n == 1
  let b : Bool := decide (Nat.Prime 15555958185589021979)
  a && b
#eval strictTest 0
#eval "E1 done"
