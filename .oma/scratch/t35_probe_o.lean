-- K7: exact cascadeBool shape, prm := decide (Nat.Prime LITERAL prime).
-- HANG -> prm forced regardless of literal/variable (chain/let structure).
-- Fast -> forcing is specific to decide(Nat.Prime <let-variable x>).
import GapCheckBase
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000
def cascLitPrm (_C D _P Q lo hi k d : ℕ) : Bool :=
  let D2 := 2 * D
  let ap := (d + D2 * Q) % k == 0
  let x := (d + D2 * Q) / k
  let rng := lo ≤ x && x ≤ hi
  let prm := decide (Nat.Prime 77779790927940557293)
  let E := D2 * Q * (x - 1)
  let wgt := x * d < E - 1
  ap && rng && prm && wgt
#eval cascLitPrm 125067215 65691648 87846723451 83623680000 1138152 2276301 9653157521035 750820573780568265609500461274485
#eval "O done"
