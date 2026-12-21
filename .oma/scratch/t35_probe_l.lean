-- t35_probe_l: K2 - exact cascadeBool shape but prm := false (no decide).
-- If FAST on d_hang -> the decide(Nat.Prime x) node is the staller.
import GapCheckBase
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000
def t385_cascadeBool_noprime (_C D _P Q lo hi k d : ℕ) : Bool :=
  let D2 := 2 * D
  let ap := (d + D2 * Q) % k == 0
  let x := (d + D2 * Q) / k
  let rng := lo ≤ x && x ≤ hi
  let prm := false
  let E := D2 * Q * (x - 1)
  let wgt := x * d < E - 1
  ap && rng && prm && wgt
#eval t385_cascadeBool_noprime 125067215 65691648 87846723451 83623680000 1138152 2276301 9653157521035 750820573780568265609500461274485
#eval "L done"
