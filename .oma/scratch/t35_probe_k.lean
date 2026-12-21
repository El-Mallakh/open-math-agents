-- t35_probe_k: K6 - raw minFac cost calibration on the prime x. Expect HANG if
-- VM minFac on 67-bit prime is expensive (sqrt(x)~8.8e9 trial divisions).
import GapCheckBase
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000
#eval decide (Nat.Prime 77779790927940557293)
#eval "K6 done"
