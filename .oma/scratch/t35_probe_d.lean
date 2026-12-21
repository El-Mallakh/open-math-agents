-- t35_probe_d: T4 - mechanism control, no cascade involved.
-- Direct VM prime-decide on the 64-bit x; expect HANG (240s) = minFac cost
-- is the stall, independent of any wiring.
import GapCheckBase
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000
#eval decide (Nat.Prime 15555958185589021979)
#eval "T4 done"
