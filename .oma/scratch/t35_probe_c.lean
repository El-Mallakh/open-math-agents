-- t35_probe_c: T3 - single-d cascadeBool on the smallest 64-bit-x divisor.
-- x = 15555958185589021979 (64 bits); minFac to sqrt(x)~3.9e9 -> expect HANG
-- (240s timeout) if the strict-let diagnosis is right.
import GapCheckBase
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000
#eval t385_cascadeBool 125067215 65691648 87846723451 83623680000 1138152 2276301 9653157521035 150164114756113653121900092254897
#eval "T3 done"
