-- t35_probe_g: T3' - cascadeBool on the smallest 64-bit spf=None divisor.
-- x = 15555958185589021979, sqrt(x)~3.9e9. If prime-decide is forced anywhere:
-- HANG (150s). If lazy+ap=false: instant false.
import GapCheckBase
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000
#eval t385_cascadeBool 125067215 65691648 87846723451 83623680000 1138152 2276301 9653157521035 150164114756113653121900092254897
#eval "G done"
