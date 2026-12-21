-- t35_probe_b: T2 - single-d cascadeBool on the 43-bit-x divisor.
-- If VM codegen is let-STRICT: decide(Nat.Prime 6049897830140) forced ->
-- minFac trial division to sqrt(x)~2.5e6 -> seconds. If lazy: instant false.
import GapCheckBase
set_option maxRecDepth 400000
set_option maxHeartbeats 1600000
#eval t385_cascadeBool 125067215 65691648 87846723451 83623680000 1138152 2276301 9653157521035 58400605753757921753442665
#eval "T2 done"
