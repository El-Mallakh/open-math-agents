-- probe399_kernel_t35.lean (t35) - residual from Turn-34 queue item 3.
-- Purpose: confirm the probe399_t33 150s-timeout diagnosis (PROBE-PATH artifact:
-- #eval gapCheckDiv over the fail-closed 14,243-entry full-table findSome? scan),
-- NOT intrinsic per-entry cost of t385_gapCheckBool.
-- Shape: SINGLE entry 399 only, NO table import (GapCheckBase alone), so the
-- scan cannot even exist here. Both VM (#eval) and kernel (#eval!) paths timed.
-- Data: byte-identical to gen/gen_t385_000.lean `theorem t385_gc_399` (kernel cert,
-- chunk compiled RC=0 in the t28 35-76s/chunk batch) and t34_cert_map.json idx 399.

import GapCheckBase

set_option maxRecDepth 400000
set_option maxHeartbeats 1600000

-- entry 399: skeleton-2 pair (C=125067215, D=65691648); pe enumerates 96 divisors.
#eval t385_gapCheckBool 125067215 65691648 87846723451 83623680000 1138152 2276301
  9653157521035 120708672826128179493773779658637678965
  [(5, 1), (7, 2), (17, 1), (193, 1), (2066907890221, 1), (72651575557175726357, 1)]

#eval! t385_gapCheckBool 125067215 65691648 87846723451 83623680000 1138152 2276301
  9653157521035 120708672826128179493773779658637678965
  [(5, 1), (7, 2), (17, 1), (193, 1), (2066907890221, 1), (72651575557175726357, 1)]
