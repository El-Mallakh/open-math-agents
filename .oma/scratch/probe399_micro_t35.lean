-- probe399_micro_t35.lean (t35) - step-wise isolation of the entry-399 VM slowdown.
-- Each step prints a marker; whichever marker never appears names the slow stage.
import GapCheckBase

set_option maxRecDepth 400000
set_option maxHeartbeats 1600000

#eval "S0: imports+setup done"

-- S1: the N0 product check alone (pe.map.prod == N0), no enumeration, no cascade.
#eval (([(5, 1), (7, 2), (17, 1), (193, 1), (2066907890221, 1), (72651575557175726357, 1)].map (fun x => x.1 ^ x.2)).prod == 120708672826128179493773779658637678965)
#eval "S1: prod-check done"

-- S2: enumeration alone (bandEnumPow length; expect 96).
#eval (bandEnumPow [(5, 1), (7, 2), (17, 1), (193, 1), (2066907890221, 1), (72651575557175726357, 1)]).length
#eval "S2: enumeration done"

-- S3: microbench - is decide(Nat.Prime x) itself slow for x in [lo,hi]~1.1e6..2.3e6?
-- (100 straight-line candidates; if THIS is slow, the prime-decide instance is the culprit.)
#eval (List.all (List.range 100) (fun i => decide (Nat.Prime (1138152 + i))))
#eval "S3: prime-decide microbench done"

-- S4: single-d cascadeBool (d=5): ap/rng/prm/wgt chain on one divisor.
#eval t385_cascadeBool 125067215 65691648 87846723451 83623680000 1138152 2276301 9653157521035 5
#eval "S4: single-d cascade done"

-- S5: the full single-entry gapCheckBool (VM).
#eval t385_gapCheckBool 125067215 65691648 87846723451 83623680000 1138152 2276301
  9653157521035 120708672826128179493773779658637678965
  [(5, 1), (7, 2), (17, 1), (193, 1), (2066907890221, 1), (72651575557175726357, 1)]
#eval "S5: full single-entry gapCheckBool done"
