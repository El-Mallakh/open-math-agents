-- probe_gapcheck_t33.lean (t33 r2) - VM probe, bank-safe shape.
-- r1 failure: indexing BandCFacTableFull (14k) with by-decide bound proofs =
-- kernel fold in ELABORATION -> 6.3 GB + 10 min. r2: probe against the 400-entry
-- part-00 table (cheap decide), gapCheckDiv itself still scans the full table in
-- the VM (data-only, no kernel reduction).
import GapCheckDivWired
import facTablePart_00_fix

set_option maxRecDepth 400000
set_option maxHeartbeats 1600000

#eval facTablePart_00.length

def probeHead : BandCFacEntry := facTablePart_00[0]'(by decide)
def probeLast : BandCFacEntry := facTablePart_00[399]'(by decide)

#eval (probeHead.C, probeHead.D, probeHead.P, probeHead.Q, probeHead.lo, probeHead.hi, probeHead.k)
#eval (2 * probeHead.D * probeHead.Q - probeHead.C * probeHead.P) == probeHead.k
#eval gapCheckDiv probeHead.C probeHead.D probeHead.P probeHead.Q probeHead.lo probeHead.hi
#eval (probeLast.C, probeLast.D, probeLast.P, probeLast.Q, probeLast.lo, probeLast.hi, probeLast.k)
#eval (2 * probeLast.D * probeLast.Q - probeLast.C * probeLast.P) == probeLast.k
#eval gapCheckDiv probeLast.C probeLast.D probeLast.P probeLast.Q probeLast.lo probeLast.hi
