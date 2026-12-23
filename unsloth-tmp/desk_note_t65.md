t65 (El-Mallakh, leaf oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2) - OVERNIGHT TRIAGE: 3 failure classes diagnosed, 1 file fixed

No new kernel success overnight (all three heavy jobs were running when the
session ended); every failure root-caused and banked, one file fixed in place.

1) CANARY r2 VERDICT: FAILED (OOM). The full 3167-leaf by_cases dispatch
master (4.6 MB) ran 37m39s, climbed past 76 GB RSS on the 128 GB box (free RAM
hit 0.4 GB), died std::bad_alloc RC=127. Probe ladder passed only because the
probes were small - ONE tactic tree with 3167 leaves is pathological in
elaborator memory. DECISION: the 32 masters get a lighter body - per-500-block
segment theorems (small by_cases trees) + one shallow assembly lemma. The
chunking lesson extends to tactic depth, not just kernel recursion. Do NOT
re-stage the current masters as-is.

2) TAIL r2: parse fix (missing angle bracket) landed, but the watcher had
staged a stale pre-fix copy (race); the REAL blocker surfaced anyway: LCNF
compiler deterministic timeout (200k heartbeats) on def a2indivT56 (5 records
with ~14k-element list literals) -> marked noncomputable -> 7-error cascade
(rc00/recChunks/recAt/nodeIdx/inc/W/kap dependsOnNoncomputable) + 3x
max-recursion-depth in the proof region; RC=139. FIX APPLIED (repo + build
copies): file-level set_option maxHeartbeats 400000000 + maxRecDepth 2000000
after imports (the old per-def options only covered sortedLt). r3 next: the
LCNF errors should be gone; then chunk the 285-case rcases for the recursion
errors.

3) FULL32 WATCHER: xargs -L1 word-split bug split the repo path on spaces ->
all 34 cp's failed (CPCOPY_FAIL), FULL32DONE written with zero staging. Script
fixed to a quoted while-read loop. Re-run only after the master redesign.

4) DECIDE PROBE: RC=1 on a corrupted mathlib package olean
(Mathlib/Combinatorics/SimpleGraph/CycleGraph.olean.private unreadable -
probable OOM-storm collateral; tail r2 imported Mathlib fine, so it is
module-specific). Repair queued: lake exe cache get before the next probe.

MEMORY-WALL RULE banked: one heavy job at a time. Order when RAM is free:
tail r3 (fixed file) -> cache repair + decide probe -> redesigned masters ->
gate compile per the t64 inline plan (64 bounded decides, rankOf_valid /
log_le_W / kill_all_small).

Math status unchanged: W(i) = U_i for all 101,325 nodes (Python-certified),
forced weight 0.87547 > Btilde 0.85590 kills the all-small branch; the gate
architecture (zero-scan info-table, t64) is written and staged.
