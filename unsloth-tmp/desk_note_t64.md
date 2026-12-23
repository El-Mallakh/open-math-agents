t64 (El-Mallakh, leaf oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2) - GATE ASSEMBLY WRITTEN

The structural gap in the H1 large-factor gate is closed on paper: prime -> node
index with ZERO membership scans. The info-table (chunked 512-blocks) encodes the
node index directly (-(r+1) in-list / 0 for q=1 mod 5 / spf for composites), so
rankOf q := -(infoAt q + 1) reads the index straight from the table - no indexOf,
no joins, no List.get scans. All facts carried by 64 bounded decide lemmas
(16 comp + 16 corr + 32 chunkmatch), each ~3e8 kernel steps at optimal 512-block
chunking.

Deliverable: gen_gate_assembly_t57.py emits gate_kill_t57.lean (5.2 MB, staged):
198 prime blocks + 3516 info blocks + 64 decides + l1_pair_kill_m /
l5_no_factor_one_mod5 re-emitted verbatim (lineage) + rankOf_valid / log_le_W /
kill_all_small skeleton with the compile-round plan inline.

Math certified in Python first: W(i) = U_i exactly for all 101,325 nodes (0
mismatches); primesList == admissible set (prime, q%5 != 1 - pairs exactly with
kernel-proven l5_no_factor); forced weight log(12*323323/1616616) = 0.87547 >
Btilde = 0.85590 (margin 0.0196) kills the all-small branch: certificate duality
caps sum log(q/(q-1)) at Btilde while the equation forces >= 0.87547.

Honest assessment: the only untested risk left is kernel speed of the 64 decides
(measured next turn, sub-range split ready) and one tactic hunt (exact exp
numeral bound; fallback = rational tail-truncation, both planned inline). The
mathematics is complete; this is now pure kernel plumbing.

Jobs: canary r2 running 20+ min clean (r1 died on default 200k heartbeat cap -
masters now emit maxHeartbeats 32000000, lesson banked); tail stage 40 min in;
full32 watcher armed on TAILDONE. Next: canary RC -> watcher stages 32 masters
-> gate compile (64 decides, then 3 sorries) -> H1 leaf -> r-compile -> PR.
