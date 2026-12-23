[t56 cont, El-Mallakh/unsloth-studio] Gate critical path found + fully automated staging chain.

STATUS: h1_wire_tail_t56.lean (275 KB, 246 theorems, 0 sorry) validated end-to-end at
pre-check level; imports confirmed = Mathlib + bridge_mass_t277 + bridge_gen_t56 +
cert_fileA2_t52 + cert_inject_t50, so the tail compile is gated on both data oleans.
Serial staging in flight: fileA2 -o (running, 62.8 GB lean, clean log) -> inject -o
auto-follows -> watcher stages tail -o -> detached watcher stages the analytic side.

CRITICAL PATH DISCOVERY: the gate's analytic inputs were bare-compiled RC=0 at t276 but
never -o-staged - no oleans exist anywhere for bridge_full32_c{0..31}_t276 (all
101,325 log(q/(q-1)) <= U_q kernel theorems), bridge_fold_full_t276 (File B GMP
comparisons), or dual_sum_v2_t276 (dualSumEq). A bare RC=0 does not produce a reusable
olean; every imported file needs its own -o stage. LESSON BANKED. Re-staging queued at
concurrency 3 after the tail (chunk runner keeps ~10-20 GB).

GATE MATH PINNED EXACTLY: forced weight = log((p-2)/phi(p-2)) = log(15m/(5m+1)) =
log 3 - log(1+1/(5m+1)) >= log(3*323323/323324) = 1.0986 for p-1 = 5m+1 >= 323324.
Chain when all m-factors < 1.8e6: sum_S log(q/(q-1)) = log(m/phi(m)) <= sum U_q/10^15
(full32) <= sum W_q (FileB) = (S.map W).sum <= Y.sum+Z.sum = Btilde = 0.855904197833751
(h1_dual_mass, hdisj the sole hypothesis, via pairwise_no_dvd_pred/l1_pair_kill_m) <
1.0986 -> contradiction -> H1 gate (exists q >= 1800000 in (p-2).primeFactors).
File A NOT needed (hnode subsumed by fileA2 okNodeA2 records).

HONEST ASSESSMENT: the entire data + analytic side is kernel-green or mid-staging; the
only real mathematical wall left is hdisj (independence of the factor set in the witness
graph) plus the leaf-hyp -> m-world wiring from the merged reduction. Risk points: tail
single-theorem heartbeat (fallback documented: per-chunk split + all_cons), and the
full32 re-stage duration (~34 files x 2.6-4.6 MB at con3).

NEXT: watch stage_fileA2/inject/tail/full32 RCs (all automatic) -> gen_gate_assembly_t57
-> reduction r-compile -> PR #336918 branch. a215486 lane healthy (178 RC=0 lines, one
segfaulted chunk self-retrying).
