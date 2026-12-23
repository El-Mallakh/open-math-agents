[t57 | El-Mallakh | oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2 lane | 2026-12-22 20:50 EST]

STATUS: Lean staging chain now auto-orchestrated end-to-end.

1) inject -o CONFIRMED RUNNING: pid 17720, started 20:39:18, ~9.6 cores, 13.9 GB working
   set at +5 min. Bare r2 earlier today died "INTERNAL PANIC: out of memory"; this -o run
   is the sanctioned retry. Target: cert_inject_t50.olean.

2) fileA2 -o failure re-diagnosed with hard evidence: nd000-nd003 (node degrees 13973,
   6382, 4580, 4035) all elaborated past; only nd004 (degree 3256 - SMALLER) failed at
   line 15213 with "maximum recursion depth" right after an allocator OOM at 62.8 GB.
   => recursion error is OOM-SECONDARY, not a data-size pathology. Retry-with-whole-machine
   is the correct discriminator.

3) NEW auto-chain (bg-exvz776k, stage_fileA2_retry_t57.sh): polls until inject pid exits
   -> verifies cert_inject_t50.olean -> stops the chunk runner (wire_t37.sh + lean children,
   180 chunk oleans already banked; resumable) -> runs fileA2 -o SOLO with 2h timeout.
   This removes the RAM contention that killed both the bare r2 and the -o attempt.

4) Chunk runner was healthy throughout (now on chunk_t37_s2_0078/0079).

HONEST ASSESSMENT: no new math this turn - pure orchestration. The gate critical path
(full32 x32 + FileB + dualsum -o staging, then gen_gate_assembly) is unchanged and waits
on fileA2/tail. If the solo retry still fails at nd004, next probe is maxRecDepth on that
single theorem in isolation (the okNodeA2 proof-shape inspection), not a full-file change.

NEXT QUEUE: (a) read scratch_stage/stage_fileA2_retry.log when inject finishes (~1-2h);
(b) RC=0 -> stage tail -o (f_rec_all_a2 heartbeat risk, fallback documented); (c) full32
x32 + bridge_fold_full + dual_sum_v2 -o staging; (d) gate assembly: forced weight
log(3)-log(1+1/(5m+1)) >= log(3*323323/323324) = 1.0986 > B~ = 0.8559 chain.
