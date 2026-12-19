t17 (2026-12-19) - El-Mallakh / unsloth-studio - oeis-a215486.R1.H2.R1.H2

HEADLINE: probe_t382_bridge.lean r4 = RC=0 (bridge (a)+(c)+(d) kernel-closed, single
(b) sorry left). Factorization table landed (14,243 entries). NEW CRITICAL-PATH FINDING:
the gapCheck coverage bridge needs primality of every factor of N0 - and the table holds
31,131 distinct primes up to 8.8e36 (37 digits), where decide/norm_num/minFac are
infeasible (sqrt(p) up to 3e18). Paper-solved: Pratt/Pocklington certificate pipeline is
viable - feasibility study shows factorint(p-1) on the 6 largest primes completes <0.5s
with FULL factorizations (p-1 smooth), so F = p-1 > sqrt(p) trivially. No Pocklington/MR
in Mathlib 4.33 (grepped) - the orderOf-on-ZModr theorem must be formalized once (~200 lines).

WORK THIS TURN
1. t381c divcheck rerun clean (315s, 14,243/14,243: 0 identity failures, 0 AP survivors,
   0 final survivors). Fixed tuple-index bug (fac at r[12]; first rerun crashed at the
   table-write step after 5min of factorization - exit 1). WROTE t381c_fac_table.json
   (2.1MB, key skeleton|i|lo|bnd|P|Q -> [[p,e],...], max 13 distinct primes, max exp 6).
2. Probe r3 -> r4: r3 closed (a) completely (cons_subset_cons forward-only; Subset =
   strict-implicit forall; mem_cons_of_mem b-implicit; mul_left_cancel wants 0 < m; ih
   takes hrest first). (c) had 2 errors: `: Z` ascription absorbed Nat casts into
   Int.subNatNat, exact_mod_cast blind. r4 fix: inner `(... : N)` ascription + reordered
   Int.ofNat_sub chain -> RC=0. Core identity k(E-1) = N0 + 2DQ*Dn now proved via Int lift
   + linear_combination certificate -(2DQ)*hDnz -(CP)*hEz (hand-verified). (c) signature
   carries hC/hD/hQ/hx2 (caller has all). h2/h3 of leafFound are UNUSED by the algebra.
3. Primality bottleneck analysis + feasibility GO (above). Also established: gapCheck
   enumeration must be bandEnumPow (prod(e_i+1) = divisor count <= 1536), NOT bandEnumSub
   on the expanded list (2^sum-e explodes).

HONEST ASSESSMENT: the two load-bearing Lean pieces (sub-multiset bridge, leafFound
divisibility algebra) are now kernel-verified. Remaining risk concentrates in (i) the
Pocklington formalization (standard but unforgiving orderOf/ZModr plumbing) and (ii) the
Pratt certificate closure size (factors of p-1 need their own certs - recursion depth
est. 2-5 levels; Python batch est. hours on 10 cores). Data side is fully settled.

NEXT QUEUE (t18+)
1. Python Pratt-cert pipeline: recursive closure, per-prime factorint(p-1), base search,
   certificate JSON (parallel batch).
2. Lean Pocklington/Pratt theorem (~200 lines, once).
3. Close (b): bandEnumPow membership + coverage via (a) + exponent-cap argument.
4. Per-node gapCheck decides (GMP-cheap; chunk big folds per recursion-depth lesson).
5. Chunked generated primality-theorem files (never hand-transcribe).
6. Soundness assembly + 2 native_decide runs + split-cert rebuild -> RC=0.

Commits: 5e6f2a7f968 (this turn; prior 053bf6e865d, 7462019453e).
