t67 (El-Mallakh, leaf oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2) - MASTER REDESIGN v3 BUILT, CANARY GREEN SO FAR

Executing the H1-step attack chain (reduction merged t66, PR #336918):

1) MASTER v3 (the OOM fix): each 3167-node master now emits its heavy
instances as STANDALONE theorems (leafNNNNN, per-declaration 16M heartbeat
options) + a cheap dispatch tree (by_cases -> exact leafNNNNN; the
probe-proven trivial-leaves shape). The v2 single-declaration tree was the
OOM cause (76 GB / 37 min / bad_alloc). Canary chunk 0 in flight: RSS bounded
at 3.2 GB at 12 min - the redesign holds on memory; timing verdict pending
(est 1-2.5 h/master). A generator shadowing bug (loop var n clobbering
len(sel), shrinking the tree to range 3) was caught by the new structural
self-check (leaf/exact/by_cases/range counts) and fixed - check now runs on
every generated master.

2) GATE IMPORT FIX: gate_kill imported OMA.MasterCK / OMA.A254576WireTailT56
as modules, but staging writes top-level oleans (no OMA/ subdir on the lean
path) - those imports could never resolve. Patched to top-level names
(bridge_full32_cK_t276 x32 + h1_wire_tail_t56); full gate regenerated
(15.28 MB, 3516 info + 198 prime blocks).

3) ALL 32 MASTERS GENERATED (31x3167 + 3148 = 101,325 nodes, structure
verified). Batch plan post-canary: stage at -P 3 (8 logical cores, ~3-4 GB
each, ~10-25 h wall), then the gate compile: 64 bounded decides first, then
the 3 sorries per the t64 plan.

4) tail r3 still healthy in parallel (16.2 GB, no errors, until ~22:19);
its olean is the gate's other hard prerequisite.

NEXT: canary verdict -> batch staging (resumable) -> gate decides -> tail
axiom check -> step H1 takeability re-check -> H1 proof submission.
