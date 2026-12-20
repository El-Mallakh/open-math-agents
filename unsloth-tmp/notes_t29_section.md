
## Turn t29 (2026-12-20) - WIRING BRIDGE PROVED (bandC_elimDiv, probe RC=0 in 15s) + THE TWO CEILING ROOT RUNS LAUNCHED CLAMPED (t16 queue item 4 in flight) + reduction doc written

Problem: oeis-a215486.R1.H2.R1.H2 (lease 93ca0f5f-9fba-46bc-bd79-35791e686566).

DELIVERABLES:
1. probe_bandC_elimDiv_t29.lean - RC=0 in 15 s, 877-byte log = the two inherited
   unused-binder warnings (hC/hD) and nothing else. Contents:
   (a) theorem bandC_elimDiv (m C D) (hm : 2 <= m) (hG : m-1 <= bandCG.length)
       (hC : 1 <= C) (hD : 1 <= D) (hrun : (bandC_rootRunDiv m C D).1 = true) :
       ¬ BandCSol m C D := bandCRecDiv_sound m C D (m-1) 0 39 1 1 (by omega) x3 hrun
       - byte-identical argument shape to core's bandC_elim, so every kit site
       `bandC_elim <m> <C> <D> (by decide)x4 (by native_decide)` swaps verbatim.
   (b) FIVE FIDELITY SMOKE CHECKS: the clamped root run reproduces the SHIPPED
       unclamped node counts exactly - 10 / 2 / 10 / 11 / 5 for (4,3380195,1824768),
       (4,5437705,2985984), (6,146965,82944), (9,7735,4608), (5,7356895,4105728).
       No clamp bites on those (caps <= 69), so agreement is the proof that
       bandCRecDiv is faithful to bandCRec OFF the clamp branch.
   WARNING-PARITY CHECK: the 2 warnings are inherited - core ships 26 of the same
   class (compile_bandC_core_r15.log lines 20/23/40/43/59: "Variable name `hC` is not
   explicitly referenced"), so the bridge adds no new warning class.
2. bandC_elimDiv_bigcert_t29.lean + run_bigcert_t29.sh - THE OPEN STEP, LAUNCHED
   (background task bg-dqnq9tuk, log .oma/scratch/gen/logs/bigcert_t29.log,
   result line -> RESULTS_bigcert_t29.txt):
     theorem runDiv_s1 : (bandC_rootRunDiv 7 3380195 1824768).1 = true := by native_decide
     theorem elimDiv_s1 : ¬ BandCSol 7 3380195 1824768 := bandC_elimDiv ... runDiv_s1
     theorem runDiv_s2 : (bandC_rootRunDiv 6 125067215 65691648).1 = true := by native_decide
     theorem elimDiv_s2 : ¬ BandCSol 6 125067215 65691648 := bandC_elimDiv ... runDiv_s2
   Each root run is evaluated EXACTLY ONCE (named theorem consumed by the elimination -
   no duplicate VM work; the naive `bandC_elimDiv ... (by native_decide)` form would
   have paid for the tree twice). These are the two ceiling skeletons whose UNCLAMPED
   trees are provably impossible here (t15: 20 min at 3.5 GB -> jump to ~70 GB,
   +0.5 GB/min, no plateau; 406k tree extrapolates past 200 GB on a 186 GB commit limit).
   First reading: lean at 3.3 GB / 105 s CPU - off the OOM curve, clamped as designed.
3. REDUCTION-wiring_a215486_t29.md (unsloth-tmp/, 114 lines) - the written reduction:
   claim + proof term, the three soundness facts (F1 every gap node is leaf-level;
   F2 gapCheckDiv fires exactly when the clamp bites, discharged by the shipped table
   + gapCheckDiv_sound; F3 the 14,243 certificates are kernel-proved 36/36 RC=0),
   the THREE residual obligations (R1 the two clamped runs [in flight], R2 FacTableAll
   at scale [chain stage C/D], R3 the mechanical assembly swap), and the evidence table.

CHAIN STATUS AT SECTION-WRITE (run_chain_t28.sh, bg task bg-k43tjxcb, 1h25m elapsed):
- stage A: 36/36 RC=0 (t28, 8m16s) - unchanged.
- stage B: smoke RC=0 + 24/32 facP chunks RC=0, ZERO failures, every log zero bytes;
  pace degrades with chunk size (267 s -> 1033 s), ~8 chunks left at -P 3.
- stages C/D/E fire autonomously on the gates.

NEXT QUEUE:
1. Read RESULTS_bigcert_t29.txt + gen/logs/bigcert_t29.log. RC=0 => the Band-C k=2 kit's
   last kernel-compute obstacle is GONE; do R3 (assembly swap) next.
   Non-zero / OOM => t15 "plan 2b" fallback: replace the DFS by the kernel-proven cap
   argument (bandC_okX0_false + the cap=none branch) - no tree at all.
2. Watch the chain to stage D RC=0 (FacTableAll.olean). Stage B pace means ~40 min more;
   stage C (36 parts, -P 4) and D are unmeasured - if D OOMs, compile it at -P 1 with
   the parts already staged.
3. Optional audit artifact (no soundness weight): the clamped tree's node counts, one VM
   run per skeleton, to replace the two unclamped `136133 <=` / `406107 <=` cross-checks.
4. Then the kit wiring + node PR (NOTES a215486-t6 queue item 3).

LESSON lines (banked):
- A named `theorem runDiv_s1 : ... := by native_decide` CONSUMED by the elimination is
  the only cheap shape when the evaluated tree is huge: `(by native_decide)` inline in
  the application would evaluate the SAME closed term twice (Lean does not memoize
  across proof terms).
- Clamped-DFS fidelity must be PINNED, not assumed: re-run the shipped node counts on
  five small skeletons through the patched recursor before trusting the two big runs
  (15 s total, and it is the difference between "the clamp changed the answer" and
  "the clamp only bounded a window").
- Two heavy single-process Lean jobs + a -P 3 batch coexist on this box (5 lean procs,
  ~50 GB free): the clamp keeps the big-tree footprint at ~3 GB instead of 70 GB, so
  parallelism is no longer the constraint it was at t15.
