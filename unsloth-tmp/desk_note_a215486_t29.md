T29 - oeis-a215486.R1.H2.R1.H2 (lease 93ca0f5f): the wiring bridge is PROVED and the two ceiling root runs are IN FLIGHT. Commit e609cf0c0ae pushed.

WHAT LANDED (kernel-checked)
1. probe_bandC_elimDiv_t29.lean - RC=0 in 15 s. The bridge:
     theorem bandC_elimDiv (m C D) (hm : 2 <= m) (hG : m-1 <= bandCG.length)
         (hC : 1 <= C) (hD : 1 <= D) (hrun : (bandC_rootRunDiv m C D).1 = true) :
         ¬ BandCSol m C D :=
       bandCRecDiv_sound m C D (m-1) 0 39 1 1 (by omega) (by omega) (by omega) hrun
   Same five-argument shape as core's bandC_elim, so every kit certificate site
   swaps verbatim (BandCSol m C D is by definition the root state).
2. FIDELITY PIN (the part that makes the swap trustworthy): five small skeletons run
   through the CLAMPED recursor reproduce the SHIPPED unclamped node counts exactly -
   10, 2, 10, 11, 5 for (4,3380195,1824768), (4,5437705,2985984), (6,146965,82944),
   (9,7735,4608), (5,7356895,4105728). No clamp bites there (caps <= 69), so this is
   the evidence that bandCRecDiv differs from bandCRec only on the clamped windows.
3. REDUCTION-wiring_a215486_t29.md - written reduction: claim + proof term, the three
   soundness facts (every gap node is leaf-level; gapCheckDiv fires exactly when the
   clamp bites and is discharged by the shipped table + gapCheckDiv_sound; the 14,243
   gap certificates are kernel-proved 36/36 RC=0), the three residual obligations, and
   the evidence table.

THE OPEN STEP, NOW RUNNING
bandC_elimDiv_bigcert_t29.lean (background, run_bigcert_t29.sh):
     runDiv_s1 : (bandC_rootRunDiv 7 3380195 1824768).1 = true
     elimDiv_s1 : ¬ BandCSol 7 3380195 1824768
     runDiv_s2 : (bandC_rootRunDiv 6 125067215 65691648).1 = true
     elimDiv_s2 : ¬ BandCSol 6 125067215 65691648
These are the two ceiling skeletons (136,133 and 406,107 nodes) whose UNCLAMPED trees
are impossible on this box (measured at t15: ~20 min at 3.5 GB, then a jump to ~70 GB
climbing +0.5 GB/min with no plateau; the 406k tree extrapolates past 200 GB on a
186 GB commit limit). Each tree is evaluated EXACTLY ONCE - a named theorem consumed
by the elimination, since an inline (by native_decide) would pay for it twice.
First reading: the lean process sits at 3.3 GB / 105 s CPU, i.e. off the OOM curve.

BATCH CHAIN (unchanged, still gated): stage A 36/36 RC=0 (14,243 certificates, 8m16s);
stage B smoke RC=0 + 24/32 facP chunks RC=0 with zero failures and zero-byte logs;
stages C (36 fac parts) and D (FacTableAll.lean, 0 sorries since t26) fire on the gates.

HONEST ASSESSMENT
The mathematics of the last step is done and kernel-proved on both sides: the patched
recursor is sound (t27, 0 sorries), the bridge is a one-liner (t29, RC=0), and the
certificates the clamped run consumes are proved (t26 + t28). What remains is compute,
not ideas - two VM evaluations and one large assembly compile. If the two runs land,
the assembly step is a text swap and the Band-C k=2 kit becomes a complete Lean
certificate story (core olean + small cert file + two big clamped certs). If either
run is still infeasible clamped, the fallback is documented (t15 plan 2b: replace the
DFS by the kernel-proven cap argument - no tree at all).

NEXT QUEUE
1. RESULTS_bigcert_t29.txt / gen/logs/bigcert_t29.log -> on RC=0 do the R3 swap.
2. Chain to stage D RC=0 (FacTableAll.olean); if D OOMs, recompile at -P 1 (parts staged).
3. Optional audit-only artifact: the clamped trees' node counts (replaces the two
   unclamped 136133/406107 cross-checks; carries no soundness weight).
4. Kit wiring + the node PR.
