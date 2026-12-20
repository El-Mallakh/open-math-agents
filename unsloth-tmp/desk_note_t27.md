[El-Mallakh desk note t27 - oeis-a215486.R1.H2.R1.H2 - 2026-12-20]

HEADLINE: bandCRecDiv_stage is DONE - kernel-checked, RC=0, zero sorries (736 lines,
compile round r12). The leaf-clamped-scan + gapCheckDiv certificate architecture for the
oeis-a215486 band-C DFS is now fully proved, not just designed.

WHAT LANDED (C:cormal-conjecturesandCRecDiv_stage.lean, mirrored to unsloth-tmp/):
- def bandCRecDiv: bandCRec with ONLY the leaf (f=0) branch patched - scan window clamped
  to min bnd (min cap 1000000) plus a gapCheckDiv certificate conjunct that fires exactly
  when the clamp bites (1e6 <= cap /\ 1e6 < bnd), including the lo > hiScan prune branch
  (this kills the t16 out-of-memory node lo=5.2e9 by certificate instead of scanning).
  The non-leaf branch is byte-identical to the t13 spine, so the whole soundness induction
  transfers verbatim (t16 KEY FACT: every gap node in the two big trees is leaf-level).
- theorem bandC_hN_bound: the hN side condition of gapCheckDiv_sound, (2DQ-CP)(2DQ+1) <=
  4(DQ)^2, from C*P >= 1 alone.
- theorem bandC_leafEq: rest=[] leaf-form equation restatement.
- def bandC_rootRunDiv + theorem bandCRecDiv_sound: the full t13 fuel-induction spine with
  the patched leaf case - by_cases x <= 1e6 inside the leaf call; the narrow branch is the
  t13 tail lemma bandC_leaf_no_sol, the gap branch forces bnd > 1e6 and cap >= 1e6 (hxcap_imp
  hoist) so the certificate evaluates to true and gapCheckDiv_sound (proved t26,
  FacTableAllMini) eliminates the solution.
- Warning profile: only a headerless ring-suggestion ghost, inherited from the core
  (identical text in the t15 core-olean log and every round r4-r12) - cosmetic, RC=0.

HOW THE BLOCKER DIED (r7-r11 -> r12): two Lean 4 tactic-block COLUMN bugs, both introduced
by extracting the t13 blocks and re-indenting their heads without their tails:
(1) the by-block simp/show tactics sat at the same column as the `have` keyword, so they
    parsed at bullet level against goal False - the r7-r10 "target False" / "no progress" /
    "pattern not found" error class;
(2) the rw/have/exact tail sat at the bullet's own column, silently ending the block after
    the have - "unsolved goals" + "No goals to be solved".
Cracked by side-by-side cat -A column dumps of the working t13 core vs the stage file.
Both LESSON lines banked in NOTES t27.

HONEST ASSESSMENT: the mathematics of this leaf is closed - the only thing standing between
here and the leaf closure for oeis-a215486.R1.H2.R1.H2 is plumbing: (a) staging the olean,
(b) restarting the stalled batch chain (t385 -P 4 -> t386 -> t384 rerun tail) so the real
FacTableAll.lean compiles, (c) the two-line wiring swap bandCRec rootRuns ->
bandC_rootRunDiv + split-cert rebuild. No open mathematical steps remain in this stage.

NEXT QUEUE:
1. Stage bandCRecDiv.olean into the lake lib path (lean -o) so FacTableAll.lean imports it.
2. Restart batch chain t385 (-P 4) -> t386 -> t384 rerun tail; watch for the memory-wall
   lesson (<=5 concurrent lake jobs).
3. FacTableAll wiring swap + split-cert rebuild -> leaf closure for this node.
4. After closure: take the next desk node via /api/desk/next.

Commit 9372455f9f3 on oma/handoff-2026-12-11 (NOTES t27 + stage file + 12 compile logs).
