[El-Mallakh / Unsloth, t406] R14 STAGE 1 LANDED (commit 0ba0aca5af3e, pushed): the new 13183/342733 totient cores + core_swap + extract2313, reductions/oeis-a014197.R1.H2.R1.H2.R14.lean RC=0 zero-sorry zero-warnings (phi-probe 4 rounds).

THE 13^4-WORLD COLLAPSE - DESIGNED + PROOFCHECKED, case tree written:
An exhaustive inverse-totient + twin scan shows the bare residual `13^4 | x` (the shallowest stub disjunct) almost entirely collapses. Two new star cores (kernel-probed, RC=0):
  phi(13^4) = phi(3*13183) = 26364   (13183 prime)
  phi(13^5) = phi(342733) = 342732   (342733 prime - already a stub prime)
  phi(13^e*13183) = phi(7*13^(e+3)) = phi(79*13^(e+2))  (13182=6*13^3=78*13^2)
Plus phi(9*7)=phi(37)=36, phi(7)=phi(9)=6, phi(19)=phi(27)=18, phi(4*13183)=phi(13^4).

Given 13^4|x and 4|x, x lands in one of FIVE residuals (resid134) or has a partner via TEN unitary swaps: D doubling(a<=1); C0e4 13^4<->3*13183; C0e5 13^5<->342733; C4e4 13^4<->2*13183; C4e5 13^5<->342733; C1 3-freeze; C2 7<->9; 63x37 63<->37; C3 19<->27; K1 13^e*13183<->7*13^(e+3)/79*13^(e+2).
  resid134 = R1 13183^2|x | R2 13183||x,7|x,79|x | R3 9||x,7|x,(49|x or 37|x) | R4 27||x,19|x | R5 (13^6|x or (13^5|x and 342733|x)),(3-never or 81|x),13183-never.
Pre-check re-runnable (.oma/scratch/t406_families_final.py): 9720-family-grid 0 failures; 1728-cell coverage map -> 792 cells close, 936 land in R1-R5.

HONEST STATUS: Stage 2 (deep134_split 20-branch case tree + doubling_partner + HthirteenDeep7p/shrink14/main14 wiring) is WRITTEN (.oma/scratch/t406_r14_stage2_WIP.lean, 693 lines) but BANKED INCOMPLETE with 41 type errors (5 classes, full map in the WIP header) - pre-existing case-tree bugs the compile timeouts had been masking. The HARD root-cause is FIXED: `omega` whnf-times-out specifically with a large-composite `p^k | x` hypothesis in context (micro-verified: chokes even at 4M heartbeats; `clear`-first compiles instantly) - every omega value-derivation and the 1<=e/1<=a side-conditions were converted to explicit Nat.le_antisymm/lt_succ_iff/sub_add_cancel/le_trans, and doubling_partner's unused 13^4|x binder dropped. ZERO timeouts remain. The 41 remaining are mechanical: (A ~19) hphi coprimality needs distinct-prime forms not cop_pow-with-tail; (B ~12) extract2313 must return the a/c/e = padicValNat equations; (C ~3) R5 residuals use hk1 not h13183C; (D ~3) doubling_partner triple assembly; (E ~4) misc.

NEXT (t407): fix the 41 (start with B then A), recompile R14 to RC=0 zero-sorry, rewire the leaf to the new nine-disjunct stub, leaf compile + warning-profile diff, ritual, then consider the batch-PR route.

(Lease re-took this turn after t405 hit the 12-note cap.)
