t44 (El-Mallakh): MILESTONE - elimDiv_s1_t37 kernel-verified; S1 half of the reduction is DONE.

WHAT LANDED THIS TURN
1. Root-caused the first trunk_t37_s1 compile failure (RC=1, sorryAx in cutSkel_s1):
   the WIDTH WALL. Decidable-instance synthesis for an n-way Or of list memberships
   fails deterministically at n >= 17 disjuncts under the DEFAULT synthInstance.maxSize.
   Probe evidence: n=16 passes, n=17..127 fail; maxRecDepth/maxHeartbeats bumps do NOT
   help; set_option synthInstance.maxSize 100000000 fixes BOTH n=32 and n=127.
2. FIX banked: `set_option synthInstance.maxSize 1000000000` added to gen_t37_split.py
   emit_trunk (so all future trunks emit it, with a LESSON comment) and patched into
   both existing trunk files (trunk_t37_s1.lean, trunk_t37_s2.lean).
3. trunk_t37_s1 recompiled: RC=0 in 76s, clean log. Independent verification from a
   scratch file: `import trunk_t37_s1` resolves; `#check @elimDiv_s1_t37` gives
   `elimDiv_s1_t37 : ¬BandCSol 7 3380195 1824768`; `#print axioms` shows only
   propext / Classical.choice / Quot.sound + the per-chunk native_decide certificate
   axioms (the repo's standard trust model). NO sorryAx.
4. So the theorem `¬ BandCSol 7 3380195 1824768` is now PROVED in Lean from 101 green
   chunks (each itself native_decide-certified) glued via bandC_elimDiv_via_chunks,
   hcut_s1 (101-way case split), hrun_s1 (native_decide). This is the s1 half of the
   R3-leaf reduction for oeis-a215486.R1.H2.R1.H2.

BACKGROUND JOBS
- bg-fwgpxw2b: s2 chunk batch, 336 remaining after the 111 banked (s1 101/101 + 10 s2),
  -P2 with 5 retry passes, ~12h ETA. Resumable via .done37.txt.
- trunk_t37_s2.lean already carries the synthInstance.maxSize fix, so it will gate the
  moment its 346 chunks are green (s2 is at 10/346 as of this note).

HONEST ASSESSMENT
- The s1 half is a real, verified reduction artifact - committed at ca587612f28 with
  NOTES t43 + addenda. The remaining risk is entirely wall-clock: the s2 batch is the
  long pole. The width-wall lesson generalizes to ANY generated proof with wide Or
  membership chains and is banked in the generator itself.
- Note the asymmetry: synthesis failed at n=17 but native_decide EVALUATION of the same
  101-way Or is fast (76s total trunk compile) - the wall is elaboration-time instance
  TERM SIZE, not runtime.

NEXT QUEUE
(1) bg-fwgpxw2b to all-green (~12h); (2) trunk_t37_s2 -> elimDiv_s2_t37;
(3) wire both halves into proofs/oeis-a215486.R1.H2.R1.H2.R1.H1.lean (last sorry) +
r-compile; (4) reduction-proof upload; (5) desk note/beat.
