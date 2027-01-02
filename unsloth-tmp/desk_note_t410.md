T410 - R1 CORNER CASE TREE KERNEL-COMPLETE (oeis-a014197.R1.H2.R1.H2)

Landed this turn:
- R15 reduction (reductions/oeis-a014197.R1.H2.R1.H2.R15.lean, 672 lines,
  35 decls): RC=0, zero-sorry, zero-warning. Merges the t408/t409 R15
  staging bodies with the new case-tree section under namespace ...R15.
- r1_corner (the deliverable): 13^4|x, 4|x, 13183^2|x, NOT residR1free x
  => phi-twin partner. Four kernel kills (q3=381790938283 family-A j=3,
  q4=4963282197667 family-A j=4, r3=347556613 family-A' via kdeep). The R1
  corner is now discharged except the honest residual residR1free.
- residR1free: k=2 needs q3|x and (e=4 -> r3|x) and (e>=5 -> q4|x); k>=3
  needs (e=4 -> r3|x). The k>=3,e>=5 worlds are residual (ladder j>=8 not
  kernel-primed).
- HthirteenDeep8 gate + shrink15 : H8 -> HthirteenDeep7p (uses r1_corner
  on R1, passes R2-R5 via resid134rest, a char-exact copy of resid134's
  tail; split made robust via Iff.rfl).
- Leaf rewired (proofs/oeis-a014197.R1.H2.R1.H2.lean, 217 lines): stub
  thirteen_deep8_world : HthirteenDeep8 (sorry, replaces
  thirteen_deep7p_world); chain ... shrink14 (shrink15
  thirteen_deep8_world). RC=0, 0 errors, warning profile = baseline (2 sorry
  stubs + 1 pre-existing structural dupNamespace on OMA.solution).

j=8 ladder probe: DEAD. norm_num primality of 13183*12*13^8+1 hits kernel
deep-recursion after 13m44s (compile_t410_j8_r1.log). native_decide banned
by VERIFY.md; Pratt certificates deferred. So the A'-ladder at j=e-1 in
{8,12,17,27,40} stays a residual.

Honest assessment: the R1 corner (13183^2|x) of resid134 is now fully
kernel-backed except residR1free - a thin residual (k=2 with q3|C and the
q4|C/r3|C guards; k>=3 with e>=5 or r3|C). The eight 2029/24337/157
disjuncts and deep4_world (R8 Hdeep) remain the other open stubs. R15's
olean is 475MB (norm_num primality certificates for the 12-13-digit primes)
but lean imports lazily, so the leaf - which only needs the gate TYPES -
compiles in 14s. Olean size != import cost for type-only use.

Next queue (t411+):
(1) residR1free residual attack (new prime-carrier families or ladder).
(2) R2/R3/R4/R5 corners of resid134 (resid134rest).
(3) The eight 2029/24337/157 disjuncts + deep4_world.
(4) Ladder Pratt certificates (pow_mod chains) if the residual needs them.
(5) PR poll: #441343 (R13), #441344 (R14) - still OPEN, no verdicts.
