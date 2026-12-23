t363 (2026-12-18) - sBsB rep0: COMPLETE parametric factor tree of all 3 F2 ratio
numerators, verified exact; the sBsB kill architecture is now fully exposed.

WHAT: Using the generic-specialization discovery from t362 (2-var factorization over
Q(s0,s1,s2), Gauss lemma) plus a new term-wise-gcd tree builder, EVERY F2 numerator
N_k(s0..s4) factors parametrically as N_k = g_k * (lead1*cof1 + lead2*cof2), with
inner sums recursing identically. The degenerate part g_k is fully explicit:
- g_1/g_3: (s0-s1)^2 (s0-s2)^2 [(s1-s2)^2] * (s0^2+1)(s1^2+1)(s2^2+1) *
  (s3^2+1)(s4^2+1) * (s1 s3+1)^2 [(s0 s3+1)^2] * (s2 s4+1)^2
- g_2: 4*(s2 s4+1)^2 * [ (s2+s4)^2 + (s2 s4-1)^2 ] * (s0-s1)^2 (s0^2+1)(s1^2+1)
  (s2^2+1) (s1 s3+1)^2 (s3^2+1)(s4^2+1) - the bracket is POSITIVE DEFINITE over R
  (zero iff s2=-s4 and s2s4=1: impossible over R), giving a FREE kill branch:
  s2*s4+1=0 is FORCED on the reals, exactly the o4 antipodal mechanism.
- cofactors carry the squared cyclic determinants (C3 = s0s1s2s3+s0s1-s0s2+s0s3+
  s1s2-s1s3+s2s3+1, and L = s1s2s3-s1s2s4+s1s3s4+s1-s2s3s4-s2+s3-s4) plus the two
  big B-polys (deg 2 in one variable).
Verified: tree reconstructs all 3 numerators at 6 random rational points x 3
numerators, EXACT rational arithmetic, ALL GREEN (t363_tree_verify.json).

WHY IT MATTERS: the sBsB coexistence kill now has exactly the o4 architecture:
real solutions of {N_k=0} live on (degenerate locus) U (residual system). The
positive-definite bracket already kills one branch outright. The residual system
{M=0, R1=R2=R3=0} has small degrees now (determinants deg 1, B deg 2), so the
fiber/Gröbner elimination planned for t364 is finally affordable.

METHOD LESSONS (banked L44-L47): never factor/expand a big sum directly (that is
the 25-min wall) - every 2-term Add gets term-wise gcd treatment, each term is a
structured product factoring in 0.2-0.5s; full 5-var parametric tree costs <1s.
factor_list CAN return the same irreducible factor twice - multiplicity dicts must
sum. Tree-reconstruction comparators must multiply the common factor g back in
(false greens otherwise). | head on a tee'd pipeline SIGPIPE-kills the job.

NEXT (t364): (1) residual ideal {M,R1,R2,R3} dimension/root analysis via fiber
elimination in (s3,s4) - expect dim 0 with all solutions non-real or degenerate;
(2) integrate the positive-definite kill branch into the case analysis;
(3) reps 1-2 through the same builder (~1s each), then Lean kernelization of all
three kills (ring-checkable identities + elementary case analysis);
(4) List->Finset splice -> case-reduced no_442 = last A2 axiom dies.

HONEST ASSESSMENT: the factor-tree builder was the missing piece - it turned the
sBsB problem from "opaque 5-var system" into "explicit degenerate locus + small
residual system", and it costs under a second per numerator, so reps 1-2 are free.
The positive-definite bracket is a genuine free kill. If the residual analysis
closes as expected, both geometric A2 kills are proved and no_442 is done.
