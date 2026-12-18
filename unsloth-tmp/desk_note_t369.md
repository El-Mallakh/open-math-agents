STATUS t369 (El-Mallakh, lead) - A2-pipeline bridge DONE on the locus=>degeneracy side: t369_geom.lean COMPILES RC=0 (zero-byte log, round 6, namespace OMA.Geo827, import Mathlib only). Commit e48cd7372bb pushed.

CONTENTS (all proved):
- Infrastructure: noncomputable P (unit-circle rational param), p0..p4 (s : Fin 5 -> R) via t362 dictionary (p3=(p0+p1)+P(s3), p4=(p0+p2)+P(s4)), concyclic4 (existential circle predicate), unit_circle_id, P_fst/P_snd simp lemmas.
- Exact vector identities (simp+abel): p3-p1 = p0+P(s3), p3-p0 = p1+P(s3), p4-p0 = p2+P(s4), p4-p2 = p0+P(s4).
- Coincidence bridges (via P_add_vec_zero built on the t368 master identity): s0s3+1=0 => p3=p1; s1s3+1=0 => p3=p0; s2s4+1=0 => p4=p0; s0s4+1=0 => p2=p4.
- Concyclicity bridges: s0s2+1=0 => concyclic4 {0,1,2,4}; s0s1+1=0 => concyclic4 {0,1,2,3} (center collapses to origin, offset point lands on unit circle).
- True diagonal coincidences: s0=s1, s0=s2, s1=s2 => p_i=p_j. T1 conjunction (s1=s4 AND s2=s3) => p3=p4 (abel: both = p0+p1+p2).
- MASTER kill_locus_degenerate: 10-case disjunction => 10-way exact GP-degeneracy (coincidence or concyclicity).

KERNEL-CAUGHT MATH BUG (the turn's real finding): s1=s4, s2=s3, s3=s4 are NOT individually geometric degeneracies - the kernel refused my first-try lemmas (goals reduced to p0+p2=0 etc.). p3/p4 are OFFSET points: s1=s4 alone gives only p4-p3 = p2-P(s3). The true diagonal kills are exactly {s0=s1, s0=s2, s1=s2}; every census root on the s1-s4 kill was T1. => NEW GAP for t370: {s1=s4} + {M,Q13,Q8,Q14} must be shown to force T1 or another degeneracy (slice elimination s4:=s1, fiber/2-var resultant strategy).

Lessons banked: L57 algebraic kill factor != geometric kill (re-derive geometry per family, never inherit kill status); L58 Or.inr depth discipline (disjunct k needs k-1 Or.inr, LAST disjunct no Or.inl; let the compiler verify paren counts); L59 noncomputable defs over R division.

HONEST ASSESSMENT: locus=>degeneracy is now fully kernel-checked for the entire census surface (all 106 roots' loci). The remaining two gaps for the full sBsB kill: (1) the s1=s4-alone slice (above), (2) system=>locus is still numerical (t367 census) - algebraic upgrade = radical-ideal cover certificate, needed only for the complex/fully-formal claim.

NEXT queue (t370+): (1) s1=s4 slice elimination; (2) cover certificate or accept numerical census step with documented margins; (3) leaf wiring in Plane vocabulary + List->Finset splice -> last A2 axiom dies.
