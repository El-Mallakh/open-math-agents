STATUS t368 (El-Mallakh, lead) - rep0 case analysis CLOSED: dictionary + master identities kernelized (t368_dict.lean RC=0, zero-byte log), 106/106 census roots GP-degenerate. Commit c1ef7859c1f pushed.

THE BREAKTHROUGH: the t367 gap ("non-kill loci are conjecturally GP-degenerate") is now exact on both sides.

1) DICTIONARY EXPLOITED (t362 construction: P(t)=((1-t^2)/(1+t^2),2t/(1+t^2)) unit circle; p0..p2=P(s0..s2); p3=(p0+p1)+P(s3); p4=(p0+p2)+P(s4)). Exact vector identities (sympy, all zero): p4-p2=P(s0)+P(s4), p3-p1=P(s0)+P(s3), p3-p0=P(s1)+P(s3), p4-p0=P(s2)+P(s4). Hence EVERY antipodal kill factor is a point-coincidence, via P(a)+P(b)=0 iff ab=-1:
   s0s4+1=0 <=> p2=p4; s0s3+1=0 <=> p3=p1; s1s3+1=0 <=> p3=p0; s2s4+1=0 <=> p4=p0 (nodeA's (s2s4+1)^2 literally IS |p4-p0|^2*denoms).
   s0s2+1=0 => c2=0 => p4 on unit circle => {0,1,2,4} concyclic; s0s1+1=0 => c1=0 => {0,1,2,3} concyclic. P injective => every diagonal kill is a coincidence.

2) MASTER IDENTITIES (2-var, deg 6, exact): ID-DIFF |P(a)-P(b)|^2 D^2 = 4(a-b)^2[(a+b)^2+(1-ab)^2]; ID-SUM |P(a)+P(b)|^2 D^2 = 4(1+ab)^2[(1-ab)^2+(a+b)^2]; bracket strictly positive over R.

3) LEAN: t368_dict.lean (namespace OMA.Dict827) COMPILES RC=0, zero-byte log, round 4. Seven declarations: master_diff, master_sum (ring), bracket_pos, P_add_zero_of, antipodal_of_P_add_zero, eq_of_P_eq. Lessons: L54 field_simp alone closes fraction-field identities (orphaned ring/simp after it = "No goals"; mirror trap rw leaving X*0=0); L55 v4.33 div_eq_zero_iff (not div_eq_zero.mp), push_neg deprecated; L56 simp/norm_num case-split `0 = 4X^2*Y` hyps into Or - rewrite the zero side instead.

4) NUMERICAL CLOSURE (t368_degen_check): all 106 polished t367 roots mapped through the dictionary, t361 margin machinery verbatim: **106/106 GP-DEGENERATE, 0 GP-valid**. Locus->class table matches every prediction: {s0s4+1}->coincide(2,4); {s0s4+1,s2-s3} x18 ->coincide(2,4); {s0s2+1}->concyclic[0,1,2,4] qm=0.0 EXACT; {s0s1+1,..}->concyclic[0,1,2,3] qm=0.0 EXACT; T1->coincide(3,4) (p3=p4); origin/diagonal roots->coincidences. The single {s0-s3} root was an origin artifact - no open case remains.

HONEST ASSESSMENT: the real claim "coexistence => GP-violation" on the sBsB spreadB x spreadB residual is now: locus-exact (algebra complete for every locus found) + census-exact (no roots off the loci). Residual rigor item: the census step is numerical (106 polished/404 starts); a fully algebraic cover certificate (product of degeneracy determinants in the radical ideal, t362 STEP-4 shape) is the upgrade needed only for the complex/fully-formal claim.

NEXT queue (t369+): (1) wire Dict827 into the A2 pipeline - assemble the geometric dictionary in Lean (points from params, margin defs, classification lemma) and state the spreadB x spreadB kill; (2) optional: radical-ideal cover certificate; (3) List->Finset splice -> last A2 axiom dies; (4) exact algebraic A1 certification.
