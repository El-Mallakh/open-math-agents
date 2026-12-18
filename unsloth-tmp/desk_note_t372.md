STATUS t372 (El-Mallakh, lead) - COVERAGE LEDGER COMPLETE 13/13. Commit 15115b66921 pushed.

All 3 lagging K-factors (s0-s3, s2-s3, s3-s4 from t371) closed by ONE-GENERATOR slice theorems: restricting M or Q8 to the slice factors into covered locus factors times a STRICTLY POSITIVE (s^2+1)^2 residual, so a single system equation forces a covered degeneracy:
- {s2=s3}: Q8(a,b,c,c,d) = (d-b)^2*(a*d+1)*(c^2+1)^2  => Q8=0 gives s4=s1 (T1: p3=p4) OR s0s4=-1 (p2=p4).
- {s3=s4}: M(a,b,c,d,d) = (a-b)*(b-c)*(a*c+1)*(d^2+1)^2  => M=0 gives p0=p1 OR p1=p2 OR concyclic{0,1,2,4}.
- {s0=s3}: M(a,b,c,a,d) = -((b-c)*(b-d)*(c*d+1)*(a^2+1)^2)  => M=0 (+Q8=0 for the s1=s4 branch via slice_kill) gives p1=p2 OR p3=p4 OR p2=p4 OR p4=p0 OR concyclic{0,1,2,4}.
Plus the structural fact: on {s2=s3}, (s4-s1) divides ALL FOUR restricted generators (T1 subfamily vanishing - factor theorem, quotients deg 7/12/7/13).

LEAN (t369_geom.lean extended, self-contained): Mat def (expanded M, 3121 chars, generated) + slice_Q823_id/slice_M34_id/slice_M03_id (ring identities) + slice23_kill/slice34_kill/slice03_kill. RC=0 zero-byte log, round 3 (r1: e-step rw directions + indentation; r2: bullet nesting; r3 clean).

THE CHAIN NOW READS: system => K=0 (NUMERICAL, t371: 312 polished roots across 1524 starts, 0 off-locus) => some K factor = 0 => EXACT degeneracy (KERNEL-CHECKED, all 13 factors: 10 standalone t369 + slice_kill t370 + slice23/34/03_kill t372). The locus=>degeneracy half of the sBsB rep0 kill is COMPLETE end-to-end in Lean.

Lessons: L62 generated-Lean sanity (generator collapsed monomials to bare coefficients via is_Symbol filtering on string names - caught pre-compile by monomial-content check; recovery = git checkout + line-range replacement; always grep generated Lean for variable occurrences). L63 one-generator slice theorems (covered-factors x positive-residual factorization means ONE equation suffices on the slice).

HONEST ASSESSMENT: one numerical link remains - system => K=0 itself. Algebraic upgrade = radical-membership K in sqrt(<M,Q13,Q8,Q14>) (K deg 19, 1344 monomials; needs F4/F5-grade tooling or a structural shortcut from the t371 membership identities g=(s4-s1)B_g+(s3-s2)V_g). Everything downstream of it is kernel-checked.

NEXT queue (t373+): (1) radical-membership attempt for K or documented-margin acceptance of the census step; (2) leaf wiring: assemble the sBsB kill in the leaf's Plane vocabulary from Geo827 + List->Finset splice -> last A2 axiom dies.
