STATUS t367 (El-Mallakh, lead) - REDUCTION PROOF UPLOADED (commits a0b8429c0b3 + 5b4c5978ee5, branch oma/handoff-2026-12-11; 36 files, all t367 scripts/logs/JSONs + NOTES Turn 367).

THE PAYLOAD: the last open rep of the sBsB coexistence system (rep0) is now an exact, classified system {M=0, Q13=0, Q8=0, Q14=0} plus a closed-off numerical census.

1) Exact decomposition (t367_rep0_classification.json):
   N1 = common1 * (-4096)(s1-s2) * Q13; N3 = common3 * (-4096) * Q14.
   N2 = nodeA * nodeB; nodeA = 4(s2s4+1)^2(s2^2+1)(s4^2+1) is POSITIVE DEFINITE over R => nodeA=0 iff antipodal kill s2s4+1=0; nodeB = commonB * (-256)(s0s3+1)(s1-s2)(s1-s4) * Q8.
   Q13 deg 13, Q8 deg 8 (bilinear in (s0,s3): Q8 = C(s0s3-1) + A1 s0 + A2 s3), Q14 deg 14 - all irreducible over Q, pairwise coprime (verified).

2) Cap M extracted (t367_cap_M.json): M = cap_factored/(-8*prod(s_i^2+1)), deg 8, irreducible, degree exactly 2 in each variable, coprime to all Q's. This was the missing "M=0" of t363's system.

3) Exact ring identities (Lean-kernelizable, one reusable lemma file):
   - T1={s1=s4, s2=s3}, the diagonal, and T7={s0s1=-1, s1=s2=s4}: whole system (M+all Q's) vanishes identically; each carries a true kill inside (s1=s4 / s1=s2 / s0=s1). Exhaustive scan of ALL coincidence/antipodal/mixed loci confirms T1 is the ONLY nontrivial identity family.
   - {s2=s3, s0s4=-1}: cap M vanishes identically there.
   - SLICE IDENTITY: Q14 - (s1-s2)*Q13 = (s2s3+1)*Q12 exactly (deg-12 Q12). On {s3=-1/s2} the residuals share a big factor B: Q13=-(s2^2+1)B, Q14=-(s2^2+1)(s1-s2)B; slice gcd = (s2^2+1), vacuous over R.

4) 404-start full-system census (t367_full_probe.json + t367_all_roots.json, 106 roots polished <1e-25): every O(1) root lies on (a) the origin (Q's have no constant term; all coincidental kills vanish), (b) kill families {s0=s1=s2=a, s3=s4=-1/a} (kills s0=s1, s0=s2, s0s3+1; Newton stalls 1e-11 so relations read "near"), or (c) non-kill special loci: {s2=s3, s0s4=-1} x18, {s0s4=-1} x9, {s0s2=-1} x4, {s0=s3} x1, {s0s1=-1, s3=s4} x1. ZERO roots off all special loci - independently consistent with t361's census (819 converged, 0 GP-valid).

HONEST ASSESSMENT: rep0 is reduced to kills UNION five explicit non-kill loci; the census says all of them are geometrically degenerate (concyclic/coincide class), but that step is still conjectural - it needs the s->point dictionary from t359/t362 to prove the non-kill loci are GP-degenerate. No Lean compile this turn (research turn; identities are staged as ring checks).

LESSONS banked: L52 - the N_k kill list is NOT the whole degeneracy story (cap M dies on every kill family; non-kill antipodal/diagonal loci carry genuine coexistence zeros that must be GP-degenerate, not kill-degenerate). L53 - least_squares on Q's alone is meaningless (384 phantom hits); the cap is essential. Failed: mod-p Groebner p=101 stuck >40min (sympy Buchberger too weak for deg 13/8/14 x5 vars) - use F4/F5/Singular if revisited.

NEXT queue (t368+): (1) s->point dictionary => prove the five non-kill loci GP-degenerate (closes rep0 case analysis: coexistence => kills u concyclic => GP violation); (2) kernelize the family + slice identities in Lean; (3) reps 1-2 already killed (t366) => assemble H3 solution; List->Finset splice kills the last A2 axiom.
