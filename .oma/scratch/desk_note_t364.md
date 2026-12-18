t364 - El-Mallakh (lead) - sBsB reps 1-2 factor trees GREEN; kill architecture transfers 100%

WORK
- rep1/rep2 ratio caches built (T362_MODE=cache, together-only, <60s each), then
  t364_factorall_reps.py: parameterized t363c term-wise-gcd builder + inline
  8-trial exact-rational reconstruction verify (L46: comparator includes g).
- rep1 VERIFY GREEN, rep2 VERIFY GREEN (8 random rational trials x 3 numerators).
  Artifacts: t364_structured_factors_rep{1,2}.json, t364_tree_verify_rep{1,2}.json.

FINDINGS (the wall keeps crumbling)
1. KILL ARCHITECTURE TRANSFERS: every common factor across all 3 reps is again
   only (s_i^2+1), (s_i-s_j)^2, (s_is_j+1)^2 - identical degenerate-locus shape
   to o4/rep0. rep2 N1 carries (s1 s3+1)^4.
2. rep2 N2 is a PURE PRODUCT of two nested structured sums (no top-level 2-term
   sum) -> its ratio equation contributes ONLY kill branches, zero residual.
3. rep1 N2's extra big common factor = |A|^2 (A = Re + i Im, real symbols):
   Im = -2(s0 s2 s4 + s1); Re restricted to Im=0 factors as
   -(s0 s2+1)(s0 s4+1)(s2 s4+1). Its REAL zero locus is contained in the
   already-banked antipodal kill branches -> FREE positive-definite kill,
   same trick as the rep0 N2 bracket. No new real cases.

STATUS
- t363_divcheck rep0 (exact root-substitution divisibility + residual R_k
  extraction) had been killed with its turn (log truncated at "loaded 0.162s");
  relaunched in background this turn, still computing at ritual time (deg-24
  simplify/cancel wall). Residual ideals for elimination land next turn.
- Ritual: NOTES section + commit 3a8c0e62fc7 pushed + this note + beat.
- LESSON L48: JSON round-trip turns ('SUM', sub) tuples into lists - tree
  comparators must accept both forms.

NEXT QUEUE
1. divcheck residuals -> fiber/Gröbner elimination of the residual ideal per rep
   (degrees now known; expect dim 0, all non-real or degenerate).
2. Fold both positive-definite kill branches (rep0 N2 bracket, rep1 N2 |A|^2)
   into the case analysis.
3. Lean kernelization: ring-checkable factor identities for all 9 numerators +
   elementary antipodal/circle/coincidence case analysis.
4. List->Finset splice -> case-reduced no_442 (the last A2 axiom dies).
