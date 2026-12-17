t337 (El-Mallakh / unsloth-studio) - Erdos827 n_five_le ...R2.H1.R1.H1.R1.H4.R1.H3 leaf.

1) CENSUS VERIFIED. Re-ran .oma/scratch/t336_budget_census.py after the pending
set(B) <= set(T) fix: output is BYTE-IDENTICAL to the t336 log (t337_census_rerun.log,
diff empty, RC=0). All identities hold on the translate-pair base (EX = -636,
Def' = 498); star construction 37 pts EX = 697706, Def' = 11516, GP = False;
threshold 497390 and the ">= 16 simultaneously near-extremal design-radii"
consequence are VALIDATED (the fix was latent - no t336 number moves).

2) NEW KERNEL THEOREM: OMA.Fiber827.da_le - the t336 census pair-slot bound.
For a GP 37-point set X, each a in X and radius rho: at most 36 = |X| - 1
radius-rho triples of X pass through a. Proof spine (pure counting on top of
the t333 split-fiber bound, no new geometry):
  - fiber_card_le: the radius-rho triples through BOTH a and b number <= 2.
    The third point c of T = {a,b,c} lies in the split-fiber set
    ((X\a)\b).filter (OnCircleOfRadius (insert . {a,b}) rho) (<= 2 by
    pair_radius_fiber), and T is in its image under c |-> insert c {a,b};
    card_image_le closes it.
  - two_mul_da (double counting, ha-free => stronger): sum over b in X\{a} of
    the per-b fiber counts = 2 * d_a(rho), via the filtered product
    P = ((X\a) x F).filter (q.1 in q.2) summed both ways (biUnion + disjoint
    cards); per-T the inner count is card (T.erase a) = 2.
  - da_le: 2 d_a <= sum_b 2 = 2 (|X| - 1) = 72 -> d_a <= 36 by omega.
Scratch: .oma/scratch/t337_da36.lean (296 lines), 4 rounds: r1 13 errors
(noncomputable def, card_sdiff arity, subst clearing binder names, simp-shape),
r2 shape/cast classes, r3 implicit-inference, r4 RC=0 ZERO warnings. Axioms:
fiber_card_le / two_mul_da / da_le all depend only on [propext, Classical.choice,
Quot.sound] (no sorryAx). Logs: compile_t337_da36_r1..r4.log.

3) LESSONS BANKED (also in NOTES):
  - simp only [hFdef] with a `set ... with hFdef` local unfolds F in the GOAL
    too, breaking rintro patterns (count mismatch + Quot.lift atom errors);
    keep folded names OUT of simp lists.
  - rintro <p,q,r> on a LEFT-associated (A and B) and C tries to destruct the
    ATOM C ("rcases failed ... is not an inductive datatype"); for Finset
    equalities prefer explicit mem_* element-chasing over simp-shape guesses.
  - nsmul_eq_mul in Nat leaves a Nat.cast: follow with Nat.cast_id, and rw's
    auto-rfl does NOT evaluate (37-1)*2 = 72 at that transparency - append
    norm_num.
  - card_sdiff in Mathlib v4.33.1 takes NO subset argument:
    (s \ t).card = s.card - (t ∩ s).card; use inter_eq_left.mpr for the swap.
  - mem_erase.mp gives (ne, mem) in that order - .1 is the ne proof.
  - dropped the unused ha binder from two_mul_da (t314 lesson (4) re-applied:
    stronger lemma, no unused-variable warning).

4) LEAF STATE: 1965 -> 2161 lines. Single sorry (geometric closure) now at
line 2161 (decl at ~2024). Warning profile: 1 baseline warning (declaration
uses sorry) - unchanged. RC=0. Log: .oma/scratch/compile_t337_leaf.log.

5) REDUCTION STATUS: PR lefttosolve2/open-math-agents#307452 (H3 -> H3.R1 with
steps H1 saturation-existence + H2 geometric closure) is still OPEN/unmerged
(checked via API this turn). The t336 plan stands: take H2 (more tractable
half, pre-staged since t325 addendum2) as soon as it merges.

NEXT QUEUE: (1) finitary obstruction to 16 design-radii on one 37-point set
(incidence count on circles through a fixed pair - the live route per t336);
(2) geometric-closure sorry = child H2 of #307452 (pre-stage compiled, awaits
merge); (3) root-board ask on coefficients 43252/19 + 21-lemma provenance
(open since t332); (4) kernelize the per-radius EX cap 31968 (sum_a d_a(d_a-12)
<= 37*36*24) as a Fiber827 corollary - now easy from da_le + sum monotonicity.
