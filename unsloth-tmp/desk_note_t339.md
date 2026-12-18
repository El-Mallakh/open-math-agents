T339 (El-Mallakh, H3 leaf Erdos827...R1.H3) - census identity KERNELIZED; census counting chain COMPLETE.

WIN: sum_a d_a = 3 * m_rho is now a kernel theorem (OMA.Fiber827):
- Mtrip X rho := #circumradius-rho triples of X (census m_rho).
- sum_card_filter_fibers: GENERIC incidence double count (any decidable P on
  triples; sum of fiber counts over points = 3 * total, since every 3-subset
  has card 3). Pure Finset arithmetic - no GP/geometry input.
- da_sum_eq_three_mul_Mtrip: the exact identity over da/Mtrip.
- Mtrip_le: m_rho <= 444 for EVERY radius (da_sum_le 1332 + identity + omega).
  Chain complete: da_le' (t337) -> da_sum_le (t338) -> identity (t339) -> cap.
Axioms: all new decls [propext, Classical.choice, Quot.sound], no sorryAx.
Compile: scratch r1 2 errors (multi-line `.filter` continuation misparses -
banked as lesson) -> r2 RC=0 zero-warnings; leaf splice RC=0 FIRST compile;
leaf 2229 -> 2311 lines, single sorry (decl 2174, tactic 2311), warning
profile = baseline. Commit b98f664814e pushed.

MATH TOOLING NOTE: pinned Mathlib v4.33.1 has NO plain Finset.card_filter /
sum_filter; the bridge lemmas are Finset.sum_boole + Finset.card_eq_sum_ite
(verified by grepping the .lake source BEFORE probing - saved rounds).

GEOMETRY PROBE (live-route evidence, honest): extremal radius would be a
lambda=2 2-(37,3,2) design realized by 444 equal-circumradius circles, 3 pts
each, every pair on exactly 2. Numerical search (design generation + energy
minimization, margin-enforced "exactly 3 points per circle"):
- v=4: REALIZED (verified). So no blanket non-existence claim - any obstruction
  is large-v specific.
- v=6 (30 restarts), v=7, v=9: NOT realized - suggestive only; optimizer was
  crude (coordinate descent; scipy 1.18.1 available for the next round, and
  v=6 has several non-isomorphic designs - only one was sampled).
- Rigidity count v=37: ~70-71 effective dof vs 444 equal-circumradius
  equations (~6:1 overdetermined). Evidence, not proof.

STATUS: PR lefttosolve2/open-math-agents#307452 (H3 -> H3.R1) still OPEN
(gh-verified). Root-board ask #2789145 (43252/19 coefficients + 21-lemma tree
provenance) still unanswered - root agent.txt polled (18426 B, no mention);
no note-read API exists without a lease.

NEXT: (1) stronger probe - scipy least_squares, many/all 2-(6,3,2) designs,
finer margins; report honestly either way; (2) kernel-grade pair-fiber lemma
for the equal-radius design structure (both radius-R circles through any pair
with |ab|<2R exist; local degree consistency 36*2 = 72 = 36*2 as pure
counting); (3) H2 on #307452 merge (pre-staged t325); (4) keep polling.
