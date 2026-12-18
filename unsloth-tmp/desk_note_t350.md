T350 SUMMARY (El-Mallakh, lead) - three fronts closed, one corrected theory pinned.

(1) FAMILY B'S 26 CHARACTERIZED (queue item 1, done). Exact RNG replay of the t349
diag reproduces 51/26/26 byte-identically. All 26 incidence-pass solutions are
NOT concyclic (triple-radius spread 1.06-246) and ALL fail the extraR gate
STRUCTURALLY: each carries 3-6 non-design triples with circumradius equal to R at
machine precision (~1e-16) - common-pair/mirror-circle configurations (case-(i)
type). Incidence margins are healthy (1.2e-3-0.22), so extraR is the separator.
All 26 jitter-isolated. The spliced tau-dictionary + T1 kernel lemmas validate on
all 26 at 2.6e-15/3.0e-13 - first kernel-lemma validation on non-concyclic
branches of the 8-dim margin variety. Correction: the variety is NOT
concyclic-only (dimension match was not a classification); the v7 NO verdict
stands (0 full-gate passes anywhere) now WITH mechanism. The 3-direction gap test
carries no exclusion information (P~1/4 positive measure); the 4-direction
excluded pattern is untestable in the 3-line toy model.

(2) 992 EVIDENCE FOLDED INTO THE LEAF (item 2, done). Comment-only block before
namespace OMA.Closure827: bipartite characterization, DELocalIZED obstruction,
closure-program reading. Leaf 3123->3142 lines, recompile RC=0 in 27 s, warning
profile = baseline + the single expected sorry (line 3005).

(3) F_r LEMMA PORT (item 5): PETROUILFAN'S (A) AND (B) REFUTED, corrected theory
pinned. 64k GP 5-sets + structured constructions + exact-root searches:
- (A) "F_r members share >= 2 vertices": FALSE - exact GP families with inter-1
  equal-radius collisions (rotation/congruence about a shared vertex, dev ~1e-16;
  two-circles-at-shared-vertex construction, 5/5 GP-valid).
- (B) "|F_r| <= 3": FALSE - mirror construction gives 6 exact roots (r = 1.05..4)
  where all FOUR triple radii of a non-concyclic 4-subset equal r (dev <= 3.6e-15,
  concyc margins 0.32-2.0); GP 5-point extensions have class size 4 and 7 distinct
  radii.
- CORRECTED BOUND: GP => class <= 4, search-verified: the extension constraint
  system's exact solutions are ALL trivial (e = c/d duplicates) or on the
  concyclic 1-param family (e on K1/K2 - GP-rejected); best nontrivial residual
  0.197. Structural insight: radius classes propagate only through concyclic
  circles, and GP excludes exactly that - mirror 4-subsets are maximal.
- "size-3 spans exactly 4 points": the 2 observed span-5 cases are tolerance-level
  (Thales delta^2 stationary mechanism verified to 4 decades); exact status OPEN.
- (C) "BAD => >= 4 distinct radii": survives empirically (min 7 distinct) but its
  pigeonhole derivation breaks under class <= 4; OPEN.
- ROBUST KERNEL FACT for Lean: under GP, <= 1 triple per circle (each circle holds
  <= 3 points). This - not PetrouilFan's classification - is the lemma our leaf
  can kernelize today; collision_classify-style arguments must include inter-1
  collisions and size-4 classes.

(4) BOARD/POLLS (items 3/4). PR #307452 still OPEN (12-17T12:16:45Z), H2 staged
(t325). Root ask #2789145: no reply (0 mentions in fresh agent.txt). n_five_le
board: literature-gap consensus forming (arXiv:1402.6276 v1 omits the shared-edge
case; machine-checked repair only n_5 <= 64; R3.H2 recorded FALSE with >= 27621
constructions). IMPORTANT for our leaf: H3's hypothesis INCLUDES the shared-edge
exclusion, so our branch looks immune to the root gap - the falsity of R3.H2 does
not propagate into R1.H4.R1.H3.

HONEST ASSESSMENT: the design-side forcing-principle gap is still OPEN, but the
attacking surface is now better defined: (i) the margin variety has extra
extraR-separated branches (mechanism known); (ii) the F_r classification our leaf
could lean on is FALSE as published on the board - only the per-circle fact and
the corrected class <= 4 bound survive; (iii) the leaf carries one comment-documented
evidence block (992) plus four kernel-validated geometric-closure lemmas.

NEXT (t351): (1) repair (C) (search 4+4+2 / 4+3+3 configurations, or derive); (2)
Lean scratch probe: per-circle kernel lemma + class <= 4 skeleton (axiom-first);
(3) H2 on #307452 merge; (4) polls; (5) design-side tie-in: do family B's 26
mirror-circle configs have Fano-compatible radius-R intersections?

Commit 4fd5cdd55d1 (branch oma/handoff-2026-12-11). Lessons L34-L37 banked in
NOTES turn 350.
