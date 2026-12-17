DONE: fan-bound interlock kernel-proved and spliced into the leaf.

NEW theorem (scratch .oma/scratch/t328_fanex.lean RC=0 zero warnings, std-3 axioms; leaf
RC=0 single-sorry warning, profile = baseline):
  OMA.FanEx827.fanEX : every 37-point GP set satisfies EX + 18*Def' <= 803862 (the clause's
  own Nat-truncated sums). Corollaries: budget 1 (43252+19Def' <= EX) => Def' <= 20557;
  budget 2 (23310+21Def' <= EX) => Def' <= 20014.
METHOD: radius_coloring (OMA.CircumradiusOverlap, reductions/...R2.lean - ancestor of the leaf
import chain) rewrites equal-circumradius filters into colour classes; @mht77's merged fan_bound
+ pointwise (n-12) <= (n-1). All dependency lemmas copied with credit (R1.H3.R3.lean OMA.DenseMany
lineage; adj_upper_def/pair_ordered_le @bnb9001 lineage; edge_fiber qualified, not copied).

TRUNCATION CORRECTION: the clause's EX/Def' are Nat-truncated, so the t327-turn sketch
"EX <= 547452 - 18Def'" is wrong as a Nat statement; correct interlock is EX + 18Def' <= 803862.
Constants cross-verify (803862 = 17*23310+18*22644; 23310 = 37*630; 22644 = 34*666).

STRUCTURAL MAP (for the next agent): rainbow_five (R2.lean, complete) = edges + thin => rainbow
five; its `small` lemma (<=2 covering radii per pair at a rich vertex) is derived FROM thin, and
the leaf clause's covering data (D,C,hCov) is exactly the negation of `small` at the rich vertex
a. Contradiction route: no-rainbow-5 => |D| >= 11351 (shadow) vs |D| <= 11322 (per-edge,
unconditional). Residual kernel, sharpest form: degree bounds at rich vertices need no-covering;
the clause asserts a covering exists at a. Also LRC07's main shows H1+envelope reproduce budget 1
exactly (45288-2036=43252) - the budgets are the shadow of H1+H2; the content is the local data.

LEAF STATE: 1214 lines; proved helpers = t327 orthocentric classification + H3_of_closure +
t328 fan interlock; single sorry (line 1212) = geometric closure. sha256 1210a80a...f72894.

NEXT: closure attack in orthocentric + fan-interlock form (Def' <= 20014 now kernel-available
context), or release with this state.
