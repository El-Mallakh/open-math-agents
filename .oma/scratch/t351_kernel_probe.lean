-- t351 kernel probe (scratch, NOT the leaf): per-circle triple uniqueness under
-- GP4 (no 4 points of X on a common circle) + skeleton statement for the
-- corrected class <= 4 bound. Validates the Finset plumbing for the t352 splice.
import Mathlib

namespace OMA.KernelProbe827
open Finset

/-- The circle (sphere in the plane) of centre `c` and radius `r`. -/
def circleOf (c : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) := { p | dist p c = r }

/-- General position at the 4-point level: no circle contains 4 points of `X`. -/
def GP4 (X : Finset (ℝ × ℝ)) : Prop :=
  ∀ (c : ℝ × ℝ) (r : ℝ), (X.filter (fun p => dist p c = r)).card ≤ 3

/-- Two distinct 3-element finsets have union of size >= 4. -/
theorem card_union_ge_four {P : Type} [DecidableEq P] (T1 T2 : Finset P)
    (h1 : T1.card = 3) (h2 : T2.card = 3) (hne : T1 ≠ T2) :
    4 ≤ (T1 ∪ T2).card := by
  have hunion : (T1 ∪ T2).card + (T1 ∩ T2).card = T1.card + T2.card :=
    card_union_add_card_inter T1 T2
  have hle : (T1 ∩ T2).card ≤ 2 := by
    by_contra hc
    have hc3 : 3 ≤ (T1 ∩ T2).card := by omega
    have e1 : T1 ∩ T2 = T1 :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    have e2 : T1 ∩ T2 = T2 :=
      eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (e1.symm.trans e2)
  omega

/-- KERNEL LEMMA (per-circle uniqueness): under GP4, two distinct triples of `X`
never share a circumcircle. Equivalently: at most one triple per circle. -/
theorem no_two_distinct_triples_on_circle {P : Type} [DecidableEq P] [Dist P]
    (X : Finset P) (hGP : ∀ (c : P) (r : ℝ),
      (X.filter (fun p => dist p c = r)).card ≤ 3)
    (c : P) (r : ℝ) (T1 T2 : Finset P)
    (hT1 : T1 ⊆ X) (hT2 : T2 ⊆ X)
    (h1 : T1.card = 3) (h2 : T2.card = 3)
    (hs1 : ∀ p ∈ T1, dist p c = r) (hs2 : ∀ p ∈ T2, dist p c = r)
    (hne : T1 ≠ T2) : False := by
  have hsub : T1 ∪ T2 ⊆ X.filter (fun p => dist p c = r) := by
    intro p hp
    rw [mem_filter]
    constructor
    · rcases mem_union.mp hp with h | h
      · exact hT1 h
      · exact hT2 h
    · rcases mem_union.mp hp with h | h
      · exact hs1 p h
      · exact hs2 p h
  have h4 : 4 ≤ (T1 ∪ T2).card :=
    card_union_ge_four T1 T2 h1 h2 hne
  have hle : (T1 ∪ T2).card ≤ (X.filter (fun p => dist p c = r)).card :=
    card_le_card hsub
  have hle3 : (X.filter (fun p => dist p c = r)).card ≤ 3 := hGP c r
  omega

/-! ## Skeleton for the corrected class <= 4 bound (t352 splice target)

Intended statement (needs the leaf's circle kit: `OnCircleOfRadius`, the
circumradius existence/uniqueness for non-collinear triples, and the radius
map `Rad : triple -> ℝ`):

  theorem radiusClass_le_four (X : Finset (ℝ × ℝ)) (hX : X.card = 5)
      (hGP : GP4 X) (r : ℝ) :
      ((X.powersetCard 3).filter (fun T => Rad T = r)).card ≤ 4

Planned spine (t350 corrected theory):
  1. A size >= 5 radius class contains two 4-subsets of X (pigeonhole on the
     5 triples), which share 3 points; the shared triple forces equal radii,
     so the whole union (>= 7 triples) shares radius r.
  2. A >= 5 equal-radius class yields a GP4 violation OR a forced concyclicity
     via the extension-system analysis (t350: all exact solutions of the
     3-constraint extension system are trivial duplicates or concyclic-family;
     best nontrivial residual 0.197).
  3. Hence class <= 4 under GP4.  Steps 1-2 need the circumradius kit; this
     probe validates only the Finset/sphere plumbing above.
-/
end OMA.KernelProbe827
