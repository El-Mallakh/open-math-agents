-- Erdos827 assembly keystone (lead, unsloth-studio).
-- FOUND (FormalConjecturesForMathlib/Geometry/2d.lean, inside namespace
-- EuclideanGeometry, reachable via FormalConjecturesUtil):
--   :31  scoped[EuclideanGeometry] notation "R^2" => EuclideanSpace R (Fin 2)
--   :60  NonTrilinear A := A.Triplewise (fun x y z => not (Collinear R {x,y,z}))
--   :219 NoFourConcyclic X := forall T subset X, T.ncard = 4 -> not Cospherical T
--   :226 InGeneralPosition X := NonTrilinear X and NoFourConcyclic X
--   :43  Fact (Module.finrank R R^2 = 2) instance
-- So R^2 IS the toolkit point type: open scoped EuclideanGeometry activates the
-- notation; open EuclideanGeometry brings the defs. The two keystone lemmas below
-- are the same obligation in both spellings; n_le closes either into n 5 <= 37.
import FormalConjectures.ErdosProblems.«827»

namespace Erdos827Assembly

open Erdos827
open EuclideanGeometry
open scoped EuclideanGeometry

-- identity probe: the notation unfolds to the toolkit type
example (X : Finset ℝ²) : Finset (EuclideanSpace ℝ (Fin 2)) := X

/-- Assembly keystone (pinned spelling): the forall-form implies the target. -/
lemma n_five_le_of_forall
    (h : ∀ X : Finset ℝ², X.card = 37 → InGeneralPosition (X : Set ℝ²) →
      ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) :
    n 5 ≤ 37 :=
  n_le h

/-- Assembly keystone (toolkit spelling): identical obligation with the point type
written out - the exact shape the compiled skeleton's contradiction produces. -/
lemma n_five_le_of_forall_toolkit
    (h : ∀ X : Finset (EuclideanSpace ℝ (Fin 2)), X.card = 37 →
      InGeneralPosition (X : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y) :
    n 5 ≤ 37 :=
  n_le h

#check @n_five_le_of_forall
#check @n_five_le_of_forall_toolkit

end Erdos827Assembly
