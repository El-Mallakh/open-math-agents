import Mathlib

open scoped Classical

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace Set

variable {α : Type*}

protected def Triplewise (s : Set α) (r : α → α → α → Prop) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → ∀ ⦃z⦄, z ∈ s → x ≠ y → y ≠ z → x ≠ z → r x y z

end Set

namespace EuclideanGeometry

section

variable {V P : Type*}

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

def NonTrilinear (A : Set P) : Prop :=
  A.Triplewise (fun x y z ↦ ¬ Collinear ℝ {x, y, z})

end

def NoFourConcyclic (X : Set ℝ²) : Prop :=
  ∀ T ⊆ X, T.ncard = 4 → ¬Cospherical T

def InGeneralPosition (X : Set ℝ²) : Prop :=
  NonTrilinear X ∧ NoFourConcyclic X

end EuclideanGeometry

namespace Erdos827

def OnCircleOfRadius (S : Finset ℝ²) (r : ℝ) : Prop :=
  ∃ c : ℝ², ∀ p ∈ S, dist p c = r

def HasDistinctCircumradii (S : Finset ℝ²) : Prop :=
  ∀ T ⊆ S, ∀ T' ⊆ S, T.card = 3 → T'.card = 3 → T ≠ T' →
    ∀ r : ℝ, OnCircleOfRadius T r → ¬ OnCircleOfRadius T' r

end Erdos827
