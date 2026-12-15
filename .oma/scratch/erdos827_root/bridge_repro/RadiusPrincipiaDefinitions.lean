import Mathlib

namespace DistinctCircumradii


/-- A point of the plane. -/
abbrev Pt := ℝ × ℝ

/-- Squared distance. -/
def sqdist (p q : Pt) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Twice the signed area of `a b c`. -/
def cross (a b c : Pt) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Three points on one line. -/
def Collinear3 (a b c : Pt) : Prop := cross a b c = 0

/-- The determinant whose vanishing says that `a b c d` lie on one circle or line. -/
def det4 (a b c d : Pt) : ℝ :=
  (a.1 ^ 2 + a.2 ^ 2) * cross b c d - (b.1 ^ 2 + b.2 ^ 2) * cross a c d
    + (c.1 ^ 2 + c.2 ^ 2) * cross a b d - (d.1 ^ 2 + d.2 ^ 2) * cross a b c

/-- Four points on one circle (or line). -/
def Concyclic4 (a b c d : Pt) : Prop := det4 a b c d = 0

/-- `(a - p) ⬝ (b - p)`. -/
def qq (a b p : Pt) : ℝ := (a.1 - p.1) * (b.1 - p.1) + (a.2 - p.2) * (b.2 - p.2)

/-- The equal-circumradius form of the two triangles `a b c` and `a b d`
sharing the edge `a b`. -/
def Psi (a b c d : Pt) : ℝ := qq a b c * cross a b d + qq a b d * cross a b c

/-- `r` is the squared circumradius of the triangle `a b c`: some point is at
squared distance `r` from all three vertices. -/
def CircumRadiusSq (a b c : Pt) (r : ℝ) : Prop :=
  ∃ o : Pt, sqdist o a = r ∧ sqdist o b = r ∧ sqdist o c = r

/-- General position: no two points equal, no three collinear, no four concyclic.
Indices are taken in increasing order, so each subset is tested once. -/
def GeneralPosition {N : ℕ} (p : Fin N → Pt) : Prop :=
  (∀ i j : Fin N, i < j → p i ≠ p j) ∧
  (∀ i j k : Fin N, i < j → j < k → ¬ Collinear3 (p i) (p j) (p k)) ∧
  (∀ i j k l : Fin N, i < j → j < k → k < l → ¬ Concyclic4 (p i) (p j) (p k) (p l))

/-- The four triangles of the four-point set `a b c d`, indexed by the omitted
vertex; `face a b c d i r` says that `r` is the squared circumradius of the
`i`-th one. -/
def face (a b c d : Pt) : Fin 4 → ℝ → Prop
  | 0 => CircumRadiusSq b c d
  | 1 => CircumRadiusSq a c d
  | 2 => CircumRadiusSq a b d
  | 3 => CircumRadiusSq a b c

/-- The four triangles of `a b c d` have pairwise different circumradii. -/
def FourDistinct (a b c d : Pt) : Prop :=
  ∀ i j : Fin 4, i ≠ j → ∀ r s : ℝ, face a b c d i r → face a b c d j s → r ≠ s

/-- Every four-point subset of `p` repeats a circumradius. -/
def EveryQuadrupleRepeats {N : ℕ} (p : Fin N → Pt) : Prop :=
  ∀ i j k l : Fin N, i < j → j < k → k < l → ¬ FourDistinct (p i) (p j) (p k) (p l)

def OctahedralSix (q : Fin 6 → Pt) : Prop :=
  ∃ (e : Fin 3 → Fin 2 → Fin 6) (r : ℝ),
    Function.Bijective (fun p : Fin 3 × Fin 2 => e p.1 p.2) ∧
    ∀ a b c : Fin 2, CircumRadiusSq (q (e 0 a)) (q (e 1 b)) (q (e 2 c)) r

def refl2 (O x : Pt) : Pt := (2 * O.1 - x.1, 2 * O.2 - x.2)

def CentralSix (q : Fin 6 → Pt) : Prop :=
  ∃ O : Pt, ∀ i : Fin 6, ∃ j : Fin 6, q j = refl2 O (q i)

end DistinctCircumradii
