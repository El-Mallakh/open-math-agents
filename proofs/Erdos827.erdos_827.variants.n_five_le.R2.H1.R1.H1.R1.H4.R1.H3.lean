import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1

/-!
# Step Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3

High-excess core of the n_five_le tree: four budgets + a saturated monochromatic
K4 (an orthocentric system by the inlined t327 classification) with >= 396 free
outside pairs => a rainbow five-set. Inlined helpers: the orthocentric
classification (Principia n4=7 machinery + the gabrielmontufar radius bridge)
and the leaf plumbing `H3_of_closure`. The single remaining `sorry` is exactly
the geometric closure.
-/

-- Step Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3: hypothesis H3 of reduction Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1
-- Credit: @El-Mallakh
-- H3 := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →   let EX := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),     (((X.powersetCard 3).filter (fun U => a ∈ U ∧       ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)   let Def' := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ     ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧       ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)   43252 + 19 * Def' ≤ EX →   (∀ S ⊆ X, (∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧         ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C) → S.card ≤ 24) →   23310 + 21 * Def' ≤ EX →   38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 222 + Def' →   ∀ a ∈ X, let F (r : ℝ) := (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r))   ∀ (s : ℝ), 13 ≤ (F s).card → ∀ D ∈ (X.erase a).powersetCard 2, ∀ C : Finset ℝ, C.card = 3 →   (∀ r ∈ C, 9 ≤ (F r).card ∧ D ⊆ (F r).biUnion id) →   (∃ r ∈ C, OnCircleOfRadius (insert a D) r) →   ∀ r ∈ insert s C, ∀ Q ⊆ X, Q.card = 4 → a ∈ Q →   (∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) →   (∀ B ∈ Q.powersetCard 2, ∀ z ∈ X \ Q, ¬OnCircleOfRadius (insert z B) r) →   let G := ((X \ Q).powersetCard 2).filter (fun P => ∀ b ∈ Q, ¬ OnCircleOfRadius (insert b P) r)   396 ≤ G.card →   (∀ q₀ ∈ Q, ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₀ ≠ q₁ → q₀ ≠ q₂ → q₁ ≠ q₂ →     ∀ x ∈ X \ Q, ∀ y ∈ X \ Q, x ≠ y → ∀ c : ℝ,       ¬ (OnCircleOfRadius {q₀, x, y} c ∧ OnCircleOfRadius {q₁, x, y} c ∧ OnCircleOfRadius {q₂, x, y} c)) →   249 ≤ (G.filter (fun P => ¬ ∃ B₁ ∈ Q.powersetCard 2, ∃ B₂ ∈ Q.powersetCard 2, Disjoint B₁ B₂ ∧     ∃ x y, P = {x, y} ∧ x ≠ y ∧       (∃ c₁, ∀ u ∈ B₁, OnCircleOfRadius {u, x, y} c₁) ∧       (∃ c₂, ∀ v ∈ B₂, OnCircleOfRadius {v, x, y} c₂))).card →   ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y  set_option maxHeartbeats 1800000 in

-- t327 (2026-12-17): inlined helper block - orthocentric classification of monochromatic K4s.
-- Sources (copied with credit; kernel-checked, RC=0, only propext/Classical.choice/Quot.sound):
--   * Principia (machine-checked n4 = 7 for Erdos 827): computoergosum.com/principia/lean/principia-src.tar.gz
--     modules Principia/DistinctCircumradii/Basic.lean (+ SevenPoints.lean), Lean 4.33.1 / Mathlib v4.33.1.
--   * Bridge lemmas: @gabrielmontufar's kernel-verified Erdos827RadiusBridge (repo .oma/scratch/erdos827_root/).
--   * Parallelogram exclusion: @LRC07's OMA.CircumradiusHyperbola.eq_radius_four_no_parallelogram (imported).
-- Numerical evidence: 432/432 clean GP monochromatic-K4 solutions are orthocentric systems
--   (.oma/scratch/t327_ortho_numerics.py). Canonical scratch: .oma/scratch/t327_orthoclass.lean.

namespace OMA.OrthoClass

open scoped Classical

-- ============================================================================
-- Part A: Principia core (copied verbatim, Basic.lean)
-- ============================================================================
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


def Psi (a b c d : Pt) : ℝ := qq a b c * cross a b d + qq a b d * cross a b c


def CircumRadiusSq (a b c : Pt) (r : ℝ) : Prop :=
  ∃ o : Pt, sqdist o a = r ∧ sqdist o b = r ∧ sqdist o c = r


/-- The inner product of the differences `a - b` and `c - d`. -/
def dotd (a b c d : Pt) : ℝ := (a.1 - b.1) * (c.1 - d.1) + (a.2 - b.2) * (c.2 - d.2)


/-- The cross product of the differences `a - b` and `c - d`. -/
def crossd (a b c d : Pt) : ℝ := (a.1 - b.1) * (c.2 - d.2) - (a.2 - b.2) * (c.1 - d.1)

def Orthocentric (u v c d : Pt) : Prop := dotd u d v c = 0 ∧ dotd u c v d = 0

/-- The sum of two complementary witness forms. -/
theorem psi_add_psi_complementary (u v c d : Pt) :
    Psi u v c d + Psi c d u v = 2 * dotd u d v c * crossd u c v d := by
  simp only [Psi, qq, cross, dotd, crossd]
  ring


/-- The difference of two complementary witness forms. -/
theorem psi_sub_psi_complementary (u v c d : Pt) :
    Psi c d u v - Psi u v c d = -2 * dotd u c v d * crossd u d v c := by
  simp only [Psi, qq, cross, dotd, crossd]
  ring

/-- The third orthogonality of an orthocentric system. -/
theorem dotd_third_of_orthocentric (u v c d : Pt) (h : Orthocentric u v c d) :
    dotd u v c d = 0 := by
  obtain ⟨h1, h2⟩ := h
  simp only [dotd] at h1 h2 ⊢
  nlinarith [h1, h2]


theorem sqdist_ne_zero {p q : Pt} (h : p ≠ q) : sqdist p q ≠ 0 := by
  intro hz
  simp only [sqdist] at hz
  have h1 : p.1 - q.1 = 0 ∧ p.2 - q.2 = 0 := by
    constructor <;> nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  exact h (Prod.ext (by linarith [h1.1]) (by linarith [h1.2]))


/-- Vanishing squared distance forces equality of the points. -/
theorem eq_of_sqdist_eq_zero {p q : Pt} (h : sqdist p q = 0) : p = q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp [sqdist] at h
  have h1 : a = c := by nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]
  have h2 : b = d := by nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]
  rw [h1, h2]


/-- A sum of two squares vanishes only when both terms do. -/
theorem eq_zero_of_sq_add_sq_eq_zero (a b : ℝ) (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  constructor
  · nlinarith [sq_nonneg a, sq_nonneg b]
  · nlinarith [sq_nonneg a, sq_nonneg b]

/-- Lagrange's identity in the plane. -/
theorem sq_dot_add_sq_cross (x₁ x₂ y₁ y₂ : ℝ) :
    (x₁ * y₁ + x₂ * y₂) ^ 2 + (x₁ * y₂ - x₂ * y₁) ^ 2
      = (x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2) := by
  ring


theorem sq_norm_mul_cross_eq_zero (g₁ g₂ x₁ x₂ y₁ y₂ : ℝ)
    (hx : g₁ * x₂ - g₂ * x₁ = 0) (hy : g₁ * y₂ - g₂ * y₁ = 0) :
    (g₁ ^ 2 + g₂ ^ 2) * (x₁ * y₂ - x₂ * y₁) = 0 := by
  linear_combination (g₁ * x₁ + g₂ * x₂) * hy - (g₁ * y₁ + g₂ * y₂) * hx


theorem sqdist_mul_sqdist_eq_zero_of (a b c d : Pt)
    (hdot : dotd a b c d = 0) (hcross : crossd a b c d = 0) :
    sqdist a b * sqdist c d = 0 := by
  have h := sq_dot_add_sq_cross (a.1 - b.1) (a.2 - b.2) (c.1 - d.1) (c.2 - d.2)
  simp only [dotd] at hdot
  simp only [crossd] at hcross
  simp only [sqdist]
  nlinarith [h, hdot, hcross]

theorem circumRadiusSq_formula {a b c o : Pt} {r : ℝ}
    (ha : sqdist o a = r) (hb : sqdist o b = r) (hc : sqdist o c = r) :
    4 * r * cross a b c ^ 2 = sqdist a b * sqdist b c * sqdist c a := by
  simp only [sqdist, cross] at ha hb hc ⊢
  have f : 2 * ((o.1 - a.1) * (b.1 - a.1) + (o.2 - a.2) * (b.2 - a.2))
      = (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by linear_combination ha - hb
  have g : 2 * ((o.1 - a.1) * (c.1 - a.1) + (o.2 - a.2) * (c.2 - a.2))
      = (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2 := by linear_combination ha - hc
  have hx : 2 * (o.1 - a.1) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1))
      = ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) * (c.2 - a.2)
        - ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) * (b.2 - a.2) := by
    linear_combination (c.2 - a.2) * f - (b.2 - a.2) * g
  have hy : 2 * (o.2 - a.2) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1))
      = ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) * (b.1 - a.1)
        - ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) * (c.1 - a.1) := by
    linear_combination (b.1 - a.1) * g - (c.1 - a.1) * f
  linear_combination
    (-4 * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)) ^ 2) * ha
    + (2 * (o.1 - a.1) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1))
        + ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) * (c.2 - a.2)
        - ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) * (b.2 - a.2)) * hx
    + (2 * (o.2 - a.2) * ((b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1))
        + ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) * (b.1 - a.1)
        - ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) * (c.1 - a.1)) * hy


theorem circum_diff_factor (a b c d : Pt) :
    sqdist b c * sqdist c a * cross a b d ^ 2 - sqdist b d * sqdist d a * cross a b c ^ 2
      = det4 a b c d * Psi a b c d := by
  simp only [sqdist, cross, det4, Psi, qq]
  ring


theorem eqRadSq_iff_psi {a b c d : Pt} {r s : ℝ}
    (hab : a ≠ b) (hc : ¬ Collinear3 a b c) (hd : ¬ Collinear3 a b d)
    (hcyc : ¬ Concyclic4 a b c d)
    (hr : CircumRadiusSq a b c r) (hs : CircumRadiusSq a b d s) :
    r = s ↔ Psi a b c d = 0 := by
  obtain ⟨o, o1, o2, o3⟩ := hr
  obtain ⟨p, p1, p2, p3⟩ := hs
  have hfc : 4 * r * cross a b c ^ 2 = sqdist a b * sqdist b c * sqdist c a :=
    circumRadiusSq_formula o1 o2 o3
  have hfd : 4 * s * cross a b d ^ 2 = sqdist a b * sqdist b d * sqdist d a :=
    circumRadiusSq_formula p1 p2 p3
  have hcc : cross a b c ≠ 0 := fun h => hc h
  have hdd : cross a b d ≠ 0 := fun h => hd h
  have hd4 : det4 a b c d ≠ 0 := fun h => hcyc h
  have hs4 : sqdist a b ≠ 0 := sqdist_ne_zero hab
  have key : sqdist a b * (det4 a b c d * Psi a b c d)
      = 4 * (r - s) * (cross a b c ^ 2 * cross a b d ^ 2) := by
    rw [← circum_diff_factor]
    linear_combination cross a b c ^ 2 * hfd - cross a b d ^ 2 * hfc
  constructor
  · intro hrs
    rw [hrs] at key
    simp only [sub_self, mul_zero, zero_mul] at key
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hs4
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hd4
      · exact h'
  · intro hpsi
    rw [hpsi, mul_zero, mul_zero] at key
    have h4 : (4 : ℝ) ≠ 0 := by norm_num
    have hcd : cross a b c ^ 2 * cross a b d ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hcc) (pow_ne_zero 2 hdd)
    have hrs : r - s = 0 := by
      rcases mul_eq_zero.mp key.symm with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact absurd h' h4
        · exact h'
      · exact absurd h hcd
    linarith

theorem parallelogram_or_orthocentric (u v c d : Pt)
    (huc : u ≠ c) (hud : u ≠ d) (hvc : v ≠ c) (hvd : v ≠ d)
    (hucd : ¬ Collinear3 u c d)
    (h1 : Psi u v c d = 0) (h2 : Psi c d u v = 0) :
    (u.1 + v.1 = c.1 + d.1 ∧ u.2 + v.2 = c.2 + d.2) ∨ Orthocentric u v c d := by
  have e1 := psi_add_psi_complementary u v c d
  have e2 := psi_sub_psi_complementary u v c d
  rw [h1, h2] at e1 e2
  have p1 : dotd u d v c * crossd u c v d = 0 := by linarith
  have p2 : dotd u c v d * crossd u d v c = 0 := by linarith
  rcases mul_eq_zero.mp p1 with hA | hA
  · rcases mul_eq_zero.mp p2 with hB | hB
    · exact Or.inr ⟨hA, hB⟩
    · -- `⟪u - d, v - c⟫ = 0` and `(u - d) × (v - c) = 0`: `u = d` or `v = c`
      exfalso
      rcases mul_eq_zero.mp (sqdist_mul_sqdist_eq_zero_of u d v c hA hB) with h | h
      · exact hud (eq_of_sqdist_eq_zero h)
      · exact hvc (eq_of_sqdist_eq_zero h)
  · rcases mul_eq_zero.mp p2 with hB | hB
    · -- `⟪u - c, v - d⟫ = 0` and `(u - c) × (v - d) = 0`: `u = c` or `v = d`
      exfalso
      rcases mul_eq_zero.mp (sqdist_mul_sqdist_eq_zero_of u c v d hB hA) with h | h
      · exact huc (eq_of_sqdist_eq_zero h)
      · exact hvd (eq_of_sqdist_eq_zero h)
    · -- both cross terms vanish: `u - c` and `u - d` are parallel to `u + v - c - d`
      left
      simp only [crossd] at hA hB
      have hx : (u.1 + v.1 - c.1 - d.1) * (u.2 - c.2)
          - (u.2 + v.2 - c.2 - d.2) * (u.1 - c.1) = 0 := by
        linear_combination -hA
      have hy : (u.1 + v.1 - c.1 - d.1) * (u.2 - d.2)
          - (u.2 + v.2 - c.2 - d.2) * (u.1 - d.1) = 0 := by
        linear_combination -hB
      have key := sq_norm_mul_cross_eq_zero (u.1 + v.1 - c.1 - d.1) (u.2 + v.2 - c.2 - d.2)
        (u.1 - c.1) (u.2 - c.2) (u.1 - d.1) (u.2 - d.2) hx hy
      have hz : (u.1 + v.1 - c.1 - d.1) ^ 2 + (u.2 + v.2 - c.2 - d.2) ^ 2 = 0 := by
        rcases mul_eq_zero.mp key with h | h
        · exact h
        · exact absurd (show cross u c d = 0 by simp only [cross]; linear_combination h) hucd
      obtain ⟨hG, hH⟩ := eq_zero_of_sq_add_sq_eq_zero _ _ hz
      exact ⟨by linarith, by linarith⟩

-- ============================================================================
-- Part B: metric ↔ coordinate bridge (copied from Erdos827RadiusBridge.lean,
-- Credit: @gabrielmontufar; kernel-verified, standard axioms only)
-- ============================================================================
abbrev Plane := EuclideanSpace ℝ (Fin 2)


def coords (p : Plane) : Pt := (p 0, p 1)


noncomputable def planePoint (p : Pt) : Plane :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then p.1 else p.2)


theorem coords_planePoint (p : Pt) : coords (planePoint p) = p := by
  cases p
  rfl


theorem coords_injective : Function.Injective coords := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h


theorem sqdist_coords (p q : Plane) :
    sqdist (coords p) (coords q) = dist p q ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [sqdist, coords, Real.dist_eq, sq_abs]


private theorem eq_of_sq_eq_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (squares : x ^ 2 = y ^ 2) : x = y := by
  have h : (x - y) * (x + y) = 0 := by linear_combination squares
  rcases mul_eq_zero.mp h with h | h <;> linarith


private theorem dist_eq_of_sqdist {p : Plane} {o : Pt} {r : ℝ} (hr : 0 ≤ r)
    (h : sqdist o (coords p) = r ^ 2) : dist p (planePoint o) = r := by
  apply eq_of_sq_eq_nonneg dist_nonneg hr
  rw [dist_comm p (planePoint o), ← sqdist_coords, coords_planePoint, h]


theorem on_circle_triangle_iff (a b c : Plane) (r : ℝ) (hnonneg : 0 ≤ r) :
    Erdos827.OnCircleOfRadius {a, b, c} r ↔
      CircumRadiusSq (coords a) (coords b) (coords c) (r ^ 2) := by
  classical
  constructor
  · rintro ⟨o, ho⟩
    have at_sq (p : Plane) (hp : p ∈ ({a, b, c} : Finset Plane)) :
        sqdist (coords o) (coords p) = r ^ 2 := by
      rw [sqdist_coords, dist_comm o p, ho p hp]
    exact ⟨coords o, at_sq a (by simp), at_sq b (by simp), at_sq c (by simp)⟩
  · rintro ⟨o, ha, hb, hc⟩
    refine ⟨planePoint o, ?_⟩
    intro p h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact dist_eq_of_sqdist hnonneg ha
    · exact dist_eq_of_sqdist hnonneg hb
    · exact dist_eq_of_sqdist hnonneg hc


private theorem solve_two_equations {u v x y : ℝ} (p q : ℝ)
    (nonsingular : u * y - v * x ≠ 0) :
    ∃ s t : ℝ, u * s + v * t = p ∧ x * s + y * t = q := by
  let det := u * y - v * x
  have hdet : det ≠ 0 := nonsingular
  refine ⟨(p * y - v * q) / det, (u * q - p * x) / det, ?_, ?_⟩
  · calc
      _ = (u * (p * y - v * q) + v * (u * q - p * x)) / det := by ring
      _ = (p * det) / det := by
        rw [show u * (p * y - v * q) + v * (u * q - p * x) = p * det by
          dsimp [det]
          ring]
      _ = p := by field_simp [hdet]
  · calc
      _ = (x * (p * y - v * q) + y * (u * q - p * x)) / det := by ring
      _ = (q * det) / det := by
        rw [show x * (p * y - v * q) + y * (u * q - p * x) = q * det by
          dsimp [det]
          ring]
      _ = q := by field_simp [hdet]


private theorem squared_circumcenter {a b c : Pt} (h : cross a b c ≠ 0) :
    ∃ o : Pt, sqdist o b = sqdist o a ∧ sqdist o c = sqdist o a := by
  let u := b.1 - a.1
  let v := b.2 - a.2
  let x := c.1 - a.1
  let y := c.2 - a.2
  obtain ⟨s, t, hb, hc⟩ := solve_two_equations (u := u) (v := v) (x := x) (y := y)
    ((u ^ 2 + v ^ 2) / 2) ((x ^ 2 + y ^ 2) / 2) h
  refine ⟨(a.1 + s, a.2 + t), ?_, ?_⟩
  · dsimp [u, v] at hb
    simp only [sqdist]
    linear_combination -2 * hb
  · dsimp [x, y] at hc
    simp only [sqdist]
    linear_combination -2 * hc


private theorem det4_as_power (a b c d o : Pt)
    (hb : sqdist o b = sqdist o a) (hc : sqdist o c = sqdist o a) :
    det4 a b c d = (sqdist o a - sqdist o d) * cross a b c := by
  calc
    det4 a b c d = sqdist o a * cross b c d - sqdist o b * cross a c d
        + sqdist o c * cross a b d - sqdist o d * cross a b c := by
      unfold det4 sqdist cross
      ring
    _ = (sqdist o a - sqdist o d) * cross a b c := by
      rw [hb, hc]
      unfold cross
      ring


theorem det4_zero_iff_four_on_circle (a b c d : Plane)
    (nondegenerate : cross (coords a) (coords b) (coords c) ≠ 0) :
    det4 (coords a) (coords b) (coords c) (coords d) = 0 ↔
      ∃ r : ℝ, Erdos827.OnCircleOfRadius {a, b, c, d} r := by
  classical
  constructor
  · intro zero
    obtain ⟨o, hb, hc⟩ := squared_circumcenter nondegenerate
    have power := det4_as_power (coords a) (coords b) (coords c) (coords d) o hb hc
    rw [zero] at power
    have hd := (sub_eq_zero.mp ((mul_eq_zero.mp power.symm).resolve_right nondegenerate)).symm
    let r := Real.sqrt (sqdist o (coords a))
    have hSq : r ^ 2 = sqdist o (coords a) := by
      apply Real.sq_sqrt
      unfold sqdist
      positivity
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    refine ⟨r, planePoint o, ?_⟩
    intro p hp
    apply dist_eq_of_sqdist hr
    rw [hSq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rfl
    · exact hb
    · exact hc
    · exact hd
  · rintro ⟨r, o, equidistant⟩
    have sd (p : Plane) (hp : p ∈ ({a, b, c, d} : Finset Plane)) :
        sqdist (coords o) (coords p) = r ^ 2 := by
      rw [sqdist_coords, dist_comm o p, equidistant p hp]
    have eA := sd a (by simp)
    have eB := sd b (by simp)
    have eC := sd c (by simp)
    have eD := sd d (by simp)
    rw [det4_as_power (coords a) (coords b) (coords c) (coords d) (coords o)
      (eB.trans eA.symm) (eC.trans eA.symm), eA, eD, sub_self, zero_mul]


theorem collinear_of_cross_zero {a b c : Plane} (different : a ≠ b)
    (zero : cross (coords a) (coords b) (coords c) = 0) :
    Collinear ℝ ({a, b, c} : Set Plane) := by
  have determinant :
      (b 0 - a 0) * (c 1 - a 1) = (b 1 - a 1) * (c 0 - a 0) :=
    sub_eq_zero.mp zero
  have exists_scale :
      ∃ t : ℝ, c 0 - a 0 = t * (b 0 - a 0) ∧ c 1 - a 1 = t * (b 1 - a 1) := by
    by_cases nonzero : b 0 - a 0 ≠ 0
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_, ?_⟩
      · field_simp
      · field_simp
        nlinarith only [determinant]
    · have zero_x : b 0 - a 0 = 0 := not_ne_iff.mp nonzero
      have nonzero_y : b 1 - a 1 ≠ 0 := by
        intro zero_y
        apply different
        apply coords_injective
        exact Prod.ext (sub_eq_zero.mp zero_x).symm (sub_eq_zero.mp zero_y).symm
      rw [zero_x, zero_mul] at determinant
      have cx : c 0 - a 0 = 0 := (mul_eq_zero.mp determinant.symm).resolve_left nonzero_y
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_, ?_⟩
      · rw [zero_x, cx, mul_zero]
      · field_simp
  obtain ⟨t, ht₀, ht₁⟩ := exists_scale
  have hc : c = t • (b - a) + a := by
    apply coords_injective
    apply Prod.ext
    · change c 0 = t * (b 0 - a 0) + a 0
      linarith only [ht₀]
    · change c 1 = t * (b 1 - a 1) + a 1
      linarith only [ht₁]
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨a, b - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp [vadd_eq_add]⟩
  · exact ⟨t, by simpa only [vadd_eq_add] using hc⟩


-- ============================================================================
-- Part C: NEW — the orthocentric classification of monochromatic K4s.
-- A four-point set in general position whose four face triangles all share one
-- circumradius is an orthocentric system; the parallelogram alternative of
-- `parallelogram_or_orthocentric` is ruled out by the tree's own
-- `eq_radius_four_no_parallelogram` (Credit: @LRC07).
-- ============================================================================

lemma cross_cyclic (a b c : Pt) : cross a b c = cross b c a := by
  simp only [cross]; ring

/-- `det4` is invariant under the even 4-cycle `(a b c d) ↦ (c d a b)`. -/
lemma det4_cycle (a b c d : Pt) : det4 c d a b = det4 a b c d := by
  simp only [det4, cross]; ring

lemma CircumRadiusSq.cyc {a b c : Pt} {r : ℝ} (h : CircumRadiusSq a b c r) :
    CircumRadiusSq b c a r ∧ CircumRadiusSq c a b r := by
  obtain ⟨o, ha, hb, hc⟩ := h
  exact ⟨⟨o, hb, hc, ha⟩, ⟨o, hc, ha, hb⟩⟩

/-- **Monochromatic K4 dichotomy (coordinate form).** Four distinct points, no three
collinear, no four concyclic, all four face triangles with the same squared
circumradius `r ^ 2`: either the matching `{a, b} | {c, d}` is a parallelogram or
`{a, b, c, d}` is an orthocentric system (`Orthocentric a b c d`: `d` is the
orthocentre of triangle `a b c`). -/
theorem monoK4_dichotomy (a b c d : Pt) {r : ℝ}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (n012 : cross a b c ≠ 0) (n013 : cross a b d ≠ 0) (n023 : cross a c d ≠ 0) (n123 : cross b c d ≠ 0)
    (hdet : det4 a b c d ≠ 0)
    (habc : CircumRadiusSq a b c (r ^ 2)) (habd : CircumRadiusSq a b d (r ^ 2))
    (hcda : CircumRadiusSq c d a (r ^ 2)) (hcdb : CircumRadiusSq c d b (r ^ 2)) :
    (a.1 + b.1 = c.1 + d.1 ∧ a.2 + b.2 = c.2 + d.2) ∨ Orthocentric a b c d := by
  have psi1 : Psi a b c d = 0 :=
    (eqRadSq_iff_psi hab (fun h => n012 h) (fun h => n013 h) (fun h => hdet h) habc habd).mp rfl
  have ncda : cross c d a ≠ 0 := by
    rw [cross_cyclic c d a, cross_cyclic d a c]; exact n023
  have ncdb : cross c d b ≠ 0 := by
    rw [cross_cyclic c d b, cross_cyclic d b c]; exact n123
  have psi2 : Psi c d a b = 0 :=
    (eqRadSq_iff_psi hcd (fun h => ncda h) (fun h => ncdb h)
      (fun h => hdet (by rw [← det4_cycle a b c d]; exact h)) hcda hcdb).mp rfl
  exact parallelogram_or_orthocentric a b c d hac had hbc hbd (fun h => n023 h) psi1 psi2

open Finset EuclideanGeometry Erdos827 in
/-- **Monochromatic K4s of the tree are orthocentric systems.** For `Q ⊆ X` with `X`
in general position and all four faces of `Q` on circles of radius `r`: labelling
`Q = {q₀, q₁, q₂, q₃}`, the point `q₃` is the orthocentre of triangle `q₀ q₁ q₂`. -/
theorem monoK4_orthocentric {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {Q : Finset ℝ²} (hQX : Q ⊆ X) (hQ4 : Q.card = 4) {r : ℝ}
    (hQr : ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) :
    ∃ q₀ q₁ q₂ q₃ : ℝ², Q = {q₀, q₁, q₂, q₃} ∧
      (q₀ 0 - q₃ 0) * (q₁ 0 - q₂ 0) + (q₀ 1 - q₃ 1) * (q₁ 1 - q₂ 1) = 0 ∧
      (q₀ 0 - q₂ 0) * (q₁ 0 - q₃ 0) + (q₀ 1 - q₂ 1) * (q₁ 1 - q₃ 1) = 0 := by
  obtain ⟨q₀, q₁, q₂, q₃, n01, n02, n03, n12, n13, n23, hQ⟩ := card_eq_four.mp hQ4
  subst hQ
  have card3 (a b c : ℝ²) (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
      ({a, b, c} : Finset ℝ²).card = 3 := by
    rw [card_insert_of_notMem (by simp [h1, h2]), card_insert_of_notMem (by simp [h3]),
      card_singleton]
  have card4 : ({q₀, q₁, q₂, q₃} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [n01, n02, n03]),
      card_insert_of_notMem (by simp [n12, n13]),
      card_insert_of_notMem (by simp [n23]), card_singleton]
  have hT012 : ({q₀, q₁, q₂} : Finset ℝ²) ∈ ({q₀, q₁, q₂, q₃} : Finset ℝ²).powersetCard 3 :=
    mem_powersetCard.mpr ⟨by simp, card3 q₀ q₁ q₂ n01 n02 n12⟩
  obtain ⟨o, ho⟩ := hQr _ hT012
  have hr0 : 0 ≤ r := by
    have := ho q₀ (by simp)
    rw [← this]; exact dist_nonneg
  have face (a b c : ℝ²) (hab : a ≠ b) (hbc' : b ≠ c) (hac' : a ≠ c)
      (hsub : ({a, b, c} : Finset ℝ²) ⊆ ({q₀, q₁, q₂, q₃} : Finset ℝ²)) :
      OnCircleOfRadius ({a, b, c} : Finset ℝ²) r :=
    hQr _ (mem_powersetCard.mpr ⟨hsub, card3 a b c hab hac' hbc'⟩)
  have sub012 : ({q₀, q₁, q₂} : Finset ℝ²) ⊆ ({q₀, q₁, q₂, q₃} : Finset ℝ²) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl|rfl|rfl <;> simp
  have sub013 : ({q₀, q₁, q₃} : Finset ℝ²) ⊆ ({q₀, q₁, q₂, q₃} : Finset ℝ²) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl|rfl|rfl <;> simp
  have sub023 : ({q₀, q₂, q₃} : Finset ℝ²) ⊆ ({q₀, q₁, q₂, q₃} : Finset ℝ²) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl|rfl|rfl <;> simp
  have sub123 : ({q₁, q₂, q₃} : Finset ℝ²) ⊆ ({q₀, q₁, q₂, q₃} : Finset ℝ²) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl|rfl|rfl <;> simp
  have sub230 : ({q₂, q₃, q₀} : Finset ℝ²) ⊆ ({q₀, q₁, q₂, q₃} : Finset ℝ²) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl|rfl|rfl <;> simp
  have sub231 : ({q₂, q₃, q₁} : Finset ℝ²) ⊆ ({q₀, q₁, q₂, q₃} : Finset ℝ²) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp ⊢
    rcases hp with rfl|rfl|rfl <;> simp
  have f012 : OnCircleOfRadius ({q₀, q₁, q₂} : Finset ℝ²) r := face q₀ q₁ q₂ n01 n12 n02 sub012
  have f013 : OnCircleOfRadius ({q₀, q₁, q₃} : Finset ℝ²) r := face q₀ q₁ q₃ n01 n13 n03 sub013
  have f023 : OnCircleOfRadius ({q₀, q₂, q₃} : Finset ℝ²) r := face q₀ q₂ q₃ n02 n23 n03 sub023
  have f123 : OnCircleOfRadius ({q₁, q₂, q₃} : Finset ℝ²) r := face q₁ q₂ q₃ n12 n23 n13 sub123
  have f230 : OnCircleOfRadius ({q₂, q₃, q₀} : Finset ℝ²) r := face q₂ q₃ q₀ n23 (Ne.symm n03) (Ne.symm n02) sub230
  have f231 : OnCircleOfRadius ({q₂, q₃, q₁} : Finset ℝ²) r := face q₂ q₃ q₁ n23 (Ne.symm n13) (Ne.symm n12) sub231
  have C012 : CircumRadiusSq (coords q₀) (coords q₁) (coords q₂) (r ^ 2) :=
    (on_circle_triangle_iff q₀ q₁ q₂ r hr0).mp f012
  have C013 : CircumRadiusSq (coords q₀) (coords q₁) (coords q₃) (r ^ 2) :=
    (on_circle_triangle_iff q₀ q₁ q₃ r hr0).mp f013
  have C230 : CircumRadiusSq (coords q₂) (coords q₃) (coords q₀) (r ^ 2) :=
    (on_circle_triangle_iff q₂ q₃ q₀ r hr0).mp f230
  have C231 : CircumRadiusSq (coords q₂) (coords q₃) (coords q₁) (r ^ 2) :=
    (on_circle_triangle_iff q₂ q₃ q₁ r hr0).mp f231
  have memq0 : q₀ ∈ (X : Set ℝ²) := hQX (by simp)
  have memq1 : q₁ ∈ (X : Set ℝ²) := hQX (by simp)
  have memq2 : q₂ ∈ (X : Set ℝ²) := hQX (by simp)
  have memq3 : q₃ ∈ (X : Set ℝ²) := hQX (by simp)
  have ncol (a b c : ℝ²) (ha : a ∈ (X : Set ℝ²)) (hb : b ∈ (X : Set ℝ²)) (hc : c ∈ (X : Set ℝ²))
      (hab : a ≠ b) (hbc' : b ≠ c) (hac' : a ≠ c) :
      cross (coords a) (coords b) (coords c) ≠ 0 := by
    intro z
    exact gp.1 ha hb hc hab hbc' hac' (collinear_of_cross_zero hab z)
  have nc012 := ncol q₀ q₁ q₂ memq0 memq1 memq2 n01 n12 n02
  have nc013 := ncol q₀ q₁ q₃ memq0 memq1 memq3 n01 n13 n03
  have nc023 := ncol q₀ q₂ q₃ memq0 memq2 memq3 n02 n23 n03
  have nc123 := ncol q₁ q₂ q₃ memq1 memq2 memq3 n12 n23 n13
  have hdet : det4 (coords q₀) (coords q₁) (coords q₂) (coords q₃) ≠ 0 := by
    intro z
    obtain ⟨r', o', ho'⟩ := (det4_zero_iff_four_on_circle q₀ q₁ q₂ q₃ nc012).mp z
    exact gp.2 (({q₀, q₁, q₂, q₃} : Finset ℝ²) : Set ℝ²) (Finset.coe_subset.mpr hQX)
      (by rw [Set.ncard_coe_finset]; exact card4)
      ⟨o', r', fun p hp => ho' p hp⟩
  have ncoords : ∀ {p q : ℝ²}, p ≠ q → coords p ≠ coords q := fun h e => h (coords_injective e)
  have dich := monoK4_dichotomy (coords q₀) (coords q₁) (coords q₂) (coords q₃)
    (ncoords n01) (ncoords n02) (ncoords n03) (ncoords n12) (ncoords n13) (ncoords n23)
    nc012 nc013 nc023 nc123 hdet C012 C013 C230 C231
  rcases dich with ⟨hp1, hp2⟩ | hor
  · have hpar : q₀ + q₁ = q₂ + q₃ := by
      refine coords_injective ?_
      simp only [coords]
      exact Prod.ext hp1 hp2
    have hX0 : q₀ ∈ X := hQX (by simp)
    have hX1 : q₁ ∈ X := hQX (by simp)
    have hX2 : q₂ ∈ X := hQX (by simp)
    have hX3 : q₃ ∈ X := hQX (by simp)
    exact absurd hpar (OMA.CircumradiusHyperbola.eq_radius_four_no_parallelogram gp.2
      hX0 hX1 hX2 hX3 card4 f012 f013 f023)
  · exact ⟨q₀, q₁, q₂, q₃, rfl, hor.1, hor.2⟩

open Finset EuclideanGeometry Erdos827 in
/-- All four orthocentrisms at once: every point is the orthocentre of the
triangle formed by the other three. -/
theorem monoK4_orthocentric_all {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {Q : Finset ℝ²} (hQX : Q ⊆ X) (hQ4 : Q.card = 4) {r : ℝ}
    (hQr : ∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) :
    ∃ q₀ q₁ q₂ q₃ : ℝ², Q = {q₀, q₁, q₂, q₃} ∧
      ((q₀ 0 - q₃ 0) * (q₁ 0 - q₂ 0) + (q₀ 1 - q₃ 1) * (q₁ 1 - q₂ 1) = 0 ∧
       (q₀ 0 - q₂ 0) * (q₁ 0 - q₃ 0) + (q₀ 1 - q₂ 1) * (q₁ 1 - q₃ 1) = 0 ∧
       (q₀ 0 - q₁ 0) * (q₂ 0 - q₃ 0) + (q₀ 1 - q₁ 1) * (q₂ 1 - q₃ 1) = 0) ∧
      ((q₂ 0 - q₀ 0) * (q₁ 0 - q₃ 0) + (q₂ 1 - q₀ 1) * (q₁ 1 - q₃ 1) = 0 ∧
       (q₂ 0 - q₁ 0) * (q₀ 0 - q₃ 0) + (q₂ 1 - q₁ 1) * (q₀ 1 - q₃ 1) = 0 ∧
       (q₂ 0 - q₃ 0) * (q₀ 0 - q₁ 0) + (q₂ 1 - q₃ 1) * (q₀ 1 - q₁ 1) = 0) ∧
      ((q₁ 0 - q₀ 0) * (q₂ 0 - q₃ 0) + (q₁ 1 - q₀ 1) * (q₂ 1 - q₃ 1) = 0 ∧
       (q₁ 0 - q₂ 0) * (q₀ 0 - q₃ 0) + (q₁ 1 - q₂ 1) * (q₀ 1 - q₃ 1) = 0 ∧
       (q₁ 0 - q₃ 0) * (q₀ 0 - q₂ 0) + (q₁ 1 - q₃ 1) * (q₀ 1 - q₂ 1) = 0) ∧
      ((q₀ 0 - q₁ 0) * (q₂ 0 - q₃ 0) + (q₀ 1 - q₁ 1) * (q₂ 1 - q₃ 1) = 0 ∧
       (q₀ 0 - q₂ 0) * (q₁ 0 - q₃ 0) + (q₀ 1 - q₂ 1) * (q₁ 1 - q₃ 1) = 0 ∧
       (q₀ 0 - q₃ 0) * (q₁ 0 - q₂ 0) + (q₀ 1 - q₃ 1) * (q₁ 1 - q₂ 1) = 0) := by
  obtain ⟨q₀, q₁, q₂, q₃, hQ, hA, hB⟩ := monoK4_orthocentric gp hQX hQ4 hQr
  have h3 : (q₀ 0 - q₁ 0) * (q₂ 0 - q₃ 0) + (q₀ 1 - q₁ 1) * (q₂ 1 - q₃ 1) = 0 :=
    dotd_third_of_orthocentric (coords q₀) (coords q₁) (coords q₂) (coords q₃) ⟨hA, hB⟩
  refine ⟨q₀, q₁, q₂, q₃, hQ, ⟨hA, hB, h3⟩, ?_, ?_, ?_⟩
  · exact ⟨by linear_combination -hB, by linear_combination -hA, by linear_combination h3⟩
  · exact ⟨by linear_combination -h3, by linear_combination hA, by linear_combination hB⟩
  · exact ⟨h3, hB, hA⟩


-- ============================================================================
-- Part D: leaf plumbing — the H3 clause hands over the saturated-Q data, so the
-- geometric closure ALONE proves H3 (child H1 of PR #307452 is not needed for
-- this leaf).  `Closure` is child H2 of that reduction, copied verbatim.
-- ============================================================================

open Finset EuclideanGeometry Erdos827 in
abbrev Closure : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let EX := ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)
  let Def' := ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
    ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
      ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)
  43252 + 19 * Def' ≤ EX →
  (∀ S ⊆ X, (∃ (M : ℝ²) (A B C : ℝ), A^2+B^2 ≠ 0 ∧
        ∀ x ∈ S, A*((4*x 0-M 0)^2-(4*x 1-M 1)^2)+B*(2*(4*x 0-M 0)*(4*x 1-M 1)) = C) → S.card ≤ 24) →
  23310 + 21 * Def' ≤ EX →
  38 * (X.filter (fun x => x ∉ convexHull ℝ ((X.erase x : Finset ℝ²) : Set ℝ²))).card ≤ 222 + Def' →
  ∀ (r : ℝ), ∀ Q ⊆ X, Q.card = 4 →
    (∀ T ∈ Q.powersetCard 3, OnCircleOfRadius T r) →
    (∀ B ∈ Q.powersetCard 2, ∀ z ∈ X \ Q, ¬OnCircleOfRadius (insert z B) r) →
    396 ≤ (((X \ Q).powersetCard 2).filter (fun P => ∀ b ∈ Q, ¬OnCircleOfRadius (insert b P) r)).card →
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- **H3 follows from the geometric closure alone.** -/
theorem H3_of_closure (hclo : Closure) :
    OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1.H3 := by
  intro X size gp EX D h1 hcap hd hull a ha F s hs Db hDb C hC hCr haD r hr Q hQX hQ4 haQ hQr hnsat G hG hno3 h249
  exact hclo X size gp h1 hcap hd hull r Q hQX hQ4 hQr hnsat hG
end OMA.OrthoClass


theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1.H3 := by
  apply OMA.OrthoClass.H3_of_closure
  -- THE ONLY REMAINING GAP: the geometric closure -
  --   (4 budgets + saturated mono-K4 Q (now known orthocentric) + >= 396 free outside pairs)
  --   => a rainbow five-set. See desk notes / NOTES turn 327 for the full reduction analysis.
  sorry

