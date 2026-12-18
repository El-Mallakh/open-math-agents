import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1

/-!
# Step Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3

High-excess core of the n_five_le tree: four budgets + a saturated monochromatic
K4 (an orthocentric system by the inlined t327 classification) with >= 396 free
outside pairs => a rainbow five-set. Inlined helpers: the orthocentric
classification (Principia n4=7 machinery + the gabrielmontufar radius bridge)
and the leaf plumbing `H3_of_closure`. The single remaining `sorry` is exactly
the geometric closure. t356: `OMA.RadTransport827` (appended at the end of this
file) kernelizes the rad-transport toolkit the closure needs: the well-defined
canonical circumradius map `circumradiusOf` (t355 kit + Classical.choose), the
OnCircleOfRadius bridge, `bad_witness_rad` / `bad_witness_rad_gp`, and
`hasDistinctCircumradii_iff_radiusInj` - std-3 axioms only, sorry-free.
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

/-- **Orthocentric bridge (Principia, DistinctCircumradii/SevenPoints.lean, verbatim
certificate).** Two perpendicularities of a quadruple force the equal-circumradius
witness identity `Psi u v c d = 0`. -/
theorem psi_of_orthocentric' {u v c d : Pt}
    (h1 : dotd u v c d = 0) (h2 : dotd u c v d = 0) : Psi u v c d = 0 := by
  simp only [dotd, Psi, qq, cross] at h1 h2 ⊢
  linear_combination
    (-((c.1 - d.1) * (c.2 - u.2) - (c.2 - d.2) * (c.1 - u.1))
      - ((v.1 - u.1) * (c.2 - u.2) - (v.2 - u.2) * (c.1 - u.1))) * h1
    + (((v.1 - u.1) * (d.2 - u.2) - (v.2 - u.2) * (d.1 - u.1))
      + ((v.1 - u.1) * (c.2 - u.2) - (v.2 - u.2) * (c.1 - u.1))) * h2

/-- **All four face circumradii of an orthocentric system are equal** - the
circumradius form (Principia `eqRadSq_of_orthocentric`): under the GP side
conditions, two circumradius witnesses of an orthocentric quadruple coincide.
This is the construction-direction bridge: a triangle of X whose orthocentre
lies in X yields a monochromatic K4 at the common radius. -/
theorem eqRadSq_of_orthocentric' {u v c d : Pt} {r s : ℝ}
    (hab : u ≠ v) (hc : ¬ Collinear3 u v c) (hd : ¬ Collinear3 u v d)
    (hcyc : ¬ Concyclic4 u v c d)
    (hr : CircumRadiusSq u v c r) (hs : CircumRadiusSq u v d s)
    (h1 : dotd u v c d = 0) (h2 : dotd u c v d = 0) : r = s :=
  (eqRadSq_iff_psi hab hc hd hcyc hr hs).mpr (psi_of_orthocentric' h1 h2)

end OMA.OrthoClass

-- ============================================================================
-- t328 (2026-12-17): fan-bound interlock helpers (kernel-checked, ZERO sorries,
-- std-3 axioms only). `fanEX`: every 37-point general-position set satisfies
--   EX + 18 * Def' <= 803862
-- with the clause's own Nat-truncated sums; corollaries: budget 1 (43252 +
-- 19 Def' <= EX) forces Def' <= 20557, budget 2 (23310 + 21 Def' <= EX) forces
-- Def' <= 20014. Sources (credited in-file): @mht77's merged fan_bound
-- (proofs/...R1.H3.R3.H1.R1.H2.R1.H2.lean); dependency lemmas from
-- reductions/...R1.H3.R3.lean (OMA.DenseMany - DavidZag, after @ivillar,
-- @Genbox, Marcus Buffett, @lettucrisp); adj_upper_def + pair_ordered_le
-- (@bnb9001 lineage); radius_coloring / edge_fiber (OMA.CircumradiusOverlap,
-- reductions/...R2.lean - already in this module's import chain).
-- Canonical scratch + compile logs: .oma/scratch/t328_fanex.lean,
-- compile_t328_r{1..5}.log.
-- ============================================================================

namespace OMA.FanEx827
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

-- | exchange: double count of a relation (reductions/...R2.lean, OMA.CircumradiusOverlap)
lemma exchange {β γ : Type*} (S : Finset β) (T : Finset γ) (R : β → γ → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ S, (T.filter (R a)).card) = ∑ b ∈ T, (S.filter fun a => R a b).card := by
  simp only [card_filter]
  exact sum_comm


-- | card_filter_prod (reductions/...R1.H3.R3.lean, OMA.DenseMany)
lemma card_filter_prod {β γ : Type*} (s : Finset β) (t : Finset γ) (P : β → γ → Prop)
    [∀ a b, Decidable (P a b)] :
    ((s ×ˢ t).filter (fun x => P x.1 x.2)).card = ∑ a ∈ s, (t.filter (P a)).card := by
  rw [card_filter, sum_product]
  simp only [card_filter]

-- | vertex_fiber (reductions/...R1.H3.R3.lean, OMA.DenseMany)
lemma vertex_fiber (X : Finset α) (c : Finset α → ℝ) (a : α) (r : ℝ) (k : ℕ)
    (cap : (((X.erase a).powersetCard 2).filter (fun B => c (insert a B)=r)).card ≤ k) :
    (((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T=r)).card ≤ k := by
  apply le_trans _ cap
  apply card_le_card_of_injOn (fun T : Finset α => T.erase a)
  · intro T hT
    obtain ⟨hT,col⟩ := mem_filter.mp hT
    obtain ⟨hT,contains⟩ := mem_filter.mp hT
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT
    have ha := singleton_subset_iff.mp contains
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨erase_subset_erase _ sub,?_⟩,?_⟩
    · rw [card_erase_of_mem ha,sz]
    · simpa only [insert_erase ha] using col
  · intro T hT U hU eq
    have h (V) (hv : V ∈ ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T=r)) :
        a∈V := singleton_subset_iff.mp (mem_filter.mp (mem_filter.mp hv).1).2
    exact (insert_erase (h _ hT)).symm.trans ((congrArg (insert a) eq).trans (insert_erase (h _ hU)))

-- | Gv_card (reductions/...R1.H3.R3.lean, OMA.DenseMany)
lemma Gv_card (X : Finset α) (hX : X.card = 37) {a : α} (ha : a ∈ X) : (((X.powersetCard 3).filter (a ∈ ·))).card = 630 := by
  have e : ((X.powersetCard 3).filter (a ∈ ·)) = (X.powersetCard 3).filter ({a} ⊆ ·) := by
    exact filter_congr (fun T _ => singleton_subset_iff.symm)
  rw [e, card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp), hX,
    card_singleton]; decide

-- | fan_degree' (reductions/...R1.H3.R3.lean, OMA.DenseMany)
theorem fan_degree' {α : Type*} [DecidableEq α] (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter fun z => c (insert z B)=r).card≤2)
    {a : α} (ha : a ∈ X) (r : ℝ) (b : α) :
    let L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r
    (L.filter (b ∈ ·)).card ≤ 2 := by
  dsimp only
  let L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r
  let U := L.biUnion id
  have support : U ⊆ X.erase a := by
    intro x hx
    obtain ⟨B,hB,mem⟩ := mem_biUnion.mp hx
    exact (mem_powersetCard.mp (mem_filter.mp hB).1).1 mem
  change (L.filter (b ∈ ·)).card ≤ 2
  by_cases inU : b ∈ U
  ·
    have hb : b ∈ X.erase a := support inU
    have ba : b ≠ a := (mem_erase.mp hb).1
    let P : Finset α := {a,b}
    have sz : P.card = 2 := card_pair ba.symm
    have hP : P ⊆ X := insert_subset ha (singleton_subset_iff.mpr (mem_erase.mp hb).2)
    let T := (X\P).filter fun z => c (insert z P) = r
    have sub : L.filter (b ∈ ·) ⊆ T.image (fun z => ({b,z} : Finset α)) := by
      intro B h
      obtain ⟨hB,bB⟩ := mem_filter.mp h
      obtain ⟨hB,col⟩ := mem_filter.mp hB
      obtain ⟨inV,szB⟩ := mem_powersetCard.mp hB
      obtain ⟨z,ne,w,eq⟩ := Finset.card_eq_two.mp szB
      rcases (show b = z ∨ b = ne by simpa [eq] using bB) with e|e
      · subst z
        have hn := mem_erase.mp (inV (show ne∈B by simp [eq]))
        exact mem_image.mpr ⟨ne,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn.2,by simp [P,hn.1,w.symm]⟩,
          by convert col using 2; ext x; simp [P,eq]; tauto⟩,eq.symm⟩
      · subst ne
        have hn := mem_erase.mp (inV (show z∈B by simp [eq]))
        exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn.2,by simp [P,hn.1,w]⟩,
          by convert col using 2; ext x; simp [P,eq]; tauto⟩,by rw [eq,pair_comm]⟩
    exact (card_le_card sub).trans (card_image_le.trans (edges P hP sz r))
  · have empty : L.filter (b ∈ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B h
      obtain ⟨hB,hb⟩ := mem_filter.mp h
      exact inU (mem_biUnion.mpr ⟨B,hB,hb⟩)
    simp [empty]

-- | fan_le (reductions/...R1.H3.R3.lean, OMA.DenseMany)
lemma fan_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card=37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter fun z => c (insert z B)=r).card≤2)
    {a : α} (ha : a ∈ X) (r : ℝ) :
    (((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r).card ≤ 36 := by
  classical
  set L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B)=r with hL
  have deg (b : α) : (L.filter (b ∈ ·)).card ≤ 2 := fan_degree' X c edges ha r b
  have ex := exchange (X.erase a) L (fun b B => b ∈ B)
  have each (B) (hB : B ∈ L) : ((X.erase a).filter (· ∈ B)).card = 2 := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp (mem_filter.mp hB).1
    rw [← sz]; congr 1; ext x; simp only [mem_filter]; exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
  rw [sum_congr rfl each, sum_const, smul_eq_mul] at ex
  have up : ∑ b ∈ X.erase a, (L.filter (b ∈ ·)).card ≤ ∑ b ∈ X.erase a, 2 := sum_le_sum fun b _ => deg b
  rw [sum_const, smul_eq_mul, card_erase_of_mem ha, hX] at up
  omega

-- | pair_ordered_le (reductions/...R1.H3.R3.lean, OMA.DenseMany; edge_fiber call qualified
--   to OMA.CircumradiusOverlap.edge_fiber, already in this module's import chain)
/-- Ordered equal-colour pairs of triangles through a fixed pair: at most 34. -/
lemma pair_ordered_le (X B : Finset α) (c : Finset α → ℝ) (hX : X.card = 37) (bx : B ⊆ X)
    (sb : B.card = 2) (cap : ∀ r, ((X\B).filter fun z => c (insert z B)=r).card ≤ 2) :
    (((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))).card ≤ 34 := by
  set S := (X.powersetCard 3).filter (B ⊆ ·) with hSdef
  have hS : S.card = 35 := by
    rw [hSdef, card_filter_powersetCard_subset _ _ _ bx (by omega), sb, hX]; decide
  rw [card_filter_prod S S (fun p q => q ≠ p ∧ c q = c p)]
  have eqv (p) : S.filter (fun q => q ≠ p ∧ c q = c p) = (S.filter (fun q => c q = c p)).erase p := by
    ext q; simp only [mem_filter, mem_erase]; tauto
  simp only [eqv]
  have fib (r) : (S.filter (fun q => c q = r)).card ≤ 2 := OMA.CircumradiusOverlap.edge_fiber X B c r sb (cap r)
  have le1 (p) (hp : p ∈ S) : ((S.filter (fun q => c q = c p)).erase p).card ≤ 1 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hp, rfl⟩ : p ∈ S.filter (fun q => c q = c p))]
    have := fib (c p); omega
  have tot : ∑ p ∈ S, ((S.filter (fun q => c q = c p)).erase p).card ≤ 35 := by
    calc _ ≤ ∑ p ∈ S, 1 := sum_le_sum le1
      _ = 35 := by simp [hS]
  have ev : Even (∑ p ∈ S, ((S.filter (fun q => c q = c p)).erase p).card) := by
    rw [← sum_fiberwise_of_maps_to (g := c) (t := S.image c) (fun p hp => mem_image_of_mem c hp)]
    apply even_sum
    intro r _
    have h (p) (hp : p ∈ S.filter (fun p => c p = r)) :
        ((S.filter (fun q => c q = c p)).erase p).card = (S.filter (fun q => c q = r)).card - 1 := by
      obtain ⟨hp, e⟩ := mem_filter.mp hp
      rw [e, card_erase_of_mem (mem_filter.mpr ⟨hp, e⟩)]
    rw [sum_congr rfl h, sum_const, smul_eq_mul]
    exact Nat.even_mul_pred_self _
  obtain ⟨k, hk⟩ := ev
  omega

/-- Two distinct faces of a four-set share an edge and span it. -/

-- | adj_upper_def (reductions/...R1.H3.R3.H1.R1.lean, @bnb9001)
lemma adj_upper_def (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    (((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2))).card + ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) ≤ 22644 := by
  have sub : ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)) ⊆ (X.powersetCard 2).biUnion (fun B =>
      ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))) := by
    intro x hx
    obtain ⟨hx, ne, col, int⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    refine mem_biUnion.mpr ⟨x.1 ∩ x.2, mem_powersetCard.mpr
      ⟨inter_subset_left.trans (mem_powersetCard.mp h1).1, int⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h1, inter_subset_left⟩,
      mem_filter.mpr ⟨h2, inter_subset_right⟩⟩, ne, col⟩
  have le := (card_le_card sub).trans card_biUnion_le
  have each : ∀ B ∈ X.powersetCard 2, ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card + (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card) = 34 := by
    intro B hB
    obtain ⟨bx, sb⟩ := mem_powersetCard.mp hB
    have := pair_ordered_le X B c hX bx sb (edges B bx sb)
    omega
  have tot : ∑ B ∈ X.powersetCard 2, (((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card + (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)) = 22644 := by
    rw [sum_congr rfl each, sum_const, card_powersetCard, hX, smul_eq_mul,
      show Nat.choose 37 2 = 666 by decide]
  rw [sum_add_distrib] at tot
  omega



end OMA.FanEx827

-- | FanBound827 (verbatim @mht77 block, two namespace adaptations)
namespace OMA.FanBound827
open Finset OMA.FanEx827
open scoped Classical
variable {α : Type*} [DecidableEq α]

/-- One radius class `K` at a vertex `a`, with `e` triangles: `4 e ≤ 72 + (ordered adjacent pairs in K)`.
Every other point lies on `d` triangles of `K`, and `2 d ≤ 2 + d (d - 1)`. -/
lemma class_bound (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37) {a : α} (ha : a ∈ X) (r : ℝ) :
    4 * (((X.powersetCard 3).filter (a ∈ ·)).filter (fun T => c T = r)).card ≤
      72 + ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter (fun T => c T = r),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card := by
  set G := (X.powersetCard 3).filter (a ∈ ·) with hG
  set K := G.filter (fun T => c T = r) with hK
  have link : ∀ T ∈ K, (X.erase a).filter (fun b => b ∈ T) = T.erase a := by
    intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp (mem_filter.mp hT).1
    obtain ⟨tx, -⟩ := mem_powersetCard.mp hT3
    ext z
    simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, tx h.2⟩, h.2⟩⟩
  have flags : ∑ b ∈ X.erase a, (K.filter (b ∈ ·)).card = 2 * K.card := by
    rw [exchange (X.erase a) K (fun b T => b ∈ T), mul_comm, ← smul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro T hT
    obtain ⟨hT3, aT⟩ := mem_filter.mp (mem_filter.mp hT).1
    rw [link T hT, card_erase_of_mem aT, (mem_powersetCard.mp hT3).2]
  have adjlow : ∀ T ∈ K, ∑ b ∈ T.erase a, ((K.filter (b ∈ ·)).card - 1) ≤
      (G.filter (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card := by
    intro T hT
    obtain ⟨hTG, cT⟩ := mem_filter.mp hT
    obtain ⟨hT3, aT⟩ := mem_filter.mp hTG
    obtain ⟨-, t3⟩ := mem_powersetCard.mp hT3
    have e1 : ∀ b ∈ T.erase a,
        (K.filter (b ∈ ·)).card - 1 = ((K.filter (b ∈ ·)).erase T).card := by
      intro b hb
      rw [card_erase_of_mem (mem_filter.mpr ⟨hT, (mem_erase.mp hb).2⟩)]
    rw [sum_congr rfl e1, ← card_biUnion]
    · apply card_le_card
      intro w hw
      obtain ⟨b, hb, hw⟩ := mem_biUnion.mp hw
      obtain ⟨wT, hw⟩ := mem_erase.mp hw
      obtain ⟨hwK, bw⟩ := mem_filter.mp hw
      obtain ⟨hwG, cw⟩ := mem_filter.mp hwK
      obtain ⟨hw3, aw⟩ := mem_filter.mp hwG
      obtain ⟨ba, bT⟩ := mem_erase.mp hb
      have w3 := (mem_powersetCard.mp hw3).2
      refine mem_filter.mpr ⟨hwG, aT, aw, Ne.symm wT, cT.trans cw.symm, ?_⟩
      have ge : 2 ≤ (T ∩ w).card := by
        have sub : ({a, b} : Finset α) ⊆ T ∩ w := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact mem_inter.mpr ⟨aT, aw⟩
          · rw [mem_singleton.mp hx]; exact mem_inter.mpr ⟨bT, bw⟩
        have := card_le_card sub
        rwa [card_pair (Ne.symm ba)] at this
      have le : (T ∩ w).card ≤ 2 := by
        by_contra h
        have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := T) (s₂ := w)) (by omega)
        have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := T) (s₂ := w)) (by omega)
        exact wT (e2.symm.trans e1)
      omega
    · intro b hb b' hb' ne
      have hb2 : b ∈ T.erase a := hb
      have hb2' : b' ∈ T.erase a := hb'
      obtain ⟨ba, bT⟩ := mem_erase.mp hb2
      obtain ⟨ba', bT'⟩ := mem_erase.mp hb2'
      refine disjoint_left.mpr ?_
      intro w h1 h2
      obtain ⟨wT, h1⟩ := mem_erase.mp h1
      obtain ⟨hwK, bw⟩ := mem_filter.mp h1
      obtain ⟨-, bw'⟩ := mem_filter.mp (mem_erase.mp h2).2
      obtain ⟨hw3, aw⟩ := mem_filter.mp (mem_filter.mp hwK).1
      have w3 := (mem_powersetCard.mp hw3).2
      have c3 : ({a, b, b'} : Finset α).card = 3 :=
        card_eq_three.mpr ⟨a, b, b', Ne.symm ba, Ne.symm ba', ne, rfl⟩
      have subT : ({a, b, b'} : Finset α) ⊆ T := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact aT
        · exact bT
        · exact bT'
      have subw : ({a, b, b'} : Finset α) ⊆ w := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact aw
        · exact bw
        · exact bw'
      have eT := eq_of_subset_of_card_le subT (by omega)
      have ew := eq_of_subset_of_card_le subw (by omega)
      exact wT (ew.symm.trans eT)
  have swap : ∑ T ∈ K, ∑ b ∈ T.erase a, ((K.filter (b ∈ ·)).card - 1) =
      ∑ b ∈ X.erase a, (K.filter (b ∈ ·)).card * ((K.filter (b ∈ ·)).card - 1) := by
    have h1 : ∀ T ∈ K, ∑ b ∈ T.erase a, ((K.filter (b ∈ ·)).card - 1) =
        ∑ b ∈ X.erase a, if b ∈ T then ((K.filter (b ∈ ·)).card - 1) else 0 := by
      intro T hT
      rw [← sum_filter, link T hT]
    rw [sum_congr rfl h1, sum_comm]
    apply sum_congr rfl
    intro b _
    rw [← sum_filter, sum_const, smul_eq_mul]
  have perb : ∀ b ∈ X.erase a, 2 * (K.filter (b ∈ ·)).card ≤
      2 + (K.filter (b ∈ ·)).card * ((K.filter (b ∈ ·)).card - 1) := by
    intro b _
    generalize (K.filter (b ∈ ·)).card = d
    rcases d with _ | _ | d
    · omega
    · omega
    · have h : d + 1 + 1 - 1 = d + 1 := by omega
      rw [h]
      nlinarith
  have s1 := sum_le_sum perb
  rw [← mul_sum, flags, sum_add_distrib, sum_const, card_erase_of_mem ha, hX, smul_eq_mul,
    ← swap] at s1
  have s2 := sum_le_sum adjlow
  omega

/-- All triangles at one vertex: `Σ (class size - 1) ≤ 17 * 630 + 9 * (ordered adjacent pairs)`. -/
lemma vertex_fan (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    {a : α} (ha : a ∈ X) :
    ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1) ≤
      10710 + 9 * ∑ g ∈ (X.powersetCard 3).filter (a ∈ ·),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card := by
  set G := (X.powersetCard 3).filter (a ∈ ·) with hG
  have per : ∀ r ∈ G.image c,
      ∑ T ∈ G.filter (fun T => c T = r), ((G.filter (fun U => c U = c T)).card - 1) ≤
      ∑ T ∈ G.filter (fun T => c T = r), (17 + 9 * (G.filter
        (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) := by
    intro r _
    have cb := class_bound X c hX ha r
    rw [← hG] at cb
    have e36 : (G.filter (fun T => c T = r)).card ≤ 36 := by
      have conv : G.filter (fun T => c T = r) =
          ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T = r) := by
        congr 1
        exact filter_congr (fun T _ => singleton_subset_iff.symm)
      rw [conv]
      exact vertex_fiber X c a r 36 (fan_le X c hX edges ha r)
    have lhs : ∑ T ∈ G.filter (fun T => c T = r), ((G.filter (fun U => c U = c T)).card - 1) =
        (G.filter (fun T => c T = r)).card * ((G.filter (fun T => c T = r)).card - 1) := by
      rw [← smul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro T hT
      rw [(mem_filter.mp hT).2]
    rw [lhs, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]
    generalize (∑ g ∈ G.filter (fun T => c T = r), (G.filter
      (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card) = S at cb ⊢
    generalize (G.filter (fun T => c T = r)).card = e at cb e36 ⊢
    by_cases small : e ≤ 18
    · exact (Nat.mul_le_mul_left e (by omega : e - 1 ≤ 17)).trans (Nat.le_add_right _ _)
    · obtain ⟨j, rfl⟩ : ∃ j, e = 18 + j := ⟨e - 18, by omega⟩
      have h1 : (18 + j) * j ≤ 36 * j := Nat.mul_le_mul_right j (by omega)
      have h2 : 18 + j - 1 = 17 + j := by omega
      rw [h2]
      nlinarith
  have key : ∑ T ∈ G, ((G.filter (fun U => c U = c T)).card - 1) ≤
      ∑ T ∈ G, (17 + 9 * (G.filter
        (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) := by
    calc ∑ T ∈ G, ((G.filter (fun U => c U = c T)).card - 1)
        = ∑ r ∈ G.image c, ∑ T ∈ G.filter (fun T => c T = r),
            ((G.filter (fun U => c U = c T)).card - 1) :=
          (sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem c hp) _).symm
      _ ≤ ∑ r ∈ G.image c, ∑ T ∈ G.filter (fun T => c T = r), (17 + 9 * (G.filter
            (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) :=
          sum_le_sum per
      _ = ∑ T ∈ G, (17 + 9 * (G.filter
            (fun w => a ∈ T ∧ a ∈ w ∧ T ≠ w ∧ c T = c w ∧ (T ∩ w).card = 2)).card) :=
          sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem c hp) _
  rw [sum_add_distrib, sum_const, hG, Gv_card X hX ha, smul_eq_mul, ← mul_sum] at key
  rw [hG]
  omega

/-- Fan bound: `Σ_a Σ_T (class size - 1) + 18 * (doubled pair deficit) ≤ 803862`. -/
theorem fan_bound (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2) :
    ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1)
      + 18 * ∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
          ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
      ≤ 803862 := by
  have sumA : ∑ a ∈ X, ∑ g ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card ≤
      2 * ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).card := by
    have step (a : α) : ∑ g ∈ (X.powersetCard 3).filter (a ∈ ·),
        (((X.powersetCard 3).filter (a ∈ ·)).filter
          (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card =
        ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x =>
          a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card := by
      rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3)
        (fun u v => a ∈ u ∧ a ∈ v ∧ u ≠ v ∧ c u = c v ∧ (u ∩ v).card = 2)]
      rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
      have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
          ((X.powersetCard 3).filter
            (fun v => a ∈ g ∧ a ∈ v ∧ g ≠ v ∧ c g = c v ∧ (g ∩ v).card = 2)).card = 0 := by
        apply sum_eq_zero
        intro g hg
        apply card_eq_zero.mpr
        apply filter_eq_empty_iff.mpr
        intro x _ h
        exact (mem_filter.mp hg).2 h.1
      rw [z, add_zero]
      apply sum_congr rfl
      intro g hg
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.2.1⟩, h.2⟩⟩
    simp only [step]
    rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3)
      (fun a x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)]
    calc ∑ x ∈ X.powersetCard 3 ×ˢ X.powersetCard 3, (X.filter (fun a =>
            a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card
        ≤ ∑ x ∈ X.powersetCard 3 ×ˢ X.powersetCard 3,
            (if x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2 then 2 else 0) := by
          apply sum_le_sum
          intro x _
          split_ifs with h
          · rw [← h.2.2]
            apply card_le_card
            intro z hz
            obtain ⟨-, z1, z2, -⟩ := mem_filter.mp hz
            exact mem_inter.mpr ⟨z1, z2⟩
          · apply le_of_eq
            apply card_eq_zero.mpr
            apply filter_eq_empty_iff.mpr
            intro z _ hz
            exact h ⟨Ne.symm hz.2.2.1, hz.2.2.2.1.symm, hz.2.2.2.2⟩
      _ = 2 * ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
            (fun x₀ => x₀.2 ≠ x₀.1 ∧ c x₀.2 = c x₀.1 ∧ (x₀.1 ∩ x₀.2).card = 2)).card := by
          rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  have up := adj_upper_def X c hX edges
  have tot := sum_le_sum (fun a ha => vertex_fan X c hX edges ha)
  rw [sum_add_distrib, sum_const, hX, smul_eq_mul, ← mul_sum] at tot
  omega

end OMA.FanBound827
open Finset EuclideanGeometry Erdos827 in
open scoped Classical in
/-- **The fan-bound interlock.** For every 37-point general-position set,
the leaf clause's `EX` and `Def'` satisfy `EX + 18 * Def' <= 803862`. -/
theorem OMA.FanEx827.fanEX (X : Finset ℝ²) (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) :
    (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
          ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)))
      + 18 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
          ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
            ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 803862 := by
  obtain ⟨c, track, cap⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  have e1 : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12))) =
      (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 12)) := by
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp hT
    have feq : (X.powersetCard 3).filter (fun U => b ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) =
        ((X.powersetCard 3).filter (b ∈ ·)).filter (fun U => c U = c T) := by
      ext U
      simp only [mem_filter]
      constructor
      · rintro ⟨h3, hb, h⟩
        exact ⟨⟨h3, hb⟩, (same T hT3 U h3).mp h⟩
      · rintro ⟨⟨h3, hb⟩, h⟩
        exact ⟨h3, hb, (same T hT3 U h3).mpr h⟩
    rw [feq]
  have le_pointwise : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 12)) ≤
      (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      ((((X.powersetCard 3).filter (a ∈ ·)).filter (fun U => c U = c T)).card - 1)) := by
    apply sum_le_sum
    intro a _
    apply sum_le_sum
    intro T _
    exact Nat.sub_le_sub_left (by decide : 1 ≤ 12) _
  have defeq : (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) =
      (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)) := by
    apply sum_congr rfl
    intro B _
    congr 2
    apply filter_congr
    intro x hx
    obtain ⟨h1, h2⟩ := mem_product.mp hx
    rw [same x.1 (mem_filter.mp h1).1 x.2 (mem_filter.mp h2).1]
  have fb := OMA.FanBound827.fan_bound X c hX cap
  rw [e1, defeq]
  omega

open Finset EuclideanGeometry Erdos827 in
open scoped Classical in
/-- Budget 1 + fan interlock: `Def' <= 20557`. -/
theorem OMA.FanEx827.budget1_def_le (X : Finset ℝ²) (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²))
    (b1 : 43252 + 19 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
      (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
          ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)))) :
    (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 20557 := by
  have := OMA.FanEx827.fanEX X hX gp
  omega

open Finset EuclideanGeometry Erdos827 in
open scoped Classical in
/-- Budget 2 + fan interlock: `Def' <= 20014`. -/
theorem OMA.FanEx827.budget2_def_le (X : Finset ℝ²) (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²))
    (b2 : 23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
      (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
          ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)))) :
    (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
        ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤ 20014 := by
  have := OMA.FanEx827.fanEX X hX gp
  omega



-- ============================================================================
-- t329 (2026-12-17): budget => rich vertex (kernel-checked, ZERO sorries,
-- std-3 axioms). The first budget forces a DENSE radius: some vertex a with
-- F_a(r) = {B in (X-a)^2 : {a} cup B on a circle of radius r} of card >= 13.
-- Proof: EX sums (n - 12) (Nat-truncated) over (a,T); every class size <= 12
-- makes all terms 0, so EX = 0, contradicting 43252 + 19 Def' <= EX. Class
-- sizes compared through the radius colouring c (radius_coloring, importable);
-- U |-> U.erase a injects {U in X^3 : a in U} into (X-a)^2.
-- Bridge for the closure: a mono K4 under GP is an orthocentric system =
-- {triangle, its orthocentre} (all four face circumradii automatically equal,
-- sine rule: angle BHC = 180 - A gives BC / sin(BHC) = 2R).
-- Canonical scratch: .oma/scratch/t329_rich.lean (RC=0, compile_t329_r*.log).
-- ============================================================================

namespace OMA.Rich827

open Finset EuclideanGeometry Erdos827
open scoped Classical

theorem rich_vertex_of_pos (X : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²))
    (hEX : 1 ≤ (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
        ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
          ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)))) :
    ∃ a ∈ X, ∃ r : ℝ,
      13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card := by
  obtain ⟨c, track, -⟩ := OMA.CircumradiusOverlap.radius_coloring X gp
  by_contra! h
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  have hz : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12))) = 0 := by
    apply sum_eq_zero
    intro a ha
    apply sum_eq_zero
    intro T hT
    obtain ⟨hT3, haT⟩ := mem_filter.mp hT
    obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.mp hT3
    have feq : (X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r) =
        (X.powersetCard 3).filter (fun U => a ∈ U ∧ c U = c T) := by
      apply filter_congr
      intro U hU
      exact and_congr_right fun _ => same T hT3 U hU
    rw [feq]
    have hle : ((X.powersetCard 3).filter (fun U => a ∈ U ∧ c U = c T)).card ≤ 12 := by
      have hinj : ((X.powersetCard 3).filter (fun U => a ∈ U ∧ c U = c T)).card ≤
          (((X.erase a).powersetCard 2).filter (fun B => c (insert a B) = c T)).card := by
        apply Finset.card_le_card_of_injOn (fun U => U.erase a)
        · intro U hU
          obtain ⟨hU3, hUa, hUc⟩ := by
            simpa using mem_filter.mp hU
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
          · intro x hx
            exact mem_erase.mpr ⟨ne_of_mem_erase hx, hU3.1 (mem_of_mem_erase hx)⟩
          · rw [card_erase_of_mem hUa, hU3.2]
          · rw [insert_erase hUa]; exact hUc
        · intro U₁ hU₁ U₂ hU₂ hEq
          obtain ⟨hU13, hU1a, -⟩ := by simpa using mem_filter.mp hU₁
          obtain ⟨hU23, hU2a, -⟩ := by simpa using mem_filter.mp hU₂
          have hEq' : U₁.erase a = U₂.erase a := hEq
          rw [← insert_erase hU1a, ← insert_erase hU2a]
          exact congrArg (insert a) hEq'
      have htrk : (((X.erase a).powersetCard 2).filter (fun B => c (insert a B) = c T)).card =
          (((X.erase a).powersetCard 2).filter (fun B =>
            OnCircleOfRadius (insert a B) (c T))).card := by
        congr 1
        apply filter_congr
        intro B hB
        obtain ⟨hBs, hBcard⟩ := mem_powersetCard.mp hB
        have hns : a ∉ B := fun hcon => notMem_erase a X (hBs hcon)
        have hsub : insert a B ⊆ X := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact ha
          · exact mem_of_mem_erase (hBs hx)
        have hc3 : (insert a B).card = 3 := by
          rw [card_insert_of_notMem hns, hBcard]
        exact (track (insert a B) hsub hc3 (c T))
      have hlt := h a ha (c T)
      omega
    exact Nat.sub_eq_zero_of_le hle
  have := hEX
  rw [hz] at this
  omega

theorem rich_vertex (X : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²))
    (b1 : 43252 + 19 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
          ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
            ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
        (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
          ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
            ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)))) :
    ∃ a ∈ X, ∃ r : ℝ,
      13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card :=
  rich_vertex_of_pos X gp (by omega)

/-- The SECOND budget also forces a dense radius. -/
theorem rich_vertex_b2 (X : Finset ℝ²)
    (gp : InGeneralPosition (X : Set ℝ²))
    (b2 : 23310 + 21 * (∑ B ∈ X.powersetCard 2, (34 - ((((X.powersetCard 3).filter (B ⊆ ·)) ×ˢ
          ((X.powersetCard 3).filter (B ⊆ ·))).filter (fun x => x.2 ≠ x.1 ∧
            ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card)) ≤
        (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
          ((((X.powersetCard 3).filter (fun U => a ∈ U ∧
            ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12)))) :
    ∃ a ∈ X, ∃ r : ℝ,
      13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card :=
  rich_vertex_of_pos X gp (by omega)

end OMA.Rich827


-- ============================================================================
-- t330 (2026-12-17): free396 - the closure's `396 <= G.card` premise is
-- AUTOMATIC (kernel-checked, ZERO sorries, std-3 axioms). Verbatim credited
-- copies of @DavidZag's private chain from reductions/
-- Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H3.R1.lean
-- (two_distances_dz, three_insert_impossible_dz, fan_degree_dz, free396;
-- their only non-Mathlib dependency is Mathlib's
-- eq_of_dist_eq_of_dist_eq_of_finrank_eq_two). Tight bound: C(33,2) = 528
-- total pairs, |Bad w| <= 33 per w via the degree-<=2 link count,
-- 528 - 4*33 = 396. Consequence: for ANY 4-subset Q and radius r, at least
-- 396 outside pairs avoid extension by every w in Q.
-- Canonical scratch: .oma/scratch/t330_free396.lean (RC=0).
-- ============================================================================

namespace OMA.Free396

open Finset EuclideanGeometry Erdos827
open scoped Classical

-- | two_distances (@DavidZag, reductions/...H3.R1.lean:94; Mathlib one-liner)
lemma two_distances_dz {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

-- | three_insert_impossible (@DavidZag, reductions/...H3.R1.lean:142)
lemma three_insert_impossible_dz {X E : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) (hEX : E ⊆ X) (hE : E.card = 2)
    {x y z : ℝ²} (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  have centers_ne {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X)
      (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r)
      (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huX
      · obtain rfl | hw := Finset.mem_insert.mp hw
        · exact hvX
        · exact hEX hw
    · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [huv, hu]),
        Finset.card_insert_of_notMem hv, hE]
    · refine ⟨c, r, fun w hw => ?_⟩
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huc _ (Finset.mem_insert_self ..)
      · exact hvc w hw
  obtain ⟨c, hc⟩ := h₁; obtain ⟨d, hd⟩ := h₂; obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun hh => centers_ne hxX hyX hx hy hxy hc (hh ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain h | h := two_distances_dz hab hcd
    ((dist_comm _ _).trans (hc a (by simp))) ((dist_comm _ _).trans (hd a (by simp)))
    ((dist_comm _ _).trans (he a (by simp))) ((dist_comm _ _).trans (hc b (by simp)))
    ((dist_comm _ _).trans (hd b (by simp))) ((dist_comm _ _).trans (he b (by simp)))
  · exact centers_ne hxX hzX hx hz hxz hc (h ▸ he)
  · exact centers_ne hyX hzX hy hz hyz hd (h ▸ he)

-- | fan_degree (@DavidZag, reductions/...H3.R1.lean:210)
lemma fan_degree_dz {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a : ℝ²} (ha : a ∈ X) (r : ℝ) (b : ℝ²) :
    ((((X.erase a).powersetCard 2).filter
      (fun P => OnCircleOfRadius (insert a P) r)).filter (b ∈ ·)).card ≤ 2 := by
  let L := ((X.erase a).powersetCard 2).filter (fun P => OnCircleOfRadius (insert a P) r)
  change (L.filter (b ∈ ·)).card ≤ 2
  by_cases hb : b ∈ X.erase a
  · have hba : b ≠ a := (mem_erase.mp hb).1
    have hbX : b ∈ X := (mem_erase.mp hb).2
    let E : Finset ℝ² := {a, b}
    have hEX : E ⊆ X := insert_subset ha (singleton_subset_iff.mpr hbX)
    have hEc : E.card = 2 := card_pair hba.symm
    let T := (X \ E).filter (fun z => OnCircleOfRadius (insert z E) r)
    have hT : T.card ≤ 2 := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp hlt
      obtain ⟨hxE, hxr⟩ := mem_filter.mp hx
      obtain ⟨hyE, hyr⟩ := mem_filter.mp hy
      obtain ⟨hzE, hzr⟩ := mem_filter.mp hz
      exact three_insert_impossible_dz gp.2 hEX hEc (mem_sdiff.mp hxE).1 (mem_sdiff.mp hyE).1
        (mem_sdiff.mp hzE).1 (mem_sdiff.mp hxE).2 (mem_sdiff.mp hyE).2 (mem_sdiff.mp hzE).2
        hxy hxz hyz hxr hyr hzr
    have hsub : L.filter (b ∈ ·) ⊆ T.image (fun z => ({b, z} : Finset ℝ²)) := by
      intro P hP
      obtain ⟨hPL, hbP⟩ := mem_filter.mp hP
      obtain ⟨hP2, hPr⟩ := mem_filter.mp hPL
      obtain ⟨hPsub, hPc⟩ := mem_powersetCard.mp hP2
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hPc
      rcases (show b = u ∨ b = v by simpa using hbP) with rfl | rfl
      · have hv := mem_erase.mp (hPsub (show v ∈ ({b, v} : Finset ℝ²) by simp))
        refine mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv.2, by simp [E, hv.1, huv.symm]⟩, ?_⟩, rfl⟩
        have heq : insert v E = insert a ({b, v} : Finset ℝ²) := by
          ext t; simp [E]; tauto
        rwa [heq]
      · have hu := mem_erase.mp (hPsub (show u ∈ ({u, b} : Finset ℝ²) by simp))
        refine mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu.2, by simp [E, hu.1, huv]⟩, ?_⟩,
          pair_comm b u⟩
        have heq : insert u E = insert a ({u, b} : Finset ℝ²) := by
          ext t; simp [E]; tauto
        rwa [heq]
    exact (card_le_card hsub).trans (card_image_le.trans hT)
  · have hempty : L.filter (b ∈ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hP
      obtain ⟨hPL, hbP⟩ := mem_filter.mp hP
      exact hb ((mem_powersetCard.mp (mem_filter.mp hPL).1).1 hbP)
    simp [hempty]

-- | free396 (@DavidZag's outside_pairs_396, reductions/...H3.R1.lean:311)
lemma free396 {X K : Finset ℝ²} (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) (hKX : K ⊆ X) (hKc : K.card = 4) (r : ℝ) :
    396 ≤ (((X \ K).powersetCard 2).filter
      (fun P => ∀ w ∈ K, ¬ OnCircleOfRadius (insert w P) r)).card := by
  let W := X \ K
  have hWc : W.card = 33 := by rw [card_sdiff_of_subset hKX, hX, hKc]
  let Bad (w : ℝ²) := (W.powersetCard 2).filter (fun P => OnCircleOfRadius (insert w P) r)
  have hBad_le (w : ℝ²) (hw : w ∈ K) : (Bad w).card ≤ 33 := by
    have hsub : Bad w ⊆ ((X.erase w).powersetCard 2).filter
        (fun P => OnCircleOfRadius (insert w P) r) := by
      intro P hP
      obtain ⟨hP2, hPr⟩ := mem_filter.mp hP
      obtain ⟨hPW, hPc⟩ := mem_powersetCard.mp hP2
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, hPc⟩, hPr⟩
      intro x hx
      have hxW := mem_sdiff.mp (hPW hx)
      exact mem_erase.mpr ⟨fun he => hxW.2 (he ▸ hw), hxW.1⟩
    have hdeg (x : ℝ²) : ((Bad w).filter (x ∈ ·)).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ hsub)).trans (fan_degree_dz gp (hKX hw) r x)
    have hsum1 : ∑ P ∈ Bad w, P.card = 2 * (Bad w).card := by
      rw [sum_congr rfl (fun P hP => (mem_powersetCard.mp (mem_filter.mp hP).1).2),
        sum_const, smul_eq_mul, mul_comm]
    have hsum2 : ∑ P ∈ Bad w, P.card = ∑ x ∈ W, ((Bad w).filter (x ∈ ·)).card := by
      have h1 : ∀ P ∈ Bad w, P.card = ∑ x ∈ W, if x ∈ P then 1 else 0 := by
        intro P hP
        have hPW := (mem_powersetCard.mp (mem_filter.mp hP).1).1
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hPW]
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl fun x _ => by rw [← card_filter]
    have hsum3 : ∑ x ∈ W, ((Bad w).filter (x ∈ ·)).card ≤ ∑ _x ∈ W, 2 :=
      sum_le_sum fun x _ => hdeg x
    simp only [sum_const, smul_eq_mul, hWc] at hsum3
    omega
  have hU_le : (K.biUnion Bad).card ≤ 132 := by
    calc (K.biUnion Bad).card ≤ ∑ w ∈ K, (Bad w).card := card_biUnion_le
      _ ≤ ∑ _w ∈ K, 33 := sum_le_sum hBad_le
      _ = 132 := by simp [hKc]
  have htot : (W.powersetCard 2).card = 528 := by rw [card_powersetCard, hWc]; decide
  have hfilt : (W.powersetCard 2).filter (fun P => ∀ w ∈ K, ¬ OnCircleOfRadius (insert w P) r) =
      W.powersetCard 2 \ K.biUnion Bad := by
    ext P
    simp only [mem_filter, mem_sdiff, mem_biUnion, Bad]
    constructor
    · rintro ⟨hP, hno⟩; exact ⟨hP, fun ⟨w, hw, _, hr⟩ => hno w hw hr⟩
    · rintro ⟨hP, hno⟩; exact ⟨hP, fun w hw hr => hno ⟨w, hw, hP, hr⟩⟩
  have hsubU : K.biUnion Bad ⊆ W.powersetCard 2 :=
    biUnion_subset.mpr fun _ _ => filter_subset _ _
  rw [hfilt, card_sdiff_of_subset hsubU, htot]
  omega


end OMA.Free396


/-
# t333 scratch: the equal-radius fiber bound (Route A ingredient)

`pair_radius_fiber`: for distinct u != v and radius rho, at most TWO points x outside
{u,v} of X form a triangle {u,v,x} of circumradius rho. Proof: the <= 2 circles of
radius rho through {u,v} (DavidZag's two_distances_dz: points equidistant from two
distinct points number at most 2) each hold <= 1 further point of X (no four concyclic),
so three candidates force four concyclic points - GP contradiction.

`poisoned_le`: at most 12 points x of X\Q are "rho-poisoned" through the edges of a
mono-K4 Q (6 Q-edges x 2) - this is the kernel form of the root intel's "<= 12 affected
per partial five-set" bound (NOTES 2026-12-11 line 73, gabrielmontufar root analysis).
-/

namespace OMA.Fiber827

open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Two points equidistant (r, s) from two distinct points: at most two positions.
@DavidZag lineage (reductions/...H3.R1.lean, also copied in OMA.Free396). -/
lemma two_distances_dz {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

/-- Four distinct points of X on one circle contradict NoFourConcyclic. -/
lemma no_four_on_circle (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    {p q s t : ℝ²} (hpX : p ∈ X) (hqX : q ∈ X) (hsX : s ∈ X) (htX : t ∈ X)
    (hpq : p ≠ q) (hps : p ≠ s) (hpt : p ≠ t) (hqs : q ≠ s) (hqt : q ≠ t) (hst : s ≠ t)
    (c : ℝ²) (r : ℝ) (hc : ∀ w ∈ ({p, q, s, t} : Finset ℝ²), dist w c = r) : False := by
  have hcard : ({p, q, s, t} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · intro h; simp only [mem_singleton] at h; tauto
    · intro h; simp only [mem_insert, mem_singleton] at h; tauto
    · intro h; simp only [mem_insert, mem_singleton] at h; tauto
  have hsub : (({p, q, s, t} : Finset ℝ²) : Set ℝ²) ⊆ (X : Set ℝ²) := by
    intro w hw
    have hw' : w ∈ ({p, q, s, t} : Finset ℝ²) := hw
    simp only [mem_insert, mem_singleton] at hw'
    rcases hw' with rfl | rfl | rfl | rfl <;> assumption
  have hnc : (({p, q, s, t} : Finset ℝ²) : Set ℝ²).ncard = 4 := by
    rw [Set.ncard_coe_finset, hcard]
  exact gp.2 _ hsub hnc (cospherical_def _ |>.mpr ⟨c, r, hc⟩)

/-- **Route A ingredient (kernel-checked).** For distinct u != v in X and radius rho,
at most two points x outside {u,v} form a triangle {u,v,x} of circumradius rho. -/
theorem pair_radius_fiber {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {u v : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v) (ρ : ℝ) :
    (((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ)).card ≤ 2 := by
  set S := ((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ) with hSdef
  by_contra! h3
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hxe : 1 < (S.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase x).card)
  obtain ⟨hyx', hyS⟩ := mem_erase.mp hy
  have hze : 0 < ((S.erase x).erase y).card := by rw [card_erase_of_mem hy]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hze
  obtain ⟨hzy, hzyS⟩ := mem_erase.mp hz
  obtain ⟨hzx', hzS⟩ := mem_erase.mp hzyS
  obtain ⟨hxX, hxO⟩ := by rw [hSdef] at hx; exact mem_filter.mp hx
  obtain ⟨hxv, hxX1⟩ := mem_erase.mp hxX
  obtain ⟨hxu, hxX2⟩ := mem_erase.mp hxX1
  obtain ⟨hyX, hyO⟩ := by rw [hSdef] at hyS; exact mem_filter.mp hyS
  obtain ⟨hyv, hyX1⟩ := mem_erase.mp hyX
  obtain ⟨hyu, hyX2⟩ := mem_erase.mp hyX1
  obtain ⟨hzX, hzO⟩ := by rw [hSdef] at hzS; exact mem_filter.mp hzS
  obtain ⟨hzv, hzX1⟩ := mem_erase.mp hzX
  obtain ⟨hzu, hzX2⟩ := mem_erase.mp hzX1
  obtain ⟨cx, hcx⟩ := hxO
  obtain ⟨cy, hcy⟩ := hyO
  obtain ⟨cz, hcz⟩ := hzO
  have hux : dist cx u = ρ := by rw [dist_comm]; exact hcx u (by simp)
  have hvx : dist cx v = ρ := by rw [dist_comm]; exact hcx v (by simp)
  have huy : dist cy u = ρ := by rw [dist_comm]; exact hcy u (by simp)
  have hvy : dist cy v = ρ := by rw [dist_comm]; exact hcy v (by simp)
  have huz : dist cz u = ρ := by rw [dist_comm]; exact hcz u (by simp)
  have hvz : dist cz v = ρ := by rw [dist_comm]; exact hcz v (by simp)

  by_cases hcc : cx = cy
  · exact no_four_on_circle X gp hu hv hxX2 hyX2 huv
      (Ne.symm hxu) (Ne.symm hyu) (Ne.symm hxv) (Ne.symm hyv) (Ne.symm hyx')
      cx ρ (by
        intro w hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with h | h | h | h
        · rw [h]; exact hcx u (by simp)
        · rw [h]; exact hcx v (by simp)
        · rw [h]; exact hcx x (by simp)
        · rw [h, hcc]; exact hcy y (by simp))
  · obtain hczz | hczz := two_distances_dz huv hcc hux huy huz hvx hvy hvz
    · exact no_four_on_circle X gp hu hv hxX2 hzX2 huv
        (Ne.symm hxu) (Ne.symm hzu) (Ne.symm hxv) (Ne.symm hzv) (Ne.symm hzx')
        cx ρ (by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with h | h | h | h
          · rw [h]; exact hcx u (by simp)
          · rw [h]; exact hcx v (by simp)
          · rw [h]; exact hcx x (by simp)
          · rw [h, ← hczz]; exact hcz z (by simp))
    · exact no_four_on_circle X gp hu hv hyX2 hzX2 huv
        (Ne.symm hyu) (Ne.symm hzu) (Ne.symm hyv) (Ne.symm hzv) (Ne.symm hzy)
        cy ρ (by
          intro w hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with h | h | h | h
          · rw [h]; exact hcy u (by simp)
          · rw [h]; exact hcy v (by simp)
          · rw [h]; exact hcy y (by simp)
          · rw [h, ← hczz]; exact hcz z (by simp))

/-- **Aggregate form - the "12 affected per radius" bound.** For a mono-K4 candidate
Q in X and radius rho: at most 12 points outside Q are rho-poisoned through Q-edges
(6 edges x 2, by pair_radius_fiber). The Y-restriction to the three edges of one
face gives <= 6 by the identical argument on a 3-edge subfamily. -/
theorem poisoned_le {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {Q : Finset ℝ²} (hQX : Q ⊆ X) (hQ4 : Q.card = 4) (ρ : ℝ) :
    ((X \ Q).filter (fun x => ∃ B ∈ Q.powersetCard 2,
        OnCircleOfRadius (insert x B) ρ)).card ≤ 12 := by
  have fib (B : Finset ℝ²) (hB : B ∈ Q.powersetCard 2) :
      (((X \ Q).filter (fun x => OnCircleOfRadius (insert x B) ρ))).card ≤ 2 := by
    obtain ⟨hBQ, hBc⟩ := mem_powersetCard.mp hB
    obtain ⟨u, v, huv, hBuv⟩ := Finset.card_eq_two.mp hBc
    subst hBuv
    have huX : u ∈ X := hQX (hBQ (by simp))
    have hvX : v ∈ X := hQX (hBQ (by simp))
    have hle := pair_radius_fiber gp huX hvX huv ρ
    have hsub : ((X \ Q).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ)) ⊆
        ((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
      obtain ⟨hxX, hxQ⟩ := mem_sdiff.mp hx1
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hxX⟩⟩, hx2⟩
      · intro he; subst he; exact hxQ (hBQ (by simp))
      · intro he; subst he; exact hxQ (hBQ (by simp))
    exact (card_le_card hsub).trans hle

  calc ((X \ Q).filter (fun x => ∃ B ∈ Q.powersetCard 2,
          OnCircleOfRadius (insert x B) ρ)).card
      ≤ ((Q.powersetCard 2).biUnion
          (fun B => (X \ Q).filter (fun x => OnCircleOfRadius (insert x B) ρ))).card := by
        apply card_le_card
        intro x hx
        obtain ⟨hxXQ, hrest⟩ := mem_filter.mp hx
        obtain ⟨B, hB, hO⟩ := hrest
        exact mem_biUnion.mpr ⟨B, hB, mem_filter.mpr ⟨hxXQ, hO⟩⟩
    _ ≤ ∑ B ∈ Q.powersetCard 2,
          (((X \ Q).filter (fun x => OnCircleOfRadius (insert x B) ρ))).card := card_biUnion_le
    _ ≤ ∑ _B ∈ Q.powersetCard 2, 2 := sum_le_sum (fun B hB => fib B hB)
    _ = 12 := by
        rw [sum_const, smul_eq_mul]
        have h6 : (Q.powersetCard 2).card = 6 := by rw [card_powersetCard, hQ4]; decide
        rw [h6]

-- t337: census pair-slot bound (kernelization of the t336 budget-census item; scratch
-- .oma/scratch/t337_da36.lean, r4 RC=0 zero-warning, axioms clean):
-- d_a(rho) <= 36 = |X| - 1 for GP 37-sets. Pure counting on top of
-- pair_radius_fiber (split-fiber <= 2 per (pair, radius)) + the double-counting
-- identity 2 d_a(rho) = sum_b #{T : a,b in T} <= 2 (|X| - 1). Reuses the
-- Fiber827 pair_radius_fiber above (no helper duplication).

/-- `d_a(rho)`: number of circumradius-rho triples of X through `a` (t336 census).
(Noncomputable: the radius predicate is classically decidable only.) -/
noncomputable def da (X : Finset ℝ²) (a : ℝ²) (ρ : ℝ) : ℕ :=
  ((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ)).card

/-- **Per-pair fiber bound (census).** At most two radius-rho triples through BOTH
a and b: the third point c of any such triple T = {a,b,c} lies in the split-fiber
set through {a,b}, and T is in the image of that set under c |-> insert c {a,b}. -/
lemma fiber_card_le {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {a b : ℝ²}
    (ha : a ∈ X) (hb : b ∈ X) (hab : a ≠ b) (ρ : ℝ) :
    ((((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ))).filter
        (fun T => b ∈ T)).card ≤ 2 := by
  have hkey := pair_radius_fiber gp ha hb hab ρ
  have hcard2 : ({a, b} : Finset ℝ²).card = 2 := by
    rw [show ({a, b} : Finset ℝ²) = insert a ({b} : Finset ℝ²) from rfl,
        card_insert_of_notMem (by simpa using hab), card_singleton]
  have hsub : ((((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ))).filter
        (fun T => b ∈ T)) ⊆
      ((((X.erase a).erase b).filter
          (fun x => OnCircleOfRadius (insert x ({a, b} : Finset ℝ²)) ρ)).image
        (fun c => insert c ({a, b} : Finset ℝ²))) := by
    intro T hT
    obtain ⟨hF, hbT⟩ := mem_filter.mp hT
    obtain ⟨hT3, haT, hOT⟩ := mem_filter.mp hF
    obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
    have hsubab : ({a, b} : Finset ℝ²) ⊆ T := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact haT
      · exact hbT
    have hsd : (T \ ({a, b} : Finset ℝ²)).card = 1 := by
      rw [card_sdiff, Finset.inter_eq_left.mpr hsubab, hTc, hcard2]
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hsd
    obtain ⟨hcT, hcn⟩ := mem_sdiff.mp (by rw [hc]; exact mem_singleton_self c)
    have hca : c ≠ a := by
      intro h; rw [h] at hcn; exact hcn (by simp)
    have hcb : c ≠ b := by
      intro h; rw [h] at hcn; exact hcn (by simp)
    have hTeq : T = insert c ({a, b} : Finset ℝ²) := by
      ext x
      constructor
      · intro hxT
        by_cases hxab : x ∈ ({a, b} : Finset ℝ²)
        · simp only [mem_insert, mem_singleton] at hxab ⊢
          rcases hxab with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · have hxd : x ∈ T \ ({a, b} : Finset ℝ²) := mem_sdiff.mpr ⟨hxT, hxab⟩
          rw [hc] at hxd
          simp only [mem_singleton] at hxd
          simp only [mem_insert, mem_singleton]
          exact Or.inl hxd
      · intro hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hcT
        · exact haT
        · exact hbT
    have hcS : c ∈ ((X.erase a).erase b).filter
        (fun x => OnCircleOfRadius (insert x ({a, b} : Finset ℝ²)) ρ) := by
      refine mem_filter.mpr ⟨?_, ?_⟩
      · refine mem_erase.mpr ⟨hcb, mem_erase.mpr ⟨hca, hTX hcT⟩⟩
      · rw [← hTeq]
        exact hOT
    exact mem_image.mpr ⟨c, hcS, hTeq.symm⟩
  calc ((((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ))).filter
        (fun T => b ∈ T)).card
      ≤ ((((X.erase a).erase b).filter
          (fun x => OnCircleOfRadius (insert x ({a, b} : Finset ℝ²)) ρ)).image
        (fun c => insert c ({a, b} : Finset ℝ²))).card := card_le_card hsub
    _ ≤ (((X.erase a).erase b).filter
          (fun x => OnCircleOfRadius (insert x ({a, b} : Finset ℝ²)) ρ)).card := card_image_le
    _ ≤ 2 := hkey

/-- **Double counting.** The sum over b in X \ {a} of the per-b fiber counts
equals 2 d_a(rho): each radius-rho triple through a is counted once per one of
its two other points. -/
lemma two_mul_da {X : Finset ℝ²} {a : ℝ²} (ρ : ℝ) :
    ∑ b ∈ X.erase a, ((((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ))).filter
        (fun T => b ∈ T)).card
      = 2 * ((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ)).card := by
  set F := (X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ)
  set P := ((X.erase a) ×ˢ F).filter (fun q => q.1 ∈ q.2) with hPdef
  have hP1 : P.card = ∑ b ∈ X.erase a, ((F.filter (fun T => b ∈ T)).card) := by
    have hbi : P = (X.erase a).biUnion (fun b => ({b} : Finset ℝ²) ×ˢ (F.filter (fun T => b ∈ T))) := by
      apply Finset.ext
      intro q
      constructor
      · intro hq
        have hq' : q ∈ (X.erase a ×ˢ F).filter (fun r => r.1 ∈ r.2) := by
          rw [← hPdef]; exact hq
        obtain ⟨hqP, hqx⟩ := mem_filter.mp hq'
        obtain ⟨hqX, hqF⟩ := mem_product.mp hqP
        exact mem_biUnion.mpr ⟨q.1, hqX,
          mem_product.mpr ⟨mem_singleton.mpr rfl, mem_filter.mpr ⟨hqF, hqx⟩⟩⟩
      · intro hq
        obtain ⟨b, hb, hqb⟩ := mem_biUnion.mp hq
        obtain ⟨hb1, hb2⟩ := mem_product.mp hqb
        have hxb : q.1 = b := mem_singleton.mp hb1
        obtain ⟨hbF, hbx⟩ := mem_filter.mp hb2
        rw [hPdef]
        exact mem_filter.mpr
          ⟨mem_product.mpr ⟨by rw [hxb]; exact hb, hbF⟩, by rw [hxb]; exact hbx⟩
    rw [hbi, card_biUnion]
    · refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [card_product, card_singleton, one_mul]
    · intro b₁ hb₁ b₂ hb₂ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro q hq₁ hq₂
      have h1 : q.1 = b₁ := mem_singleton.mp (mem_product.mp hq₁).1
      have h2 : q.1 = b₂ := mem_singleton.mp (mem_product.mp hq₂).1
      exact hne (h1.symm.trans h2)
  have hP2 : P.card = ∑ T ∈ F, ((X.erase a).filter (fun b => b ∈ T)).card := by
    have hbi2 : P = F.biUnion (fun T =>
        ((X.erase a).filter (fun b => b ∈ T)) ×ˢ ({T} : Finset (Finset ℝ²))) := by
      apply Finset.ext
      intro q
      constructor
      · intro hq
        have hq' : q ∈ (X.erase a ×ˢ F).filter (fun r => r.1 ∈ r.2) := by
          rw [← hPdef]; exact hq
        obtain ⟨hqP, hqx⟩ := mem_filter.mp hq'
        obtain ⟨hqX, hqF⟩ := mem_product.mp hqP
        exact mem_biUnion.mpr ⟨q.2, hqF,
          mem_product.mpr ⟨mem_filter.mpr ⟨hqX, hqx⟩, mem_singleton.mpr rfl⟩⟩
      · intro hq
        obtain ⟨U, hU, hqU⟩ := mem_biUnion.mp hq
        obtain ⟨hqU1, hqU2⟩ := mem_product.mp hqU
        have hUq : q.2 = U := mem_singleton.mp hqU2
        obtain ⟨hqX, hqU⟩ := mem_filter.mp hqU1
        rw [hPdef]
        exact mem_filter.mpr
          ⟨mem_product.mpr ⟨hqX, by rw [hUq]; exact hU⟩, by rw [hUq]; exact hqU⟩
    rw [hbi2, card_biUnion]
    · refine Finset.sum_congr rfl (fun T hT => ?_)
      rw [card_product, card_singleton, mul_one]
    · intro T₁ hT₁ T₂ hT₂ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro q hq₁ hq₂
      have h1 : q.2 = T₁ := mem_singleton.mp (mem_product.mp hq₁).2
      have h2 : q.2 = T₂ := mem_singleton.mp (mem_product.mp hq₂).2
      exact hne (h1.symm.trans h2)
  have h3 : ∀ T ∈ F, ((X.erase a).filter (fun b => b ∈ T)).card = 2 := by
    intro T hT
    obtain ⟨hT3, haT, _⟩ := mem_filter.mp hT
    obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
    have hfeq : (X.erase a).filter (fun b => b ∈ T) = T.erase a := by
      ext x
      constructor
      · intro hx
        have hx1 : x ∈ X.erase a := (mem_filter.mp hx).1
        have hx2 : x ∈ T := (mem_filter.mp hx).2
        exact mem_erase.mpr ⟨(mem_erase.mp hx1).1, hx2⟩
      · intro hx
        have hne : x ≠ a := (mem_erase.mp hx).1
        have hxT : x ∈ T := (mem_erase.mp hx).2
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hne, hTX hxT⟩, hxT⟩
    rw [hfeq, card_erase_of_mem haT, hTc]
  calc ∑ b ∈ X.erase a, ((F.filter (fun T => b ∈ T)).card)
      = P.card := hP1.symm
    _ = ∑ T ∈ F, ((X.erase a).filter (fun b => b ∈ T)).card := hP2
    _ = ∑ _T ∈ F, 2 := Finset.sum_congr rfl h3
    _ = 2 * F.card := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]

/-- **The pair-slot bound (kernel form of the t336 census item).** For a 37-point
GP set X, each point a and radius rho: at most 36 = |X| - 1 radius-rho triples
of X pass through a. -/
theorem da_le {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {a : ℝ²} (ha : a ∈ X)
    (hX : X.card = 37) (ρ : ℝ) :
    ((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ)).card ≤ 36 := by
  have h1 := @two_mul_da X a ρ
  have h2 : ∑ b ∈ X.erase a, ((((X.powersetCard 3).filter
        (fun T => a ∈ T ∧ OnCircleOfRadius T ρ))).filter
        (fun T => b ∈ T)).card ≤ ∑ _b ∈ X.erase a, 2 :=
    Finset.sum_le_sum (fun b hb =>
      fiber_card_le gp ha (mem_erase.mp hb).2 (Ne.symm (mem_erase.mp hb).1) ρ)
  have h3 : ∑ _b ∈ X.erase a, (2 : ℕ) = 72 := by
    rw [sum_const, nsmul_eq_mul, Nat.cast_id, card_erase_of_mem ha, hX]
    norm_num
  omega

theorem da_le' {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {a : ℝ²} (ha : a ∈ X)
    (hX : X.card = 37) (ρ : ℝ) : da X a ρ ≤ 36 :=
  da_le gp ha hX ρ

-- t338: per-radius EX cap (kernelization of t336 census item [4]; scratch
-- .oma/scratch/t338_excap.lean r2 RC=0 zero-warning, axioms clean; Python
-- pre-check .oma/scratch/t338_excap_check.py, all asserts pass). EXRad is the
-- Nat-DOMINATING form of the per-radius budget contribution sum_a d_a*(d_a-12)
-- (integer-valued, possibly negative; truncated subtraction dominates it
-- termwise), capped at 37*36*24 = 31968 per radius; radii_ge_16 is the census
-- consequence "threshold 497390 forces >= 16 near-extremal radii". DEAD END
-- logged (check [4]): the pair-slot SYMMETRY refinement sum_a d_a <= 2*C(37,2)
-- = 1332 is VACUOUS (= the trivial per-point bound's sum); no tightening over
-- m_rho <= 444 exists that way.

/-- **Pointwise integer bound (the max of x(x-12) on [0,36] is 864 at x=36).**
Nat-truncated subtraction: for d < 12 the product is 0. -/
lemma dmul12_le (d : ℕ) (h : d ≤ 36) : d * (d - 12) ≤ 864 := by
  interval_cases d <;> norm_num

/-- **Sum bound (census line "sum_a d_a <= 1332", i.e. m_rho <= 444 triples).** -/
theorem da_sum_le {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (hX : X.card = 37) (ρ : ℝ) :
    ∑ a ∈ X, da X a ρ ≤ 1332 := by
  calc ∑ a ∈ X, da X a ρ
      ≤ ∑ _a ∈ X, 36 := Finset.sum_le_sum (fun a ha => da_le' gp ha hX ρ)
    _ = 1332 := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, hX]; norm_num

/-- Per-radius budget contribution, Nat-DOMINATING form: sum_a d_a*(d_a-12)^+
(truncated subtraction; dominates the integer EX_rho = sum_a d_a*(d_a-12)). -/
noncomputable def EXRad (X : Finset ℝ²) (ρ : ℝ) : ℕ :=
  ∑ a ∈ X, da X a ρ * (da X a ρ - 12)

/-- **Per-radius EX cap (census item [4], kernel form).** Each radius
contributes at most 37*36*24 = 31968 to the excess budget. -/
theorem EXRad_le {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (hX : X.card = 37) (ρ : ℝ) : EXRad X ρ ≤ 31968 := by
  have hpt : ∀ a ∈ X, da X a ρ * (da X a ρ - 12) ≤ 864 := by
    intro a ha
    exact dmul12_le (da X a ρ) (da_le' gp ha hX ρ)
  calc EXRad X ρ = ∑ a ∈ X, da X a ρ * (da X a ρ - 12) := rfl
    _ ≤ ∑ _a ∈ X, 864 := Finset.sum_le_sum hpt
    _ = 31968 := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, hX]; norm_num

/-- Census constant pins (t336 budget census). -/
lemma cap_pin : (37 : ℕ) * 36 * 24 = 31968 := by norm_num
lemma thr_pin : (43252 : ℕ) + 19 * 23902 = 497390 := by norm_num
lemma cap_shortfall : 15 * 31968 < 497390 := by norm_num

/-- **The ">= 16 near-extremal radii" consequence (kernel form).** If a finite
set S of radii carries total per-radius contribution >= 497390 (the budget
threshold 43252 + 19*23902), then |S| >= 16: 15 radii cap at 15*31968 =
479520 < 497390. -/
theorem radii_ge_16 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (hX : X.card = 37) {S : Finset ℝ} (hS : 497390 ≤ ∑ ρ ∈ S, EXRad X ρ) :
    16 ≤ S.card := by
  by_contra! h
  have h15 : S.card ≤ 15 := by omega
  have hle : ∑ ρ ∈ S, EXRad X ρ ≤ ∑ _ρ ∈ S, (31968 : ℕ) :=
    Finset.sum_le_sum (fun ρ _ => EXRad_le gp hX ρ)
  have heq : ∑ _ρ ∈ S, (31968 : ℕ) = S.card * 31968 := by
    rw [sum_const, nsmul_eq_mul, Nat.cast_id]
  have h2 : S.card * 31968 ≤ 479520 := by
    have h3 := Nat.mul_le_mul_right 31968 h15
    norm_num at h3
    exact h3
  omega

-- t339: census double-counting identity (queue item t338(2); scratch
-- .oma/scratch/t339_sum3.lean r2 RC=0 zero warnings; python pre-check
-- .oma/scratch/t339_design_probe.py). m_rho := number of circumradius-rho
-- TRIPLES of X. Each triple has 3 members and each member a counts it in its
-- own d_a, so the incidence swap gives the EXACT identity sum_a d_a = 3*m_rho
-- (pure Finset arithmetic - NO general-position input). With da_sum_le
-- (t337: sum_a d_a <= 1332) this yields Mtrip_le: m_rho <= 444 for EVERY
-- radius - the census counting chain is complete:
--   da_le' (t337) -> da_sum_le (t338) -> [identity t339] -> Mtrip_le (t339).
-- Geometry probe (t339_design_probe.py, honest assessment for the live route):
-- equal-circumradius 2-(v,3,2) designs ARE realizable at v=4 (4 points, 4
-- blocks, each block circle excluding the 4th point) but NOT at v=6 in 10
-- random restarts (suggestive, not proof); v=37 rigidity count ~70-71 eff
-- dof vs 444 equal-circumradius equations (~6:1 overdetermined).

/-- **m_rho**: number of circumradius-rho triples of X (census quantity;
the per-radius design count of the t336 budget census). -/
noncomputable def Mtrip (X : Finset ℝ²) (ρ : ℝ) : ℕ :=
  ((X.powersetCard 3).filter (fun T => OnCircleOfRadius T ρ)).card

/-- **Generic incidence double count** (no geometry): for any decidable
predicate P on triples, summing fiber counts over points = 3 * total count,
because every 3-subset of X has card 3. Toolkit: sum_boole (card = ite-sum),
card_eq_sum_ite (subset indicator sum = card), sum_comm (swap), sum_const. -/
lemma sum_card_filter_fibers {X : Finset ℝ²} {P : Finset ℝ² → Prop} [DecidablePred P] :
    ∑ a ∈ X, ((((X.powersetCard 3).filter P)).filter (fun T => a ∈ T)).card
      = 3 * ((X.powersetCard 3).filter P).card := by
  set J := (X.powersetCard 3).filter P with hJ
  calc ∑ a ∈ X, ((J.filter (fun T => a ∈ T)).card)
      = ∑ a ∈ X, ∑ T ∈ J, if a ∈ T then 1 else 0 := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          exact (Finset.sum_boole (fun T => a ∈ T) J).symm
    _ = ∑ T ∈ J, ∑ a ∈ X, if a ∈ T then 1 else 0 := Finset.sum_comm
    _ = ∑ T ∈ J, T.card := by
          refine Finset.sum_congr rfl (fun T hT => ?_)
          have hT3 : T ∈ X.powersetCard 3 := (Finset.mem_filter.mp hT).1
          have hTX : T ⊆ X := (Finset.mem_powersetCard.mp hT3).1
          exact (Finset.card_eq_sum_ite hTX).symm
    _ = ∑ _T ∈ J, 3 := by
          refine Finset.sum_congr rfl (fun T hT => ?_)
          have hT3 : T ∈ X.powersetCard 3 := (Finset.mem_filter.mp hT).1
          exact (Finset.mem_powersetCard.mp hT3).2
    _ = 3 * J.card := by
          rw [Finset.sum_const]
          simp [mul_comm]

/-- **The census identity (exact form over `da`/`Mtrip`).** -/
lemma da_sum_eq_three_mul_Mtrip {X : Finset ℝ²} (ρ : ℝ) :
    ∑ a ∈ X, da X a ρ = 3 * Mtrip X ρ := by
  have key : ∀ a : ℝ², a ∈ X →
      da X a ρ = ((((X.powersetCard 3).filter (fun T => OnCircleOfRadius T ρ))).filter
        (fun T => a ∈ T)).card := by
    intro a _
    show (((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ)).card) =
      ((((X.powersetCard 3).filter (fun T => OnCircleOfRadius T ρ))).filter
        (fun T => a ∈ T)).card
    congr 1
    ext T
    simp only [Finset.mem_filter]
    tauto
  calc ∑ a ∈ X, da X a ρ
      = ∑ a ∈ X, ((((X.powersetCard 3).filter (fun T => OnCircleOfRadius T ρ))).filter
          (fun T => a ∈ T)).card :=
        Finset.sum_congr rfl (fun a ha => key a ha)
    _ = 3 * ((X.powersetCard 3).filter (fun T => OnCircleOfRadius T ρ)).card :=
        sum_card_filter_fibers (P := fun T => OnCircleOfRadius T ρ)
    _ = 3 * Mtrip X ρ := by rw [Mtrip]

/-- **Per-radius triple cap (census chain complete).** sum_a d_a <= 1332
(t337) + the incidence identity => m_rho <= 444 for every radius rho. -/
theorem Mtrip_le {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (hX : X.card = 37) (ρ : ℝ) : Mtrip X ρ ≤ 444 := by
  have h1 : ∑ a ∈ X, da X a ρ = 3 * Mtrip X ρ := da_sum_eq_three_mul_Mtrip ρ
  have h2 : ∑ a ∈ X, da X a ρ ≤ 1332 := da_sum_le gp hX ρ
  omega

/-- Census constant pin (identity normalizer). -/
lemma three_mul_444_pin : 3 * 444 = 1332 := by norm_num

-- | t340: partner double count / local degree consistency (scratch:
-- .oma/scratch/t340_pairfiber.lean, r5 RC=0 one cosmetic warning ->
-- final log zero warnings). Generic incidence lemma, PURE counting,
-- no geometry: in an incidence structure Inc (points x circles), if each
-- circle through `a` carries exactly 2 partner points (hpar) and each other
-- point shares exactly 2 circles with `a` (hcommon), then
--   2 * #circles(a) = 2 * #(X.erase a),  i.e.  #circles(a) = n - 1.
-- Census use case (n = 37): 36 partners * 2 = 72 = 2 * 36 circles (pin_72).
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def circlesThrough (Inc : Finset (α × β)) (a : α) : Finset β :=
  (Inc.image Prod.snd).filter (fun c => (a, c) ∈ Inc)

def partnerInc (Inc : Finset (α × β)) (a : α) : Finset (α × β) :=
  Inc.filter (fun p => p.1 ≠ a)

theorem partner_double_count (Inc : Finset (α × β)) (X : Finset α) (a : α) (_ha : a ∈ X)
    (hInc : ∀ p ∈ Inc, p.1 ∈ X)
    (hpar : ∀ c ∈ circlesThrough Inc a,
      ((partnerInc Inc a).filter (fun p => p.2 = c)).card = 2)
    (hcommon : ∀ b ∈ X.erase a,
      ((circlesThrough Inc a).filter (fun c => (b, c) ∈ Inc)).card = 2) :
    (circlesThrough Inc a).card * 2 = (X.erase a).card * 2 := by
  -- T := incidences (b,c) with b ∈ X.erase a and (a,c) ∈ Inc, counted both ways
  set S1 := Inc.filter (fun p => p.1 ∈ X.erase a) with hS1
  set S2 := Inc.filter (fun p => p.2 ∈ circlesThrough Inc a) with hS2
  have hS1' : S1 = partnerInc Inc a := by
    ext p; simp only [hS1, partnerInc, mem_filter]
    constructor
    · rintro ⟨hp, hpX⟩; exact ⟨hp, (Finset.mem_erase.mp hpX).1⟩
    · rintro ⟨hp, hne⟩; exact ⟨hp, Finset.mem_erase.mpr ⟨hne, hInc p hp⟩⟩
  have hT : S1.filter (fun p => p.2 ∈ circlesThrough Inc a)
          = S2.filter (fun p => p.1 ∈ X.erase a) := by
    ext p; simp only [hS1, hS2, mem_filter]; tauto
  -- Route A (circles): #T = Σ_{c ∈ circlesThrough} #fiber = #circlesThrough * 2
  have hA : (S1.filter (fun p => p.2 ∈ circlesThrough Inc a)).card
      = (circlesThrough Inc a).card * 2 := by
    rw [← sum_card_fiberwise_eq_card_filter (κ := β) (t := circlesThrough Inc a) (g := Prod.snd)]
    have : ∀ c ∈ circlesThrough Inc a,
        #{p ∈ S1 | p.2 = c} = 2 := by
      intro c hc
      rw [hS1', hpar c hc]
    rw [sum_congr rfl this]
    exact sum_const_nat (fun _ _ => rfl)
  -- Route B (points): #T = Σ_{b ∈ X.erase a} #fiber = (X.erase a).card * 2
  have hB : (S2.filter (fun p => p.1 ∈ X.erase a)).card
      = (X.erase a).card * 2 := by
    rw [← sum_card_fiberwise_eq_card_filter (κ := α) (t := X.erase a) (g := Prod.fst)]
    have : ∀ b ∈ X.erase a,
        #{p ∈ S2 | p.1 = b} = 2 := by
      intro b hb
      have hbij : (S2.filter (fun p => p.1 = b)).card
          = ((circlesThrough Inc a).filter (fun c => (b, c) ∈ Inc)).card := by
        apply Finset.card_bij (fun (p : α × β) _ => p.2)
        · intro p hp
          have hp' := Finset.mem_filter.mp hp
          obtain ⟨x, y⟩ := p
          have hx : x = b := by simpa using hp'.2
          have hy : y ∈ circlesThrough Inc a := (Finset.mem_filter.mp hp'.1).2
          have hInc' : (x, y) ∈ Inc := (Finset.mem_filter.mp hp'.1).1
          simp only [mem_filter]
          refine ⟨hy, ?_⟩
          rw [← hx]; exact hInc'
        · intro p1 hp1 p2 hp2 h
          obtain ⟨x, y⟩ := p1; obtain ⟨u, v⟩ := p2
          have hx : x = b := by simpa using (Finset.mem_filter.mp hp1).2
          have hu : u = b := by simpa using (Finset.mem_filter.mp hp2).2
          exact Prod.ext (hx.trans hu.symm) h
        · intro c hc
          simp only [mem_filter] at hc
          refine ⟨(b, c), ?_, rfl⟩
          simp only [hS2, mem_filter]
          exact ⟨⟨hc.2, hc.1⟩, trivial⟩
      have hgoal : #{p ∈ S2 | p.1 = b} = (S2.filter (fun p => p.1 = b)).card := rfl
      rw [hgoal, hbij, hcommon b hb]
    rw [sum_congr rfl this]
    exact sum_const_nat (fun _ _ => rfl)
  rw [hT] at hA
  omega

/-- cancel the 2: local degree consistency - #circles(a) = #partners -/
theorem card_circlesThrough_eq (Inc : Finset (α × β)) (X : Finset α) (a : α) (ha : a ∈ X)
    (hInc : ∀ p ∈ Inc, p.1 ∈ X)
    (hpar : ∀ c ∈ circlesThrough Inc a,
      ((partnerInc Inc a).filter (fun p => p.2 = c)).card = 2)
    (hcommon : ∀ b ∈ X.erase a,
      ((circlesThrough Inc a).filter (fun c => (b, c) ∈ Inc)).card = 2) :
    (circlesThrough Inc a).card = (X.erase a).card := by
  have h := partner_double_count Inc X a ha hInc hpar hcommon
  omega

/-- census numeric pin (n = 37): 36 partners * 2 = 72 = 2 * 36 -/
theorem pin_72 : (37 - 1) * 2 = 72 := by norm_num

-- t341: GEOMETRY-FREE core of the degree cap (scratch .oma/scratch/t341_degcap.lean,
-- r8 RC=0 zero-warning). `da_le` above instantiates this shape geometrically
-- (fiber_card_le supplies the per-pair bound); the identity below is pure
-- incidence counting, reusable for ANY family of 3-sets:
-- 2*|S| = sum_x m_{{a,x}} (each T in S consumes exactly two pair-slots {a,x}).
theorem pair_slot_double_count (S : Finset (Finset α)) (U : Finset α) (a : α)
    (hS : ∀ T ∈ S, T ⊆ U)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (haS : ∀ T ∈ S, a ∈ T) :
    2 * S.card = ∑ x ∈ U.erase a,
      (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card := by
  -- per-x rewrite of the filter predicate: {a,x} ⊆ T <-> x ∈ T.erase a
  have h1 : ∀ x ∈ U.erase a,
      (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card
        = ∑ T ∈ S, (if x ∈ T.erase a then 1 else 0) := by
    intro x hx
    have hne : x ≠ a := (Finset.mem_erase.mp hx).1
    have hfeq : S.filter (fun T => ({a, x} : Finset α) ⊆ T)
        = S.filter (fun T => x ∈ T.erase a) := by
      apply Finset.filter_congr
      intro T hT
      constructor
      · intro h
        have hxT : x ∈ T := h (by simp)
        exact Finset.mem_erase.mpr ⟨hne, hxT⟩
      · intro hmem
        have hxT : x ∈ T := (Finset.mem_erase.mp hmem).2
        intro b hb
        have hb' : b = a ∨ b = x := by simpa using hb
        cases hb' with
        | inl h => rw [h]; exact haS T hT
        | inr h => rw [h]; exact hxT
    rw [hfeq]
    have hb := (Finset.sum_boole (R := ℕ) (fun T => x ∈ T.erase a) S).symm
    rwa [Nat.cast_id] at hb
  have hin : ∀ T ∈ S, ∑ x ∈ U.erase a,
      (if x ∈ T.erase a then 1 else 0) = 2 := by
    intro T hT
    have hfe : (U.erase a).filter (fun x => x ∈ T.erase a) = T.erase a := by
      apply Finset.ext; intro y
      constructor
      · intro hy
        have hy1 : y ∈ U.erase a := (Finset.mem_filter.mp hy).1
        have hy2 : y ∈ T.erase a := (Finset.mem_filter.mp hy).2
        exact Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hy1).1, (Finset.mem_erase.mp hy2).2⟩
      · intro hy
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,
            hS T hT (Finset.mem_erase.mp hy).2⟩, hy⟩
    have hb := (Finset.sum_boole (R := ℕ) (fun x => x ∈ T.erase a) (U.erase a)).symm
    rw [Nat.cast_id] at hb
    rw [← hb, hfe, Finset.card_erase_of_mem (haS T hT), hS3 T hT]
  calc 2 * S.card
      = S.card * 2 := Nat.mul_comm _ _
    _ = ∑ T ∈ S, 2 := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ = ∑ T ∈ S, ∑ x ∈ U.erase a, (if x ∈ T.erase a then 1 else 0) := by
          refine Finset.sum_congr rfl (fun T hT => ?_)
          rw [hin T hT]
    _ = ∑ x ∈ U.erase a, ∑ T ∈ S, (if x ∈ T.erase a then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ x ∈ U.erase a,
          (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [h1 x hx]

/-- Generic degree cap: a family of 3-subsets of a 37-set universe in which
every pair {a,x} lies in at most 2 members has at most 36 members. This is the
counting half of t336 census item (a); the geometric half is fiber_card_le. -/
theorem deg_cap_36 (S : Finset (Finset α)) (U : Finset α) (a : α)
    (hU : U.card = 37) (ha : a ∈ U)
    (hS : ∀ T ∈ S, T ⊆ U)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (haS : ∀ T ∈ S, a ∈ T)
    (hbnd : ∀ x ∈ U.erase a,
      (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card ≤ 2) :
    S.card ≤ 36 := by
  have h5 : 2 * S.card ≤ 2 * 36 := by
    calc 2 * S.card
        = ∑ x ∈ U.erase a,
            (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card :=
          pair_slot_double_count S U a hS hS3 haS
      _ ≤ ∑ _x ∈ U.erase a, 2 :=
          Finset.sum_le_sum (fun x hx => hbnd x hx)
      _ = (U.erase a).card * 2 := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      _ = 36 * 2 := by rw [Finset.card_erase_of_mem ha, hU]
  exact Nat.le_of_mul_le_mul_left h5 (by norm_num)

/-- census instance of deg_cap_36 on the standard 37-point universe. -/
theorem deg_cap_37_instance (S : Finset (Finset ℕ)) (a : ℕ)
    (ha : a ∈ Finset.range 37)
    (hS : ∀ T ∈ S, T ⊆ Finset.range 37)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (haS : ∀ T ∈ S, a ∈ T)
    (hbnd : ∀ x ∈ (Finset.range 37).erase a,
      (S.filter (fun T => ({a, x} : Finset ℕ) ⊆ T)).card ≤ 2) :
    S.card ≤ 36 :=
  deg_cap_36 S (Finset.range 37) a (by simp) ha hS hS3 haS hbnd


-- t343: TIGHT-CENSUS => PAIR-LEVEL DESIGN RIGIDITY (scratch
-- .oma/scratch/t343_pairrig.lean, r3 RC=0 ZERO warnings; pure counting,
-- geometry-free; precheck t343_rigidity_precheck.py ALL_ASSERTS_PASS).
-- Zero-slack forcing: d_a = 36 + pair-cap <= 2 => every pair {a,x} lies in
-- exactly 2 members; the tight census block system is exactly a
-- 2-(37,3,2) design; two members through a pair meet in exactly that pair;
-- d_a = 36 everywhere forces |S| = 444.
/-- **(1) Tightness forcing.** If every member of S contains `a`, S is a family
of 3-subsets of the 37-set U with d_a = 36 and every pair {a,x} has multiplicity
at most 2, then EVERY pair {a,x} has multiplicity exactly 2 (the slot sum is
72 = 36 terms each <= 2; any deficit drops the sum below 72). -/
theorem pair_forced_two (S : Finset (Finset α)) (U : Finset α) (a : α)
    (hU : U.card = 37) (ha : a ∈ U)
    (hS : ∀ T ∈ S, T ⊆ U)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (haS : ∀ T ∈ S, a ∈ T)
    (hdeg : S.card = 36)
    (hbnd : ∀ x ∈ U.erase a,
      (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card ≤ 2) :
    ∀ x ∈ U.erase a, (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card = 2 := by
  have h1 := pair_slot_double_count S U a hS hS3 haS
  have hsum : ∑ x ∈ U.erase a,
      (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card = 72 := by
    rw [hdeg] at h1
    omega
  have h72 : ∑ _y ∈ U.erase a, 2 = 72 := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
      Finset.card_erase_of_mem ha, hU]
    norm_num
  intro x hx
  have hle := hbnd x hx
  rcases Nat.lt_or_ge (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card 2 with h | h
  · exfalso
    have hlt : ∑ y ∈ U.erase a,
        (S.filter (fun T => ({a, y} : Finset α) ⊆ T)).card
        < ∑ _y ∈ U.erase a, 2 :=
      Finset.sum_lt_sum (fun y hy => hbnd y hy) ⟨x, hx, h⟩
    omega
  · omega

/-- **(2) Global design rigidity.** Under the tight census hypotheses, EVERY
2-subset p of U lies in exactly 2 members of S: the block system is exactly a
2-(37,3,2) design (lambda = 2 per pair, forced, with zero geometric slack). -/
theorem design_lambda_two (S : Finset (Finset α)) (U : Finset α)
    (hU : U.card = 37)
    (hS : ∀ T ∈ S, T ⊆ U)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (hdeg : ∀ a ∈ U, (S.filter (fun T => a ∈ T)).card = 36)
    (hbnd : ∀ a ∈ U, ∀ x ∈ U.erase a,
      (S.filter (fun T => ({a, x} : Finset α) ⊆ T)).card ≤ 2) :
    ∀ p ∈ U.powersetCard 2, (S.filter (fun T => (p : Finset α) ⊆ T)).card = 2 := by
  intro p hp
  have hpU : p ⊆ U := (Finset.mem_powersetCard.mp hp).1
  have hpc : p.card = 2 := (Finset.mem_powersetCard.mp hp).2
  obtain ⟨a, x, hax, rfl⟩ := Finset.card_eq_two.mp hpc
  have haU : a ∈ U := hpU (Finset.mem_insert_self a {x})
  have hxU : x ∈ U := hpU (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
  have hne : x ∈ U.erase a := Finset.mem_erase.mpr ⟨Ne.symm hax, hxU⟩
  have hfe_gen : ∀ z : α,
      (S.filter (fun T => a ∈ T)).filter (fun T => ({a, z} : Finset α) ⊆ T)
        = S.filter (fun T => ({a, z} : Finset α) ⊆ T) := by
    intro z
    rw [Finset.filter_filter]
    apply Finset.filter_congr; intro T _
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨h (Finset.mem_insert_self a {z}), h⟩
  have key := pair_forced_two (S.filter (fun T => a ∈ T)) U a hU haU
    (fun T hT => hS T (Finset.mem_filter.mp hT).1)
    (fun T hT => hS3 T (Finset.mem_filter.mp hT).1)
    (fun T hT => (Finset.mem_filter.mp hT).2)
    (hdeg a haU)
    (fun y hy => by rw [hfe_gen y]; exact hbnd a haU y hy)
  rw [← hfe_gen x]
  exact key x hne

/-- **(3) Linearity.** Two distinct members of S that both contain the pair
{a,x} (a ≠ x) meet in EXACTLY {a,x}: a shared third point would force equality
of the two 3-sets. -/
theorem blocks_meet_in_pair (S : Finset (Finset α)) (a x : α) (hax : a ≠ x)
    (T₁ T₂ : Finset α)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (hT1 : T₁ ∈ S) (hT2 : T₂ ∈ S)
    (hax1 : ({a, x} : Finset α) ⊆ T₁) (hax2 : ({a, x} : Finset α) ⊆ T₂)
    (hne : T₁ ≠ T₂) : T₁ ∩ T₂ = {a, x} := by
  apply Finset.Subset.antisymm
  · intro y hy
    have hy1 : y ∈ T₁ := (Finset.mem_inter.mp hy).1
    have hy2 : y ∈ T₂ := (Finset.mem_inter.mp hy).2
    by_cases ha : y = a
    · rw [ha]; exact Finset.mem_insert_self a {x}
    · by_cases hx : y = x
      · rw [hx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
      · exfalso
        have hsub1 : ({a, x, y} : Finset α) ⊆ T₁ := by
          intro b hb
          have hb' : b = a ∨ b = x ∨ b = y := by simpa using hb
          rcases hb' with hba | hbx | hby
          · rw [hba]; exact hax1 (Finset.mem_insert_self a {x})
          · rw [hbx]; exact hax1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
          · rw [hby]; exact hy1
        have hsub2 : ({a, x, y} : Finset α) ⊆ T₂ := by
          intro b hb
          have hb' : b = a ∨ b = x ∨ b = y := by simpa using hb
          rcases hb' with hba | hbx | hby
          · rw [hba]; exact hax2 (Finset.mem_insert_self a {x})
          · rw [hbx]; exact hax2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self x))
          · rw [hby]; exact hy2
        have hcard : ({a, x, y} : Finset α).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_singleton]
          · intro hmem
            have : x = y := by simpa using hmem
            exact hx this.symm
          · intro hmem
            have : a = x ∨ a = y := by simpa using hmem
            rcases this with h | h
            · exact hax h
            · exact ha h.symm
        have h1 : ({a, x, y} : Finset α) = T₁ :=
          Finset.eq_of_subset_of_card_le hsub1 (by rw [hS3 T₁ hT1, hcard])
        have h2 : ({a, x, y} : Finset α) = T₂ :=
          Finset.eq_of_subset_of_card_le hsub2 (by rw [hS3 T₂ hT2, hcard])
        exact hne (h1.symm.trans h2)
  · intro y hy
    exact Finset.mem_inter.mpr ⟨hax1 hy, hax2 hy⟩

/-- **(4a) Generic incidence swap** (the t339 identity, universe-generic):
sum_a #{T in S : a in T} = 3 * |S| for any family of 3-subsets of U. -/
theorem sum_card_fibers_eq_three_mul (S : Finset (Finset α)) (U : Finset α)
    (hS : ∀ T ∈ S, T ⊆ U) (hS3 : ∀ T ∈ S, T.card = 3) :
    ∑ a ∈ U, (S.filter (fun T => a ∈ T)).card = 3 * S.card := by
  calc ∑ a ∈ U, (S.filter (fun T => a ∈ T)).card
      = ∑ a ∈ U, ∑ T ∈ S, (if a ∈ T then 1 else 0) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          exact (Finset.sum_boole (R := ℕ) (fun T => a ∈ T) S).symm
    _ = ∑ T ∈ S, ∑ a ∈ U, (if a ∈ T then 1 else 0) := Finset.sum_comm
    _ = ∑ T ∈ S, T.card := by
        refine Finset.sum_congr rfl (fun T hT => ?_)
        have hb := (Finset.sum_boole (R := ℕ) (fun a => a ∈ T) U).symm
        rw [Nat.cast_id] at hb
        rw [← hb]
        have hfe : U.filter (fun a => a ∈ T) = T := by
          apply Finset.ext; intro z
          constructor
          · intro h; exact (Finset.mem_filter.mp h).2
          · intro h; exact Finset.mem_filter.mpr ⟨hS T hT h, h⟩
        rw [hfe]
    _ = ∑ _T ∈ S, 3 := by
        refine Finset.sum_congr rfl (fun T hT => hS3 T hT)
    _ = 3 * S.card := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]

/-- **(4b) Design consistency pin.** d_a = 36 at every one of the 37 points
forces |S| = 444 exactly (3*444 = 1332 = 37*36; the 2-(37,3,2) block count). -/
theorem card_eq_444 (S : Finset (Finset α)) (U : Finset α)
    (hU : U.card = 37)
    (hS : ∀ T ∈ S, T ⊆ U) (hS3 : ∀ T ∈ S, T.card = 3)
    (hdeg : ∀ a ∈ U, (S.filter (fun T => a ∈ T)).card = 36) :
    S.card = 444 := by
  have h1 : ∑ a ∈ U, (S.filter (fun T => a ∈ T)).card = 3 * S.card :=
    sum_card_fibers_eq_three_mul S U hS hS3
  have h2 : ∑ a ∈ U, (S.filter (fun T => a ∈ T)).card = 37 * 36 := by
    rw [Finset.sum_congr rfl (fun a ha => hdeg a ha)]
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hU]
  omega

/-- census arithmetic pin: 37*36 = 3*444 and 2*C(37,2) = 1332. -/
lemma design_arith_pin : 37 * 36 = 3 * 444 ∧ 2 * Nat.choose 37 2 = 1332 := by
  constructor
  · norm_num
  · norm_num [Nat.choose]

/-- census instance of design_lambda_two on the standard 37-point universe. -/
theorem design_lambda_two_37 (S : Finset (Finset ℕ))
    (hS : ∀ T ∈ S, T ⊆ Finset.range 37)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (hdeg : ∀ a ∈ Finset.range 37, (S.filter (fun T => a ∈ T)).card = 36)
    (hbnd : ∀ a ∈ Finset.range 37, ∀ x ∈ (Finset.range 37).erase a,
      (S.filter (fun T => ({a, x} : Finset ℕ) ⊆ T)).card ≤ 2) :
    ∀ p ∈ (Finset.range 37).powersetCard 2,
      (S.filter (fun T => (p : Finset ℕ) ⊆ T)).card = 2 :=
  design_lambda_two S (Finset.range 37) (by simp) hS hS3 hdeg hbnd

/-- census instance of card_eq_444. -/
theorem card_eq_444_37 (S : Finset (Finset ℕ))
    (hS : ∀ T ∈ S, T ⊆ Finset.range 37)
    (hS3 : ∀ T ∈ S, T.card = 3)
    (hdeg : ∀ a ∈ Finset.range 37, (S.filter (fun T => a ∈ T)).card = 36) :
    S.card = 444 :=
  card_eq_444 S (Finset.range 37) (by simp) hS hS3 hdeg

end OMA.Fiber827

#print axioms OMA.Fiber827.pair_radius_fiber
#print axioms OMA.Fiber827.poisoned_le
#print axioms OMA.Fiber827.fiber_card_le
#print axioms OMA.Fiber827.two_mul_da
#print axioms OMA.Fiber827.da_le
#print axioms OMA.Fiber827.dmul12_le
#print axioms OMA.Fiber827.da_sum_le
#print axioms OMA.Fiber827.EXRad_le
#print axioms OMA.Fiber827.radii_ge_16
#print axioms OMA.Fiber827.sum_card_filter_fibers
#print axioms OMA.Fiber827.da_sum_eq_three_mul_Mtrip
#print axioms OMA.Fiber827.Mtrip_le
#print axioms OMA.Fiber827.partner_double_count
#print axioms OMA.Fiber827.card_circlesThrough_eq
#print axioms OMA.Fiber827.pin_72
#print axioms OMA.Fiber827.pair_slot_double_count
#print axioms OMA.Fiber827.deg_cap_36
#print axioms OMA.Fiber827.deg_cap_37_instance

-- t334: twin rigidity block (scratch: .oma/scratch/t334_rigidity.lean, r2 RC=0)
namespace OMA.Rigidity827

open Finset EuclideanGeometry Erdos827
open scoped Classical

-- t352: per-circle triple uniqueness kernelled in-leaf (no_two_distinct_triples_on_circle).
-- t334: twin rigidity. Every Route A collision is a FIBER-SATURATING twin event:
-- two points completing one pair at one radius exhaust the (<= 2) fiber of that
-- pair at that radius (pair_radius_fiber). Consequences kernelled here:
--  (1) triple_completion_exclusion - three distinct points never complete a
--      common pair at a common radius. The clause's `hno3` hypothesis is thus a
--      THEOREM of general position (face_triple_no_common_radius).
--  (2) twin_fiber_pinned - an edge-collision pins the fiber exactly (no third).
--  (3) structured_radii_ne - the two structured radii c1, c2 of a 249-filter
--      pair are necessarily distinct (B1, B2 disjoint would give 3 completers).

/-- **Twin rigidity.** Three distinct points of X never complete a common pair
{u, v} of X at a common radius: the rho-fiber of {u,v} (points x with {u,v,x} of
circumradius rho) has at most 2 elements (pair_radius_fiber), so three completers
are impossible. -/
theorem triple_completion_exclusion {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {u v z0 z1 z2 : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v)
    (hz0 : z0 ∈ X) (hz1 : z1 ∈ X) (hz2 : z2 ∈ X)
    (h0u : z0 ≠ u) (h0v : z0 ≠ v) (h1u : z1 ≠ u) (h1v : z1 ≠ v)
    (h2u : z2 ≠ u) (h2v : z2 ≠ v)
    (h01 : z0 ≠ z1) (h02 : z0 ≠ z2) (h12 : z1 ≠ z2) (ρ : ℝ) :
    ¬ (OnCircleOfRadius (insert z0 ({u, v} : Finset ℝ²)) ρ
      ∧ OnCircleOfRadius (insert z1 ({u, v} : Finset ℝ²)) ρ
      ∧ OnCircleOfRadius (insert z2 ({u, v} : Finset ℝ²)) ρ) := by
  intro h
  obtain ⟨h0, h1, h2⟩ := h
  have hle := OMA.Fiber827.pair_radius_fiber gp hu hv huv ρ
  have m0 : z0 ∈ ((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h0v, mem_erase.mpr ⟨h0u, hz0⟩⟩, h0⟩
  have m1 : z1 ∈ ((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h1v, mem_erase.mpr ⟨h1u, hz1⟩⟩, h1⟩
  have m2 : z2 ∈ ((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ) :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨h2v, mem_erase.mpr ⟨h2u, hz2⟩⟩, h2⟩
  have hsub : ({z0, z1, z2} : Finset ℝ²) ⊆
      ((X.erase u).erase v).filter (fun x => OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ) := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact m0
    · exact m1
    · exact m2
  have hcard : ({z0, z1, z2} : Finset ℝ²).card = 3 := by
    rw [card_insert_of_notMem (by
          intro hm
          simp at hm
          tauto),
        card_insert_of_notMem (by
          intro hm
          simp at hm
          tauto),
        card_singleton]
  have h3 : 3 ≤ 2 := by
    rw [← hcard]
    exact (card_le_card hsub).trans hle
  exact absurd h3 (by decide)

/-- **The `hno3` clause hypothesis is automatic.** For any distinct q0, q1, q2 of X
and any pair x != y of X, the three face triples {q0,x,y}, {q1,x,y}, {q2,x,y} never
share a radius (twin rigidity). The 561-family counting may use it freely. -/
theorem face_triple_no_common_radius {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {q0 q1 q2 x y : ℝ²} (hq0 : q0 ∈ X) (hq1 : q1 ∈ X) (hq2 : q2 ∈ X)
    (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (h01 : q0 ≠ q1) (h02 : q0 ≠ q2) (h12 : q1 ≠ q2)
    (h0x : q0 ≠ x) (h0y : q0 ≠ y) (h1x : q1 ≠ x) (h1y : q1 ≠ y) (h2x : q2 ≠ x) (h2y : q2 ≠ y) :
    ∀ c : ℝ, ¬ (OnCircleOfRadius {q0, x, y} c ∧ OnCircleOfRadius {q1, x, y} c
      ∧ OnCircleOfRadius {q2, x, y} c) := by
  intro c hc
  exact triple_completion_exclusion gp hx hy hxy hq0 hq1 hq2 h0x h0y h1x h1y h2x h2y h01 h02 h12 c hc

/-- **Edge-collision pinning.** If x != y both complete the pair {u,v} at radius
rho, then no third point z completes {u,v} at rho: the collision exhausts the
fiber (size <= 2). Route A E-type collisions are exactly these saturating events. -/
theorem twin_fiber_pinned {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {u v x y z : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (huv : u ≠ v)
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (hzu : z ≠ u) (hzv : z ≠ v)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (ρ : ℝ)
    (hcx : OnCircleOfRadius (insert x ({u, v} : Finset ℝ²)) ρ)
    (hcy : OnCircleOfRadius (insert y ({u, v} : Finset ℝ²)) ρ) :
    ¬ OnCircleOfRadius (insert z ({u, v} : Finset ℝ²)) ρ := by
  intro hcz
  exact triple_completion_exclusion gp hu hv huv hx hy hz hxu hxv hyu hyv hzu hzv hxy hxz hyz ρ
    ⟨hcx, hcy, hcz⟩

/-- **Structured radii are distinct.** For a 249-filter pair {x,y} with disjoint
Q-edge completer sets B1 (radius c1) and B2 (radius c2), necessarily c1 != c2:
otherwise two completers from B1 plus one from B2 (disjointness gives distinctness)
are three points completing {x,y} at one radius - twin rigidity. -/
theorem structured_radii_ne {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {Q : Finset ℝ²} (hQX : Q ⊆ X) {B1 B2 : Finset ℝ²}
    (hB1 : B1 ∈ Q.powersetCard 2) (hB2 : B2 ∈ Q.powersetCard 2)
    (hdisj : Disjoint B1 B2) {x y : ℝ²} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y)
    (hcx : x ∉ Q) (hcy : y ∉ Q) (c1 c2 : ℝ)
    (hf1 : ∀ u ∈ B1, OnCircleOfRadius {u, x, y} c1)
    (hf2 : ∀ v ∈ B2, OnCircleOfRadius {v, x, y} c2) :
    c1 ≠ c2 := by
  intro heq
  obtain ⟨hB1Q, hB1c⟩ := mem_powersetCard.mp hB1
  obtain ⟨hB2Q, hB2c⟩ := mem_powersetCard.mp hB2
  obtain ⟨u0, u1, hu01, rfl⟩ := Finset.card_eq_two.mp hB1c
  obtain ⟨v0, v1, hv01, rfl⟩ := Finset.card_eq_two.mp hB2c
  have hu0Q : u0 ∈ Q := hB1Q (show u0 ∈ ({u0, u1} : Finset ℝ²) by simp)
  have hu1Q : u1 ∈ Q := hB1Q (show u1 ∈ ({u0, u1} : Finset ℝ²) by simp)
  have hv0Q : v0 ∈ Q := hB2Q (show v0 ∈ ({v0, v1} : Finset ℝ²) by simp)
  have hu0X : u0 ∈ X := hQX hu0Q
  have hu1X : u1 ∈ X := hQX hu1Q
  have hv0X : v0 ∈ X := hQX hv0Q
  have hu0x : u0 ≠ x := fun h => hcx (h ▸ hu0Q)
  have hu0y : u0 ≠ y := fun h => hcy (h ▸ hu0Q)
  have hu1x : u1 ≠ x := fun h => hcx (h ▸ hu1Q)
  have hu1y : u1 ≠ y := fun h => hcy (h ▸ hu1Q)
  have hv0x : v0 ≠ x := fun h => hcx (h ▸ hv0Q)
  have hv0y : v0 ≠ y := fun h => hcy (h ▸ hv0Q)
  have hu0v0 : u0 ≠ v0 := by
    intro h
    have hmv : u0 ∈ ({v0, v1} : Finset ℝ²) := by rw [h]; simp
    exact Finset.disjoint_left.mp hdisj (show u0 ∈ ({u0, u1} : Finset ℝ²) by simp) hmv
  have hu1v0 : u1 ≠ v0 := by
    intro h
    have hmv : u1 ∈ ({v0, v1} : Finset ℝ²) := by rw [h]; simp
    exact Finset.disjoint_left.mp hdisj (show u1 ∈ ({u0, u1} : Finset ℝ²) by simp) hmv
  have h0 : OnCircleOfRadius (insert u0 ({x, y} : Finset ℝ²)) c1 := hf1 u0 (by simp)
  have h1 : OnCircleOfRadius (insert u1 ({x, y} : Finset ℝ²)) c1 := hf1 u1 (by simp)
  have h2 : OnCircleOfRadius (insert v0 ({x, y} : Finset ℝ²)) c2 := hf2 v0 (by simp)
  rw [← heq] at h2
  exact triple_completion_exclusion gp hx hy hxy hu0X hu1X hv0X
    hu0x hu0y hu1x hu1y hv0x hv0y hu01 hu0v0 hu1v0 c1 ⟨h0, h1, h2⟩

/-- Two distinct triples never share a 3-point intersection (t352 probe machinery,
validated in t352_splice_probe.lean). -/
private theorem card_inter_le_two_of_ne {P : Type} [DecidableEq P] (T1 T2 : Finset P)
    (h1 : T1.card = 3) (h2 : T2.card = 3) (hne : T1 ≠ T2) : (T1 ∩ T2).card ≤ 2 := by
  by_contra hc
  have hc3 : 3 ≤ (T1 ∩ T2).card := by omega
  have e1 : T1 ∩ T2 = T1 := eq_of_subset_of_card_le inter_subset_left (by omega)
  have e2 : T1 ∩ T2 = T2 := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact hne (e1.symm.trans e2)

/-- **Per-circle triple uniqueness (t350 kernel fact, t351 probe PROVED, spliced
in-leaf t352).** Under general position two distinct 3-subsets of `X` never share
a circumcircle: the union of two distinct triples has >= 4 points, all on that
circle, contradicting `no_four_on_circle` (Fiber827). This is the design-side
kernel fact behind the corrected class <= 4 radius theory (t350/t351). -/
theorem no_two_distinct_triples_on_circle {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (c : ℝ²) (r : ℝ) (T1 T2 : Finset ℝ²)
    (hT1 : T1 ⊆ X) (hT2 : T2 ⊆ X) (h1 : T1.card = 3) (h2 : T2.card = 3)
    (hs1 : ∀ p ∈ T1, dist p c = r) (hs2 : ∀ p ∈ T2, dist p c = r)
    (hne : T1 ≠ T2) : False := by
  have hunion : (T1 ∪ T2).card + (T1 ∩ T2).card = T1.card + T2.card :=
    card_union_add_card_inter T1 T2
  have hle2 : (T1 ∩ T2).card ≤ 2 := card_inter_le_two_of_ne T1 T2 h1 h2 hne
  have h4 : 4 ≤ (T1 ∪ T2).card := by omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq h4
  obtain ⟨w, x, y, z, hwx, hwy, hwz, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_four.mp hUcard
  have memX (p : ℝ²) (hp : p ∈ ({w, x, y, z} : Finset ℝ²)) : p ∈ X := by
    rcases mem_union.mp (hUsub hp) with h | h
    · exact hT1 h
    · exact hT2 h
  have memd (p : ℝ²) (hp : p ∈ ({w, x, y, z} : Finset ℝ²)) : dist p c = r := by
    rcases mem_union.mp (hUsub hp) with h | h
    · exact hs1 p h
    · exact hs2 p h
  exact OMA.Fiber827.no_four_on_circle X gp (memX w (by simp)) (memX x (by simp))
    (memX y (by simp)) (memX z (by simp)) hwx hwy hwz hxy hxz hyz c r
    (fun p hp => memd p hp)

end OMA.Rigidity827

#print axioms OMA.Rigidity827.triple_completion_exclusion
#print axioms OMA.Rigidity827.face_triple_no_common_radius
#print axioms OMA.Rigidity827.twin_fiber_pinned
#print axioms OMA.Rigidity827.no_two_distinct_triples_on_circle
#print axioms OMA.Rigidity827.structured_radii_ne
#print axioms OMA.Fiber827.pair_forced_two
#print axioms OMA.Fiber827.design_lambda_two
#print axioms OMA.Fiber827.blocks_meet_in_pair
#print axioms OMA.Fiber827.sum_card_fibers_eq_three_mul
#print axioms OMA.Fiber827.card_eq_444
#print axioms OMA.Fiber827.design_arith_pin
#print axioms OMA.Fiber827.design_lambda_two_37
#print axioms OMA.Fiber827.card_eq_444_37



-- ============================================================================
-- t344: MIRROR-GEOMETRY STEP (t343 queue item (i)) - namespace OMA.Mirror827.
-- The two radius-r circles through a pair {a, b} have centers symmetric about
-- the line ab (o and a + b - o); the reflection of any point c of the first
-- circle about the line ab lies on the OTHER circle. Kernelized via the
-- denominator-cleared algebraic core mirror_core_identity (precheck
-- t344_mirror_precheck.py: 200/200 exact-integer trials PASS; scratch
-- t344_mirrorgemo.lean r1 4 err classes -> r2 RC=0 zero warnings).
-- ============================================================================

namespace OMA.Mirror827

def Pt := ℝ × ℝ

def sqdist (p q : Pt) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- The other center through {a, b}: point reflection of o through the
midpoint of ab (= reflection about the line ab for centers on the
perpendicular bisector). -/
def secondCenter (a b o : Pt) : Pt := (a.1 + b.1 - o.1, a.2 + b.2 - o.2)

def denomAB (a b : Pt) : ℝ := (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2

def reflNum1 (a b c : Pt) : ℝ :=
  2 * ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2)) * (b.1 - a.1)
    - denomAB a b * (c.1 - a.1)

def reflNum2 (a b c : Pt) : ℝ :=
  2 * ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2)) * (b.2 - a.2)
    - denomAB a b * (c.2 - a.2)

/-- Reflection of c about the line through a and b. -/
noncomputable def mirrorPt (a b c : Pt) : Pt :=
  (a.1 + reflNum1 a b c / denomAB a b, a.2 + reflNum2 a b c / denomAB a b)

def gvec (u d ca : Pt) : Pt := (u.1 - d.1 - ca.1, u.2 - d.2 - ca.2)

def Vvec (dd k : ℝ) (g d : Pt) : Pt :=
  (dd * g.1 + 2 * k * d.1, dd * g.2 + 2 * k * d.2)

theorem second_center_is_center (a b o : Pt) :
    sqdist (secondCenter a b o) a = sqdist o b ∧
    sqdist (secondCenter a b o) b = sqdist o a := by
  constructor <;> simp only [secondCenter, sqdist] <;> ring

/-- Algebraic core of the mirror step: denominator-cleared identity. -/
theorem mirror_core_identity (d u ca : Pt) (dd k : ℝ)
    (hdd : dd = d.1 ^ 2 + d.2 ^ 2)
    (h1 : 2 * (u.1 * d.1 + u.2 * d.2) = dd)
    (h2 : 2 * (ca.1 * u.1 + ca.2 * u.2) = ca.1 ^ 2 + ca.2 ^ 2)
    (hk : k = ca.1 * d.1 + ca.2 * d.2) :
    (Vvec dd k (gvec u d ca) d).1 ^ 2 + (Vvec dd k (gvec u d ca) d).2 ^ 2
      = dd ^ 2 * (u.1 ^ 2 + u.2 ^ 2) := by
  have hg : (u.1 - d.1 - ca.1) ^ 2 + (u.2 - d.2 - ca.2) ^ 2
      = u.1 ^ 2 + u.2 ^ 2 + 2 * k
      := by
    linear_combination -h1 - h2 - hdd - 2 * hk
  have hgd : 2 * ((u.1 - d.1 - ca.1) * d.1 + (u.2 - d.2 - ca.2) * d.2)
      = -dd - 2 * k := by
    linear_combination h1 + 2 * hdd + 2 * hk
  simp only [Vvec, gvec]
  linear_combination dd ^ 2 * hg + 2 * k * dd * hgd - 4 * k ^ 2 * hdd

/-- The mirror step: c on the radius-r circle centered o through {a, b}
(a != b) => its reflection about the line ab lies on the OTHER radius-r
circle through {a, b}, centered a + b - o. -/
theorem mirror_second_circle {a b o c : Pt} {r : ℝ}
    (hab : sqdist a b ≠ 0)
    (ha : sqdist o a = r) (hb : sqdist o b = r) (hc : sqdist o c = r) :
    sqdist (secondCenter a b o) (mirrorPt a b c) = r := by
  have hab0 := hab
  simp only [sqdist] at ha hb hc hab
  have hab' : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 ≠ 0 := by
    have hne : (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 ≠ 0 := by
      have hdef : sqdist a b = (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 := rfl
      rw [← hdef]; exact hab0
    intro h
    apply hne
    linear_combination h
  have hdd : sqdist a b = (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
    simp only [sqdist]; ring
  have h1 : 2 * ((o.1 - a.1) * (b.1 - a.1) + (o.2 - a.2) * (b.2 - a.2))
      = sqdist a b := by
    simp only [sqdist] at ha hb ⊢
    linear_combination ha - hb
  have h2 : 2 * ((c.1 - a.1) * (o.1 - a.1) + (c.2 - a.2) * (o.2 - a.2))
      = (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2 := by
    linear_combination ha - hc
  have key := mirror_core_identity
    (d := ((b.1 - a.1, b.2 - a.2) : Pt))
    (u := ((o.1 - a.1, o.2 - a.2) : Pt))
    (ca := ((c.1 - a.1, c.2 - a.2) : Pt))
    (dd := sqdist a b)
    (k := (c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2))
    hdd h1 h2 rfl
  have hV1 : (Vvec (sqdist a b)
        ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2))
        (gvec ((o.1 - a.1, o.2 - a.2) : Pt) ((b.1 - a.1, b.2 - a.2) : Pt)
          ((c.1 - a.1, c.2 - a.2) : Pt))
        ((b.1 - a.1, b.2 - a.2) : Pt)).1
      = sqdist a b * ((mirrorPt a b c).1 - (secondCenter a b o).1) := by
    simp only [Vvec, gvec, mirrorPt, reflNum1, reflNum2, secondCenter,
      denomAB, sqdist]
    field_simp [hab']
    ring
  have hV2 : (Vvec (sqdist a b)
        ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2))
        (gvec ((o.1 - a.1, o.2 - a.2) : Pt) ((b.1 - a.1, b.2 - a.2) : Pt)
          ((c.1 - a.1, c.2 - a.2) : Pt))
        ((b.1 - a.1, b.2 - a.2) : Pt)).2
      = sqdist a b * ((mirrorPt a b c).2 - (secondCenter a b o).2) := by
    simp only [Vvec, gvec, mirrorPt, reflNum1, reflNum2, secondCenter,
      denomAB, sqdist]
    field_simp [hab']
    ring
  have hV : (sqdist a b * ((mirrorPt a b c).1 - (secondCenter a b o).1)) ^ 2
      + (sqdist a b * ((mirrorPt a b c).2 - (secondCenter a b o).2)) ^ 2
      = (sqdist a b) ^ 2 * r := by
    rw [← hV1, ← hV2, key]
    rw [ha]
  have hsq : (sqdist a b) ^ 2 * sqdist (secondCenter a b o) (mirrorPt a b c)
      = (sqdist a b) ^ 2 * r := by
    have hmul : (sqdist a b) ^ 2 * sqdist (secondCenter a b o) (mirrorPt a b c)
        = (sqdist a b * ((mirrorPt a b c).1 - (secondCenter a b o).1)) ^ 2
          + (sqdist a b * ((mirrorPt a b c).2 - (secondCenter a b o).2)) ^ 2 := by
      simp only [sqdist]; ring
    rw [hmul, hV]
  exact mul_left_cancel₀ (pow_ne_zero 2 hab0) hsq


/-- x^2 = 0 => x = 0, via pow_two + mul_eq_zero (`pow_eq_zero` is NOT in
scope in this Mathlib pin - unknown identifier). -/
private theorem sq_zero {x : ℝ} (hx : x ^ 2 = 0) : x = 0 :=
  (mul_eq_zero.mp (by rw [← pow_two]; exact hx)).elim id id

/-- A vector whose coordinate-wise products with a nonzero direction both
vanish is zero (Lagrange: c^2*|d|^2 = (c*d1)^2 + (c*d2)^2). -/
theorem eq_zero_of_mul_dir {c d1 d2 : ℝ} (hd : d1 ^ 2 + d2 ^ 2 ≠ 0)
    (h1 : c * d1 = 0) (h2 : c * d2 = 0) : c = 0 := by
  have hz : c ^ 2 * (d1 ^ 2 + d2 ^ 2) = 0 := by
    have hid : c ^ 2 * (d1 ^ 2 + d2 ^ 2) = (c * d1) ^ 2 + (c * d2) ^ 2 := by ring
    rw [hid, h1, h2]
    ring
  rcases mul_eq_zero.mp hz with h | h
  · exact sq_zero h
  · exact absurd h hd

/-- sqdist separates distinct points. -/
theorem sqdist_ne_zero {p q : Pt} (h : p ≠ q) : sqdist p q ≠ 0 := by
  intro hz
  apply h
  have hd : sqdist p q = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := rfl
  rw [hd] at hz
  have hx : (p.1 - q.1) ^ 2 = 0 := by
    linarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have hy : (p.2 - q.2) ^ 2 = 0 := by
    linarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  exact Prod.ext (sub_eq_zero.mp (sq_zero hx)) (sub_eq_zero.mp (sq_zero hy))

/-- **Equal-radius center dichotomy.** Two points o, o' both equidistant
(sqdist = r) from u and v with u != v: either o' = o or o' is the midpoint
point-reflection secondCenter u v o. The perpendicular bisector meets the
radius constraint in exactly two mirror points. -/
theorem equal_radius_center_dichotomy {u v o o' : Pt} {r : ℝ}
    (huo : sqdist o u = r) (hvo : sqdist o v = r)
    (huo' : sqdist o' u = r) (hvo' : sqdist o' v = r) (huv : u ≠ v) :
    o' = o ∨ o' = secondCenter u v o := by
  simp only [sqdist] at huo hvo huo' hvo'
  -- equidistance linearized: 2((o-u).d) = dd with d = v-u, dd = |d|^2
  have h1 : 2 * ((o.1 - u.1) * (v.1 - u.1) + (o.2 - u.2) * (v.2 - u.2))
      = (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 := by
    linear_combination huo - hvo
  have h2 : 2 * ((o'.1 - u.1) * (v.1 - u.1) + (o'.2 - u.2) * (v.2 - u.2))
      = (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 := by
    linear_combination huo' - hvo'
  have hdd0 : (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 ≠ 0 := by
    intro hz
    apply huv
    have hx : (v.1 - u.1) ^ 2 = 0 := by
      linarith [sq_nonneg (v.1 - u.1), sq_nonneg (v.2 - u.2)]
    have hy : (v.2 - u.2) ^ 2 = 0 := by
      linarith [sq_nonneg (v.1 - u.1), sq_nonneg (v.2 - u.2)]
    exact Prod.ext (sub_eq_zero.mp (sq_zero hx)).symm
      (sub_eq_zero.mp (sq_zero hy)).symm
  have hw2 : 2 * ((o.1 - o'.1) * (v.1 - u.1) + (o.2 - o'.2) * (v.2 - u.2)) = 0 := by
    linear_combination h1 - h2
  have he2 : 2 * ((o.1 + o'.1 - u.1 - v.1) * (v.1 - u.1)
      + (o.2 + o'.2 - u.2 - v.2) * (v.2 - u.2)) = 0 := by
    linear_combination h1 + h2
  have hed : (o.1 + o'.1 - u.1 - v.1) * (v.1 - u.1)
      + (o.2 + o'.2 - u.2 - v.2) * (v.2 - u.2) = 0 := by linarith
  have hwd : (o.1 - o'.1) * (v.1 - u.1) + (o.2 - o'.2) * (v.2 - u.2) = 0 := by
    linarith
  have hd2 : 2 * ((o.1 + o'.1 - u.1 - v.1) * (o.1 - o'.1)
      + (o.2 + o'.2 - u.2 - v.2) * (o.2 - o'.2)) = 0 := by
    linear_combination 2 * huo - 2 * huo' - h1 + h2
  have hd : (o.1 + o'.1 - u.1 - v.1) * (o.1 - o'.1)
      + (o.2 + o'.2 - u.2 - v.2) * (o.2 - o'.2) = 0 := by linarith
  have hc1 : ((o.1 + o'.1 - u.1 - v.1) * (o.2 - o'.2)
      - (o.2 + o'.2 - u.2 - v.2) * (o.1 - o'.1)) * (v.1 - u.1) = 0 := by
    linear_combination (o.2 - o'.2) * hed - (o.2 + o'.2 - u.2 - v.2) * hwd
  have hc2 : ((o.1 + o'.1 - u.1 - v.1) * (o.2 - o'.2)
      - (o.2 + o'.2 - u.2 - v.2) * (o.1 - o'.1)) * (v.2 - u.2) = 0 := by
    linear_combination (o.1 + o'.1 - u.1 - v.1) * hwd - (o.1 - o'.1) * hed
  have hcr : (o.1 + o'.1 - u.1 - v.1) * (o.2 - o'.2)
      - (o.2 + o'.2 - u.2 - v.2) * (o.1 - o'.1) = 0 :=
    eq_zero_of_mul_dir hdd0 hc1 hc2
  have hlag : ((o.1 + o'.1 - u.1 - v.1) * (o.1 - o'.1)
      + (o.2 + o'.2 - u.2 - v.2) * (o.2 - o'.2)) ^ 2
      + ((o.1 + o'.1 - u.1 - v.1) * (o.2 - o'.2)
      - (o.2 + o'.2 - u.2 - v.2) * (o.1 - o'.1)) ^ 2
      = ((o.1 + o'.1 - u.1 - v.1) ^ 2 + (o.2 + o'.2 - u.2 - v.2) ^ 2)
      * ((o.1 - o'.1) ^ 2 + (o.2 - o'.2) ^ 2) := by ring
  rw [hd, hcr] at hlag
  -- NB: `norm_num at h` on a non-numeral equation simp-mangles it (the simp
  -- lemma mul_eq_zero fires, turning 0 = A*B into a disjunction) - use an
  -- explicit ring-proved rewrite instead (t345 r1 lesson).
  have h0 : (0:ℝ) ^ 2 + 0 ^ 2 = 0 := by ring
  rw [h0] at hlag
  have hzz : ((o.1 + o'.1 - u.1 - v.1) ^ 2 + (o.2 + o'.2 - u.2 - v.2) ^ 2)
      * ((o.1 - o'.1) ^ 2 + (o.2 - o'.2) ^ 2) = 0 := hlag.symm
  rcases mul_eq_zero.mp hzz with hA | hB
  · have he1 : (o.1 + o'.1 - u.1 - v.1) ^ 2 = 0 := by
      linarith [sq_nonneg (o.1 + o'.1 - u.1 - v.1), sq_nonneg (o.2 + o'.2 - u.2 - v.2)]
    have he2' : (o.2 + o'.2 - u.2 - v.2) ^ 2 = 0 := by
      linarith [sq_nonneg (o.1 + o'.1 - u.1 - v.1), sq_nonneg (o.2 + o'.2 - u.2 - v.2)]
    right
    have h1' : o'.1 = u.1 + v.1 - o.1 := by linarith [sq_zero he1]
    have h2' : o'.2 = u.2 + v.2 - o.2 := by linarith [sq_zero he2']
    exact Prod.ext h1' h2'
  · have hw1 : (o.1 - o'.1) ^ 2 = 0 := by
      linarith [sq_nonneg (o.1 - o'.1), sq_nonneg (o.2 - o'.2)]
    have hw2' : (o.2 - o'.2) ^ 2 = 0 := by
      linarith [sq_nonneg (o.1 - o'.1), sq_nonneg (o.2 - o'.2)]
    left
    exact Prod.ext (sub_eq_zero.mp (sq_zero hw1)).symm
      (sub_eq_zero.mp (sq_zero hw2')).symm

/-- **Census bridge (block-level reflection pairing).** Two blocks {u, v, x}
and {u, v, y} of one common radius r (u != v): either the two blocks share
one circle (y lies on x's circle centered o), or they are reflection-linked
across the pair line - y AND the mirror of x about line uv both lie on the
reflected circle centered secondCenter u v o. -/
theorem block_pair_same_or_mirrored {u v x y o o' : Pt} {r : ℝ}
    (hou : sqdist o u = r) (hvo : sqdist o v = r) (hox : sqdist o x = r)
    (hou' : sqdist o' u = r) (hvo' : sqdist o' v = r) (hoy' : sqdist o' y = r)
    (huv : u ≠ v) :
    sqdist o y = r ∨ (sqdist (secondCenter u v o) (mirrorPt u v x) = r ∧
      sqdist (secondCenter u v o) y = r) := by
  rcases equal_radius_center_dichotomy hou hvo hou' hvo' huv with h | h
  · exact Or.inl (h ▸ hoy')
  · exact Or.inr ⟨mirror_second_circle (sqdist_ne_zero huv) hou hvo hox,
      h ▸ hoy'⟩

/-- **Census wrapper (general-position form).** Two blocks `{u, v, x}` and
`{u, v, y}` of one common radius `r` (`u != v`) with `det4 u v x y != 0`
(general position: no four concyclic): the two centers are point reflections
across the pair midpoint, `o' = secondCenter u v o`. The same-circle branch
of `block_pair_same_or_mirrored` is impossible: it would put `y` on `o`'s
circle, forcing `det4 u v x y = (sqdist o u - sqdist o y) * cross u v x = 0`
via the `det4_as_power` ring identity (cross-cocycle bracket). -/
theorem block_pair_center_reflected {u v x y o o' : Pt} {r : ℝ}
    (hou : sqdist o u = r) (hov : sqdist o v = r) (hox : sqdist o x = r)
    (hou' : sqdist o' u = r) (hov' : sqdist o' v = r) (hoy' : sqdist o' y = r)
    (huv : u ≠ v) (hdet : OMA.OrthoClass.det4 u v x y ≠ 0) :
    o' = secondCenter u v o := by
  rcases equal_radius_center_dichotomy hou hov hou' hov' huv with h | h
  · exfalso
    apply hdet
    have hoy : sqdist o y = r := h ▸ hoy'
    have key : OMA.OrthoClass.det4 u v x y
        = (sqdist o u - sqdist o y) * OMA.OrthoClass.cross u v x := by
      calc
        OMA.OrthoClass.det4 u v x y
            = sqdist o u * OMA.OrthoClass.cross v x y
              - sqdist o v * OMA.OrthoClass.cross u x y
              + sqdist o x * OMA.OrthoClass.cross u v y
              - sqdist o y * OMA.OrthoClass.cross u v x := by
          unfold OMA.OrthoClass.det4 sqdist OMA.OrthoClass.cross
          ring
        _ = (sqdist o u - sqdist o y) * OMA.OrthoClass.cross u v x := by
          rw [show sqdist o v = sqdist o u from hov.trans hou.symm,
            show sqdist o x = sqdist o u from hox.trans hou.symm]
          unfold OMA.OrthoClass.cross
          ring
    rw [key, hou, hoy]
    ring
  · exact h
end OMA.Mirror827

-- t349: geometric-closure kernel lemmas - the T1 inversion-tangent structure theorem.
-- Provenance: t347 P1 (198/198 exact rational circles), t348 C2 (tau-dictionary
-- <o-a, x-a> = |x-a|^2/2 verified 1.2e-14 on all 111 real v=4 margin solutions);
-- kernelized in scratch .oma/scratch/t348_t1.lean, fresh RC=0 zero-warning recheck
-- .oma/scratch/compile_t349_t1_check.log (t349). These four decls are the first
-- geometric-closure kernel lemmas: the center-direction dictionary pins tau = (o-a)/R
-- from companion points alone - the computable handle on the hull-vertex exclusion.

-- t350: design-side evidence folded into the closure discussion (992-converse
-- characterization, t349_992b; evidence .oma/scratch/t349_992b_characterization.json,
-- NOTES turn 349 item (3)). On the 7-point Fano-square-Fano design the exact
-- 40k-prefix census splits into (even,decomposes) 12672, (odd,odd) 26336 and
-- exactly 992 (even,non-decomposes) counterexamples to the naive converse. Theorem-grade
-- equivalence (validated against exhaustive exact-cover backtracking on a 1000-design
-- stratified sample, 0 mismatches):
--   decomposes  <=>  the block-conflict graph G (one edge per point-pair joined by
--   two blocks) is bipartite;
-- non-bipartiteness occurs only at doubled-block counts 2 or 4; genuine odd link
-- cycles (BFS fundamental cycles, lengths 3/5/7) NEVER contain a doubled block and
-- share at most 1 point across cycle items - the obstruction is DELocalIZED, living
-- entirely in the 20 non-doubled blocks. Design-side reading for the closure program:
-- every LOCAL (per-block, per-point) invariant is blind to the obstruction, so any
-- forcing argument must be global - consistent with the v7 margin-probe verdict
-- (t349: the excluded consistent+small-gap ordering never appears as an isolated
-- margin solution; the margin variety is concyclic-only) and with the tau-dictionary
-- being the only exact computable handle found so far.

namespace OMA.Closure827
abbrev Pt := ℝ × ℝ

def sqdist (p q : Pt) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Dictionary identity (perp bisector): o equidistant from a and p means
<o-a, p-a> = |p-a|^2 / 2. This is the identity that pins the center-direction
tau = (o-a)/R from the companion points (t348 crux probe, C2). -/
theorem dictionary_inner (a o p : Pt) (h : sqdist o p = sqdist o a) :
    (o.1 - a.1) * (p.1 - a.1) + (o.2 - a.2) * (p.2 - a.2) = sqdist p a / 2 := by
  simp only [sqdist] at h ⊢
  linear_combination (-h) / 2

/-- The tangent foot m = mid(a, o) sits at squared distance R^2/4 from a
(the tangency point of C(a, R/2) on the inverted circle's image line). -/
theorem tangent_foot_dist (a o : Pt) :
    sqdist (a.1 + (o.1 - a.1) / 2, a.2 + (o.2 - a.2) / 2) a = sqdist o a / 4 := by
  simp only [sqdist]
  ring

/-- T1 (scaled form, division-free): s is the inversion scale with
s * sqdist p a = sqdist o a (power R^2 = sqdist o a); then the inverted
point a + s*(p-a) minus the foot m = mid(a,o) is orthogonal to (o - a),
i.e. it lies on the tangent line to C(a, R/2) at m. -/
theorem inv_on_tangent_line_scaled (a o p : Pt) (s : ℝ)
    (hs : s * sqdist p a = sqdist o a) (h : sqdist o p = sqdist o a) :
    (a.1 + s * (p.1 - a.1) - (a.1 + (o.1 - a.1) / 2)) * (o.1 - a.1)
      + (a.2 + s * (p.2 - a.2) - (a.2 + (o.2 - a.2) / 2)) * (o.2 - a.2)
    = 0 := by
  have hd := dictionary_inner a o p h
  -- unfold sqdist so ring sees polynomials (sqdist is a def, opaque to ring)
  simp only [sqdist] at hd hs
  -- residual: s*<o-a,p-a> - S/2 = s*(<o-a,p-a> - D/2) + (1/2)*(s*D - S)
  linear_combination s * hd + (1 / 2) * hs

/-- T1 (division form): instantiate s := sqdist o a / sqdist p a. -/
theorem inv_on_tangent_line (a o p : Pt) (hpa : sqdist p a ≠ 0)
    (h : sqdist o p = sqdist o a) :
    (a.1 + (sqdist o a / sqdist p a) * (p.1 - a.1) - (a.1 + (o.1 - a.1) / 2)) * (o.1 - a.1)
      + (a.2 + (sqdist o a / sqdist p a) * (p.2 - a.2) - (a.2 + (o.2 - a.2) / 2)) * (o.2 - a.2)
    = 0 := by
  refine inv_on_tangent_line_scaled a o p (sqdist o a / sqdist p a) ?_ h
  field_simp

-- Smoke: a=(0,0), o=(2,0) (R=2), p=(2,2): inv(p) = (1,1), foot = (1,0),
-- (1,1)-(1,0) = (0,1) orthogonal to (2,0). norm_num closes it directly.
example : (0 + (sqdist (2, 0) (0, 0) / sqdist (2, 2) (0, 0)) * (2 - 0)
      - (0 + (2 - 0) / 2)) * (2 - 0)
    + (0 + (sqdist (2, 0) (0, 0) / sqdist (2, 2) (0, 0)) * (2 - 0)
      - (0 + (0 - 0) / 2)) * (0 - 0) = 0 := by
  norm_num [sqdist]

end OMA.Closure827

#print axioms OMA.Closure827.dictionary_inner
#print axioms OMA.Closure827.tangent_foot_dist
#print axioms OMA.Closure827.inv_on_tangent_line_scaled
#print axioms OMA.Closure827.inv_on_tangent_line


#print axioms OMA.Mirror827.second_center_is_center
#print axioms OMA.Mirror827.mirror_core_identity
#print axioms OMA.Mirror827.mirror_second_circle
#print axioms OMA.Mirror827.eq_zero_of_mul_dir
#print axioms OMA.Mirror827.sqdist_ne_zero
#print axioms OMA.Mirror827.equal_radius_center_dichotomy
#print axioms OMA.Mirror827.block_pair_same_or_mirrored
#print axioms OMA.Mirror827.block_pair_center_reflected




-- ============================================================================
-- t346: Census wrapper B - the Plane-level (Erdos827-world) bridge.
-- ============================================================================

open OMA.OrthoClass in
/-- **Census bridge (Erdos827 world).** Two triples `{u, v, x}`, `{u, v, y}`
on circles of one radius `r >= 0`, with `det4 (coords u) (coords v) (coords x)
(coords y) != 0`: there are centers `o, o' : Pt` witnessing both circles
(dist form) with `coords o' = secondCenter (coords u) (coords v) (coords o)`.
Application glue (not kernelized): from `B ∈ X.powersetCard 2` extract
`B = {p, q}` (`Finset.card_eq_two`); `insert z B` is then syntactically the
literal `{z, p, q}`; `0 <= r` follows from any `OnCircleOfRadius` witness
(`dist_nonneg`, the triple is nonempty). -/
theorem OMA.Census827.on_circle_block_pair_center_reflected {u v x y : Plane} {r : ℝ}
    (hr : 0 ≤ r)
    (hvx : Erdos827.OnCircleOfRadius {u, v, x} r)
    (hvy : Erdos827.OnCircleOfRadius {u, v, y} r)
    (huv : u ≠ v)
    (hdet : det4 (coords u) (coords v) (coords x) (coords y) ≠ 0) :
    ∃ o o' : Pt,
      (∀ p ∈ ({u, v, x} : Finset Plane), dist p (planePoint o) = r) ∧
      (∀ p ∈ ({u, v, y} : Finset Plane), dist p (planePoint o') = r) ∧
      o' = OMA.Mirror827.secondCenter (coords u) (coords v) (o) := by
  obtain ⟨o, hou, hov, hox⟩ := (on_circle_triangle_iff u v x r hr).mp hvx
  obtain ⟨o', hou', hov', hoy'⟩ := (on_circle_triangle_iff u v y r hr).mp hvy
  have hne : coords u ≠ coords v := fun h => huv (coords_injective h)
  have href := OMA.Mirror827.block_pair_center_reflected hou hov hox hou' hov' hoy' hne hdet
  refine ⟨o, o', ?_, ?_, href⟩
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact dist_eq_of_sqdist hr hou
    · exact dist_eq_of_sqdist hr hov
    · exact dist_eq_of_sqdist hr hox
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact dist_eq_of_sqdist hr hou'
    · exact dist_eq_of_sqdist hr hov'
    · exact dist_eq_of_sqdist hr hoy'
#print axioms OMA.Census827.on_circle_block_pair_center_reflected

open Erdos827 in
theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1.H3 := by
  -- t331: DIRECT route - the full clause is the better target than the t327
  -- `Closure` abbreviation: it additionally supplies the covering data at the
  -- thick vertex (s, hs, B, C, hCov=hC, hw=hCr), `haD : a ∈ Q`, `hno3` and the
  -- 249-filter `h249`. `H3_of_closure` stays proved as the fallback assembly.
  intro X size gp EX D h1 hcap hd hull a ha F s hs B hb C hC hCr haD r hr Q hQX hQ4 haQ hQr hnsat hG hno3 h249
  -- kernel-proved structural facts available in this context:
  have hfan : EX + 18 * D ≤ 803862 := OMA.FanEx827.fanEX X size gp
  have hD1 : D ≤ 20557 := by omega
  have hD2 : D ≤ 20014 := by omega
  have hor := OMA.OrthoClass.monoK4_orthocentric gp hQX hQ4 hQr
  have hrich := OMA.Rich827.rich_vertex X gp h1
  have hpos : 1 ≤ EX := by omega
  have hrich2 := OMA.Rich827.rich_vertex_of_pos X gp hpos
  have hGauto := OMA.Free396.free396 size gp hQX hQ4 r
  -- THE ONLY REMAINING GAP: the geometric closure core. Route analysis:
  -- Route A (561-family counting): Y = {q0,q1,q2,x,y} with {x,y} in G (|G| >= 396,
  --   canonical by free396): the 10 radii split as {q0q1q2} = r; six {qi,qj,w} != r
  --   (SATURATION hnsat); three {qi,x,y} != r (FREEDOM, G-membership) - collisions
  --   can only occur among the remaining nine triples. Naive counting fails: each
  --   collision pair lies in <= 33 of the 561 family members and E1 can reach
  --   803862 (fanEX).
  -- t334 UPDATE (twin rigidity, OMA.Rigidity827 - kernel-checked):
  --   * triple_completion_exclusion: 3 distinct points never complete a common
  --     pair at a common radius. CONSEQUENCE: the clause's hno3 hypothesis is a
  --     THEOREM of general position (face_triple_no_common_radius) - free to use.
  --   * Every collision among the nine triples is a FIBER-SATURATING twin event
  --     (twin_fiber_pinned): a collision at radius c on pair P exhausts P's
  --     c-fiber (size <= 2 by Fiber827.pair_radius_fiber).
  --   * E-type ({qi,qj,x} ~ {qi,qj,y}, Q-edge collision): <= 6 edges x floor(33/2)
  --     = 96 saturating events; F-type (2 face points completing {x,y} at c):
  --     <= 6 Q-pairs x 16 = 96; each bad pair consumes one event.
  --   * structured_radii_ne: for a 249-filter pair, the two structured radii
  --     c1 != c2 (B1, B2 disjoint would give 3 completers of {x,y}).
  --   * RESIDUAL: E~F mixed-pair collisions ({qi,qj,x} ~ {qj,x,y} across a mixed
  --     pair {qj,x}): naive bound 132 mixed pairs x 3 = 396 - exactly at the
  --     396 threshold, so mixed-pair rigidity (orthocentric Q + saturation at r +
  --     the 249-structure) must be quantified to close Route A.
  -- t335 CORRECTION (full taxonomy + realizability probes;
  --   .oma/scratch/t335_routeA_probe.py, self-checking):
  --   The 36 triple-pairs of Y split as 3 TWIN-Qedge, 3 TWIN-freepair,
  --   18 TWIN-mixed (Q~Q AND Q~F), 6 SHARE1-Qpoint, 6 SHARE1-outer. The t334
  --   bound covered twin classes only and missed Q~Q and both single-shared
  --   families; corrected bounds (family sees only Q3; fibers partition by
  --   unique radius; fiber <= 2; circles hold <= 1 new X-point):
  --   * E~E <= 3 edges x 16 = 48; F~F <= 3 Q3-pairs x 16 = 48;
  --     Q~F split fibers <= 3 x 33 x 2 = 198 (each kills exactly 1 pair).
  --   * Q~Q: <= 1 fiber per mixed pair UNCONDITIONALLY (3 Q-points, each in
  --     <= 1 fiber): 99 family-relevant events, each killing up to 32 pairs
  --     (all pairs through the outer point): capped by C(33,2) = 528.
  --   * SHARE1-Qpoint {qm,qa,x} ~ {qm,qb,y}: <= 4 per (m,{a,b},x) (two
  --     radius-c circles through {qm,qb}, <= 1 new X-point each): <= 396.
  --   * SHARE1-outer {qi,qj,x} ~ {qk,x,y} + mirror: <= 396.
  --   TRUE event-charge bound: 48+48+528+198+396+396 = 1614 vs threshold 395.
  --   The t334 "shave 1" framing was wrong (its own 588 already exceeded 395).
  --   REALIZABILITY (numerics, seed 335): (A) TWO split fibers coexist on one
  --   mixed pair (GP + saturation clean) - per-pair rigidity is dead; the t334
  --   probe question answers YES. (B) The Q~Q radius-equality locus
  --   {x : R(qj,qi,x) = R(qk,qi,x)} is a genuine curve (400 distinct Newton
  --   points, |x0-q3| = 11): all outer points on one locus defeat the WHOLE
  --   Q3-family (every pair carries {qi,qj,x} ~ {qi,qk,x}). (C) 10 GP-clean
  --   S1 events stack on one config. Random configs: ZERO near-equalities in
  --   every class (codim-1) - events need adversarial placement.
  --   => Route A closure now reads: either PROVE the budgets (EX >= 43252 +
  --   19 Def', the hull/conic budgets) exclude locus-type configurations, or
  --   replace the collision-counting invariant. The single-shared classes
  --   (792) exceed the threshold alone; the 249-filter and saturation do NOT
  --   exclude any constructed class (verified in A/B/C).
  -- Route B (degree route): noY => |D| >= 11351 (shadow_budget) vs |D| <= 11322
  --   (per-edge, unconditional); needs degree bounds (L{a} <= 3465) at ALL
  --   vertices: non-rich automatic; rich vertices need small(a) (<= 2 covering
  --   radii per pair) - but the clause's own covering data (C, hC) is the
  --   NEGATION of small at a, so this route needs the Q/covering structure to
  --   bound L{a} another way. Slack: total excess over the uniform bound
  --   tolerated = 665 (Sigma_a (L{a}).card up to 128870 vs uniform 128205).
  -- Route C (construction): dense radius (hrich/hrich2) + bridge
  --   eqRadSq_of_orthocentric': search X for a triangle whose orthocentre lies in
  --   X => monochromatic K4 at the common radius; saturation check via the 12
  --   Q-free face circles; then Route A on the constructed Q.
  -- Route D (conic window, t332): under NOT-done the cap24 hypothesis is itself
  --   a CONSEQUENCE of the importable HyperbolaEight.rectangular25 (>= 25 points
  --   on a clause conic => rainbow five; #check-verified in this module's import
  --   chain - LRC07's main uses exactly this implication). The ROOT-side lemma
  --   rectangular_conic_case_of_twenty_one (gabrielmontufar validation tree:
  --   RectangularConicUnrestricted + SixPoint* modules; provenance: root board
  --   notes - NOT found in gabrielmontufar/open-math-agents trees at cb54a8db or
  --   main, 68k entries searched) would shrink the open window from "sections
  --   <= 24" to "sections <= 20" and covers reflected pairs. Open window remains:
  --   every conic section <= 20 (resp. <= 24 under cap24) points. Root-level
  --   context: e827-five-set-count.md (local copy) states the FULL 37-point
  --   assertion remains open despite the branch bounds (D <= 12462) and the
  --   boundary exclusions (12468/12466/12464) - the closure core is open at
  --   root level, consistent with the team's 0.15 forecast.
  -- t336 BUDGET CENSUS (exact rationals; .oma/scratch/t336_budget_census.py,
  --   self-checked: the EX = sum_a d_a(d_a-12) and Def' identities verified
  --   against the brute clause formulas on a GP base with a translate pair;
  --   RC=0, log t336_census_run.log). Answers the t335 queue item (2):
  --   (a) CORRECTED per-radius cap. Under GP the split-fiber bound (t333,
  --   kernel) gives m_B(rho) <= 2 triples per pair; each radius-rho triple
  --   through a consumes TWO pair-slots {a,x}, hence d_a(rho) <= 36 (an
  --   earlier same-day pass printed d_a <= 72 / cap 185148 / ">= 3 radii":
  --   a factor-2 pair-slot double-count; cross-checked against the STS(37)
  --   lambda=1 identity r = 18 blocks/point). So m_rho <= 444 triples and
  --   the per-radius EX contribution is <= 37*36*24 = 31968, attained only
  --   by a FULL 2-(37,3,2) design at that radius (counting-feasible;
  --   geometric realizability unknown). Random GP sets (large int lattice):
  --   max d_a = 1, max m_B = 1 - radius near-equality is codim-1 (t335(D)).
  --   (b) The budget threshold 43252 + 19*23902 = 497390 therefore needs
  --   >= 16 radii simultaneously near-extremal: 16 distinct radii each
  --   carrying a complete 2-(37,3,2) design on the SAME 37 points (every
  --   pair covered exactly twice per radius), with all cross-radius and
  --   cross-pair concyclicity still zero (GP). For one pair {u,v}: 32
  --   distinct circles (16 radii x split fiber) and 32 third points.
  --   (c) Star construction (origin + 18 centers on |c|=5, two distance-5
  --   points per center; rho=5): EX = 697706, Def' = 11516, EX-19Def' =
  --   478902 >= 43252 - the budget HOLDS with >11x margin, but GP=False.
  --   Every budget-satisfying configuration found by the census is exactly
  --   the concyclic packing GP forbids; no GP-compatible configuration near
  --   the threshold was found (small-lattice random trials: 18/18 failed to
  --   produce a GP set - incidental concyclicities are dense on small
  --   rational grids, ~O(10) per 37-point set - so adversarial placement
  --   needs large coordinates or algebraic points).
  --   (d) Mirror/conic dead-end: two reflection pairs across a COMMON axis
  --   are always concyclic (centers on the axis solve |cA|=|cB|, one linear
  --   equation) - confirmed: the 18-pair xy=1 set violates GP. The root's
  --   conic/reflection budget-filling machinery cannot carry the budget
  --   under GP; the Route D window and the budget hypothesis pull apart.
  --   (e) The Q-block vacuity hope is dead: orthocentric systems (t327/t333)
  --   are GP-consistent (4 distinct same-radius circles, no concyclic 4-set),
  --   so the saturation clause is NOT vacuous - do not re-explore.
  --   => Route A(i) read STRENGTHENED: budgets + GP appear to force >= 16
  --   design-radii at once. Follow-ups: (1) kernelize d_a(rho) <= 36 as a
  --   new Fiber827 lemma (pure counting off split-fiber + pair-slot
  --   identity sum_{T ni a} 2 = sum_{x} m_{{a,x}}); (2) hunt a finitary
  --   obstruction to 16 design-radii on one 37-set (incidence count on the
  --   circles through a fixed pair); (3) root-board ask on the provenance
  --   of the coefficients 43252 / 19 (open since t332).
  sorry


-- ============================================================================
-- t356 (2026-12-18): OMA.RadTransport827 - the well-defined circumradius map,
-- spliced from the t355/t356 probes (.oma/scratch/t356_radtransport.lean; kit
-- = unsloth-tmp/circuniq_kit_t355.lean r4-GREEN bytes). Namespaced; the kit's
-- `abbrev Plane` dropped (leaf's OMA.OrthoClass.Plane reused via the open
-- below); the probe's local OnCircleOfRadius/HasDistinctCircumradii defs
-- dropped (bare names resolve to the pinned Erdos827 defs - this file opens
-- Erdos827 globally). Gives OMA.solution's closure the radius-transport tools:
-- circumradiusOf, the bridge to OnCircleOfRadius, bad_witness_rad(_of_eq/_gp),
-- and hasDistinctCircumradii_iff_radiusInj.
-- ============================================================================
open OMA.OrthoClass
open Finset AffineSubspace EuclideanGeometry Set Erdos827
open scoped Real InnerProductSpace

noncomputable section

namespace OMA.RadTransport827

private theorem mem_affineSpan_of_forall_dist_eq {a b d c : Plane}
    (hnc : ¬ Collinear ℝ ({a, b, d} : Set Plane))
    {r : ℝ} (hc : ∀ p ∈ ({a, b, d} : Finset Plane), dist p c = r) :
    c ∈ affineSpan ℝ (Set.range (![a, b, d] : Fin 3 → Plane)) := by
  have hai : AffineIndependent ℝ (![a, b, d] : Fin 3 → Plane) :=
    affineIndependent_iff_not_collinear_set.mpr hnc
  let s : Affine.Simplex ℝ Plane 2 := ⟨![a, b, d], hai⟩
  -- squared distances from the circumcenter (all equal the circumradius)
  have e0 : ‖a -ᵥ s.circumcenter‖ ^ 2 = s.circumradius ^ 2 := by
    have h0 := s.dist_circumcenter_eq_circumradius (0 : Fin 3)
    rw [dist_eq_norm_vsub] at h0
    have e : s.points (0 : Fin 3) = a := by simp [s]
    rw [e] at h0
    exact congrArg (· ^ 2) h0
  have e1 : ‖b -ᵥ s.circumcenter‖ ^ 2 = s.circumradius ^ 2 := by
    have h0 := s.dist_circumcenter_eq_circumradius (1 : Fin 3)
    rw [dist_eq_norm_vsub] at h0
    have e : s.points (1 : Fin 3) = b := by simp [s]
    rw [e] at h0
    exact congrArg (· ^ 2) h0
  have e2 : ‖d -ᵥ s.circumcenter‖ ^ 2 = s.circumradius ^ 2 := by
    have h0 := s.dist_circumcenter_eq_circumradius (2 : Fin 3)
    rw [dist_eq_norm_vsub] at h0
    have e : s.points (2 : Fin 3) = d := by simp [s]
    rw [e] at h0
    exact congrArg (· ^ 2) h0
  -- squared distances from c (all equal r)
  have ea : ‖a -ᵥ c‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm_vsub, hc a (by simp)]
  have eb : ‖b -ᵥ c‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm_vsub, hc b (by simp)]
  have ed : ‖d -ᵥ c‖ ^ 2 = r ^ 2 := by rw [← dist_eq_norm_vsub, hc d (by simp)]
  set w := c -ᵥ s.circumcenter
  have key1 : a -ᵥ c = (a -ᵥ s.circumcenter) - w := by simp [w]
  have key2 : b -ᵥ c = (b -ᵥ s.circumcenter) - w := by simp [w]
  have key3 : d -ᵥ c = (d -ᵥ s.circumcenter) - w := by simp [w]
  rw [key1, norm_sub_sq_real] at ea
  rw [key2, norm_sub_sq_real] at eb
  rw [key3, norm_sub_sq_real] at ed
  have hRab : ‖a -ᵥ s.circumcenter‖ ^ 2 = ‖b -ᵥ s.circumcenter‖ ^ 2 := by rw [e0, e1]
  have hab0 : ⟪a -ᵥ b, w⟫_ℝ = 0 := by
    have hsub : (a -ᵥ s.circumcenter) - (b -ᵥ s.circumcenter) = a -ᵥ b := by simp
    have h1 : ⟪a -ᵥ b, w⟫_ℝ = ⟪a -ᵥ s.circumcenter, w⟫_ℝ - ⟪b -ᵥ s.circumcenter, w⟫_ℝ := by
      rw [← hsub, inner_sub_left]
    linarith
  have had0 : ⟪a -ᵥ d, w⟫_ℝ = 0 := by
    have hsub : (a -ᵥ s.circumcenter) - (d -ᵥ s.circumcenter) = a -ᵥ d := by simp
    have h1 : ⟪a -ᵥ d, w⟫_ℝ = ⟪a -ᵥ s.circumcenter, w⟫_ℝ - ⟪d -ᵥ s.circumcenter, w⟫_ℝ := by
      rw [← hsub, inner_sub_left]
    linarith
  -- w is orthogonal to the whole vector span
  have hwperp : w ∈ (vectorSpan ℝ ({a, b, d} : Set Plane))ᗮ := by
    rw [vectorSpan_eq_span_vsub_set_left ℝ (p := a)
      (show (a : Plane) ∈ ({a, b, d} : Set Plane) by simp), Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun x _ => ⟪x, w⟫_ℝ = 0) ?_ ?_ ?_ ?_ hu
    · rintro x ⟨y, hy, rfl⟩
      simp at hy
      rcases hy with rfl | rfl | rfl
      · simp
      · exact hab0
      · exact had0
    · simp
    · rintro x y _ _ hx hy
      simp [inner_add_left, hx, hy]
    · rintro t x _ hx
      simp [inner_smul_left, hx]
  -- the vector span of a non-collinear triple is everything (dim 2 ESSENTIAL)
  have hrng : Set.range (![a, b, d] : Fin 3 → Plane) = ({a, b, d} : Set Plane) := by
    ext x
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · simp at hi; subst hi; simp
      · simp at hi; subst hi; simp
      · simp at hi; subst hi; simp
    · intro hx
      simp at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨2, by simp⟩
  have htop : vectorSpan ℝ ({a, b, d} : Set Plane) = ⊤ := by
    rw [← hrng]
    exact hai.vectorSpan_eq_top_of_card_eq_finrank_add_one (by simp)
  have hw0 : w = 0 := by
    rw [htop, Submodule.mem_orthogonal] at hwperp
    have h2 : ⟪w, w⟫_ℝ = 0 := hwperp w (by simp)
    exact real_inner_self_nonpos.mp (le_of_eq h2)
  have hco : c = s.circumcenter := by
    have hw0' : c -ᵥ s.circumcenter = 0 := hw0
    have h2 := AddTorsor.vsub_vadd' c s.circumcenter
    rw [hw0'] at h2
    rw [zero_vadd] at h2
    exact h2.symm
  rw [hco]
  exact s.circumcenter_mem_affineSpan

/-- **Kit item (rad-transport):** a 3-element, non-collinear subset of the plane
has a UNIQUE circumradius: two circles through the same 3 non-collinear points
coincide. -/
theorem circumradius_unique (T : Finset Plane) (hT : T.card = 3)
    (hnc : ¬ Collinear ℝ (T : Set Plane)) {r r' : ℝ}
    (h : ∃ c, ∀ p ∈ T, dist p c = r) (h' : ∃ c', ∀ p ∈ T, dist p c' = r') :
    r = r' := by
  obtain ⟨a, b, d, _hab, _hac, _hbc, rfl⟩ := Finset.card_eq_three.mp hT
  have hncS : ¬ Collinear ℝ ({a, b, d} : Set Plane) := by simpa using hnc
  have hai : AffineIndependent ℝ (![a, b, d] : Fin 3 → Plane) :=
    affineIndependent_iff_not_collinear_set.mpr hncS
  let s : Affine.Simplex ℝ Plane 2 := ⟨![a, b, d], hai⟩
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  have hcS : ∀ i : Fin 3, dist (s.points i) c = r := by
    intro i
    have hmem : s.points i ∈ ({a, b, d} : Finset Plane) := by
      fin_cases i <;> simp [s]
    exact hc _ hmem
  have hc'S : ∀ i : Fin 3, dist (s.points i) c' = r' := by
    intro i
    have hmem : s.points i ∈ ({a, b, d} : Finset Plane) := by
      fin_cases i <;> simp [s]
    exact hc' _ hmem
  have hspan : c ∈ affineSpan ℝ (Set.range s.points) :=
    mem_affineSpan_of_forall_dist_eq hncS hc
  have hspan' : c' ∈ affineSpan ℝ (Set.range s.points) :=
    mem_affineSpan_of_forall_dist_eq hncS hc'
  have h1 := s.eq_circumradius_of_dist_eq hspan hcS
  have h2 := s.eq_circumradius_of_dist_eq hspan' hc'S
  exact h1.trans h2.symm

/-- **Existence half:** every 3-element non-collinear subset of the plane lies on
a circle (the Simplex circumsphere). -/
theorem exists_onCircleOfRadius (T : Finset Plane)
    (hT : T.card = 3) (hnc : ¬ Collinear ℝ (T : Set Plane)) :
    ∃ r c, ∀ p ∈ T, dist p c = r := by
  obtain ⟨a, b, d, _hab, _hac, _hbc, rfl⟩ := Finset.card_eq_three.mp hT
  have hncS : ¬ Collinear ℝ ({a, b, d} : Set Plane) := by simpa using hnc
  have hai : AffineIndependent ℝ (![a, b, d] : Fin 3 → Plane) :=
    affineIndependent_iff_not_collinear_set.mpr hncS
  let s : Affine.Simplex ℝ Plane 2 := ⟨![a, b, d], hai⟩
  refine ⟨s.circumradius, s.circumcenter, ?_⟩
  intro p hp
  simp at hp
  rcases hp with rfl | rfl | rfl
  · have := s.dist_circumcenter_eq_circumradius (0 : Fin 3)
    simpa [s] using this
  · have := s.dist_circumcenter_eq_circumradius (1 : Fin 3)
    simpa [s] using this
  · have := s.dist_circumcenter_eq_circumradius (2 : Fin 3)
    simpa [s] using this

/-- **The rad-transport package:** the radius of a 3-point non-collinear subset
is well-defined (exists unique r with a circle-of-radius-r witness). -/
theorem existsUnique_onCircleOfRadius (T : Finset Plane)
    (hT : T.card = 3) (hnc : ¬ Collinear ℝ (T : Set Plane)) :
    ∃! r, ∃ c, ∀ p ∈ T, dist p c = r := by
  obtain ⟨r, c, hc⟩ := exists_onCircleOfRadius T hT hnc
  refine ⟨r, ⟨c, hc⟩, ?_⟩
  intro r' hr'
  obtain ⟨c', hc'⟩ := hr'
  exact (circumradius_unique T hT hnc ⟨c, hc⟩ ⟨c', hc'⟩).symm

#print axioms circumradius_unique
#print axioms exists_onCircleOfRadius
#print axioms existsUnique_onCircleOfRadius


-- ============================================================================
-- t356 (2026-12-18): rad-transport bad_witness - the well-defined circumradius
-- map (t355 kit queue item (1)). `circumradiusOf` := Classical.choose on
-- `exists_onCircleOfRadius`; the bridge `onCircleOfRadius_iff_eq_circumradiusOf`
-- (via the kit's circumradius_unique) makes the circumradius a genuine function
-- of the triple, and the (C) skeleton's bad_witness upgrades to radius-transport
-- form:
--   bad_witness_rad       : ¬HasDistinctCircumradii => two distinct triples
--                           with EQUAL canonical circumradius;
--   bad_witness_rad_of_eq : the converse (equal canonical radii => NOT distinct);
--   hasDistinctCircumradii_iff_radiusInj : the full iff - HasDistinctCircumradii
--     is exactly injectivity of circumradiusOf on 3-subsets.
-- In this probe the two defs below are local verbatim copies (827.lean:41-48);
-- in the LEAF splice they are dropped and the bare names resolve to the pinned
-- Erdos827 defs (the leaf opens Erdos827 globally).
-- ============================================================================

/-- **The canonical circumradius** of a 3-element non-collinear planar subset -
well-defined by the t355 kit (existence + uniqueness of the circumradius). -/
noncomputable def circumradiusOf (T : Finset Plane) (hT : T.card = 3)
    (hnc : ¬ Collinear ℝ (T : Set Plane)) : ℝ :=
  Classical.choose (exists_onCircleOfRadius T hT hnc)

/-- The canonical radius really is a circumradius (Classical.choose_spec). -/
theorem circumradiusOf_spec (T : Finset Plane) (hT : T.card = 3)
    (hnc : ¬ Collinear ℝ (T : Set Plane)) :
    ∃ c, ∀ p ∈ T, dist p c = circumradiusOf T hT hnc :=
  Classical.choose_spec (exists_onCircleOfRadius T hT hnc)

/-- **The rad-transport bridge:** a 3-element non-collinear planar subset lies
on a circle of radius r iff r IS its canonical circumradius. -/
theorem onCircleOfRadius_iff_eq_circumradiusOf (T : Finset Plane) (hT : T.card = 3)
    (hnc : ¬ Collinear ℝ (T : Set Plane)) {r : ℝ} :
    OnCircleOfRadius T r ↔ r = circumradiusOf T hT hnc := by
  constructor
  · intro hr
    exact (circumradius_unique T hT hnc (circumradiusOf_spec T hT hnc) hr).symm
  · intro h
    rw [h]
    exact circumradiusOf_spec T hT hnc

/-- BAD witness extraction (GP-free geometric form; t352 skeleton verbatim). -/
theorem bad_witness {X : Finset Plane}
    (hbad : ¬ HasDistinctCircumradii X) :
    ∃ T U, T ⊆ X ∧ U ⊆ X ∧ T.card = 3 ∧ U.card = 3 ∧ T ≠ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r := by
  by_contra hnone
  apply hbad
  intro T hT U hU hT3 hU3 hne r hrT hrU
  exact hnone ⟨T, U, hT, hU, hT3, hU3, hne, r, hrT, hrU⟩

/-- **RAD-TRANSPORT bad_witness (the t355 queue item):** if a planar set fails
HasDistinctCircumradii and all its triples are non-collinear (so canonical
radii exist), two distinct triples carry EQUAL canonical circumradius. -/
theorem bad_witness_rad {X : Finset Plane}
    (hnc : ∀ T ⊆ X, T.card = 3 → ¬ Collinear ℝ (T : Set Plane))
    (hbad : ¬ HasDistinctCircumradii X) :
    ∃ (T U : Finset Plane) (hTX : T ⊆ X) (hUX : U ⊆ X) (hT : T.card = 3) (hU : U.card = 3),
      T ≠ U ∧ circumradiusOf T hT (hnc T hTX hT) = circumradiusOf U hU (hnc U hUX hU) := by
  obtain ⟨T, U, hTX, hUX, hT, hU, hne, r, hrT, hrU⟩ := bad_witness hbad
  refine ⟨T, U, hTX, hUX, hT, hU, hne, ?_⟩
  have e1 := (onCircleOfRadius_iff_eq_circumradiusOf T hT (hnc T hTX hT)).mp hrT
  have e2 := (onCircleOfRadius_iff_eq_circumradiusOf U hU (hnc U hUX hU)).mp hrU
  exact e1.symm.trans e2

/-- The converse transport: equal canonical circumradii => NOT HasDistinctCircumradii. -/
theorem bad_witness_rad_of_eq {X : Finset Plane}
    (hnc : ∀ T ⊆ X, T.card = 3 → ¬ Collinear ℝ (T : Set Plane))
    {T U : Finset Plane} (hTX : T ⊆ X) (hUX : U ⊆ X) (hT : T.card = 3) (hU : U.card = 3)
    (hne : T ≠ U)
    (heq : circumradiusOf T hT (hnc T hTX hT) = circumradiusOf U hU (hnc U hUX hU)) :
    ¬ HasDistinctCircumradii X := by
  intro hdisj
  have h1 := circumradiusOf_spec T hT (hnc T hTX hT)
  have h2 := circumradiusOf_spec U hU (hnc U hUX hU)
  rw [← heq] at h2
  exact hdisj T hTX U hUX hT hU hne _ h1 h2

/-- **The full package:** under triple non-collinearity, HasDistinctCircumradii
is EXACTLY injectivity of the canonical circumradius map on 3-subsets. -/
theorem hasDistinctCircumradii_iff_radiusInj {X : Finset Plane}
    (hnc : ∀ T ⊆ X, T.card = 3 → ¬ Collinear ℝ (T : Set Plane)) :
    HasDistinctCircumradii X ↔
    ∀ (T : Finset Plane) (hT : T ∈ X.powersetCard 3) (U : Finset Plane) (hU : U ∈ X.powersetCard 3),
      T ≠ U →
      circumradiusOf T (mem_powersetCard.mp hT).2
        (hnc T (mem_powersetCard.mp hT).1 (mem_powersetCard.mp hT).2) ≠
      circumradiusOf U (mem_powersetCard.mp hU).2
        (hnc U (mem_powersetCard.mp hU).1 (mem_powersetCard.mp hU).2) := by
  constructor
  · intro hdisj T hT U hU hne heq
    have hTx : T ⊆ X := (mem_powersetCard.mp hT).1
    have hUx : U ⊆ X := (mem_powersetCard.mp hU).1
    have hT3 : T.card = 3 := (mem_powersetCard.mp hT).2
    have hU3 : U.card = 3 := (mem_powersetCard.mp hU).2
    exact bad_witness_rad_of_eq hnc hTx hUx hT3 hU3 hne heq hdisj
  · intro hinj
    by_contra hbad
    obtain ⟨T, U, hTX, hUX, hT, hU, hne, heq⟩ := bad_witness_rad hnc hbad
    exact hinj T (mem_powersetCard.mpr ⟨hTX, hT⟩) U (mem_powersetCard.mpr ⟨hUX, hU⟩) hne heq


/-- Every 3-subset of a general-position finset is non-collinear (the pinned
InGeneralPosition = NonTrilinear ∧ NoFourConcyclic, Triplewise form). -/
theorem triple_noncollinear_of_gp {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {T : Finset ℝ²} (hTX : T ⊆ X) (hT : T.card = 3) :
    ¬ Collinear ℝ (T : Set ℝ²) := by
  obtain ⟨a, b, d, hab, had, hbd, hTeq⟩ := Finset.card_eq_three.mp hT
  subst hTeq
  have ha : a ∈ (X : Set ℝ²) := Finset.mem_coe.mpr (hTX (by simp))
  have hb : b ∈ (X : Set ℝ²) := Finset.mem_coe.mpr (hTX (by simp))
  have hd : d ∈ (X : Set ℝ²) := Finset.mem_coe.mpr (hTX (by simp))
  have h := gp.1 ha hb hd hab hbd had
  simpa using h

/-- **Leaf-facing rad-transport bad_witness:** a 5-point general-position set
that fails HasDistinctCircumradii has two distinct triples with equal canonical
circumradius (InGeneralPosition supplies the triple non-collinearity). -/
theorem bad_witness_rad_gp {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (hbad : ¬ Erdos827.HasDistinctCircumradii X) :
    ∃ (T U : Finset ℝ²) (hTX : T ⊆ X) (hUX : U ⊆ X) (hT : T.card = 3) (hU : U.card = 3),
      T ≠ U ∧
      circumradiusOf T hT (triple_noncollinear_of_gp gp hTX hT) =
      circumradiusOf U hU (triple_noncollinear_of_gp gp hUX hU) :=
  bad_witness_rad (fun _T hTX hT => triple_noncollinear_of_gp gp hTX hT) hbad

#print axioms triple_noncollinear_of_gp
#print axioms bad_witness_rad_gp

end OMA.RadTransport827
