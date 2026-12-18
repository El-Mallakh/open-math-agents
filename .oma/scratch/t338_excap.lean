import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1
import Mathlib

/-!
# t338 scratch: per-radius EX cap 31968 + the ">= 16 near-extremal radii" consequence

Kernelization of t336-budget-census item [4] (queue item t337(1)). Census
quantity (EXACT INTEGERS, .oma/scratch/t338_excap_check.py pre-checked):

  per radius rho, the budget contribution is  EX_rho = sum_a d_a(rho)*(d_a(rho)-12)
  (integer-valued, can be negative for d_a < 12). In Nat we use the pointwise
  DOMINATING quantity  EXRad = sum_a d_a*(d_a-12)^+  (truncated subtraction),
  so EX_rho <= EXRad, and:

  * dmul12_le   : d <= 36 => d*(d-12) <= 864          (interval_cases + norm_num)
  * EXRad_le    : EXRad X rho <= 37*864 = 31968       (sum_le_sum + sum_const)
  * da_sum_le   : sum_a d_a <= 37*36 = 1332           (same shape; census m_rho <= 444)
  * radii_ge_16 : sum over a Finset S of radii of EXRad >= 497390
                  => 16 <= S.card                     (contradiction at 15: 479520 < thr)

Constants pinned (norm_num): 37*36*24 = 31968 ; 43252 + 19*23902 = 497390 ;
15*31968 = 479520 < 497390 <= 16*31968 = 511488.

DEAD END logged (check [4]): the pair-slot SYMMETRY refinement sum_a d_a <=
2*C(37,2) is VACUOUS (2*666 = 1332 = the trivial bound). The 1260 conjecture
was a C(37,2) arithmetic slip; no tightening over m_rho <= 444 exists this way.

Scratch protocol (t316 lesson): `da` is the VERBATIM leaf definition; `da_le'`
is an EXACT-SIGNATURE AXIOM STUB (real proof = OMA.Fiber827.da_le', t337,
axiom-clean). The stub appears in the scratch profile by design; the leaf
splice consumes the real da_le', and the merged leaf profile proves resolution.
-/

namespace OMA.Excap827

open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- `d_a(rho)`: number of circumradius-rho triples of X through `a` (t336 census).
(Noncomputable: the radius predicate is classically decidable only.) -/
noncomputable def da (X : Finset ℝ²) (a : ℝ²) (ρ : ℝ) : ℕ :=
  ((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ)).card

/-- AXIOM STUB (scratch-only): the real theorem is `OMA.Fiber827.da_le'` (t337,
r4 RC=0, axioms [propext, Classical.choice, Quot.sound]). -/
axiom da_le' {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {a : ℝ²}
    (ha : a ∈ X) (hX : X.card = 37) (ρ : ℝ) : da X a ρ ≤ 36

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

/-- **Per-radius EX cap (census item [4], kernel form).** Each radius contributes
at most 37*36*24 = 31968 to the excess budget. -/
theorem EXRad_le {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (hX : X.card = 37) (ρ : ℝ) : EXRad X ρ ≤ 31968 := by
  have hpt : ∀ a ∈ X, da X a ρ * (da X a ρ - 12) ≤ 864 := by
    intro a ha
    exact dmul12_le (da X a ρ) (da_le' gp ha hX ρ)
  calc EXRad X ρ = ∑ a ∈ X, da X a ρ * (da X a ρ - 12) := rfl
    _ ≤ ∑ _a ∈ X, 864 := Finset.sum_le_sum hpt
    _ = 31968 := by rw [sum_const, nsmul_eq_mul, Nat.cast_id, hX]; norm_num

/-- Census constant pins. -/
lemma cap_pin : (37 : ℕ) * 36 * 24 = 31968 := by norm_num
lemma thr_pin : (43252 : ℕ) + 19 * 23902 = 497390 := by norm_num
lemma cap_shortfall : 15 * 31968 < 497390 := by norm_num

/-- **The ">= 16 near-extremal radii" consequence (kernel form).** If a finite
set S of radii carries total per-radius contribution >= 497390 (the budget
threshold), then |S| >= 16: 15 radii cap at 15*31968 = 479520 < 497390. -/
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

end OMA.Excap827

#print axioms OMA.Excap827.dmul12_le
#print axioms OMA.Excap827.da_sum_le
#print axioms OMA.Excap827.EXRad_le
#print axioms OMA.Excap827.radii_ge_16
#print axioms OMA.Excap827.cap_pin
#print axioms OMA.Excap827.thr_pin
#print axioms OMA.Excap827.cap_shortfall
