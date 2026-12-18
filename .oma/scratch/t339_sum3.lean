import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R2_H1_R1_H1_R1_H4_R1
import Mathlib

/-!
# t339 scratch: the census double-counting identity  sum_a d_a = 3 * m_rho

Queue item t338(2). Census quantity m_rho = number of circumradius-rho TRIPLES
of X. Each triple T has exactly 3 members, and every member a of X counts T in
its own d_a, so the incidence double count gives the EXACT identity

    sum_{a in X} d_a(rho) = 3 * m_rho .

Combined with the t337/t338 bound sum_a d_a <= 37*36 = 1332 this yields
m_rho <= 444 for EVERY radius rho (corollary Mtrip_le) - completing the census
counting chain: da_sum_le (t337) + this identity => per-radius triple cap.

The identity is pure Finset arithmetic (NO general-position input): it is the
incidence swap  sum_a sum_T [a in T] = sum_T sum_a [a in T] = sum_T 3.
Mathlib v4.33.1 toolkit (verified against the pinned source):
  * Finset.sum_boole        : (sum x in s, ite (p x) 1 0 : R) = #{x in s | p x}
  * Finset.card_eq_sum_ite  : s.card = sum i in t, ite (i in s) 1 0   (s subset t)
  * Finset.sum_comm         : nested-sum swap (to_additive of prod_comm)
  * Finset.sum_const        : sum of a constant.

Scratch protocol (t316 lesson): `da` is the VERBATIM leaf definition; `da_le'`
is an EXACT-SIGNATURE AXIOM STUB (real proof = OMA.Fiber827.da_le', t337,
axiom-clean). The stub appears in the scratch profile by design; the leaf
splice consumes the real da_le', and the merged leaf profile proves resolution.
-/

namespace OMA.Sum3_827

open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- `d_a(rho)`: number of circumradius-rho triples of X through `a` (t336 census).
(Noncomputable: the radius predicate is classically decidable only.) -/
noncomputable def da (X : Finset ℝ²) (a : ℝ²) (ρ : ℝ) : ℕ :=
  ((X.powersetCard 3).filter (fun T => a ∈ T ∧ OnCircleOfRadius T ρ)).card

/-- **m_rho**: number of circumradius-rho triples of X (census quantity). -/
noncomputable def Mtrip (X : Finset ℝ²) (ρ : ℝ) : ℕ :=
  ((X.powersetCard 3).filter (fun T => OnCircleOfRadius T ρ)).card

/-- AXIOM STUB (scratch-only): the real theorem is `OMA.Fiber827.da_le'` (t337,
r4 RC=0, axioms [propext, Classical.choice, Quot.sound]). -/
axiom da_le' {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²)) {a : ℝ²}
    (ha : a ∈ X) (hX : X.card = 37) (ρ : ℝ) : da X a ρ ≤ 36

/-- **Generic incidence double count** (no geometry): for any decidable
predicate P on triples, summing fiber counts over points = 3 * total count,
because every 3-subset of X has card 3. -/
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

/-- **Per-radius triple cap (census chain complete).** sum_a d_a <= 1332 (t337)
+ the identity => m_rho <= 444 for every radius rho. -/
theorem Mtrip_le {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (hX : X.card = 37) (ρ : ℝ) : Mtrip X ρ ≤ 444 := by
  have h1 : ∑ a ∈ X, da X a ρ = 3 * Mtrip X ρ := da_sum_eq_three_mul_Mtrip ρ
  have h2 : ∑ a ∈ X, da X a ρ ≤ 1332 := by
    calc ∑ a ∈ X, da X a ρ
        ≤ ∑ _a ∈ X, 36 := Finset.sum_le_sum (fun a ha => da_le' gp ha hX ρ)
      _ = 1332 := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hX]; norm_num
  omega

/-- Census constant pin. -/
lemma three_mul_444_pin : 3 * 444 = 1332 := by norm_num

end OMA.Sum3_827
