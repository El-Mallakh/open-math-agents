import Mathlib

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

-- t287 probe: the PminU(844) SWAP LEMMA logic (abstract form - fast iteration).
-- Mirror of the merged min_at_96_smallest (proof_omega97.lean line ~195) with the
-- mapping 541->7459, 7->547, 96->844, Bset->B (abstract Finset), card96->hBcard,
-- bounds96->hBbounds, covers96->hcov. The concrete instantiation binds B := B844fin
-- with the t287 sieve file's covers844 + card + bounds, and the P844 product cert (t285).
-- All template tactic names are merge-proven (mem_sdiff, card_sdiff_add_card_inter,
-- inv_le_one_of_one_le_0, inv_anti_0, pow_le_pow_of_le_one, prod_inter_mul_prod_sdiff).

lemma min_at_844_smallest (B : Finset ℕ)
    (hBbounds : ∀ q ∈ B, 547 ≤ q ∧ q ≤ 7457)
    (hBcard : B.card = 844)
    (hcov : ∀ q < 7459, 547 ≤ q → q ∉ B → ¬ q.Prime)
    (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ 547 ≤ q) (hc : T.card ≤ 844) :
    ∏ q ∈ B, (1 - (q : ℚ)⁻¹) ≤ ∏ q ∈ T, (1 - (q : ℚ)⁻¹) := by
  have g0 : ∀ q : ℕ, 547 ≤ q → (0 : ℚ) ≤ 1 - (q : ℚ)⁻¹ := fun q hq => by
    have : (q : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q))
    linarith
  have hB : ∏ q ∈ B \ T, (1 - (q : ℚ)⁻¹) ≤ (1 - (7459 : ℚ)⁻¹) ^ (B \ T).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun q hq => g0 q ((hBbounds q ((Finset.mem_sdiff.mp hq)).1)).1) fun q hq => ?_
    have h := hBbounds q ((Finset.mem_sdiff.mp hq).1)
    have : (7459 : ℚ)⁻¹ ≤ (q : ℚ)⁻¹ :=
      inv_anti₀ (by exact_mod_cast (by omega : 0 < q)) (by exact_mod_cast (by omega : q ≤ 7459))
    linarith
  have hTB : (1 - (7459 : ℚ)⁻¹) ^ (T \ B).card ≤ ∏ q ∈ T \ B, (1 - (q : ℚ)⁻¹) := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) fun q hq => ?_
    obtain ⟨hqT, hqB⟩ := Finset.mem_sdiff.mp hq
    have h7459 : 7459 ≤ q := by
      by_contra hlt
      exact hcov q (by omega) (hT q hqT).2 hqB (hT q hqT).1
    have : (q : ℚ)⁻¹ ≤ (7459 : ℚ)⁻¹ :=
      inv_anti₀ (by norm_num) (by exact_mod_cast h7459)
    linarith
  have hcard : (T \ B).card ≤ (B \ T).card := by
    have h1 := Finset.card_sdiff_add_card_inter T B
    have h2 := Finset.card_sdiff_add_card_inter B T
    rw [Finset.inter_comm] at h2
    rw [hBcard] at h2
    omega
  have hpow : (1 - (7459 : ℚ)⁻¹) ^ (B \ T).card ≤ (1 - (7459 : ℚ)⁻¹) ^ (T \ B).card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
  have hI : (0 : ℚ) ≤ ∏ q ∈ B ∩ T, (1 - (q : ℚ)⁻¹) :=
    Finset.prod_nonneg fun q hq => g0 q ((hBbounds q ((Finset.mem_inter.mp hq)).1)).1
  rw [← Finset.prod_inter_mul_prod_sdiff B T, ← Finset.prod_inter_mul_prod_sdiff T B,
    Finset.inter_comm T B]
  exact mul_le_mul_of_nonneg_left (hB.trans (hpow.trans hTB)) hI

-- the per-element bridge: (1 - q^-1) = (q-1)/q  (for q >= 2)
lemma one_sub_inv_eq_pred_div (q : ℕ) (hq : 2 ≤ q) :
    (1 : ℚ) - (q : ℚ)⁻¹ = ((q - 1 : ℕ) : ℚ) / q := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  field_simp
  rw [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]

-- product-form bridge
lemma prod_inv_form_eq_pred_div (T : Finset ℕ) (hT : ∀ q ∈ T, 2 ≤ q) :
    ∏ q ∈ T, (1 - (q : ℚ)⁻¹) = ∏ q ∈ T, ((q - 1 : ℕ) : ℚ) / q := by
  apply Finset.prod_congr rfl
  intro q hq
  exact one_sub_inv_eq_pred_div q (hT q hq)
