import OMAReductions.R_oeis_a092938_R1_H1_R2

-- Step oeis-a092938.R1.H1.R2.H2: hypothesis H2 of reduction oeis-a092938.R1.H1.R2
-- Credit: @El-Mallakh
-- H2 := ∀ q : ℕ, q.Prime → 1000000 < q → q % 6 = 1 →   (∀ p : ℕ, p.Prime → p ≤ 601 → ¬(2*q-p).Prime) →   (∀ d : ℕ, 0 < d → d ≤ 601 → ¬((q-d).Prime ∧ (q+d).Prime)) →   ∃ p : ℕ, 601 < p ∧ p+601 < q ∧ p.Prime ∧ (2*q-p).Prime  private theorem affine_residue {c m u v : ℕ} (hc : c.Coprime m) (hu : u ≤ m) :     ∃ a : ℕ, c*a+u ≡ v [MOD m] := by   let b := Nat.chineseRemainder hc 0 (m+v-u)   obtain ⟨a,ha⟩ := Nat.modEq_zero_iff_dvd.mp b.property.1   have rel := b.property.2.add_right u   rw [Nat.sub_add_cancel (by omega : u ≤ m+v),ha] at rel   exact ⟨a,rel.trans (by simp)⟩

theorem OMA.solution : OMA.R_oeis_a092938_R1_H1_R2.H2 := by
  sorry

