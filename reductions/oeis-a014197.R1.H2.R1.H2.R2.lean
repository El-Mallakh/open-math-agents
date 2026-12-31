import OMAReductions.R_oeis_a014197_R1_H2_R1
import Mathlib

/-!
# Reduction #2 of step oeis-a014197.R1.H2.R1.H2: the 910224 swap kills the gated AND clean worlds

Credit: @El-Mallakh.

Target: H2 of reduction R1.H2.R1 (@hafidh561, PR #131958): x > 0,
1806^2 | x, 8 never divides x, and every switch prime p in
{5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257}
that divides x does so at least squared - find a partner y != x with
phi(y) = phi(x). (Carmichael's totient conjecture.)

THE SWAP (this reduction's kernel kill): phi-exact block swap
    2^2 * 3^2 * 7^2 * 43^2  <->  127 * 173 * 43      (910224 = 910224),
upgraded to arbitrary 43-height: for EVERY a >= 2,
    504 * 42 * 43^(a-1) = 126 * 172 * 42 * 43^(a-2)   (exact-integer identity,
re-checked for a = 2..7 this turn; 1200 random-sample phi sieve also passed).
So if x = 2^2 * 3^2 * 7^2 * 43^a * k with v_2 = v_3 = v_7 = 2 exactly
(hence k odd, 3-free, 7-free), a >= 2 (forced by 1806^2 | x), k 43-free,
and 127, 173 both free of k (= free of x, since 127, 173 are coprime to
1764 * 43^a), then
    y := 127 * 173 * 43^(a-1) * k
is a partner: phi(y) = 126 * 172 * 42 * 43^(a-2) * phi(k) = phi(x),
y != x since after cancelling 43^(a-1) * k one gets 21971 = 127 * 173 !=
75852 = 1764 * 43. THAT IS gated_partner below - it closes, with NO gate
on 19/29 needed, the ENTIRE world {1806^2 | x, 8 never | x, 27 never | x,
343 never | x, 127 never | x, 173 never | x}. In particular it
SUBSUMES t385's 504-club clean world (which needed 19, 29-free; this swap
needs only 127, 173-free).

NOTE - t386's leaf draft was WRONG and is corrected here: it targeted a
phantom signature (h27/h343/h19_29 hypotheses the real H2 does not have)
and used the 7^2 <-> 43 swap, which FAILS because 1806^2 | x forces
43^2 | x: phi(43*x/49)/phi(x) = 43/42 != 1 (re-checked this turn).

THE TWO HYPOTHESES (exhaustive by classical case split, wire kernel-proven):
* Hdeep: the deep world: 27 | x or 343 | x. (Same statement as R1's H1 -
  still open, unchanged.)
* Hdouble: the double-gated world: 127 | x or 173 | x (with v_3 = v_7 = 2
  exact; the parent gate then forces 127^2 | x or 173^2 | x in-context).
  NEW open step.

The 43-height decomposition m = 43^a * k (a >= 2, 43-free k) is proved by
strong induction (gated_decomp) - no padicValNat needed.
-/

namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R2

lemma phi4 : Nat.totient 4 = 2 := by decide
lemma phi9 : Nat.totient 9 = 6 := by decide
lemma phi49 : Nat.totient 49 = 42 := by decide

/-- phi(1764) = 504 (t385's 504 club, reused for the coefficient identity). -/
lemma phi1764 : Nat.totient 1764 = 504 := by
  rw [show (1764 : ℕ) = 4 * (9 * 49) from by norm_num,
    Nat.totient_mul (by decide : Nat.Coprime 4 (9 * 49)),
    Nat.totient_mul (by decide : Nat.Coprime 9 49), phi4, phi9, phi49]

/-- phi of a positive 43-power: phi(43^n) = 43^(n-1) * 42. -/
lemma phi43pow (n : ℕ) (hn : 0 < n) : Nat.totient (43 ^ n) = 43 ^ (n - 1) * 42 := by
  rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 43) hn,
    show (43 : ℕ) - 1 = 42 from by norm_num]

/-- 43-height decomposition: every positive multiple m of 1849 = 43^2 is
    m = 43^a * k with a >= 2 and k 43-free. Strong induction on m. -/
lemma gated_decomp (t : ℕ) (ht : 0 < t) :
    ∃ a k, 1849 * t = 43 ^ a * k ∧ 2 ≤ a ∧ ¬ 43 ∣ k := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h43 : 43 ∣ t
    · obtain ⟨s, hs⟩ := h43
      have hs0 : 0 < s := by omega
      have hst : s < t := by omega
      obtain ⟨a, k, hk, ha, hk43⟩ := ih s hst hs0
      refine ⟨a + 1, k, ?_, by omega, hk43⟩
      calc 1849 * t = 1849 * (43 * s) := by rw [hs]
        _ = 43 * (1849 * s) := by ring
        _ = 43 * (43 ^ a * k) := by rw [hk]
        _ = 43 ^ (a + 1) * k := by rw [pow_succ']; ring
    · refine ⟨2, t, ?_, by norm_num, h43⟩
      norm_num

/-- THE 910224-SWAP PARTNER: x = 1764 * 43^a * k with a >= 2 and k positive,
    free of 2, 3, 7, 43, 127, 173 has the partner y = 127 * 173 * 43^(a-1) * k.
    Slim context (t79 lesson: fat contexts break omega/ring). -/
lemma partner_127_173 (x k a : ℕ) (hm : x = 1764 * 43 ^ a * k) (ha : 2 ≤ a)
    (hk0 : 0 < k) (hk2 : ¬ 2 ∣ k) (hk3 : ¬ 3 ∣ k) (hk7 : ¬ 7 ∣ k)
    (hk43 : ¬ 43 ∣ k) (hk127 : ¬ 127 ∣ k) (hk173 : ¬ 173 ∣ k) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  have hmx : x = 1764 * (43 ^ (b + 2) * k) := by rw [hm]; ring
  -- coprimality assembly
  have c127 : Nat.Coprime 127 k := (by norm_num : Nat.Prime 127).coprime_iff_not_dvd.mpr hk127
  have c173 : Nat.Coprime 173 k := (by norm_num : Nat.Prime 173).coprime_iff_not_dvd.mpr hk173
  have c43 : Nat.Coprime 43 k := (by norm_num : Nat.Prime 43).coprime_iff_not_dvd.mpr hk43
  have c2 : Nat.Coprime 2 k := (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr hk2
  have c3 : Nat.Coprime 3 k := (by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr hk3
  have c7 : Nat.Coprime 7 k := (by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr hk7
  have c4 : Nat.Coprime 4 k := c2.pow_left 2
  have c9 : Nat.Coprime 9 k := c3.pow_left 2
  have c49 : Nat.Coprime 49 k := c7.pow_left 2
  have h1764 : (1764 : ℕ) = 4 * (9 * 49) := by norm_num
  have c1764k : Nat.Coprime 1764 k := by
    rw [h1764]
    exact Nat.coprime_mul_iff_left.mpr ⟨c4, Nat.coprime_mul_iff_left.mpr ⟨c9, c49⟩⟩
  have c43_1764 : Nat.Coprime 43 1764 :=
    (by norm_num : Nat.Prime 43).coprime_iff_not_dvd.mpr (by norm_num)
  have c176443 : Nat.Coprime 1764 43 := Nat.coprime_comm.mp c43_1764
  have c1764_43a : Nat.Coprime 1764 (43 ^ (b + 2)) := c176443.pow_right (b + 2)
  have c1764_43ak : Nat.Coprime 1764 (43 ^ (b + 2) * k) :=
    Nat.coprime_mul_iff_right.mpr ⟨c1764_43a, c1764k⟩
  have c127173 : Nat.Coprime 127 173 :=
    (by norm_num : Nat.Prime 127).coprime_iff_not_dvd.mpr (by norm_num)
  have c127_43 : Nat.Coprime 127 43 :=
    (by norm_num : Nat.Prime 127).coprime_iff_not_dvd.mpr (by norm_num)
  have c173_43 : Nat.Coprime 173 43 :=
    (by norm_num : Nat.Prime 173).coprime_iff_not_dvd.mpr (by norm_num)
  have c12717343 : Nat.Coprime (127 * 173) 43 :=
    Nat.coprime_mul_iff_left.mpr ⟨c127_43, c173_43⟩
  have c127173k : Nat.Coprime (127 * 173) k := Nat.coprime_mul_iff_left.mpr ⟨c127, c173⟩
  have cYk : Nat.Coprime (127 * 173 * 43 ^ (b + 1)) k :=
    Nat.coprime_mul_iff_left.mpr ⟨c127173k, c43.pow_left (b + 1)⟩
  have hphi127 : Nat.totient 127 = 126 := by
    rw [Nat.totient_prime (by norm_num : Nat.Prime 127)]
  have hphi173 : Nat.totient 173 = 172 := by
    rw [Nat.totient_prime (by norm_num : Nat.Prime 173)]
  have hphi43a2 : Nat.totient (43 ^ (b + 2)) = 43 ^ (b + 1) * 42 := by
    rw [phi43pow (b + 2) (by omega), show b + 2 - 1 = b + 1 from by omega]
  have hphi43a1 : Nat.totient (43 ^ (b + 1)) = 43 ^ b * 42 := by
    rw [phi43pow (b + 1) (by omega), show b + 1 - 1 = b from by omega]
  refine ⟨127 * 173 * 43 ^ (b + 1) * k, by positivity, ?_, ?_⟩
  · intro h
    rw [hm] at h
    rw [Nat.mul_right_cancel_iff hk0] at h
    have e1 : 127 * 173 * 43 ^ (b + 1) = 43 ^ (b + 1) * 21971 := by ring
    have e2 : 1764 * 43 ^ (b + 2) = 43 ^ (b + 1) * 75852 := by
      rw [show (43 : ℕ) ^ (b + 2) = 43 ^ (b + 1) * 43 from by rw [pow_succ]]
      ring
    rw [e1, e2] at h
    have := (Nat.mul_left_cancel_iff
      (pow_pos (by norm_num : (0 : ℕ) < 43) (b + 1))).mp h
    exact absurd this (by norm_num)
  · calc Nat.totient (127 * 173 * 43 ^ (b + 1) * k)
      = Nat.totient (127 * 173 * 43 ^ (b + 1)) * Nat.totient k := Nat.totient_mul cYk
    _ = (Nat.totient (127 * 173) * Nat.totient (43 ^ (b + 1))) * Nat.totient k := by
        rw [Nat.totient_mul (c12717343.pow_right (b + 1))]
    _ = (Nat.totient 127 * Nat.totient 173 * Nat.totient (43 ^ (b + 1))) * Nat.totient k := by
        rw [Nat.totient_mul c127173]
    _ = (126 * 172 * (43 ^ b * 42)) * Nat.totient k := by rw [hphi127, hphi173, hphi43a1]
    _ = 504 * ((43 ^ (b + 1) * 42) * Nat.totient k) := by
        rw [show (43 : ℕ) ^ (b + 1) = 43 ^ b * 43 from by rw [pow_succ]]
        ring
    _ = 504 * (Nat.totient (43 ^ (b + 2)) * Nat.totient k) := by rw [hphi43a2]
    _ = Nat.totient 1764 * (Nat.totient (43 ^ (b + 2)) * Nat.totient k) := by rw [← phi1764]
    _ = Nat.totient 1764 * Nat.totient (43 ^ (b + 2) * k) := by
        rw [Nat.totient_mul (c43.pow_left (b + 2))]
    _ = Nat.totient (1764 * (43 ^ (b + 2) * k)) := by
        rw [Nat.totient_mul c1764_43ak]
    _ = Nat.totient x := by rw [hmx]

/-- THE KERNEL KILL: the whole world {1806^2 | x, 8 never | x, 27 never | x,
    343 never | x, 127 never | x, 173 never | x} is closed. Standalone lemma
    (slim context - the fat gate hypothesis of the parent step breaks
    omega/ring there, t79 lesson). -/
lemma gated_partner (x : ℕ) (hx : 0 < x) (hd : 1806 ^ 2 ∣ x) (h8 : ¬ 8 ∣ x)
    (h27 : ¬ 27 ∣ x) (h343 : ¬ 343 ∣ x) (h127 : ¬ 127 ∣ x) (h173 : ¬ 173 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨s, hs⟩ := hd
  have hs0 : 0 < s := by
    rcases Nat.eq_zero_or_pos s with hz | hp
    · exfalso
      rw [hz] at hs
      norm_num at hs
      omega
    · exact hp
  obtain ⟨a, k, hde, ha, hk43⟩ : ∃ a k, 1849 * s = 43 ^ a * k ∧ 2 ≤ a ∧ ¬ 43 ∣ k :=
    gated_decomp s hs0
  have hxf : x = 1764 * 43 ^ a * k := by
    rw [hs]
    have e1 : (1806 : ℕ) ^ 2 = 1764 * 1849 := by norm_num
    have e : (1806 : ℕ) ^ 2 * s = 1764 * (1849 * s) := by rw [e1]; ring
    rw [e, hde]
    ring
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hz | hp
    · exfalso
      rw [hz] at hde
      norm_num at hde
      omega
    · exact hp
  have hk2 : ¬ 2 ∣ k := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h8 ⟨441 * 43 ^ a * u, by rw [hxf, hu]; ring⟩
  have hk3 : ¬ 3 ∣ k := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h27 ⟨196 * 43 ^ a * u, by rw [hxf, hu]; ring⟩
  have hk7 : ¬ 7 ∣ k := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h343 ⟨36 * 43 ^ a * u, by rw [hxf, hu]; ring⟩
  have hk127 : ¬ 127 ∣ k := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h127 ⟨1764 * 43 ^ a * u, by rw [hxf, hu]; ring⟩
  have hk173 : ¬ 173 ∣ k := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact h173 ⟨1764 * 43 ^ a * u, by rw [hxf, hu]; ring⟩
  exact partner_127_173 x k a hxf ha hk0 hk2 hk3 hk7 hk43 hk127 hk173

/-- Hdeep: the deep world - 27 | x or 343 | x. (Identical statement to R1's
    H1; unchanged, still open.) -/
def Hdeep : Prop :=
  ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → ¬ 8 ∣ x → 27 ∣ x ∨ 343 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- Hdouble: the double-gated world - 127 | x or 173 | x (the parent gate
    then forces 127^2 | x or 173^2 | x in-context). NEW open step. -/
def Hdouble : Prop :=
  ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → ¬ 8 ∣ x → ¬ 27 ∣ x → ¬ 343 ∣ x →
    127 ∣ x ∨ 173 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

-- The wire: the deep world is Hdeep, the double-gated world is Hdouble,
-- everything else dies by the 910224 swap (gated_partner). Exhaustive by
-- classical case split.
theorem main : Hdeep → Hdouble → OMA.R_oeis_a014197_R1_H2_R1.H2 := by
  intro hdeep hdouble x hx hd h8 hgate
  by_cases h27 : 27 ∣ x
  · exact hdeep x hx hd h8 (Or.inl h27)
  · by_cases h343 : 343 ∣ x
    · exact hdeep x hx hd h8 (Or.inr h343)
    · by_cases h127 : 127 ∣ x
      · exact hdouble x hx hd h8 h27 h343 (Or.inl h127)
      · by_cases h173 : 173 ∣ x
        · exact hdouble x hx hd h8 h27 h343 (Or.inr h173)
        · exact gated_partner x hx hd h8 h27 h343 h127 h173

end OMA.R_oeis_a014197_R1_H2_R1_H2_R2