-- R15 for oeis-a014197.R1.H2.R1.H2: the R1 CORNER CASE TREE (t410; t411
-- revision: r1_kill_k2_absorbed + residR1free k=2 branch tightened to
-- q3|x AND r3|x AND (e>=5 -> q4|x) - see the residR1free comment below).
-- KEEP: committed reduction deliverable (mirrors to
-- /c/fc/formal-conjectures/OMAReductions/R_oeis_a014197_R1_H2_R1_H2_R15.lean).
-- Merges the kernel-verified R15 staging content (t408 core + t409 assembly,
-- both RC=0 zero-sorry zero-warning) with the NEW case-tree section:
--   residR1free / resid134rest / extractR1 / r1_corner / HthirteenDeep8 / shrink15.
-- r1_corner: given 13^4|x, 4|x, 13183^2|x and NOT residR1free x, a phi-twin
-- partner exists via the four kernel-proven kills (q3=381790938283 family-A
-- j=3, q4=4963282197667 family-A j=4, r3=347556613 family-A' j=3 via kdeep).
-- HONEST RESIDUAL (residR1free): k=2: q3|x and (e=4 -> r3|x) and (e>=5 -> q4|x);
-- k>=3: (e=4 -> r3|x). The k>=3, e>=5 worlds stay residual because the A'-ladder
-- primes at j = e-1 in {8,12,17,27,40} are NOT kernel-primed (norm_num deep
-- recursion at j=8 after 13m44s, compile_t410_j8_r1.log; native_decide BANNED
-- by VERIFY.md; Pratt-certificate route deferred).
import OMAReductions.R_oeis_a014197_R1_H2_R1_H2_R14
import Mathlib

namespace OMA.R_oeis_a014197_R1_H2_R1_H2_R15


-- local helper, same as R14:282 (Mathlib v4.33.1 has no bare coprime_mul_right)
lemma coprime_mul_right {k m n : ℕ} (h1 : Nat.Coprime k m) (h2 : Nat.Coprime k n) :
    Nat.Coprime k (m * n) := Nat.Coprime.mul_right h1 h2

lemma prime2 : Nat.Prime 2 := by norm_num
lemma prime3 : Nat.Prime 3 := by norm_num
lemma prime13 : Nat.Prime 13 := by norm_num
lemma prime13183 : Nat.Prime 13183 := by norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 80000000 in
lemma primeq3 : Nat.Prime 381790938283 := by norm_num

-- (q4 = 4963282197667 prime-ness deferred to t409's bad-case lemma: its
-- norm_num proof costs ~2.5 min per compile round and the j=4 family is the
-- third fallback in the chain, not needed for the two lemmas below.)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
lemma primer3 : Nat.Prime 347556613 := by norm_num

lemma phiq3 : Nat.totient 381790938283 = 381790938282 := by
  rw [Nat.totient_prime primeq3]

lemma phiq3fact : 381790938282 = 13183 * 13182 * 13 ^ 3 := by norm_num

-- phi(13^e) = 12 * 13^(e-1) for e >= 1
lemma h13p (e : ℕ) (he : 1 ≤ e) : Nat.totient (13 ^ e) = 12 * 13 ^ (e - 1) := by
  rw [Nat.totient_prime_pow prime13 (by omega)]
  ring

-- phi(13183^2) = 13183 * 13182
lemma phi13183sq : Nat.totient (13183 ^ 2) = 13183 * 13182 := by
  rw [Nat.totient_prime_pow prime13183 (by norm_num)]
  norm_num

-- Coprime (13^m) (2^s * 3^c * C): 13-free cofactor helper
lemma coprime13pow (m s c : ℕ) (C : ℕ) (hC13 : ¬ 13 ∣ C) :
    Nat.Coprime (13 ^ m) (2 ^ s * 3 ^ c * C) := by
  have h1 : Nat.Coprime 13 (2 ^ s) :=
    (prime13.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13 : ℕ) ∣ 2)).pow_right s
  have h2 : Nat.Coprime 13 (3 ^ c) :=
    (prime13.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13 : ℕ) ∣ 3)).pow_right c
  have h3 : Nat.Coprime 13 C := prime13.coprime_iff_not_dvd.mpr hC13
  exact ((coprime_mul_right (coprime_mul_right h1 h2) h3).pow_left m)

-- Coprime (q3) (2^s * 3^c * 13^e * 13183^2 * C): the y != x engine
lemma coprimeq3x (s c e : ℕ) (C : ℕ) (hCq : ¬ 381790938283 ∣ C) :
    Nat.Coprime 381790938283
      (2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C) := by
  have h1 : Nat.Coprime 381790938283 (2 ^ s) :=
    (primeq3.coprime_iff_not_dvd.mpr (by norm_num : ¬ (381790938283 : ℕ) ∣ 2)).pow_right s
  have h2 : Nat.Coprime 381790938283 (3 ^ c) :=
    (primeq3.coprime_iff_not_dvd.mpr (by norm_num : ¬ (381790938283 : ℕ) ∣ 3)).pow_right c
  have h3 : Nat.Coprime 381790938283 (13 ^ e) :=
    (primeq3.coprime_iff_not_dvd.mpr (by norm_num : ¬ (381790938283 : ℕ) ∣ 13)).pow_right e
  have h4 : Nat.Coprime 381790938283 (13183 ^ 2) :=
    (primeq3.coprime_iff_not_dvd.mpr (by norm_num : ¬ (381790938283 : ℕ) ∣ 13183)).pow_right 2
  have h5 : Nat.Coprime 381790938283 C := primeq3.coprime_iff_not_dvd.mpr hCq
  exact coprime_mul_right (coprime_mul_right (coprime_mul_right (coprime_mul_right h1 h2) h3) h4) h5

-- CORE SWAP (family A, j=3): phi(q3 * 13^(e-3)) = phi(13^e * 13183^2), e >= 4.
-- q3 - 1 = 13183 * 13182 * 13^3 absorbs the 13183^2 core; the 13^3 cost is
-- paid by 13^e -> 13^(e-3) (phi keeps 12 * 13^(e-1) total).
lemma core_swap_r1 (e : ℕ) (he : 4 ≤ e) :
    Nat.totient (381790938283 * 13 ^ (e - 3))
      = Nat.totient (13 ^ e * 13183 ^ 2) := by
  have hc1 : Nat.Coprime 381790938283 (13 ^ (e - 3)) := by
    refine primeq3.coprime_iff_not_dvd.mpr ?_
    intro h
    have hd := Nat.Prime.dvd_of_dvd_pow primeq3 h
    rw [Nat.dvd_prime prime13] at hd
    rcases hd with h1 | h13 <;> omega
  have hc2 : Nat.Coprime (13 ^ e) (13183 ^ 2) :=
    ((prime13.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13 : ℕ) ∣ 13183)).pow_left e).pow_right 2
  rw [Nat.totient_mul hc1, phiq3, phiq3fact, h13p (e - 3) (by omega),
    Nat.totient_mul hc2, h13p e (by omega), phi13183sq]
  -- goal: 13183 * 13182 * 13^3 * (12 * 13^(e-3-1)) = 12 * 13^(e-1) * (13183 * 13182)
  have h1 : e - 3 - 1 = e - 4 := by omega
  rw [h1]
  have hp : (13 : ℕ) ^ 3 * 13 ^ (e - 4) = 13 ^ (e - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [show 13183 * 13182 * 13 ^ 3 * (12 * 13 ^ (e - 4))
      = 13183 * 13182 * 12 * (13 ^ 3 * 13 ^ (e - 4)) by ring, hp]
  ring

-- THE k=2 GOOD-CASE KILL: q3 does not divide C.
-- (stronger form: the group atom 2^s * 3^c * C is kept intact, so no s >= 2
-- and no 2/3-freeness of C are needed - only 13-, 13183-, q3-freeness)
lemma r1_kill_k2 (s c e : ℕ) (C : ℕ) (he : 4 ≤ e) (hC : 1 ≤ C)
    (hC13 : ¬ 13 ∣ C) (hC13183 : ¬ 13183 ∣ C) (hCq : ¬ 381790938283 ∣ C) :
    ∃ y : ℕ, 0 < y ∧ y ≠ 2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C ∧
      y.totient = (2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C).totient := by
  -- q3 is coprime to the whole cofactor side
  have hnc : ¬ 381790938283 ∣ 2 ^ s * 3 ^ c * C := by
    intro h
    rw [primeq3.dvd_mul] at h
    rcases h with h | h
    · rw [primeq3.dvd_mul] at h
      rcases h with h | h
      · exact absurd (Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow primeq3 h))
          (by norm_num)
      · exact absurd (Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow primeq3 h))
          (by norm_num)
    · exact hCq h
  have g1 : Nat.Coprime (2 ^ s * 3 ^ c * C) 381790938283 :=
    Nat.coprime_comm.mp (primeq3.coprime_iff_not_dvd.mpr hnc)
  have g2 : Nat.Coprime (2 ^ s * 3 ^ c * C) (13 ^ (e - 3)) :=
    Nat.coprime_comm.mp (coprime13pow (e - 3) s c C hC13)
  have g12 : Nat.Coprime (2 ^ s * 3 ^ c * C) (381790938283 * 13 ^ (e - 3)) :=
    coprime_mul_right g1 g2
  have g3 : Nat.Coprime (2 ^ s * 3 ^ c * C) (13 ^ e) :=
    Nat.coprime_comm.mp (coprime13pow e s c C hC13)
  have hnc183 : ¬ 13183 ∣ 2 ^ s * 3 ^ c * C := by
    intro h
    rw [prime13183.dvd_mul] at h
    rcases h with h | h
    · rw [prime13183.dvd_mul] at h
      rcases h with h | h
      · exact absurd (Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow prime13183 h))
          (by norm_num)
      · exact absurd (Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow prime13183 h))
          (by norm_num)
    · exact hC13183 h
  have g4' : Nat.Coprime (2 ^ s * 3 ^ c * C) (13183 ^ 2) :=
    (Nat.coprime_comm.mp (prime13183.coprime_iff_not_dvd.mpr hnc183)).pow_right 2
  have h2grp : Nat.Coprime (2 ^ s * 3 ^ c * C) (13 ^ e * 13183 ^ 2) :=
    coprime_mul_right g3 g4'
  refine ⟨2 ^ s * 3 ^ c * 381790938283 * 13 ^ (e - 3) * C, by positivity, ?_, ?_⟩
  · intro h
    have hd : 381790938283 ∣ 2 ^ s * 3 ^ c * 381790938283 * 13 ^ (e - 3) * C :=
      dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _
    rw [h] at hd
    exact (primeq3.coprime_iff_not_dvd.mp (coprimeq3x s c e C hCq)) hd
  · have hy :
        2 ^ s * 3 ^ c * 381790938283 * 13 ^ (e - 3) * C
          = (2 ^ s * 3 ^ c * C) * (381790938283 * 13 ^ (e - 3)) := by ring
    have hx :
        2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C
          = (2 ^ s * 3 ^ c * C) * (13 ^ e * 13183 ^ 2) := by ring
    rw [hy, Nat.totient_mul g12, core_swap_r1 e he, ← Nat.totient_mul h2grp, hx]

lemma h2p (m : ℕ) (hm : 1 ≤ m) : Nat.totient (2 ^ m) = 2 ^ (m - 1) := by
  rw [Nat.totient_prime_pow prime2 (by omega)]
  ring


-- r3 - 1 = 2 * 13183 * 13182 exactly (r3 = 13183*12*13^3 + 1)
lemma phi_r3 : Nat.totient 347556613 = 2 * 13183 * 13182 := by
  rw [Nat.totient_prime primer3]


-- phi(13183^k) = 13183^(k-1) * 13182 for k >= 1
lemma phi13183pow (k : ℕ) (hk : 1 ≤ k) :
    Nat.totient (13183 ^ k) = 13183 ^ (k - 1) * 13182 := by
  rw [Nat.totient_prime_pow prime13183 (by omega)]


-- 13^(e-1) >= 1 (the p1-size engine)
lemma pow13pos (e : ℕ) : 1 ≤ 13 ^ (e - 1) := Nat.one_le_pow _ _ (by norm_num)


-- THE PARAMETERIZED A'-at-j=e-1 KILL, all k >= 2.
lemma r1_kill_kdeep (s c e k : ℕ) (C : ℕ) (p1 : ℕ)
    (hp1 : Nat.Prime p1) (hph : p1 - 1 = 13183 * 12 * 13 ^ (e - 1))
    (he : 1 ≤ e) (hk : 2 ≤ k)
    (hC : 1 ≤ C) (hC13 : ¬ 13 ∣ C) (hC13183 : ¬ 13183 ∣ C) (hCp1 : ¬ p1 ∣ C) :
    ∃ y : ℕ, 0 < y ∧ y ≠ 2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ k * C ∧
      y.totient = (2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ k * C).totient := by
  -- p1 = 13183*12*13^(e-1) + 1 >= 158197 (the size bound kills p1 | 2, 3, 13)
  have p1p1 : p1 = 13183 * 12 * 13 ^ (e - 1) + 1 := by
    have := hp1.pos
    omega
  have hp1ge : 158197 ≤ p1 := by
    rw [p1p1]
    have := pow13pos e
    omega
  -- 13183 \ p1 (p1 = 13183*m + 1; omega sees 158196*s + 1 = 13183*n infeasible)
  have h13183np1 : ¬ 13183 ∣ p1 := by
    intro h
    obtain ⟨n, hn⟩ := h
    rw [p1p1, mul_assoc] at hn
    omega
  -- p1 \ 2^s * 3^c * C (p1 huge, hCp1) - the y-side coprimality engine
  have p1ndvdG : ¬ p1 ∣ 2 ^ s * 3 ^ c * C := by
    intro h
    -- lesson (v): Nat.Prime.dvd_mul is the PRIME disjunction
    rw [hp1.dvd_mul] at h
    rcases h with h | h
    · rw [hp1.dvd_mul] at h
      rcases h with h | h
      · have := Nat.le_of_dvd (by norm_num : 0 < 2) (hp1.dvd_of_dvd_pow h)
        omega
      · have := Nat.le_of_dvd (by norm_num : 0 < 3) (hp1.dvd_of_dvd_pow h)
        omega
    · exact hCp1 h
  have g1 : Nat.Coprime (2 ^ s * 3 ^ c * C) p1 :=
    Nat.coprime_comm.mp (hp1.coprime_iff_not_dvd.mpr p1ndvdG)
  -- 13183 \ 2^s * 3^c * C
  have n13183G : ¬ 13183 ∣ 2 ^ s * 3 ^ c * C := by
    intro h
    rw [prime13183.dvd_mul] at h
    rcases h with h | h
    · rw [prime13183.dvd_mul] at h
      rcases h with h | h
      · exact absurd (Nat.le_of_dvd (by norm_num) (prime13183.dvd_of_dvd_pow h))
          (by norm_num)
      · exact absurd (Nat.le_of_dvd (by norm_num) (prime13183.dvd_of_dvd_pow h))
          (by norm_num)
    · exact hC13183 h
  have g2 : Nat.Coprime (2 ^ s * 3 ^ c * C) (13183 ^ (k - 1)) :=
    Nat.coprime_comm.mp
      (prime13183.coprime_iff_not_dvd.mpr n13183G |>.pow_left (k - 1))
  have g12 : Nat.Coprime (2 ^ s * 3 ^ c * C) (p1 * 13183 ^ (k - 1)) :=
    coprime_mul_right g1 g2
  -- 13 \ 2^s * 3^c * C  (x-side)
  have n13G : ¬ 13 ∣ 2 ^ s * 3 ^ c * C := by
    intro h
    rw [prime13.dvd_mul] at h
    rcases h with h | h
    · rw [prime13.dvd_mul] at h
      rcases h with h | h
      · exact absurd (Nat.le_of_dvd (by norm_num) (prime13.dvd_of_dvd_pow h))
          (by norm_num)
      · exact absurd (Nat.le_of_dvd (by norm_num) (prime13.dvd_of_dvd_pow h))
          (by norm_num)
    · exact hC13 h
  have g3 : Nat.Coprime (2 ^ s * 3 ^ c * C) (13 ^ e) :=
    Nat.coprime_comm.mp (prime13.coprime_iff_not_dvd.mpr n13G |>.pow_left e)
  have g4 : Nat.Coprime (2 ^ s * 3 ^ c * C) (13183 ^ k) :=
    Nat.coprime_comm.mp (prime13183.coprime_iff_not_dvd.mpr n13183G |>.pow_left k)
  have g34 : Nat.Coprime (2 ^ s * 3 ^ c * C) (13 ^ e * 13183 ^ k) :=
    coprime_mul_right g3 g4
  -- CORE SWAP (A'-at-j=e-1): phi(p1 * 13183^(k-1)) = phi(13^e * 13183^k)
  have core : Nat.totient (p1 * 13183 ^ (k - 1))
      = Nat.totient (13 ^ e * 13183 ^ k) := by
    -- lesson (y): flip FIRST, then power
    have hcp1 : Nat.Coprime p1 (13183 ^ (k - 1)) :=
      Nat.coprime_comm.mp
        ((prime13183.coprime_iff_not_dvd.mpr h13183np1).pow_left (k - 1))
    rw [Nat.totient_mul hcp1, Nat.totient_prime hp1, hph,
      Nat.totient_mul ((prime13.coprime_iff_not_dvd.mpr
        (by norm_num : ¬ (13 : ℕ) ∣ 13183)).pow_left e |>.pow_right k),
      h13p e he, phi13183pow k (by omega), phi13183pow (k - 1) (by omega)]
    -- goal: 13183 * 12 * 13^(e-1) * (13183^(k-1-1) * 13182)
    --     = 12 * 13^(e-1) * (13183^(k-1) * 13182)
    have hpow : 13183 * 13183 ^ (k - 1 - 1) = 13183 ^ (k - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have hre : 13183 * 12 * 13 ^ (e - 1) * (13183 ^ (k - 1 - 1) * 13182)
        = 12 * 13 ^ (e - 1) * 13182 * (13183 * 13183 ^ (k - 1 - 1)) := by ring
    rw [hre, hpow]
    ring
  refine ⟨2 ^ s * 3 ^ c * p1 * 13183 ^ (k - 1) * C, by positivity, ?_, ?_⟩
  · intro h
    -- y = x -> cancel G > 0 and 13183^(k-1) > 0 -> p1 = 13^e * 13183
    --   -> 13183 | p1, contradiction
    have hG : 0 < 2 ^ s * 3 ^ c * C := by positivity
    have hy : 2 ^ s * 3 ^ c * p1 * 13183 ^ (k - 1) * C
        = (2 ^ s * 3 ^ c * C) * (p1 * 13183 ^ (k - 1)) := by ring
    have hx : 2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ k * C
        = (2 ^ s * 3 ^ c * C) * (13 ^ e * 13183 ^ k) := by ring
    rw [hy, hx] at h
    have h1 : p1 * 13183 ^ (k - 1) = 13 ^ e * 13183 ^ k :=
      (Nat.mul_left_cancel_iff hG).mp h
    have h2 : 13183 ^ k = 13183 ^ (k - 1) * 13183 := by
      conv => lhs; rw [show k = (k - 1) + 1 by omega]
      rw [pow_succ]
    rw [h2] at h1
    have h1'' : p1 * 13183 ^ (k - 1) = 13 ^ e * 13183 * 13183 ^ (k - 1) := by
      rw [mul_comm (13183 ^ (k - 1)) 13183, ← mul_assoc] at h1
      exact h1
    have h4 : p1 = 13 ^ e * 13183 :=
      (Nat.mul_right_cancel_iff (by positivity : 0 < 13183 ^ (k - 1))).mp h1''
    have h5 : 13183 ∣ p1 := by
      rw [h4]
      exact dvd_mul_of_dvd_right dvd_rfl _
    exact h13183np1 h5
  · have hy :
        2 ^ s * 3 ^ c * p1 * 13183 ^ (k - 1) * C
          = (2 ^ s * 3 ^ c * C) * (p1 * 13183 ^ (k - 1)) := by ring
    have hx :
        2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ k * C
          = (2 ^ s * 3 ^ c * C) * (13 ^ e * 13183 ^ k) := by ring
    rw [hy, Nat.totient_mul g12, core, ← Nat.totient_mul g34, hx]


-- ======================= STAGE C: the j=4 A-family fallback =======================
-- q4 = 13183*13182*13^4 + 1 (family A, j=4): the k=2 kill for e >= 5 when q3 | C.
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 800000000 in
lemma primeq4 : Nat.Prime 4963282197667 := by norm_num

lemma phiq4 : Nat.totient 4963282197667 = 4963282197666 := by
  rw [Nat.totient_prime primeq4]

lemma phiq4fact : 4963282197666 = 13183 * 13182 * 13 ^ 4 := by norm_num


-- CORE SWAP (family A, j=4): phi(q4 * 13^(e-4)) = phi(13^e * 13183^2), e >= 5.
lemma core_swap_r1_j4 (e : ℕ) (he : 5 ≤ e) :
    Nat.totient (4963282197667 * 13 ^ (e - 4))
      = Nat.totient (13 ^ e * 13183 ^ 2) := by
  have hc1 : Nat.Coprime 4963282197667 (13 ^ (e - 4)) := by
    refine primeq4.coprime_iff_not_dvd.mpr ?_
    intro h
    have hd := Nat.Prime.dvd_of_dvd_pow primeq4 h
    rw [Nat.dvd_prime prime13] at hd
    rcases hd with h1 | h13 <;> omega
  have hc2 : Nat.Coprime (13 ^ e) (13183 ^ 2) :=
    ((prime13.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13 : ℕ) ∣ 13183)).pow_left e).pow_right 2
  rw [Nat.totient_mul hc1, phiq4, phiq4fact, h13p (e - 4) (by omega),
    Nat.totient_mul hc2, h13p e (by omega), phi13183sq]
  have h1 : e - 4 - 1 = e - 5 := by omega
  rw [h1]
  have hp : (13 : ℕ) ^ 4 * 13 ^ (e - 5) = 13 ^ (e - 1) := by
    rw [← pow_add]; congr 1; omega
  rw [show 13183 * 13182 * 13 ^ 4 * (12 * 13 ^ (e - 5))
      = 13183 * 13182 * 12 * (13 ^ 4 * 13 ^ (e - 5)) by ring, hp]
  ring


-- q4-coprimality engine for the y != x side
lemma coprimeq4x (s c e : ℕ) (C : ℕ) (hCq : ¬ 4963282197667 ∣ C) :
    Nat.Coprime 4963282197667
      (2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C) := by
  have h1 : Nat.Coprime 4963282197667 (2 ^ s) :=
    (primeq4.coprime_iff_not_dvd.mpr (by norm_num : ¬ (4963282197667 : ℕ) ∣ 2)).pow_right s
  have h2 : Nat.Coprime 4963282197667 (3 ^ c) :=
    (primeq4.coprime_iff_not_dvd.mpr (by norm_num : ¬ (4963282197667 : ℕ) ∣ 3)).pow_right c
  have h3 : Nat.Coprime 4963282197667 (13 ^ e) :=
    (primeq4.coprime_iff_not_dvd.mpr (by norm_num : ¬ (4963282197667 : ℕ) ∣ 13)).pow_right e
  have h4 : Nat.Coprime 4963282197667 (13183 ^ 2) :=
    (primeq4.coprime_iff_not_dvd.mpr (by norm_num : ¬ (4963282197667 : ℕ) ∣ 13183)).pow_right 2
  have h5 : Nat.Coprime 4963282197667 C := primeq4.coprime_iff_not_dvd.mpr hCq
  exact coprime_mul_right (coprime_mul_right (coprime_mul_right (coprime_mul_right h1 h2) h3) h4) h5


-- 13183-freeness engine (t408 port)
lemma n13183_group (s c : ℕ) (C : ℕ) (hC13183 : ¬ 13183 ∣ C) :
    ¬ 13183 ∣ 2 ^ s * 3 ^ c * C := by
  intro h
  rw [prime13183.dvd_mul] at h
  rcases h with h | h
  · rw [prime13183.dvd_mul] at h
    rcases h with h | h
    · exact absurd (Nat.le_of_dvd (by norm_num) (prime13183.dvd_of_dvd_pow h))
        (by norm_num)
    · exact absurd (Nat.le_of_dvd (by norm_num) (prime13183.dvd_of_dvd_pow h))
        (by norm_num)
  · exact hC13183 h


-- k=2, e >= 5, q4 \ C kill (the A4 branch; mirrors t408's r1_kill_k2)
lemma r1_kill_k2_j4 (s c e : ℕ) (C : ℕ) (he : 5 ≤ e) (hC : 1 ≤ C)
    (hC13 : ¬ 13 ∣ C) (hC13183 : ¬ 13183 ∣ C) (hCq4 : ¬ 4963282197667 ∣ C) :
    ∃ y : ℕ, 0 < y ∧ y ≠ 2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C ∧
      y.totient = (2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C).totient := by
  have hnc : ¬ 4963282197667 ∣ 2 ^ s * 3 ^ c * C := by
    intro h
    rw [primeq4.dvd_mul] at h
    rcases h with h | h
    · rw [primeq4.dvd_mul] at h
      rcases h with h | h
      · exact absurd (Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow primeq4 h))
          (by norm_num)
      · exact absurd (Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow primeq4 h))
          (by norm_num)
    · exact hCq4 h
  have g1 : Nat.Coprime (2 ^ s * 3 ^ c * C) 4963282197667 :=
    Nat.coprime_comm.mp (primeq4.coprime_iff_not_dvd.mpr hnc)
  have g2 : Nat.Coprime (2 ^ s * 3 ^ c * C) (13 ^ (e - 4)) :=
    Nat.coprime_comm.mp (coprime13pow (e - 4) s c C hC13)
  have g12 : Nat.Coprime (2 ^ s * 3 ^ c * C) (4963282197667 * 13 ^ (e - 4)) :=
    coprime_mul_right g1 g2
  have g3 : Nat.Coprime (2 ^ s * 3 ^ c * C) (13 ^ e) :=
    Nat.coprime_comm.mp (coprime13pow e s c C hC13)
  have g4' : Nat.Coprime (2 ^ s * 3 ^ c * C) (13183 ^ 2) :=
    (Nat.coprime_comm.mp
      (prime13183.coprime_iff_not_dvd.mpr (n13183_group s c C hC13183))).pow_right 2
  have h2grp : Nat.Coprime (2 ^ s * 3 ^ c * C) (13 ^ e * 13183 ^ 2) :=
    coprime_mul_right g3 g4'
  refine ⟨2 ^ s * 3 ^ c * 4963282197667 * 13 ^ (e - 4) * C, by positivity, ?_, ?_⟩
  · intro h
    have hd : 4963282197667 ∣ 2 ^ s * 3 ^ c * 4963282197667 * 13 ^ (e - 4) * C :=
      dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _) _
    rw [h] at hd
    exact (primeq4.coprime_iff_not_dvd.mp (coprimeq4x s c e C hCq4)) hd
  · have hy :
        2 ^ s * 3 ^ c * 4963282197667 * 13 ^ (e - 4) * C
          = (2 ^ s * 3 ^ c * C) * (4963282197667 * 13 ^ (e - 4)) := by ring
    have hx :
        2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C
          = (2 ^ s * 3 ^ c * C) * (13 ^ e * 13183 ^ 2) := by ring
    rw [hy, Nat.totient_mul g12, core_swap_r1_j4 e he, ← Nat.totient_mul h2grp, hx]


-- The 2-absorbed r3 kill (t411): y = 2^(s-1)*3^c*13^e*r3*C replaces the
-- 13183^2 core. Key identity (s >= 2): phi(2^(s-1))*phi(r3)
--   = 2^(s-2) * (2*13183*13182) = 2^(s-1)*13183*13182
--   = phi(2^s)*phi(13183^2), since r3 - 1 = 2*13183*13182 exactly.
-- Covers ALL k=2 worlds with ~r3|C (ANY e, NO q3/q4 conditions): the t409
-- "v2(C)" objection is void because extractR1 supplies ~2|C and 4|x gives
-- 2 <= s. Python grid 200/200 + low-e boundary 3/3 (t411 precheck).
lemma r1_kill_k2_absorbed (s c e : ℕ) (C : ℕ)
    (hs2 : 2 ≤ s) (hC : 1 ≤ C) (hC2 : ¬ 2 ∣ C)
    (hC13 : ¬ 13 ∣ C) (hC13183 : ¬ 13183 ∣ C)
    (hCr3 : ¬ 347556613 ∣ C) :
    ∃ y : ℕ, 0 < y ∧ y ≠ 2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C ∧
      y.totient = (2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C).totient := by
  -- 2 \ 3^c * C (odd part) -> the 2-powers are coprime to it
  have hodd : ¬ 2 ∣ 3 ^ c * C := by
    intro h
    rw [prime2.dvd_mul] at h
    rcases h with h | h
    · -- prime 2 is SMALL: le_of_dvd gives 2 <= 3 (true!) - the contradiction
      -- is the false literal 2 | 3 itself (t411 lesson: le_of_dvd absurdity
      -- only works for primes >= 5 in this role).
      exact absurd (prime2.dvd_of_dvd_pow h) (by norm_num)
    · exact hC2 h
  have hcops1 : Nat.Coprime (2 ^ (s - 1)) (3 ^ c * C) :=
    (prime2.coprime_iff_not_dvd.mpr hodd).pow_left (s - 1)
  have hcops : Nat.Coprime (2 ^ s) (3 ^ c * C) :=
    (prime2.coprime_iff_not_dvd.mpr hodd).pow_left s
  -- 13 \ 2^m * 3^c * C for any m
  have n13G : ∀ (m : ℕ), ¬ 13 ∣ 2 ^ m * 3 ^ c * C := by
    intro m h
    rw [prime13.dvd_mul] at h
    rcases h with h | h
    · rw [prime13.dvd_mul] at h
      rcases h with h | h
      · exact absurd (Nat.le_of_dvd (by norm_num) (prime13.dvd_of_dvd_pow h))
          (by norm_num)
      · exact absurd (Nat.le_of_dvd (by norm_num) (prime13.dvd_of_dvd_pow h))
          (by norm_num)
    · exact hC13 h
  -- 13183 \ 2^m * 3^c * C for any m
  have n13183G : ∀ (m : ℕ), ¬ 13183 ∣ 2 ^ m * 3 ^ c * C := by
    intro m h
    rw [prime13183.dvd_mul] at h
    rcases h with h | h
    · rw [prime13183.dvd_mul] at h
      rcases h with h | h
      · exact absurd (Nat.le_of_dvd (by norm_num)
          (prime13183.dvd_of_dvd_pow h)) (by norm_num)
      · exact absurd (Nat.le_of_dvd (by norm_num)
          (prime13183.dvd_of_dvd_pow h)) (by norm_num)
    · exact hC13183 h
  -- r3 \ 2^(s-1) * 3^c * C (r3 > 3 kills the 2/3 powers; hCr3 the rest)
  have nr3G : ¬ 347556613 ∣ 2 ^ (s - 1) * 3 ^ c * C := by
    intro h
    rw [primer3.dvd_mul] at h
    rcases h with h | h
    · rw [primer3.dvd_mul] at h
      rcases h with h | h
      · exact absurd (Nat.le_of_dvd (by norm_num)
          (primer3.dvd_of_dvd_pow h)) (by norm_num)
      · exact absurd (Nat.le_of_dvd (by norm_num)
          (primer3.dvd_of_dvd_pow h)) (by norm_num)
    · exact hCr3 h
  -- coprimality engines
  have hc13e : ∀ (m : ℕ), Nat.Coprime (2 ^ m * 3 ^ c * C) (13 ^ e) := fun m =>
    Nat.coprime_comm.mp ((prime13.coprime_iff_not_dvd.mpr (n13G m)).pow_left e)
  have hc13183sq : Nat.Coprime (2 ^ s * 3 ^ c * C) (13183 ^ 2) :=
    Nat.coprime_comm.mp
      ((prime13183.coprime_iff_not_dvd.mpr (n13183G s)).pow_left 2)
  have hcr3 : Nat.Coprime (2 ^ (s - 1) * 3 ^ c * C) 347556613 :=
    Nat.coprime_comm.mp (primer3.coprime_iff_not_dvd.mpr nr3G)
  have hc13r3 : Nat.Coprime (13 ^ e) 347556613 :=
    (Nat.coprime_comm.mp (primer3.coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (347556613 : ℕ) ∣ 13))).pow_left e
  have hc13_183 : Nat.Coprime (13 ^ e) (13183 ^ 2) :=
    ((Nat.coprime_comm.mp (prime13183.coprime_iff_not_dvd.mpr
      (by norm_num : ¬ (13183 : ℕ) ∣ 13))).pow_left e).pow_right 2
  have hcopY : Nat.Coprime (2 ^ (s - 1) * 3 ^ c * C) (13 ^ e * 347556613) :=
    coprime_mul_right (hc13e (s - 1)) hcr3
  have hcopX : Nat.Coprime (2 ^ s * 3 ^ c * C) (13 ^ e * 13183 ^ 2) :=
    coprime_mul_right (hc13e s) hc13183sq
  -- CORE (2-absorbed): phi(G')*phi(r3) = phi(G)*phi(13183^2), G' = 2^(s-1)*3^c*C
  have core : Nat.totient (2 ^ (s - 1) * 3 ^ c * C) * Nat.totient 347556613
      = Nat.totient (2 ^ s * 3 ^ c * C) * Nat.totient (13183 ^ 2) := by
    have hG' : 2 ^ (s - 1) * 3 ^ c * C = 2 ^ (s - 1) * (3 ^ c * C) := by ring
    have hG : 2 ^ s * 3 ^ c * C = 2 ^ s * (3 ^ c * C) := by ring
    rw [hG', Nat.totient_mul hcops1, h2p (s - 1) (by omega),
      hG, Nat.totient_mul hcops, h2p s (by omega), phi_r3, phi13183sq]
    -- h2p leaves 2^(s-1-1); ring sees it as a DIFFERENT atom than 2^(s-2)
    rw [show s - 1 - 1 = s - 2 by omega]
    have hpow2 : 2 ^ (s - 1) = 2 ^ (s - 2) * 2 := by
      rw [show s - 1 = (s - 2) + 1 by omega, pow_succ]
    rw [hpow2]
    ring
  refine ⟨2 ^ (s - 1) * 3 ^ c * 13 ^ e * 347556613 * C, by positivity, ?_, ?_⟩
  · -- y != x: cancel 3^c*13^e*C, then 2^(s-1) -> r3 = 2*13183^2 absurd
    intro h
    have hA : 0 < 3 ^ c * 13 ^ e * C := by positivity
    have hy' : 2 ^ (s - 1) * 3 ^ c * 13 ^ e * 347556613 * C
        = (2 ^ (s - 1) * 347556613) * (3 ^ c * 13 ^ e * C) := by ring
    have hx' : 2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C
        = (2 ^ s * 13183 ^ 2) * (3 ^ c * 13 ^ e * C) := by ring
    rw [hy', hx'] at h
    have h1 : 2 ^ (s - 1) * 347556613 = 2 ^ s * 13183 ^ 2 :=
      (Nat.mul_right_cancel_iff hA).mp h
    have h2 : 2 ^ s = 2 ^ (s - 1) * 2 := by
      -- lesson (af) AGAIN: unscoped `rw [show s = (s-1)+1]` rewrites BOTH
      -- sides (RHS s-1 -> s-1+1-1); scope with conv_lhs.
      conv_lhs => rw [show s = (s - 1) + 1 by omega]
      rw [pow_succ]
    rw [h2] at h1
    have h3 : 2 ^ (s - 1) * 347556613 = 2 ^ (s - 1) * (2 * 13183 ^ 2) := by
      rw [← mul_assoc]
      exact h1
    have h4 : 347556613 = 2 * 13183 ^ 2 :=
      (Nat.mul_left_cancel_iff (by positivity : 0 < 2 ^ (s - 1))).mp h3
    have hne : ¬ (347556613 = 2 * 13183 ^ 2) := by norm_num
    exact hne h4
  · -- phi y = phi x via the 2-absorbed core identity
    have hy : 2 ^ (s - 1) * 3 ^ c * 13 ^ e * 347556613 * C
        = (2 ^ (s - 1) * 3 ^ c * C) * (13 ^ e * 347556613) := by ring
    have hx : 2 ^ s * 3 ^ c * 13 ^ e * 13183 ^ 2 * C
        = (2 ^ s * 3 ^ c * C) * (13 ^ e * 13183 ^ 2) := by ring
    rw [hy, Nat.totient_mul hcopY, hx, Nat.totient_mul hcopX,
      Nat.totient_mul hc13r3, Nat.totient_mul hc13_183]
    have h1 : Nat.totient (2 ^ (s - 1) * 3 ^ c * C)
        * (Nat.totient (13 ^ e) * Nat.totient 347556613)
        = (Nat.totient (2 ^ (s - 1) * 3 ^ c * C) * Nat.totient 347556613)
          * Nat.totient (13 ^ e) := by ring
    have h2 : Nat.totient (2 ^ s * 3 ^ c * C)
        * (Nat.totient (13 ^ e) * Nat.totient (13183 ^ 2))
        = (Nat.totient (2 ^ s * 3 ^ c * C) * Nat.totient (13183 ^ 2))
          * Nat.totient (13 ^ e) := by ring
    rw [h1, h2, core]

-- =================== INSTANTIATION CHECKS (wiring proof) ===================
-- k >= 2 at e = 4 with p1 = r3 (kernel-primed): the kdeep instantiation shape
-- the leaf will use. hph is a norm_num identity: 347556612 = 13183*12*13^3.
example (s c k : ℕ) (C : ℕ) (hk : 2 ≤ k) (hC : 1 ≤ C)
    (hC13 : ¬ 13 ∣ C) (hC13183 : ¬ 13183 ∣ C) (hCr3 : ¬ 347556613 ∣ C) :
    ∃ y : ℕ, 0 < y ∧ y ≠ 2 ^ s * 3 ^ c * 13 ^ 4 * 13183 ^ k * C ∧
      y.totient = (2 ^ s * 3 ^ c * 13 ^ 4 * 13183 ^ k * C).totient :=
  r1_kill_kdeep s c 4 k C 347556613 primer3 (by norm_num) (by norm_num) hk hC
    hC13 hC13183 hCr3

-- =================== T410: THE R1 CORNER CASE TREE ===================
-- (Fact instances below are needed for padicValNat lemmas but are Props, so
-- the haveILetI style linter is silenced for this section.)
set_option linter.style.haveILetI false

-- The honest residual of the R1 corner (13183^2 | x) after ALL kernel kills.
-- k = 2 world (13183^2||x): residual iff q3|x and r3|x and (e>=5 -> q4|x).
-- (t411: the 2-absorbed r3 kill y = 2^(s-1)*3^c*13^e*r3*C covers EVERY
-- ~r3|C world - ANY e, no q3/q4 conditions - because r3-1 = 2*13183*13182
-- absorbs exactly one 2: phi(2^(s-1))*phi(r3) = phi(2^s)*phi(13183^2) for
-- s >= 2. The t409 "v2(C)" objection is void: extractR1 supplies ~2|C and
-- 4|x gives 2 <= s. Python grid 200/200 + low-e boundary 3/3.)
-- k >= 3 world: residual iff (e=4 -> r3|x); the e>=5 worlds are
-- residual because the A'-ladder primes at j = e-1 in {8,12,17,27,40} are NOT
-- kernel-primed (norm_num deep recursion; native_decide banned; Pratt deferred).
def residR1free (x : ℕ) : Prop :=
  13183 ^ 2 ∣ x ∧
    (¬ 13183 ^ 3 ∣ x →
      381790938283 ∣ x ∧ 347556613 ∣ x ∧
        (13 ^ 5 ∣ x → 4963282197667 ∣ x)) ∧
    (13183 ^ 3 ∣ x → (¬ 13 ^ 5 ∣ x → 347556613 ∣ x))

-- resid134 minus its R1 disjunct (R2-R5 verbatim from R14).
def resid134rest (x : ℕ) : Prop :=
  13183 ∣ x ∧ ¬ 13183 ^ 2 ∣ x ∧ 7 ∣ x ∧ 79 ∣ x
  ∨ 9 ∣ x ∧ ¬ 27 ∣ x ∧ 7 ∣ x ∧ (49 ∣ x ∨ 37 ∣ x)
  ∨ 27 ∣ x ∧ ¬ 81 ∣ x ∧ 19 ∣ x
  ∨ (13 ^ 6 ∣ x ∨ (13 ^ 5 ∣ x ∧ 342733 ∣ x)) ∧ (¬ 3 ∣ x ∨ 81 ∣ x)
    ∧ ¬ 13183 ∣ x

-- Full decomposition for the R1 corner: x = 2^a*3^c*13^e*13183^k*C with
-- a >= 2 (4|x), e >= 4 (13^4|x), k >= 2 (13183^2|x), C free of 2,3,13,13183.
lemma extractR1 (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h134 : 13 ^ 4 ∣ x)
    (hR1 : 13183 ^ 2 ∣ x) :
    ∃ (a c e k : ℕ) (C : ℕ),
      2 ≤ a ∧ 4 ≤ e ∧ 2 ≤ k ∧ e = padicValNat 13 x ∧
      x = 2 ^ a * 3 ^ c * 13 ^ e * 13183 ^ k * C ∧
      ¬ 2 ∣ C ∧ ¬ 13 ∣ C ∧ ¬ 13183 ∣ C ∧ 1 ≤ C := by
  obtain ⟨a, c, e, C1, ha2, he4, _ha_eq, _hc_eq, he_eq, hxC1, hC2c1, _hC3, hC13⟩ :=
    OMA.R_oeis_a014197_R1_H2_R1_H2_R14.extract2313 x hx h4 h134
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  have hC10 : C1 ≠ 0 := by
    intro h
    rw [h] at hxC1
    simp at hxC1
    exact hx0 hxC1
  -- 13183^2 | C1 (the 2,3,13-part is 13183-free)
  have hcop : Nat.Coprime (13183 ^ 2) (2 ^ a * 3 ^ c * 13 ^ e) := by
    have h1 : Nat.Coprime (13183 ^ 2) (2 ^ a) :=
      ((prime13183.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13183 : ℕ) ∣ 2))
        |>.pow_right a).pow_left 2
    have h2 : Nat.Coprime (13183 ^ 2) (3 ^ c) :=
      ((prime13183.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13183 : ℕ) ∣ 3))
        |>.pow_right c).pow_left 2
    have h13 : Nat.Coprime (13183 ^ 2) (13 ^ e) :=
      ((prime13183.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13183 : ℕ) ∣ 13))
        |>.pow_right e).pow_left 2
    exact coprime_mul_right (coprime_mul_right h1 h2) h13
  have h13sqC1 : 13183 ^ 2 ∣ C1 := by
    have h2 : 13183 ^ 2 ∣ 2 ^ a * 3 ^ c * 13 ^ e * C1 := by
      rw [← hxC1]; exact hR1
    exact hcop.dvd_of_dvd_mul_left h2
  haveI : Fact (Nat.Prime 13183) := ⟨prime13183⟩
  have hk2 : 2 ≤ padicValNat 13183 C1 :=
    (padicValNat_dvd_iff_le (p := 13183) hC10).mp h13sqC1
  have hpow : 13183 ^ padicValNat 13183 C1 ∣ C1 := pow_padicValNat_dvd
  obtain ⟨C, hCeq⟩ := hpow
  have hnC : ¬ 13183 ∣ C := by
    intro h
    obtain ⟨u, hu⟩ := h
    exact pow_succ_padicValNat_not_dvd (p := 13183) hC10
      ⟨u, by
        conv_lhs => rw [hCeq, hu]
        rw [pow_succ']
        ring⟩
  have hCC1 : C ∣ C1 := ⟨13183 ^ padicValNat 13183 C1, by
    conv_lhs => rw [hCeq]
    ring⟩
  have hC2' : ¬ 2 ∣ C := fun h => hC2c1 (dvd_trans h hCC1)
  have hC13' : ¬ 13 ∣ C := fun h => hC13 (dvd_trans h hCC1)
  have hC1pos : 1 ≤ C := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro h
    rw [h] at hCeq
    have : C1 = 0 := by simpa using hCeq
    exact hC10 this
  exact ⟨a, c, e, padicValNat 13183 C1, C, ha2, he4, hk2, he_eq,
    by
      conv_lhs => rw [hxC1, hCeq]
      ring, hC2', hC13', hnC, hC1pos⟩

-- Clean-context order helpers: omega on a MINIMAL context (just the variable
-- and its two bounds) avoids the whnf stall omega hits inside r1_corner, whose
-- context carries padicValNat/pow-laden hypotheses. Proved once, applied exact.
lemma nat_eq_four (e : ℕ) (h1 : 4 ≤ e) (h2 : ¬ 5 ≤ e) : e = 4 := by omega
lemma nat_eq_two (k : ℕ) (h1 : 2 ≤ k) (h2 : ¬ 3 ≤ k) : k = 2 := by omega

-- THE R1 CORNER CASE TREE: 13^4|x, 4|x, 13183^2|x, NOT residR1free x
-- forces a phi-twin partner via the four kernel-proven kills.
theorem r1_corner (x : ℕ) (hx : 0 < x) (h4 : 4 ∣ x) (h134 : 13 ^ 4 ∣ x)
    (hR1 : 13183 ^ 2 ∣ x) (hres : ¬ residR1free x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  obtain ⟨a, c, e, k, C, ha2, he4, _hk2, heq, hxC, hC2, hC13, hC13183, hC1⟩ :=
    extractR1 x hx h4 h134 hR1
  have hx0 : x ≠ 0 := Nat.ne_of_gt hx
  haveI : Fact (Nat.Prime 13) := ⟨prime13⟩
  -- C-factor transfer: p | C -> p | x (the kills' contrapositives)
  have dvdCx : ∀ (p : ℕ), p ∣ C → p ∣ x := fun p hp => by
    obtain ⟨s, hs⟩ := hp
    exact ⟨2 ^ a * 3 ^ c * 13 ^ e * 13183 ^ k * s, by rw [hxC, hs]; ring⟩
  by_cases h3 : 13183 ^ 3 ∣ x
  · -- Case A: k >= 3. P vacuous; Q fails -> e = 4, ~r3|x -> kdeep@r3.
    have hP : (¬ 13183 ^ 3 ∣ x →
        381790938283 ∣ x ∧ 347556613 ∣ x ∧
          (13 ^ 5 ∣ x → 4963282197667 ∣ x)) := fun h => absurd h3 h
    have hQf : ¬ (¬ 13 ^ 5 ∣ x → 347556613 ∣ x) := by
      intro hQ
      exact hres ⟨hR1, hP, fun _ => hQ⟩
    rw [Classical.not_imp] at hQf
    obtain ⟨h5n, hr3n⟩ := hQf
    have he4' : e = 4 := by
      have h5e : ¬ 5 ≤ e := by
        intro h5e
        exact h5n ((padicValNat_dvd_iff_le (p := 13) hx0).mpr
          (by rw [← heq]; exact h5e))
      exact nat_eq_four e he4 h5e
    rw [he4'] at hxC
    have hr3C : ¬ 347556613 ∣ C := fun h => hr3n (dvdCx _ h)
    obtain ⟨y, hy0, hyne, hyphi⟩ :=
      r1_kill_kdeep a c 4 k C 347556613 primer3 (by norm_num) (by norm_num)
        _hk2 hC1 hC13 hC13183 hr3C
    refine ⟨y, hy0, ?_, ?_⟩
    · intro h; exact hyne (h.trans hxC)
    · rw [hxC]; exact hyphi
  · -- Case B: k = 2. Q vacuous; P fails -> the q3/q4/r3 case tree.
    have hk2' : k = 2 := by
      have hnot3 : ¬ 3 ≤ k := by
        intro h3k
        have h1 : 13183 ^ 3 ∣ 13183 ^ k := pow_dvd_pow _ h3k
        have h2 : 13183 ^ k ∣ 2 ^ a * 3 ^ c * 13 ^ e * 13183 ^ k * C :=
          ⟨2 ^ a * 3 ^ c * 13 ^ e * C, by ring⟩
        have h3' : 13183 ^ 3 ∣ 2 ^ a * 3 ^ c * 13 ^ e * 13183 ^ k * C :=
          dvd_trans h1 h2
        rw [← hxC] at h3'
        exact h3 h3'
      exact nat_eq_two k _hk2 hnot3
    subst hk2'
    have hQ : (13183 ^ 3 ∣ x → (¬ 13 ^ 5 ∣ x → 347556613 ∣ x)) :=
      fun h => absurd h h3
    have hPf : ¬ (381790938283 ∣ x ∧ 347556613 ∣ x ∧
        (13 ^ 5 ∣ x → 4963282197667 ∣ x)) := by
      intro hP'
      exact hres ⟨hR1, fun _ => hP', hQ⟩
    by_cases hr3C : 347556613 ∣ C
    · -- r3 | C: the (q3, e>=5 -> q4) pair must fail.
      have hr3x : 347556613 ∣ x := dvdCx _ hr3C
      have hPf' : ¬ (381790938283 ∣ x ∧ (13 ^ 5 ∣ x → 4963282197667 ∣ x)) :=
        fun h => hPf ⟨h.1, hr3x, h.2⟩
      by_cases hq3 : 381790938283 ∣ x
      · -- q3 | x: (e>=5 -> q4) fails -> e>=5, ~q4 -> j4 kill.
        have hB : ¬ (13 ^ 5 ∣ x → 4963282197667 ∣ x) :=
          fun h => hPf' ⟨hq3, h⟩
        rw [Classical.not_imp] at hB
        obtain ⟨h5, hq4⟩ := hB
        have hq4C : ¬ 4963282197667 ∣ C := fun h => hq4 (dvdCx _ h)
        have he5' : 5 ≤ padicValNat 13 x :=
          (padicValNat_dvd_iff_le (p := 13) hx0).mp h5
        have he5 : 5 ≤ e := by rwa [← heq] at he5'
        obtain ⟨y, hy0, hyne, hyphi⟩ :=
          r1_kill_k2_j4 a c e C he5 hC1 hC13 hC13183 hq4C
        refine ⟨y, hy0, ?_, ?_⟩
        · intro h; exact hyne (h.trans hxC)
        · rw [hxC]; exact hyphi
      · -- ~q3 | x: the q3 kill.
        have hq3C : ¬ 381790938283 ∣ C := fun h => hq3 (dvdCx _ h)
        obtain ⟨y, hy0, hyne, hyphi⟩ :=
          r1_kill_k2 a c e C he4 hC1 hC13 hC13183 hq3C
        refine ⟨y, hy0, ?_, ?_⟩
        · intro h; exact hyne (h.trans hxC)
        · rw [hxC]; exact hyphi
    · -- ~r3 | C: the 2-absorbed r3 kill (ALL e, no q3/q4 conditions).
      obtain ⟨y, hy0, hyne, hyphi⟩ :=
        r1_kill_k2_absorbed a c e C ha2 hC1 hC2 hC13 hC13183 hr3C
      refine ⟨y, hy0, ?_, ?_⟩
      · intro h; exact hyne (h.trans hxC)
      · rw [hxC]; exact hyphi

-- HthirteenDeep8: the nine-disjunct stub with the R1 corner refined - the
-- bare 13183^2 | x corner of resid134 is replaced by residR1free (the honest
-- residual after ALL kernel kills). Disjuncts 2-9 verbatim from HthirteenDeep7p.
def HthirteenDeep8 : Prop :=
  ∀ x : ℕ, 0 < x →
    (13 ^ 4 ∣ x ∧ 4 ∣ x ∧ (residR1free x ∨ resid134rest x)
     ∨ 24337 ∣ x
     ∨ 157 ^ 2 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 157 ^ 2 ∣ x ∧ 342733 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 342733 ^ 2 ∣ x
     ∨ 2029 ∣ x ∧ ¬ 2029 ^ 2 ∣ x ∧ 13 ^ 3 ∣ x ∧ ¬ 13 ^ 4 ∣ x
       ∧ 1873 ∣ x
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ 13 ∣ x ∧ ¬ 13 ^ 2 ∣ x
       ∧ 157 ∣ x ∧ ¬ 157 ^ 2 ∣ x ∧ 1873 ∣ x ∧ 4 ∣ x
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ ¬ 13 ∣ x ∧ ¬ 157 ∣ x
       ∧ 4 ∣ x ∧ ¬ 8 ∣ x ∧ 3 ∣ x ∧ 27 ∣ x
     ∨ 2029 ^ 2 ∣ x ∧ ¬ 24337 ∣ x ∧ ¬ 13 ^ 4 ∣ x ∧ 13 ^ 3 ∣ x
       ∧ 3 ∣ x ∧ ¬ 157 ∣ x ∧ 4 ∣ x ∧ 7 ∣ x ∧ (¬ 8 ∣ x ∨ ¬ 9 ∣ x)) →
      ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem shrink15 (h : HthirteenDeep8) :
    OMA.R_oeis_a014197_R1_H2_R1_H2_R14.HthirteenDeep7p := by
  intro x hx hd
  rcases hd with h134 | h24337 | h157sq | hc4 | hc5 | hc6 | hc7 | hc8 | hc9
  · -- D1: 13^4 | x, 4 | x, resid134 x. Split resid134 into R1 vs R2-R5.
    obtain ⟨h134x, h4x, hres134⟩ := h134
    have hsplit : 13183 ^ 2 ∣ x ∨ resid134rest x := by
      have : OMA.R_oeis_a014197_R1_H2_R1_H2_R14.resid134 x ↔
          (13183 ^ 2 ∣ x ∨ resid134rest x) := Iff.rfl
      exact this.mp hres134
    rcases hsplit with hR1 | hrest
    · -- R1: 13183^2 | x. Either residR1free (feed H8) or r1_corner kills.
      by_cases hrf : residR1free x
      · exact h x hx (Or.inl ⟨h134x, h4x, Or.inl hrf⟩)
      · exact r1_corner x hx h4x h134x hR1 hrf
    · exact h x hx (Or.inl ⟨h134x, h4x, Or.inr hrest⟩)
  · exact h x hx (Or.inr (Or.inl h24337))
  · exact h x hx (Or.inr (Or.inr (Or.inl h157sq)))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inl hc4))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc5)))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc6))))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl hc7)))))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl hc8))))))))
  · exact h x hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr hc9))))))))
end OMA.R_oeis_a014197_R1_H2_R1_H2_R15
