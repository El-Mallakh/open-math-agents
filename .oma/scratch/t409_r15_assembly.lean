-- t409: R15 ASSEMBLY for oeis-a014197.R1.H2.R1.H2.
-- KEEP until t409 final compile; superseded by the assembled R15 leaf (t410+).
-- r1_kill_kdeep: THE parameterized A'-at-j=e-1 kill for ALL k >= 2:
--   x = 2^s * 3^c * 13^e * 13183^k * C,  p1 prime with p1 - 1 = 13183*12*13^(e-1),
--   y = 2^s * 3^c * p1 * 13183^(k-1) * C (the group atom 2^s*3^c*C shared INTACT,
--   lesson (z) - no 2-freeness of C needed).
-- Instantiations: e=4 -> p1 = r3 = 347556613 (kernel-primed, t408);
--   e=9 -> j=8, e=13 -> j=12, e=18 -> j=17, e=28 -> j=27, e=41 -> j=40
--   (j=40 prime is Python-verified only - 52 digits, norm_num-infeasible).
-- DESIGN NOTE: the 2-absorbed r3 shape y = 2^(s-1)*...*r3*... was DROPPED -
-- splitting 2^(s-1) off the 2^s side forces knowledge of v2(C) (no hC2 binder
-- exists), and its unique coverage (k=2, q3|C, q4|C, e-1 composite) is not
-- worth an unprovable binder; kdeep + the A-swaps (q3/q4) cover the tree.
import Mathlib

namespace OMA.R15Asm

-- local helper, same as R14:282 (Mathlib v4.33.1 has no bare coprime_mul_right)
lemma coprime_mul_right {k m n : ℕ} (h1 : Nat.Coprime k m) (h2 : Nat.Coprime k n) :
    Nat.Coprime k (m * n) := Nat.Coprime.mul_right h1 h2

lemma prime2 : Nat.Prime 2 := by norm_num
lemma prime3 : Nat.Prime 3 := by norm_num
lemma prime13 : Nat.Prime 13 := by norm_num
lemma prime13183 : Nat.Prime 13183 := by norm_num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 8000000 in
lemma primer3 : Nat.Prime 347556613 := by norm_num

-- phi(p^m) = p^(m-1) * (p-1) cleaned for p = 2 (t408's h13p pattern)
lemma h2p (m : ℕ) (hm : 1 ≤ m) : Nat.totient (2 ^ m) = 2 ^ (m - 1) := by
  rw [Nat.totient_prime_pow prime2 (by omega)]
  ring

lemma h13p (e : ℕ) (he : 1 ≤ e) : Nat.totient (13 ^ e) = 12 * 13 ^ (e - 1) := by
  rw [Nat.totient_prime_pow prime13 (by omega)]
  ring

lemma phi13183sq : Nat.totient (13183 ^ 2) = 13183 * 13182 := by
  rw [Nat.totient_prime_pow prime13183 (by norm_num)]
  norm_num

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

-- Coprime (13^m) (2^s * 3^c * C): 13-free cofactor helper (t408 port)
lemma coprime13pow (m s c : ℕ) (C : ℕ) (hC13 : ¬ 13 ∣ C) :
    Nat.Coprime (13 ^ m) (2 ^ s * 3 ^ c * C) := by
  have h1 : Nat.Coprime 13 (2 ^ s) :=
    (prime13.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13 : ℕ) ∣ 2)).pow_right s
  have h2 : Nat.Coprime 13 (3 ^ c) :=
    (prime13.coprime_iff_not_dvd.mpr (by norm_num : ¬ (13 : ℕ) ∣ 3)).pow_right c
  have h3 : Nat.Coprime 13 C := prime13.coprime_iff_not_dvd.mpr hC13
  exact ((coprime_mul_right (coprime_mul_right h1 h2) h3).pow_left m)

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

-- =================== INSTANTIATION CHECKS (wiring proof) ===================
-- k >= 2 at e = 4 with p1 = r3 (kernel-primed): the kdeep instantiation shape
-- the leaf will use. hph is a norm_num identity: 347556612 = 13183*12*13^3.
example (s c k : ℕ) (C : ℕ) (hk : 2 ≤ k) (hC : 1 ≤ C)
    (hC13 : ¬ 13 ∣ C) (hC13183 : ¬ 13183 ∣ C) (hCr3 : ¬ 347556613 ∣ C) :
    ∃ y : ℕ, 0 < y ∧ y ≠ 2 ^ s * 3 ^ c * 13 ^ 4 * 13183 ^ k * C ∧
      y.totient = (2 ^ s * 3 ^ c * 13 ^ 4 * 13183 ^ k * C).totient :=
  r1_kill_kdeep s c 4 k C 347556613 primer3 (by norm_num) (by norm_num) hk hC
    hC13 hC13183 hCr3

end OMA.R15Asm
