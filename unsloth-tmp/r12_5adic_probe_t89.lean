import Init
-- r12_5adic_probe_t89.lean - core-only probe of the R12 arithmetic.
-- The kernel's GMP-accelerated Nat literal ops make these rfl-able.

-- literal facts (the file uses norm_num per R9 lesson (a); rfl here
-- only verifies the CONTENT of the claim, cheaply):
example : (2 ^ 100 - 1) / 5 % 25 = 0 := by rfl
example : 2 ^ 98 % 25 = 19 := by rfl
example : 2 ^ 98 % 5 = 4 := by rfl
example : (2 ^ 100 - 1) / 5 % 5 = 0 := by rfl

-- omega step of m_mod5_r12 / t_not_dvd5_r12, in the exact shape
-- norm_num leaves after add_mod/mul_mod (nested mods, linear):
example (m t : Nat)
    (h1 : m % 5 = ((4 * (t % 5)) % 5 + 0) % 5) (h5 : ¬ 5 ∣ m) :
    ¬ 5 ∣ t := by omega

-- the m_mod5 goal shape after norm_num:
example (m t : Nat)
    (h1 : m % 5 = ((4 * (t % 5)) % 5 + 0) % 5) :
    m % 5 = (4 * (t % 5)) % 5 := by omega

-- omega step of totient_mod5_r12 (2x = 1 mod 5 -> x = 3, unique):
example (f : Nat) (h1 : (2 * (f % 5)) % 5 = 1) : f % 5 = 3 := by omega

#exit
