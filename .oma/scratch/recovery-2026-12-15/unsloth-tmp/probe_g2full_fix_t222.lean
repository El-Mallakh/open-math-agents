import Mathlib

namespace ProbeT220
open Finset

lemma two_pow_dvd_prod (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, 2 ∣ f x) :
    2 ^ s.card ∣ ∏ x ∈ s, f x := by
  classical
  revert h
  refine Finset.induction_on s ?base ?step
  · intro _; simp
  · intro a s ha ih h
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ]
    have h2 : 2 ∣ f a := h a (Finset.mem_insert_self a s)
    have hrest : 2 ^ s.card ∣ ∏ x ∈ s, f x :=
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    obtain ⟨j, hj⟩ := h2
    obtain ⟨k, hk⟩ := hrest
    use j * k
    rw [hj, hk]
    ring

/-- Bridge: for squarefree q != 0, phi(q) = prod over prime factors of (p - 1). -/
lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

/-- Isolated-context uniqueness for the FULL 2-adic gate (t220): if
    5*r+1 = 2^98*j with r < 2^98 then j = 4 (the exact quotient is
    (4*2^98 - 1)/5). t147 T3A pattern: omega in an ISOLATED context is
    instant even with 99-bit coefficients - the earlier hang was fat
    ambient context, not numeral size. The 2^98 is normalized to its
    literal first so omega only ever sees ground numerals. -/
lemma key_full_gate (r j : ℕ) (hr : r < 2^98) (hj : 5 * r + 1 = 2^98 * j) : j = 4 := by
  have hpow : (2 : ℕ) ^ 98 = 316912650057057350374175801344 := by norm_num
  rw [hpow] at hr hj
  have hj4 : j ≤ 4 := by
    by_contra hc
    omega
  interval_cases j <;> omega

/-- Isolated-context finish for the FULL 2-adic gate (t222 T3A fix): with
    r < 2^98 and 5*r + 1 = 2^98 * 4, the unique solution is
    r = C98 = (4*2^98 - 1)/5 = 253530120045645880299340641075.
    T3A isolation: omega sees ONLY the two ground facts here (fat-context
    hang fix: the t220 r1/r2 full-vehicle hangs AND the t220 g2full probe
    hang were this final omega inside the g2_full_m_mod_2pow98 context -
    the file's own T3A note says omega in a fat ambient context hangs). -/
lemma key_full_final (r : ℕ) (hr : r < 2^98) (hj : 5 * r + 1 = 2^98 * 4) :
    r = 253530120045645880299340641075 := by
  have hpow : (2 : ℕ) ^ 98 = 316912650057057350374175801344 := by norm_num
  rw [hpow] at hr hj
  omega


/-- G2 at FULL strength (t220; t219 NEXT item 2b): under (*) 12*phi(m) = 5m+1
    with omega(m) >= 96 and m odd squarefree nonzero, the 2-adic residue is
    forced at the exact modulus the equation supports:
        m = -5^{-1} (mod 2^98),  i.e.  m % 2^98 = 253530120045645880299340641075,
    the unique C98 with 5*C98 + 1 = 4 * 2^98. Same derivation as
    g2_m_mod_128 (every q ∣ m odd => 2 ∣ q-1 => 2^96 ∣ phi(m) => 2^98 ∣
    12*phi(m) = 5m+1), but the mod-128 truncation is replaced by exact
    uniqueness: with r = m % 2^98 < 2^98, the equation forces 5r+1 = 2^98*j
    with j = 4 (key_full_gate), hence 5r+1 = 4*2^98 and r = C98 (omega,
    linear). Consistency (Python-verified, t220): C98 % 128 = 51 matches
    g2_m_mod_128; C98 % 32 = 19 matches g1_residue_m's m = 19 mod 96 on the
    2-part; C98 % 3 = 0 is NO clash - l3_parity_m constrains m mod 3 = 1
    independently (CRT, coprime moduli). Descriptive gate: implied by the
    equation, adds no information beyond g2 - banked as the full-strength
    2-adic reference for the census and any future tree change. -/
theorem g2_full_m_mod_2pow98 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m) (hodd : m % 2 = 1)
    (hbig : 96 ≤ m.primeFactors.card) (heq : 12 * m.totient = 5 * m + 1) :
    m % 2^98 = 253530120045645880299340641075 := by
  have h2 : ∀ q ∈ m.primeFactors, 2 ∣ q - 1 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    rcases hqp.eq_two_or_odd with h2q | h2q
    · exfalso
      have hdm : 2 ∣ m := by
        rw [← h2q]
        exact Nat.dvd_of_mem_primeFactors hq
      rw [Nat.dvd_iff_mod_eq_zero] at hdm
      omega
    · exact Nat.dvd_of_mod_eq_zero (by omega)
  have h3 : 2 ^ m.primeFactors.card ∣ ∏ q ∈ m.primeFactors, (q - 1) :=
    two_pow_dvd_prod m.primeFactors (fun q => q - 1) h2
  have h4 : 2 ^ 96 ∣ ∏ q ∈ m.primeFactors, (q - 1) :=
    Nat.dvd_trans (pow_dvd_pow 2 hbig) h3
  rw [← phi_eq_prod_pred m hm0 hsq] at h4
  obtain ⟨k, hk⟩ := h4
  have h5 : 2 ^ 98 ∣ 5 * m + 1 := by
    refine ⟨3 * k, ?_⟩
    calc 5 * m + 1 = 12 * m.totient := heq.symm
      _ = 12 * (2 ^ 96 * k) := by rw [hk]
      _ = 2 ^ 98 * (3 * k) := by
        rw [show (2 : ℕ) ^ 98 = 2 ^ 96 * 4 by norm_num]
        ring
  have h7 : (5 * m + 1) % 2^98 = 0 := Nat.mod_eq_zero_of_dvd h5
  have e1 : 5 * m + 1 = 2^98 * (5 * (m / 2^98)) + (5 * (m % 2^98) + 1) := by
    have e2 : m = 2^98 * (m / 2^98) + m % 2^98 := (Nat.div_add_mod m (2^98)).symm
    conv_lhs => rw [e2]
    ring
  rw [e1] at h7
  have hz : (2^98 * (5 * (m / 2^98))) % 2^98 = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨5 * (m / 2^98), by ring⟩
  rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h7
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero h7
  have hj4 : j = 4 := key_full_gate (m % 2^98) j (Nat.mod_lt _ (by norm_num)) hj
  rw [hj4] at hj
  exact key_full_final (m % 2^98) (Nat.mod_lt _ (by norm_num)) hj

end ProbeT220
