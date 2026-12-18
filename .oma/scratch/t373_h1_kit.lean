-- t373: H1-step kit for oeis-a215486.R1.H2.R1.H2.R1.H1 (Lehmer's totient problem,
-- band 4 <= omega(n) <= 13). Step not openable yet (reduction PR lefttosolve2#316291
-- pending merge); this kit builds the reusable engines + proof skeleton.
--
-- MATHEMATICAL RECORD (exact rational arithmetic verified, see NOTES t373):
-- n squarefree odd composite, phi(n) | n-1, k := (n-1)/phi(n). Sieve (per prime
-- factor p of n): k * prod_{q | n, q != p} (q-1) == 1 (mod p).
-- BAND A (3 | n, 4 <= w <= 13): mod-3 sieve => no q == 1 (mod 3) among the other
--   factors => each q == 2 (mod 3) => q-1 == 1 => prod == 1 => k == 1 (mod 3).
--   Exact ratio: prod_{p|n} p/(p-1) <= 3.5281 (worst case {3,5,...,43}, 13 primes)
--   < 4 => k <= 3 => k = 1 => phi(n) = n-1 => n prime (w>=2 squarefree: phi<n-1) -- DEAD.
-- BAND B (3 not| n, w <= 6): exact ratio <= 1.9493 ({5,...,19}) < 2 => k = 1 -- DEAD.
-- BAND C (3 not| n, 7 <= w <= 13): exact ratio <= 2.4032 ({5,...,47}) < 3 => k <= 2;
--   k=1 dead; k=2 (n = 2phi(n)+1) is the stubborn literature band: ruled out by
--   Cohen-Hagis 1980 (omega >= 14 for any solution; NOT open access) -- accessible
--   route: BCF 2011 (open access, Eotvos PDF) style finite CRT case analysis, or
--   Renze's notebook (omega >= 15, not located). My same-class shortcut for the
--   5|n branch was FLAWED (the mod-5 sieve constrains only products, not single
--   classes) -- recorded so nobody re-derives it wrongly.
-- CORRECTION banked: 3-not|n omega=9 ratio is 2.1808 > 2 (NOT < 2 as first
-- estimated by hand); Band B ends at omega=6. omega=7 ratio 2.0380 > 2 already.

import Mathlib

namespace OMA.LehmerH1Kit

/-- Base product inequality: nonempty Finset of naturals >= 2: prod(p-1) <= prod(p) - 1. -/
lemma prod_pred_le {s : Finset ℕ} (hn : s.Nonempty) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, (p - 1)) ≤ (∏ p ∈ s, p) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hn; simp at hx
  | insert a s' ha ih =>
    have ha2 : 2 ≤ a := hs a (Finset.mem_insert_self a s')
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    by_cases hse : s' = ∅
    · subst hse; simp
    · have hs' : ∀ p ∈ s', 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hle : (∏ p ∈ s', (p - 1)) ≤ (∏ p ∈ s', p) - 1 :=
        ih (Finset.nonempty_iff_ne_empty.mpr hse) hs'
      have hPpos : 0 < ∏ p ∈ s', p :=
        Finset.prod_pos (fun p hp => by have := hs' p hp; omega)
      calc (a - 1) * (∏ p ∈ s', (p - 1))
          ≤ (a - 1) * ((∏ p ∈ s', p) - 1) := Nat.mul_le_mul (Nat.le_refl (a - 1)) hle
        _ = a * ((∏ p ∈ s', p) - 1) - ((∏ p ∈ s', p) - 1) := by
            rw [Nat.sub_mul, Nat.one_mul]
        _ = a * (∏ p ∈ s', p) - a - ((∏ p ∈ s', p) - 1) := by
            rw [Nat.mul_sub, Nat.mul_one]
        _ ≤ a * (∏ p ∈ s', p) - a := Nat.sub_le _ _
        _ ≤ a * (∏ p ∈ s', p) - 1 := Nat.sub_le_sub_left (by omega) _

/-- Strict version: at least two elements. -/
lemma prod_pred_lt {s : Finset ℕ} (hs : ∀ p ∈ s, 2 ≤ p) (hc : 2 ≤ s.card) :
    (∏ p ∈ s, (p - 1)) < (∏ p ∈ s, p) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty] at hc; omega
  | insert a s' ha ih =>
    have ha2 : 2 ≤ a := hs a (Finset.mem_insert_self a s')
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    by_cases hse : s' = ∅
    · subst hse; simp at hc
    · have hs' : ∀ p ∈ s', 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hle : (∏ p ∈ s', (p - 1)) ≤ (∏ p ∈ s', p) - 1 :=
        prod_pred_le (Finset.nonempty_iff_ne_empty.mpr hse) hs'
      have hPpos : 0 < ∏ p ∈ s', p :=
        Finset.prod_pos (fun p hp => by have := hs' p hp; omega)
      have hP1 : 1 ≤ ∏ p ∈ s', p := by omega
      have hmul : 2 ≤ a * (∏ p ∈ s', p) :=
        calc (2 : ℕ) = 2 * 1 := by norm_num
          _ ≤ a * (∏ p ∈ s', p) := Nat.mul_le_mul ha2 hP1
      have hle' : a ≤ a * (∏ p ∈ s', p) :=
        calc a = a * 1 := (Nat.mul_one a).symm
          _ ≤ a * (∏ p ∈ s', p) := Nat.mul_le_mul (Nat.le_refl a) hP1
      calc (a - 1) * (∏ p ∈ s', (p - 1))
          ≤ (a - 1) * ((∏ p ∈ s', p) - 1) := Nat.mul_le_mul (Nat.le_refl (a - 1)) hle
        _ = a * ((∏ p ∈ s', p) - 1) - ((∏ p ∈ s', p) - 1) := by
            rw [Nat.sub_mul, Nat.one_mul]
        _ = a * (∏ p ∈ s', p) - a - ((∏ p ∈ s', p) - 1) := by
            rw [Nat.mul_sub, Nat.mul_one]
        _ ≤ a * (∏ p ∈ s', p) - a := Nat.sub_le _ _
        _ < a * (∏ p ∈ s', p) - 1 := by omega

/-- Squarefree totient product identity (PROVED: Mathlib Euler product formula
    `Nat.totient_eq_div_primeFactors_mul` + `Nat.prod_primeFactors_of_squarefree`). -/
lemma totient_eq_prod_pred_of_squarefree {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
    Nat.div_self (Nat.pos_of_ne_zero hn), Nat.one_mul]

/-- Squarefree n = product of its prime factors (PROVED: `Nat.prod_primeFactors_of_squarefree`). -/
lemma prod_primeFactors_eq {n : ℕ} (hsq : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq

/-- Product lemma: a Finset of naturals each = 2 (mod 3) has prod (q - 1) = 1 (mod 3).
    (t374, PROVED standalone in t374_bandA_sieve.lean) -/
lemma prod_pred_mod3 {s : Finset ℕ} (h : ∀ q ∈ s, q % 3 = 2) :
    (∏ q ∈ s, (q - 1)) ≡ 1 [MOD 3] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Nat.ModEq.refl 1
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha]
    have ha2 : a % 3 = 2 := h a (Finset.mem_insert_self a s')
    have h1 : (a - 1) ≡ 1 [MOD 3] := by
      show (a - 1) % 3 = 1 % 3
      norm_num
      omega
    have hP : (∏ q ∈ s', (q - 1)) ≡ 1 [MOD 3] :=
      ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    have := Nat.ModEq.mul h1 hP
    simpa using this

/-- Band-A sieve (t374, PROVED): squarefree n with 3 | n, 3 <= n and
    n - 1 = k * phi(n) forces k = 1 (mod 3). Math record: phi = 2 * P with
    P = prod over primeFactors.erase 3 (mul_prod_erase); no q | n, q != 3 with
    q = 1 (mod 3) (else 3 | q-1 | P | phi | n-1 while 3 | n, so 3 | 1);
    hence all q = 2 (mod 3), P = 1 (mod 3), and 2k = k*phi = n-1 = 2 (mod 3). -/
lemma bandA_sieve {n k : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n) (h3 : 3 ∣ n)
    (hk : n - 1 = k * Nat.totient n) : k % 3 = 1 := by
  have hφ : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
      Nat.div_self (by omega : 0 < n), Nat.one_mul]
  have h3mem : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, h3, by omega⟩
  have hφS : Nat.totient n = 2 * ∏ q ∈ n.primeFactors.erase 3, (q - 1) := by
    rw [hφ, ← Finset.mul_prod_erase n.primeFactors (fun p => p - 1) h3mem]
  have hclass : ∀ q ∈ n.primeFactors.erase 3, q % 3 = 2 := by
    intro q hq
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have hq3 : q ≠ 3 := Finset.ne_of_mem_erase hq
    have hq2 : q % 3 ≠ 0 := by
      intro hz
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero hz
      rcases hqP.eq_one_or_self_of_dvd 3 h3q with h | h <;> omega
    have hmod : q % 3 = 1 ∨ q % 3 = 2 := by
      have := Nat.mod_lt q (by norm_num : 0 < 3)
      omega
    rcases hmod with h1 | h2
    · have hq1 : (q - 1) % 3 = 0 := by omega
      have h3dvd : 3 ∣ q - 1 := Nat.dvd_of_mod_eq_zero hq1
      have h3dvdP : 3 ∣ ∏ x ∈ n.primeFactors.erase 3, (x - 1) :=
        dvd_trans h3dvd (Finset.dvd_prod_of_mem (fun x => x - 1) hq)
      have h3dvdφ : 3 ∣ Nat.totient n := by
        rw [hφS]
        obtain ⟨u, hu⟩ := h3dvdP
        exact ⟨2 * u, by rw [hu]; ring⟩
      obtain ⟨t, ht⟩ := h3dvdφ
      obtain ⟨a, ha⟩ := h3
      have hcontra : n - 1 = 3 * (k * t) := by rw [hk, ht]; ring
      omega
    · exact h2
  have hPmodE : (∏ q ∈ n.primeFactors.erase 3, (q - 1)) ≡ 1 [MOD 3] :=
    prod_pred_mod3 hclass
  have hφE : Nat.totient n ≡ 2 [MOD 3] := by
    rw [hφS]
    have := Nat.ModEq.mul_left 2 hPmodE
    simpa using this
  have hkE : k * Nat.totient n ≡ n - 1 [MOD 3] := by
    rw [hk]
  have hn1E : n - 1 ≡ 2 [MOD 3] := by
    have h0 : n % 3 = 0 := by
      obtain ⟨a, ha⟩ := h3
      omega
    show (n - 1) % 3 = 2 % 3
    norm_num
    omega
  have hfinal : k * 2 ≡ 2 [MOD 3] :=
    (Nat.ModEq.mul_left k hφE).symm.trans (hkE.trans hn1E)
  have hcong : (k * 2) % 3 = 2 % 3 := hfinal
  have hfinal' : (k * 2) % 3 = 2 := by
    rw [hcong]
  omega

/-- k=1 engine: phi(n) = n - 1 impossible for squarefree n with >= 2 prime factors. -/
lemma engine {n : ℕ} (hn : 2 ≤ n) (hsq : Squarefree n) (hc : 2 ≤ n.primeFactors.card)
    (he : Nat.totient n = n - 1) : False := by
  have hφ : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) :=
    totient_eq_prod_pred_of_squarefree (by omega) hsq
  have hprod : ∏ p ∈ n.primeFactors, p = n := prod_primeFactors_eq hsq
  have hlt : ∏ p ∈ n.primeFactors, (p - 1) < n - 1 := by
    have h1 := prod_pred_lt (fun p hp => Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp)) hc
    have h2 : (∏ p ∈ n.primeFactors, p) - 1 = n - 1 := by rw [hprod]
    omega
  omega

/-- H1 skeleton: 4 <= omega <= 13, odd squarefree composite => (n-1) % phi(n) != 0.
    t374 state: totient identities PROVED (Mathlib Euler product), engine PROVED,
    Band-A mod-3 sieve PROVED (bandA_sieve). Remaining documented sorries: the
    three exact-ratio bounds (kbnd/kbnd3/kbnd2 - need sorted-prime product
    machinery) and Band-C k=2 (Cohen-Hagis 1980 band). -/
lemma h1_skeleton (n : ℕ) (hn3 : 3 ≤ n) (ho : Odd n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (hc4 : 4 ≤ n.primeFactors.card) (hc13 : n.primeFactors.card ≤ 13) :
    (n - 1) % Nat.totient n ≠ 0 := by
  intro hmod
  have hdvd : Nat.totient n ∣ n - 1 := Nat.dvd_of_mod_eq_zero hmod
  have engine' : Nat.totient n = n - 1 → False := engine (by omega) hsq (by omega)
  obtain ⟨k, hk⟩ := hdvd
  have hφpos : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
  have kpos : 1 ≤ k := by
    by_contra h; push Not at h
    have : k = 0 := by omega
    subst this; simp at hk; omega
  by_cases h3 : 3 ∣ n
  · -- BAND A (3 | n)
    have sieved : k % 3 = 1 := bandA_sieve hn3 hsq h3 (by rw [hk, mul_comm])
    have kbnd : n < 4 * Nat.totient n := by sorry -- exact ratio 3.5281 < 4 for 3|n, w<=13
    have klt4 : k < 4 := by
      by_contra hkc; push Not at hkc
      have h4 : 4 * Nat.totient n ≤ k * Nat.totient n := by gcongr
      have h5 : n - 1 ≥ 4 * Nat.totient n := by rw [hk, mul_comm]; exact h4
      omega
    have k1 : k = 1 := by omega
    exact engine' (by rw [hk, k1]; simp)
  · -- BANDS B/C (3 not| n)
    have kbnd3 : n < 3 * Nat.totient n := by sorry -- exact ratio 2.4032 < 3 for w<=13
    have klt3 : k < 3 := by
      by_contra hkc; push Not at hkc
      have h3' : 3 * Nat.totient n ≤ k * Nat.totient n := by gcongr
      have h5 : n - 1 ≥ 3 * Nat.totient n := by rw [hk, mul_comm]; exact h3'
      omega
    by_cases hc6 : n.primeFactors.card ≤ 6
    · -- BAND B (3 not| n, w <= 6)
      have kbnd2 : n < 2 * Nat.totient n := by sorry -- exact ratio 1.9493 < 2
      have klt2 : k < 2 := by
        by_contra hkc; push Not at hkc
        have h2' : 2 * Nat.totient n ≤ k * Nat.totient n := by gcongr
        have h5 : n - 1 ≥ 2 * Nat.totient n := by rw [hk, mul_comm]; exact h2'
        omega
      have k1 : k = 1 := by omega
      exact engine' (by rw [hk, k1]; simp)
    · -- BAND C (3 not| n, 7 <= w <= 13): k in {1,2}; k=1 dead; k=2 = literature band
      have : k = 1 ∨ k = 2 := by omega
      rcases this with h1 | h2
      · exact engine' (by rw [hk, h1]; simp)
      · -- k=2: n = 2*phi(n)+1 — ruled out by Cohen-Hagis 1980 (omega >= 14 for any
        -- solution); open-access route: BCF 2011 finite CRT case analysis. See header.
        sorry

end OMA.LehmerH1Kit
