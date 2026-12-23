-- probe_t383_pocklington.lean -- one-time Pocklington criterion for oeis-a215486 t18.
-- Mathlib v4.33.1. Target: RC=0, zero warnings (besides docstring/lint noise).
import Mathlib

set_option linter.style.haveILetI false

open Nat ZMod

/-- Nat dance helper: r ∣ k-1 and r ∣ k with k ≥ 1 and 2 ≤ r is impossible. -/
private lemma aux_false_of_dvd_sub {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (h1 : r ∣ k - 1) (h2 : r ∣ k) : False := by
  obtain ⟨t, ht⟩ := h1
  obtain ⟨s, hs⟩ := h2
  have hst : r * t + 1 = r * s := by rw [← ht, Nat.sub_add_cancel hk, hs]
  have hts : t < s := by
    have h1' : r * t < r * s := by
      rw [← hst]
      exact Nat.lt_succ_self (r * t)
    exact Nat.lt_of_mul_lt_mul_left h1'
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hts
  -- hj : s = t + j + 1
  have h3 : r * j + r = 1 := by
    have hmul : r * s = r * t + r * j + r := by rw [hj]; ring
    omega
  have hle : r ≤ r * j + r := Nat.le_add_left r (r * j)
  omega

/-- Number theory core: d ∣ n and no prime q ∣ n has d ∣ n/q forces n = d. -/
private lemma aux_eq_of_dvd_not_dvd_div (d n : ℕ) (hd : d ∣ n)
    (h : ∀ q, q ∣ n → Nat.Prime q → ¬ d ∣ n / q) : n = d := by
  obtain ⟨m, hm⟩ := hd
  by_cases hm1 : m = 1
  · subst hm1; simp at hm; exact hm
  · obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
    have hqn : q ∣ n := by rw [hm]; exact dvd_mul_of_dvd_right hqm d
    obtain ⟨k, hk⟩ := hqm
    have hdiv : n / q = d * k := by
      rw [hm, hk]
      exact Nat.div_eq_of_eq_mul_left (Nat.Prime.pos hq) (by ring : d * (q * k) = d * k * q)
    exact False.elim (h q hqn hq (by rw [hdiv]; exact dvd_mul_right d k))

/-- Pocklington's criterion: a^(p-1) ≡ 1 [MOD p] and gcd(a^((p-1)/q)-1, p) = 1
for every prime q ∣ p-1 forces p prime. -/
theorem prime_of_pocklington (p a : ℕ) (hp : 1 < p)
    (h1 : a ^ (p - 1) ≡ 1 [MOD p])
    (h2 : ∀ q, q ∣ p - 1 → Nat.Prime q → Nat.Coprime (a ^ ((p - 1) / q) - 1) p) :
    Nat.Prime p := by
  -- a ≥ 1 (else 0 ≡ 1 [MOD p], impossible for p ≥ 2)
  have ha1 : 1 ≤ a := by
    by_contra h
    have h0 : a = 0 := by omega
    subst h0
    have : (0 : ℕ) ^ (p - 1) % p = 1 % p := h1
    rw [Nat.zero_pow (by omega : 0 < p - 1)] at this
    have hmod : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
    rw [Nat.zero_mod] at this
    omega
  have hge : 1 ≤ a ^ (p - 1) := Nat.one_le_pow _ _ ha1
  -- p ∣ a^(p-1) - 1
  have h1d : p ∣ a ^ (p - 1) - 1 := (Nat.modEq_iff_dvd' hge).mp h1.symm
  -- assume p composite; take prime factor r < p
  by_contra hnp
  obtain ⟨r, hr, hrp⟩ := Nat.exists_prime_and_dvd (by omega : p ≠ 1)
  have hr2 : 2 ≤ r := hr.two_le
  have hrp' : r ≠ p := fun h => hnp (h ▸ hr)
  have hrlt : r < p := Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) hrp) hrp'
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : NeZero r := ⟨hr.ne_zero⟩
  -- ¬ r ∣ a (via r ∣ p ∣ a^(p-1)-1 and r ∣ a^(p-1))
  have hra : ¬ r ∣ a := fun h => aux_false_of_dvd_sub hr.two_le hge
    (dvd_trans hrp h1d) (dvd_pow h (by omega : p - 1 ≠ 0))
  -- (a : ZMod r) is a unit and (a)^(p-1) = 1 there
  have huz : (a : ZMod r) ≠ 0 := by
    intro hz
    rw [← Nat.cast_zero] at hz
    exact hra (Nat.modEq_zero_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff a 0 r).mp hz))
  have hpow1 : (a : ZMod r) ^ (p - 1) = 1 := by
    have hr1d : r ∣ a ^ (p - 1) - 1 := dvd_trans hrp h1d
    have hcong : a ^ (p - 1) ≡ 1 [MOD r] := ((Nat.modEq_iff_dvd' hge).mpr hr1d).symm
    have hcast : ((a ^ (p - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff _ _ r).mpr hcong
    simpa using hcast
  -- orderOf u ∣ p-1 and ∣ r-1
  let u : (ZMod r)ˣ := Units.mk0 (a : ZMod r) huz
  have hu1 : u ^ (p - 1) = 1 := by
    apply Units.ext
    simpa [u] using hpow1
  have hord1 : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu1
  have hcard : Fintype.card (ZMod r)ˣ = r - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hr]
  have hord2 : orderOf u ∣ r - 1 := by
    have := orderOf_dvd_card (x := u)
    rwa [hcard] at this
  have hodl : orderOf u ≤ r - 1 := Nat.le_of_dvd (by omega) hord2
  -- for every prime q ∣ p-1: ¬ orderOf u ∣ (p-1)/q
  have hno : ∀ q, q ∣ p - 1 → Nat.Prime q → ¬ orderOf u ∣ (p - 1) / q := by
    intro q hq hq' hd
    have hp2 : (u : ZMod r) ^ ((p - 1) / q) = 1 := by
      have h1 : u ^ ((p - 1) / q) = 1 := (orderOf_dvd_iff_pow_eq_one).mp hd
      have := congrArg (fun x : (ZMod r)ˣ => (x : ZMod r)) h1
      simpa [u] using this
    have hpa2 : (a : ZMod r) ^ ((p - 1) / q) = 1 := by simpa [u] using hp2
    have hrdvd : r ∣ a ^ ((p - 1) / q) - 1 := by
      have hcast : ((a ^ ((p - 1) / q) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by
        rw [Nat.cast_pow, Nat.cast_one]
        exact hpa2
      have hcong : a ^ ((p - 1) / q) ≡ 1 [MOD r] :=
        (ZMod.natCast_eq_natCast_iff _ _ r).mp hcast
      exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha1)).mp hcong.symm
    have hcop : Nat.Coprime (a ^ ((p - 1) / q) - 1) p := h2 q hq hq'
    rw [Nat.coprime_iff_gcd_eq_one] at hcop
    have hr1 : r ∣ 1 := hcop ▸ Nat.dvd_gcd hrdvd hrp
    have := Nat.le_of_dvd (by omega) hr1
    omega
  -- maximality: p-1 = orderOf u, but orderOf u ≤ r-1 < p-1
  have hN : p - 1 = orderOf u :=
    aux_eq_of_dvd_not_dvd_div (orderOf u) (p - 1) hord1 hno
  have hlt : r - 1 < p - 1 := by omega
  omega

-- ===== mini end-to-end (t18): p = 5641 (needs composite base 14), full generator pattern =====
-- 5640 = 2^3 * 3 * 5 * 47; base 14; per-factor coprime checks are small-literal native_decide.
example : Nat.Prime 5641 := by
  refine prime_of_pocklington 5641 14 (by omega) ?hcong ?hcop
  · exact (ZMod.natCast_eq_natCast_iff _ _ 5641).mp (by
      rw [Nat.cast_pow, Nat.cast_one]
      native_decide)
  · intro q hq hq'
    have hfac : q ∣ ((2 ^ 3 * 3) * 5) * 47 := by
      have h5640 : ((2 : ℕ) ^ 3 * 3) * 5 * 47 = 5640 := by norm_num
      rw [h5640]; exact hq
    have hq2 : 2 ≤ q := hq'.two_le
    rcases hq'.dvd_mul.mp hfac with h | h
    · rcases hq'.dvd_mul.mp h with h | h
      · rcases hq'.dvd_mul.mp h with h | h
        · -- q ∣ 2^3
          have h2 : q ∣ 2 := hq'.dvd_of_dvd_pow h
          have hq1 : q = 2 := by
            have := (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q h2
            rcases this with h' | h' <;> omega
          subst hq1; native_decide
        · -- q ∣ 3
          have hq1 : q = 3 := by
            have := (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q h
            rcases this with h' | h' <;> omega
          subst hq1; native_decide
      · -- q ∣ 5
        have hq1 : q = 5 := by
          have := (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q h
          rcases this with h' | h' <;> omega
        subst hq1; native_decide
    · -- q ∣ 47
      have hq1 : q = 47 := by
        have := (by norm_num : Nat.Prime 47).eq_one_or_self_of_dvd q h
        rcases this with h' | h' <;> omega
      subst hq1; native_decide
