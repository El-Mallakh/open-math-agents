-- probe_t384_kit.lean -- kit bridge lemma + large-prime test theorems (oeis-a215486 t19).
-- coprime_of_zmod_val_ne_one: transfers Nat coprimality from a small ZMod residue.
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

/-- Kit bridge: if a^k has ZMod p residue v (via .val) and the reduced residue
(if v = 0 then p-1 else v-1) is coprime to p, then a^k - 1 is coprime to p.
No primality of p is needed: gcd(a^k-1,p) = gcd((a^k-1) % p, p) by gcd_rec, and
(a^k-1) % p = (v + p - 1) % p computed in the v = 0 / v >= 1 split. -/
lemma coprime_of_zmod_val_ne_one (p a k v : ℕ) (hp : 1 < p) (ha : 1 ≤ a)
    (hval : ((a : ZMod p) ^ k).val = v)
    (hcop : Nat.Coprime (if v = 0 then p - 1 else v - 1) p) :
    Nat.Coprime (a ^ k - 1) p := by
  haveI : NeZero p := ⟨by omega⟩
  -- a^k % p = v
  have hres : a ^ k % p = v := by
    have h1 : ((a : ZMod p) ^ k) = ((a ^ k : ℕ) : ZMod p) := by rw [Nat.cast_pow]
    rw [h1] at hval
    rwa [ZMod.val_natCast] at hval
  have h1 : 1 ≤ a ^ k := Nat.one_le_pow _ _ ha
  have hmod : (a ^ k - 1) % p = (if v = 0 then p - 1 else v - 1) := by
    by_cases hv0 : v = 0
    · -- v = 0: p ∣ a^k, a^k = p * s with s ≥ 1
      rw [if_pos hv0]
      rw [hv0] at hres
      have hdvd : p ∣ a ^ k := Nat.dvd_of_mod_eq_zero hres
      obtain ⟨s, hs⟩ := hdvd
      have hs0 : s ≠ 0 := by rintro rfl; simp at hs; omega
      have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hs1  -- s = 1 + t
      have hsub : s - 1 = t := by rw [ht]; omega
      have hpt : p * s = p + p * t := by rw [ht]; ring
      have key : a ^ k - 1 = p * (s - 1) + (p - 1) := by
        have h2 : p * (s - 1) = p * t := by rw [hsub]
        omega
      rw [key, Nat.add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : p - 1 < p)]
    · -- v ≠ 0: a^k = p * (a^k / p) + v, v ≥ 1
      rw [if_neg hv0]
      have hlt : v < p := by rw [← hres]; exact Nat.mod_lt _ (by omega)
      have hv1 : 1 ≤ v := by omega
      have hs : a ^ k = p * (a ^ k / p) + v := by
        have hdm : p * (a ^ k / p) + a ^ k % p = a ^ k := Nat.div_add_mod _ _
        rw [hres] at hdm
        omega
      have key : a ^ k - 1 = p * (a ^ k / p) + (v - 1) := by omega
      rw [key, Nat.add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : v - 1 < p)]
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  rw [Nat.gcd_comm, Nat.gcd_rec, hmod]
  exact hcop

-- ===== tests =====
theorem primeP8846882400486017455380964652337821473 : Nat.Prime 8846882400486017455380964652337821473 := by
  refine prime_of_pocklington 8846882400486017455380964652337821473 5 (by omega) ?_ ?_
  · exact (ZMod.natCast_eq_natCast_iff _ _ 8846882400486017455380964652337821473).mp (by rw [Nat.cast_pow, Nat.cast_one]; native_decide)
  · intro q hq hq'
    have hq2 : 2 ≤ q := hq'.two_le
    have hfac : q ∣ ((((2 : ℕ) ^ 5 * 3) * 3226492703761) * 28561981528004408409187) := by
      have hN : ((((2 : ℕ) ^ 5 * 3) * 3226492703761) * 28561981528004408409187) = 8846882400486017455380964652337821472 := by norm_num
      rw [hN]; exact hq
    rcases hq'.dvd_mul.mp hfac with h | h
    ·
      rcases hq'.dvd_mul.mp h with h | h
      ·
        rcases hq'.dvd_mul.mp h with h | h
        ·
          have hqi : q ∣ 2 := hq'.dvd_of_dvd_pow h
          have hq1 : q = 2 := by
            have := (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 8846882400486017455380964652337821473 5 ((8846882400486017455380964652337821473 - 1) / 2) 8846882400486017455380964652337821472 (by omega) (by omega) (by native_decide) (by native_decide)
        ·
          have hqi : q ∣ 3 := h
          have hq1 : q = 3 := by
            have := (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 8846882400486017455380964652337821473 5 ((8846882400486017455380964652337821473 - 1) / 3) 6803182307327905068850368969968683371 (by omega) (by omega) (by native_decide) (by native_decide)
      ·
        have hqi : q ∣ 3226492703761 := h
        have hq1 : q = 3226492703761 := by
          have := (by norm_num : Nat.Prime 3226492703761).eq_one_or_self_of_dvd q hqi
          rcases this with h' | h' <;> omega
        subst hq1
        exact coprime_of_zmod_val_ne_one 8846882400486017455380964652337821473 5 ((8846882400486017455380964652337821473 - 1) / 3226492703761) 304638601038515974244635401100229720 (by omega) (by omega) (by native_decide) (by native_decide)
    ·
      have hqi : q ∣ 28561981528004408409187 := h
      have hq1 : q = 28561981528004408409187 := by
        have := (by norm_num : Nat.Prime 28561981528004408409187).eq_one_or_self_of_dvd q hqi
        rcases this with h' | h' <;> omega
      subst hq1
      exact coprime_of_zmod_val_ne_one 8846882400486017455380964652337821473 5 ((8846882400486017455380964652337821473 - 1) / 28561981528004408409187) 436307535934498279256298074181472385 (by omega) (by omega) (by native_decide) (by native_decide)

theorem primeP2197840784473 : Nat.Prime 2197840784473 := by
  refine prime_of_pocklington 2197840784473 7 (by omega) ?_ ?_
  · exact (ZMod.natCast_eq_natCast_iff _ _ 2197840784473).mp (by rw [Nat.cast_pow, Nat.cast_one]; native_decide)
  · intro q hq hq'
    have hq2 : 2 ≤ q := hq'.two_le
    have hfac : q ∣ (((((2 : ℕ) ^ 3 * 3 ^ 3) * 41 ^ 2) * 677) * 8941) := by
      have hN : (((((2 : ℕ) ^ 3 * 3 ^ 3) * 41 ^ 2) * 677) * 8941) = 2197840784472 := by norm_num
      rw [hN]; exact hq
    rcases hq'.dvd_mul.mp hfac with h | h
    ·
      rcases hq'.dvd_mul.mp h with h | h
      ·
        rcases hq'.dvd_mul.mp h with h | h
        ·
          rcases hq'.dvd_mul.mp h with h | h
          ·
            have hqi : q ∣ 2 := hq'.dvd_of_dvd_pow h
            have hq1 : q = 2 := by
              have := (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hqi
              rcases this with h' | h' <;> omega
            subst hq1
            exact coprime_of_zmod_val_ne_one 2197840784473 7 ((2197840784473 - 1) / 2) 2197840784472 (by omega) (by omega) (by native_decide) (by native_decide)
          ·
            have hqi : q ∣ 3 := hq'.dvd_of_dvd_pow h
            have hq1 : q = 3 := by
              have := (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hqi
              rcases this with h' | h' <;> omega
            subst hq1
            exact coprime_of_zmod_val_ne_one 2197840784473 7 ((2197840784473 - 1) / 3) 2102694496142 (by omega) (by omega) (by native_decide) (by native_decide)
        ·
          have hqi : q ∣ 41 := hq'.dvd_of_dvd_pow h
          have hq1 : q = 41 := by
            have := (by norm_num : Nat.Prime 41).eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 2197840784473 7 ((2197840784473 - 1) / 41) 1277549812914 (by omega) (by omega) (by native_decide) (by native_decide)
      ·
        have hqi : q ∣ 677 := h
        have hq1 : q = 677 := by
          have := (by norm_num : Nat.Prime 677).eq_one_or_self_of_dvd q hqi
          rcases this with h' | h' <;> omega
        subst hq1
        exact coprime_of_zmod_val_ne_one 2197840784473 7 ((2197840784473 - 1) / 677) 2175214931985 (by omega) (by omega) (by native_decide) (by native_decide)
    ·
      have hqi : q ∣ 8941 := h
      have hq1 : q = 8941 := by
        have := (by norm_num : Nat.Prime 8941).eq_one_or_self_of_dvd q hqi
        rcases this with h' | h' <;> omega
      subst hq1
      exact coprime_of_zmod_val_ne_one 2197840784473 7 ((2197840784473 - 1) / 8941) 2192544302261 (by omega) (by omega) (by native_decide) (by native_decide)

theorem primeP5641 : Nat.Prime 5641 := by
  refine prime_of_pocklington 5641 14 (by omega) ?_ ?_
  · exact (ZMod.natCast_eq_natCast_iff _ _ 5641).mp (by rw [Nat.cast_pow, Nat.cast_one]; native_decide)
  · intro q hq hq'
    have hq2 : 2 ≤ q := hq'.two_le
    have hfac : q ∣ ((((2 : ℕ) ^ 3 * 3) * 5) * 47) := by
      have hN : ((((2 : ℕ) ^ 3 * 3) * 5) * 47) = 5640 := by norm_num
      rw [hN]; exact hq
    rcases hq'.dvd_mul.mp hfac with h | h
    ·
      rcases hq'.dvd_mul.mp h with h | h
      ·
        rcases hq'.dvd_mul.mp h with h | h
        ·
          have hqi : q ∣ 2 := hq'.dvd_of_dvd_pow h
          have hq1 : q = 2 := by
            have := (by norm_num : Nat.Prime 2).eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 5641 14 ((5641 - 1) / 2) 5640 (by omega) (by omega) (by native_decide) (by native_decide)
        ·
          have hqi : q ∣ 3 := h
          have hq1 : q = 3 := by
            have := (by norm_num : Nat.Prime 3).eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 5641 14 ((5641 - 1) / 3) 3596 (by omega) (by omega) (by native_decide) (by native_decide)
      ·
        have hqi : q ∣ 5 := h
        have hq1 : q = 5 := by
          have := (by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd q hqi
          rcases this with h' | h' <;> omega
        subst hq1
        exact coprime_of_zmod_val_ne_one 5641 14 ((5641 - 1) / 5) 781 (by omega) (by omega) (by native_decide) (by native_decide)
    ·
      have hqi : q ∣ 47 := h
      have hq1 : q = 47 := by
        have := (by norm_num : Nat.Prime 47).eq_one_or_self_of_dvd q hqi
        rcases this with h' | h' <;> omega
      subst hq1
      exact coprime_of_zmod_val_ne_one 5641 14 ((5641 - 1) / 47) 486 (by omega) (by omega) (by native_decide) (by native_decide)

