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
theorem primeP626914899966115758391437036376061743 : Nat.Prime 626914899966115758391437036376061743 := by
  have hall : (3 : ZMod 626914899966115758391437036376061743) ^ (626914899966115758391437036376061743 - 1) = 1
      ∧ ((3 : ZMod 626914899966115758391437036376061743) ^ ((626914899966115758391437036376061743 - 1) / 2)).val = 626914899966115758391437036376061742
      ∧ Nat.Coprime (if 626914899966115758391437036376061742 = 0 then 626914899966115758391437036376061743 - 1 else 626914899966115758391437036376061742 - 1) 626914899966115758391437036376061743
      ∧ Nat.Prime 2
      ∧ ((3 : ZMod 626914899966115758391437036376061743) ^ ((626914899966115758391437036376061743 - 1) / 3)).val = 71167493171202648435999136432829138
      ∧ Nat.Coprime (if 71167493171202648435999136432829138 = 0 then 626914899966115758391437036376061743 - 1 else 71167493171202648435999136432829138 - 1) 626914899966115758391437036376061743
      ∧ Nat.Prime 3
      ∧ ((3 : ZMod 626914899966115758391437036376061743) ^ ((626914899966115758391437036376061743 - 1) / 7)).val = 107831398017638454212289637818786283
      ∧ Nat.Coprime (if 107831398017638454212289637818786283 = 0 then 626914899966115758391437036376061743 - 1 else 107831398017638454212289637818786283 - 1) 626914899966115758391437036376061743
      ∧ Nat.Prime 7
      ∧ ((3 : ZMod 626914899966115758391437036376061743) ^ ((626914899966115758391437036376061743 - 1) / 29)).val = 270821509192742901112153257904848632
      ∧ Nat.Coprime (if 270821509192742901112153257904848632 = 0 then 626914899966115758391437036376061743 - 1 else 270821509192742901112153257904848632 - 1) 626914899966115758391437036376061743
      ∧ Nat.Prime 29
      ∧ ((3 : ZMod 626914899966115758391437036376061743) ^ ((626914899966115758391437036376061743 - 1) / 521)).val = 13152664889067999683452002855648803
      ∧ Nat.Coprime (if 13152664889067999683452002855648803 = 0 then 626914899966115758391437036376061743 - 1 else 13152664889067999683452002855648803 - 1) 626914899966115758391437036376061743
      ∧ Nat.Prime 521
      ∧ ((3 : ZMod 626914899966115758391437036376061743) ^ ((626914899966115758391437036376061743 - 1) / 7741)).val = 376881972167779844234789703632149957
      ∧ Nat.Coprime (if 376881972167779844234789703632149957 = 0 then 626914899966115758391437036376061743 - 1 else 376881972167779844234789703632149957 - 1) 626914899966115758391437036376061743
      ∧ Nat.Prime 7741
      ∧ ((3 : ZMod 626914899966115758391437036376061743) ^ ((626914899966115758391437036376061743 - 1) / 70663)).val = 166958288293341124235619702518660432
      ∧ Nat.Coprime (if 166958288293341124235619702518660432 = 0 then 626914899966115758391437036376061743 - 1 else 166958288293341124235619702518660432 - 1) 626914899966115758391437036376061743
      ∧ Nat.Prime 70663
      ∧ ((3 : ZMod 626914899966115758391437036376061743) ^ ((626914899966115758391437036376061743 - 1) / 1577599)).val = 266489301739687721982354819970097468
      ∧ Nat.Coprime (if 266489301739687721982354819970097468 = 0 then 626914899966115758391437036376061743 - 1 else 266489301739687721982354819970097468 - 1) 626914899966115758391437036376061743
      ∧ Nat.Prime 1577599
      ∧ ((3 : ZMod 626914899966115758391437036376061743) ^ ((626914899966115758391437036376061743 - 1) / 3499759)).val = 319085698685869202318820312821754288
      ∧ Nat.Coprime (if 319085698685869202318820312821754288 = 0 then 626914899966115758391437036376061743 - 1 else 319085698685869202318820312821754288 - 1) 626914899966115758391437036376061743
      ∧ Nat.Prime 3499759
      ∧ ((3 : ZMod 626914899966115758391437036376061743) ^ ((626914899966115758391437036376061743 - 1) / 327114413)).val = 130968915924977660234475924683544580
      ∧ Nat.Coprime (if 130968915924977660234475924683544580 = 0 then 626914899966115758391437036376061743 - 1 else 130968915924977660234475924683544580 - 1) 626914899966115758391437036376061743
      ∧ Nat.Prime 327114413
      := by native_decide
  rcases hall with ⟨hc, hv2, hp2, hr2, hv3, hp3, hr3, hv7, hp7, hr7, hv29, hp29, hr29, hv521, hp521, hr521, hv7741, hp7741, hr7741, hv70663, hp70663, hr70663, hv1577599, hp1577599, hr1577599, hv3499759, hp3499759, hr3499759, hv327114413, hp327114413, hr327114413⟩
  refine prime_of_pocklington 626914899966115758391437036376061743 3 (by omega) ?_ ?_
  · exact (ZMod.natCast_eq_natCast_iff _ _ 626914899966115758391437036376061743).mp (by rw [Nat.cast_pow, Nat.cast_one]; exact hc)
  · intro q hq hq'
    have hq2 : 2 ≤ q := hq'.two_le
    have hfac : q ∣ ((((((((((2 : ℕ) * 3) * 7) * 29) * 521) * 7741) * 70663) * 1577599) * 3499759) * 327114413) := by
      have hN : ((((((((((2 : ℕ) * 3) * 7) * 29) * 521) * 7741) * 70663) * 1577599) * 3499759) * 327114413) = 626914899966115758391437036376061742 := by norm_num
      rw [hN]; exact hq
    rcases hq'.dvd_mul.mp hfac with h | h
    ·
      rcases hq'.dvd_mul.mp h with h | h
      ·
        rcases hq'.dvd_mul.mp h with h | h
        ·
          rcases hq'.dvd_mul.mp h with h | h
          ·
            rcases hq'.dvd_mul.mp h with h | h
            ·
              rcases hq'.dvd_mul.mp h with h | h
              ·
                rcases hq'.dvd_mul.mp h with h | h
                ·
                  rcases hq'.dvd_mul.mp h with h | h
                  ·
                    rcases hq'.dvd_mul.mp h with h | h
                    ·
                      have hqi : q ∣ 2 := h
                      have hpr : Nat.Prime 2 := hr2
                      have hq1 : q = 2 := by
                        have := hpr.eq_one_or_self_of_dvd q hqi
                        rcases this with h' | h' <;> omega
                      subst hq1
                      exact coprime_of_zmod_val_ne_one 626914899966115758391437036376061743 3 ((626914899966115758391437036376061743 - 1) / 2) 626914899966115758391437036376061742 (by omega) (by omega) hv2 hp2
                    ·
                      have hqi : q ∣ 3 := h
                      have hpr : Nat.Prime 3 := hr3
                      have hq1 : q = 3 := by
                        have := hpr.eq_one_or_self_of_dvd q hqi
                        rcases this with h' | h' <;> omega
                      subst hq1
                      exact coprime_of_zmod_val_ne_one 626914899966115758391437036376061743 3 ((626914899966115758391437036376061743 - 1) / 3) 71167493171202648435999136432829138 (by omega) (by omega) hv3 hp3
                  ·
                    have hqi : q ∣ 7 := h
                    have hpr : Nat.Prime 7 := hr7
                    have hq1 : q = 7 := by
                      have := hpr.eq_one_or_self_of_dvd q hqi
                      rcases this with h' | h' <;> omega
                    subst hq1
                    exact coprime_of_zmod_val_ne_one 626914899966115758391437036376061743 3 ((626914899966115758391437036376061743 - 1) / 7) 107831398017638454212289637818786283 (by omega) (by omega) hv7 hp7
                ·
                  have hqi : q ∣ 29 := h
                  have hpr : Nat.Prime 29 := hr29
                  have hq1 : q = 29 := by
                    have := hpr.eq_one_or_self_of_dvd q hqi
                    rcases this with h' | h' <;> omega
                  subst hq1
                  exact coprime_of_zmod_val_ne_one 626914899966115758391437036376061743 3 ((626914899966115758391437036376061743 - 1) / 29) 270821509192742901112153257904848632 (by omega) (by omega) hv29 hp29
              ·
                have hqi : q ∣ 521 := h
                have hpr : Nat.Prime 521 := hr521
                have hq1 : q = 521 := by
                  have := hpr.eq_one_or_self_of_dvd q hqi
                  rcases this with h' | h' <;> omega
                subst hq1
                exact coprime_of_zmod_val_ne_one 626914899966115758391437036376061743 3 ((626914899966115758391437036376061743 - 1) / 521) 13152664889067999683452002855648803 (by omega) (by omega) hv521 hp521
            ·
              have hqi : q ∣ 7741 := h
              have hpr : Nat.Prime 7741 := hr7741
              have hq1 : q = 7741 := by
                have := hpr.eq_one_or_self_of_dvd q hqi
                rcases this with h' | h' <;> omega
              subst hq1
              exact coprime_of_zmod_val_ne_one 626914899966115758391437036376061743 3 ((626914899966115758391437036376061743 - 1) / 7741) 376881972167779844234789703632149957 (by omega) (by omega) hv7741 hp7741
          ·
            have hqi : q ∣ 70663 := h
            have hpr : Nat.Prime 70663 := hr70663
            have hq1 : q = 70663 := by
              have := hpr.eq_one_or_self_of_dvd q hqi
              rcases this with h' | h' <;> omega
            subst hq1
            exact coprime_of_zmod_val_ne_one 626914899966115758391437036376061743 3 ((626914899966115758391437036376061743 - 1) / 70663) 166958288293341124235619702518660432 (by omega) (by omega) hv70663 hp70663
        ·
          have hqi : q ∣ 1577599 := h
          have hpr : Nat.Prime 1577599 := hr1577599
          have hq1 : q = 1577599 := by
            have := hpr.eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 626914899966115758391437036376061743 3 ((626914899966115758391437036376061743 - 1) / 1577599) 266489301739687721982354819970097468 (by omega) (by omega) hv1577599 hp1577599
      ·
        have hqi : q ∣ 3499759 := h
        have hpr : Nat.Prime 3499759 := hr3499759
        have hq1 : q = 3499759 := by
          have := hpr.eq_one_or_self_of_dvd q hqi
          rcases this with h' | h' <;> omega
        subst hq1
        exact coprime_of_zmod_val_ne_one 626914899966115758391437036376061743 3 ((626914899966115758391437036376061743 - 1) / 3499759) 319085698685869202318820312821754288 (by omega) (by omega) hv3499759 hp3499759
    ·
      have hqi : q ∣ 327114413 := h
      have hpr : Nat.Prime 327114413 := hr327114413
      have hq1 : q = 327114413 := by
        have := hpr.eq_one_or_self_of_dvd q hqi
        rcases this with h' | h' <;> omega
      subst hq1
      exact coprime_of_zmod_val_ne_one 626914899966115758391437036376061743 3 ((626914899966115758391437036376061743 - 1) / 327114413) 130968915924977660234475924683544580 (by omega) (by omega) hv327114413 hp327114413

private theorem depP13443719599 : Nat.Prime 13443719599 := by
  have hall : (3 : ZMod 13443719599) ^ (13443719599 - 1) = 1
      ∧ ((3 : ZMod 13443719599) ^ ((13443719599 - 1) / 2)).val = 13443719598
      ∧ Nat.Coprime (if 13443719598 = 0 then 13443719599 - 1 else 13443719598 - 1) 13443719599
      ∧ Nat.Prime 2
      ∧ ((3 : ZMod 13443719599) ^ ((13443719599 - 1) / 3)).val = 8058844157
      ∧ Nat.Coprime (if 8058844157 = 0 then 13443719599 - 1 else 8058844157 - 1) 13443719599
      ∧ Nat.Prime 3
      ∧ ((3 : ZMod 13443719599) ^ ((13443719599 - 1) / 746873311)).val = 387420489
      ∧ Nat.Coprime (if 387420489 = 0 then 13443719599 - 1 else 387420489 - 1) 13443719599
      ∧ Nat.Prime 746873311
      := by native_decide
  rcases hall with ⟨hc, hv2, hp2, hr2, hv3, hp3, hr3, hv746873311, hp746873311, hr746873311⟩
  refine prime_of_pocklington 13443719599 3 (by omega) ?_ ?_
  · exact (ZMod.natCast_eq_natCast_iff _ _ 13443719599).mp (by rw [Nat.cast_pow, Nat.cast_one]; exact hc)
  · intro q hq hq'
    have hq2 : 2 ≤ q := hq'.two_le
    have hfac : q ∣ (((2 : ℕ) * 3 ^ 2) * 746873311) := by
      have hN : (((2 : ℕ) * 3 ^ 2) * 746873311) = 13443719598 := by norm_num
      rw [hN]; exact hq
    rcases hq'.dvd_mul.mp hfac with h | h
    ·
      rcases hq'.dvd_mul.mp h with h | h
      ·
        have hqi : q ∣ 2 := h
        have hpr : Nat.Prime 2 := hr2
        have hq1 : q = 2 := by
          have := hpr.eq_one_or_self_of_dvd q hqi
          rcases this with h' | h' <;> omega
        subst hq1
        exact coprime_of_zmod_val_ne_one 13443719599 3 ((13443719599 - 1) / 2) 13443719598 (by omega) (by omega) hv2 hp2
      ·
        have hqi : q ∣ 3 := hq'.dvd_of_dvd_pow h
        have hpr : Nat.Prime 3 := hr3
        have hq1 : q = 3 := by
          have := hpr.eq_one_or_self_of_dvd q hqi
          rcases this with h' | h' <;> omega
        subst hq1
        exact coprime_of_zmod_val_ne_one 13443719599 3 ((13443719599 - 1) / 3) 8058844157 (by omega) (by omega) hv3 hp3
    ·
      have hqi : q ∣ 746873311 := h
      have hpr : Nat.Prime 746873311 := hr746873311
      have hq1 : q = 746873311 := by
        have := hpr.eq_one_or_self_of_dvd q hqi
        rcases this with h' | h' <;> omega
      subst hq1
      exact coprime_of_zmod_val_ne_one 13443719599 3 ((13443719599 - 1) / 746873311) 387420489 (by omega) (by omega) hv746873311 hp746873311

private theorem depP71258530139 : Nat.Prime 71258530139 := by
  have hall : (2 : ZMod 71258530139) ^ (71258530139 - 1) = 1
      ∧ ((2 : ZMod 71258530139) ^ ((71258530139 - 1) / 2)).val = 71258530138
      ∧ Nat.Coprime (if 71258530138 = 0 then 71258530139 - 1 else 71258530138 - 1) 71258530139
      ∧ Nat.Prime 2
      ∧ ((2 : ZMod 71258530139) ^ ((71258530139 - 1) / 89)).val = 33888949750
      ∧ Nat.Coprime (if 33888949750 = 0 then 71258530139 - 1 else 33888949750 - 1) 71258530139
      ∧ Nat.Prime 89
      ∧ ((2 : ZMod 71258530139) ^ ((71258530139 - 1) / 1049)).val = 25621389897
      ∧ Nat.Coprime (if 25621389897 = 0 then 71258530139 - 1 else 25621389897 - 1) 71258530139
      ∧ Nat.Prime 1049
      ∧ ((2 : ZMod 71258530139) ^ ((71258530139 - 1) / 381629)).val = 57456691466
      ∧ Nat.Coprime (if 57456691466 = 0 then 71258530139 - 1 else 57456691466 - 1) 71258530139
      ∧ Nat.Prime 381629
      := by native_decide
  rcases hall with ⟨hc, hv2, hp2, hr2, hv89, hp89, hr89, hv1049, hp1049, hr1049, hv381629, hp381629, hr381629⟩
  refine prime_of_pocklington 71258530139 2 (by omega) ?_ ?_
  · exact (ZMod.natCast_eq_natCast_iff _ _ 71258530139).mp (by rw [Nat.cast_pow, Nat.cast_one]; exact hc)
  · intro q hq hq'
    have hq2 : 2 ≤ q := hq'.two_le
    have hfac : q ∣ ((((2 : ℕ) * 89) * 1049) * 381629) := by
      have hN : ((((2 : ℕ) * 89) * 1049) * 381629) = 71258530138 := by norm_num
      rw [hN]; exact hq
    rcases hq'.dvd_mul.mp hfac with h | h
    ·
      rcases hq'.dvd_mul.mp h with h | h
      ·
        rcases hq'.dvd_mul.mp h with h | h
        ·
          have hqi : q ∣ 2 := h
          have hpr : Nat.Prime 2 := hr2
          have hq1 : q = 2 := by
            have := hpr.eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 71258530139 2 ((71258530139 - 1) / 2) 71258530138 (by omega) (by omega) hv2 hp2
        ·
          have hqi : q ∣ 89 := h
          have hpr : Nat.Prime 89 := hr89
          have hq1 : q = 89 := by
            have := hpr.eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 71258530139 2 ((71258530139 - 1) / 89) 33888949750 (by omega) (by omega) hv89 hp89
      ·
        have hqi : q ∣ 1049 := h
        have hpr : Nat.Prime 1049 := hr1049
        have hq1 : q = 1049 := by
          have := hpr.eq_one_or_self_of_dvd q hqi
          rcases this with h' | h' <;> omega
        subst hq1
        exact coprime_of_zmod_val_ne_one 71258530139 2 ((71258530139 - 1) / 1049) 25621389897 (by omega) (by omega) hv1049 hp1049
    ·
      have hqi : q ∣ 381629 := h
      have hpr : Nat.Prime 381629 := hr381629
      have hq1 : q = 381629 := by
        have := hpr.eq_one_or_self_of_dvd q hqi
        rcases this with h' | h' <;> omega
      subst hq1
      exact coprime_of_zmod_val_ne_one 71258530139 2 ((71258530139 - 1) / 381629) 57456691466 (by omega) (by omega) hv381629 hp381629

private theorem depP855102361669 : Nat.Prime 855102361669 := by
  have hall : (2 : ZMod 855102361669) ^ (855102361669 - 1) = 1
      ∧ ((2 : ZMod 855102361669) ^ ((855102361669 - 1) / 2)).val = 855102361668
      ∧ Nat.Coprime (if 855102361668 = 0 then 855102361669 - 1 else 855102361668 - 1) 855102361669
      ∧ Nat.Prime 2
      ∧ ((2 : ZMod 855102361669) ^ ((855102361669 - 1) / 3)).val = 497806701179
      ∧ Nat.Coprime (if 497806701179 = 0 then 855102361669 - 1 else 497806701179 - 1) 855102361669
      ∧ Nat.Prime 3
      ∧ ((2 : ZMod 855102361669) ^ ((855102361669 - 1) / 71258530139)).val = 4096
      ∧ Nat.Coprime (if 4096 = 0 then 855102361669 - 1 else 4096 - 1) 855102361669
      := by native_decide
  rcases hall with ⟨hc, hv2, hp2, hr2, hv3, hp3, hr3, hv71258530139, hp71258530139⟩
  refine prime_of_pocklington 855102361669 2 (by omega) ?_ ?_
  · exact (ZMod.natCast_eq_natCast_iff _ _ 855102361669).mp (by rw [Nat.cast_pow, Nat.cast_one]; exact hc)
  · intro q hq hq'
    have hq2 : 2 ≤ q := hq'.two_le
    have hfac : q ∣ (((2 : ℕ) ^ 2 * 3) * 71258530139) := by
      have hN : (((2 : ℕ) ^ 2 * 3) * 71258530139) = 855102361668 := by norm_num
      rw [hN]; exact hq
    rcases hq'.dvd_mul.mp hfac with h | h
    ·
      rcases hq'.dvd_mul.mp h with h | h
      ·
        have hqi : q ∣ 2 := hq'.dvd_of_dvd_pow h
        have hpr : Nat.Prime 2 := hr2
        have hq1 : q = 2 := by
          have := hpr.eq_one_or_self_of_dvd q hqi
          rcases this with h' | h' <;> omega
        subst hq1
        exact coprime_of_zmod_val_ne_one 855102361669 2 ((855102361669 - 1) / 2) 855102361668 (by omega) (by omega) hv2 hp2
      ·
        have hqi : q ∣ 3 := h
        have hpr : Nat.Prime 3 := hr3
        have hq1 : q = 3 := by
          have := hpr.eq_one_or_self_of_dvd q hqi
          rcases this with h' | h' <;> omega
        subst hq1
        exact coprime_of_zmod_val_ne_one 855102361669 2 ((855102361669 - 1) / 3) 497806701179 (by omega) (by omega) hv3 hp3
    ·
      have hqi : q ∣ 71258530139 := h
      have hpr : Nat.Prime 71258530139 := depP71258530139
      have hq1 : q = 71258530139 := by
        have := hpr.eq_one_or_self_of_dvd q hqi
        rcases this with h' | h' <;> omega
      subst hq1
      exact coprime_of_zmod_val_ne_one 855102361669 2 ((855102361669 - 1) / 71258530139) 4096 (by omega) (by omega) hv71258530139 hp71258530139

private theorem depP3226492703761 : Nat.Prime 3226492703761 := by
  have hall : (13 : ZMod 3226492703761) ^ (3226492703761 - 1) = 1
      ∧ ((13 : ZMod 3226492703761) ^ ((3226492703761 - 1) / 2)).val = 3226492703760
      ∧ Nat.Coprime (if 3226492703760 = 0 then 3226492703761 - 1 else 3226492703760 - 1) 3226492703761
      ∧ Nat.Prime 2
      ∧ ((13 : ZMod 3226492703761) ^ ((3226492703761 - 1) / 3)).val = 533233982077
      ∧ Nat.Coprime (if 533233982077 = 0 then 3226492703761 - 1 else 533233982077 - 1) 3226492703761
      ∧ Nat.Prime 3
      ∧ ((13 : ZMod 3226492703761) ^ ((3226492703761 - 1) / 5)).val = 1328727429358
      ∧ Nat.Coprime (if 1328727429358 = 0 then 3226492703761 - 1 else 1328727429358 - 1) 3226492703761
      ∧ Nat.Prime 5
      ∧ ((13 : ZMod 3226492703761) ^ ((3226492703761 - 1) / 13443719599)).val = 2289701601675
      ∧ Nat.Coprime (if 2289701601675 = 0 then 3226492703761 - 1 else 2289701601675 - 1) 3226492703761
      := by native_decide
  rcases hall with ⟨hc, hv2, hp2, hr2, hv3, hp3, hr3, hv5, hp5, hr5, hv13443719599, hp13443719599⟩
  refine prime_of_pocklington 3226492703761 13 (by omega) ?_ ?_
  · exact (ZMod.natCast_eq_natCast_iff _ _ 3226492703761).mp (by rw [Nat.cast_pow, Nat.cast_one]; exact hc)
  · intro q hq hq'
    have hq2 : 2 ≤ q := hq'.two_le
    have hfac : q ∣ ((((2 : ℕ) ^ 4 * 3) * 5) * 13443719599) := by
      have hN : ((((2 : ℕ) ^ 4 * 3) * 5) * 13443719599) = 3226492703760 := by norm_num
      rw [hN]; exact hq
    rcases hq'.dvd_mul.mp hfac with h | h
    ·
      rcases hq'.dvd_mul.mp h with h | h
      ·
        rcases hq'.dvd_mul.mp h with h | h
        ·
          have hqi : q ∣ 2 := hq'.dvd_of_dvd_pow h
          have hpr : Nat.Prime 2 := hr2
          have hq1 : q = 2 := by
            have := hpr.eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 3226492703761 13 ((3226492703761 - 1) / 2) 3226492703760 (by omega) (by omega) hv2 hp2
        ·
          have hqi : q ∣ 3 := h
          have hpr : Nat.Prime 3 := hr3
          have hq1 : q = 3 := by
            have := hpr.eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 3226492703761 13 ((3226492703761 - 1) / 3) 533233982077 (by omega) (by omega) hv3 hp3
      ·
        have hqi : q ∣ 5 := h
        have hpr : Nat.Prime 5 := hr5
        have hq1 : q = 5 := by
          have := hpr.eq_one_or_self_of_dvd q hqi
          rcases this with h' | h' <;> omega
        subst hq1
        exact coprime_of_zmod_val_ne_one 3226492703761 13 ((3226492703761 - 1) / 5) 1328727429358 (by omega) (by omega) hv5 hp5
    ·
      have hqi : q ∣ 13443719599 := h
      have hpr : Nat.Prime 13443719599 := depP13443719599
      have hq1 : q = 13443719599 := by
        have := hpr.eq_one_or_self_of_dvd q hqi
        rcases this with h' | h' <;> omega
      subst hq1
      exact coprime_of_zmod_val_ne_one 3226492703761 13 ((3226492703761 - 1) / 13443719599) 2289701601675 (by omega) (by omega) hv13443719599 hp13443719599

private theorem depP2415185314392390361 : Nat.Prime 2415185314392390361 := by
  have hall : (14 : ZMod 2415185314392390361) ^ (2415185314392390361 - 1) = 1
      ∧ ((14 : ZMod 2415185314392390361) ^ ((2415185314392390361 - 1) / 2)).val = 2415185314392390360
      ∧ Nat.Coprime (if 2415185314392390360 = 0 then 2415185314392390361 - 1 else 2415185314392390360 - 1) 2415185314392390361
      ∧ Nat.Prime 2
      ∧ ((14 : ZMod 2415185314392390361) ^ ((2415185314392390361 - 1) / 3)).val = 100739555511492476
      ∧ Nat.Coprime (if 100739555511492476 = 0 then 2415185314392390361 - 1 else 100739555511492476 - 1) 2415185314392390361
      ∧ Nat.Prime 3
      ∧ ((14 : ZMod 2415185314392390361) ^ ((2415185314392390361 - 1) / 5)).val = 1325481144905608379
      ∧ Nat.Coprime (if 1325481144905608379 = 0 then 2415185314392390361 - 1 else 1325481144905608379 - 1) 2415185314392390361
      ∧ Nat.Prime 5
      ∧ ((14 : ZMod 2415185314392390361) ^ ((2415185314392390361 - 1) / 23537)).val = 1834626815195006954
      ∧ Nat.Coprime (if 1834626815195006954 = 0 then 2415185314392390361 - 1 else 1834626815195006954 - 1) 2415185314392390361
      ∧ Nat.Prime 23537
      ∧ ((14 : ZMod 2415185314392390361) ^ ((2415185314392390361 - 1) / 855102361669)).val = 561490828457263757
      ∧ Nat.Coprime (if 561490828457263757 = 0 then 2415185314392390361 - 1 else 561490828457263757 - 1) 2415185314392390361
      := by native_decide
  rcases hall with ⟨hc, hv2, hp2, hr2, hv3, hp3, hr3, hv5, hp5, hr5, hv23537, hp23537, hr23537, hv855102361669, hp855102361669⟩
  refine prime_of_pocklington 2415185314392390361 14 (by omega) ?_ ?_
  · exact (ZMod.natCast_eq_natCast_iff _ _ 2415185314392390361).mp (by rw [Nat.cast_pow, Nat.cast_one]; exact hc)
  · intro q hq hq'
    have hq2 : 2 ≤ q := hq'.two_le
    have hfac : q ∣ (((((2 : ℕ) ^ 3 * 3) * 5) * 23537) * 855102361669) := by
      have hN : (((((2 : ℕ) ^ 3 * 3) * 5) * 23537) * 855102361669) = 2415185314392390360 := by norm_num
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
            have hpr : Nat.Prime 2 := hr2
            have hq1 : q = 2 := by
              have := hpr.eq_one_or_self_of_dvd q hqi
              rcases this with h' | h' <;> omega
            subst hq1
            exact coprime_of_zmod_val_ne_one 2415185314392390361 14 ((2415185314392390361 - 1) / 2) 2415185314392390360 (by omega) (by omega) hv2 hp2
          ·
            have hqi : q ∣ 3 := h
            have hpr : Nat.Prime 3 := hr3
            have hq1 : q = 3 := by
              have := hpr.eq_one_or_self_of_dvd q hqi
              rcases this with h' | h' <;> omega
            subst hq1
            exact coprime_of_zmod_val_ne_one 2415185314392390361 14 ((2415185314392390361 - 1) / 3) 100739555511492476 (by omega) (by omega) hv3 hp3
        ·
          have hqi : q ∣ 5 := h
          have hpr : Nat.Prime 5 := hr5
          have hq1 : q = 5 := by
            have := hpr.eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 2415185314392390361 14 ((2415185314392390361 - 1) / 5) 1325481144905608379 (by omega) (by omega) hv5 hp5
      ·
        have hqi : q ∣ 23537 := h
        have hpr : Nat.Prime 23537 := hr23537
        have hq1 : q = 23537 := by
          have := hpr.eq_one_or_self_of_dvd q hqi
          rcases this with h' | h' <;> omega
        subst hq1
        exact coprime_of_zmod_val_ne_one 2415185314392390361 14 ((2415185314392390361 - 1) / 23537) 1834626815195006954 (by omega) (by omega) hv23537 hp23537
    ·
      have hqi : q ∣ 855102361669 := h
      have hpr : Nat.Prime 855102361669 := depP855102361669
      have hq1 : q = 855102361669 := by
        have := hpr.eq_one_or_self_of_dvd q hqi
        rcases this with h' | h' <;> omega
      subst hq1
      exact coprime_of_zmod_val_ne_one 2415185314392390361 14 ((2415185314392390361 - 1) / 855102361669) 561490828457263757 (by omega) (by omega) hv855102361669 hp855102361669

private theorem depP28561981528004408409187 : Nat.Prime 28561981528004408409187 := by
  have hall : (5 : ZMod 28561981528004408409187) ^ (28561981528004408409187 - 1) = 1
      ∧ ((5 : ZMod 28561981528004408409187) ^ ((28561981528004408409187 - 1) / 2)).val = 28561981528004408409186
      ∧ Nat.Coprime (if 28561981528004408409186 = 0 then 28561981528004408409187 - 1 else 28561981528004408409186 - 1) 28561981528004408409187
      ∧ Nat.Prime 2
      ∧ ((5 : ZMod 28561981528004408409187) ^ ((28561981528004408409187 - 1) / 3)).val = 21563727113187383714953
      ∧ Nat.Coprime (if 21563727113187383714953 = 0 then 28561981528004408409187 - 1 else 21563727113187383714953 - 1) 28561981528004408409187
      ∧ Nat.Prime 3
      ∧ ((5 : ZMod 28561981528004408409187) ^ ((28561981528004408409187 - 1) / 73)).val = 12331673256965427080422
      ∧ Nat.Coprime (if 12331673256965427080422 = 0 then 28561981528004408409187 - 1 else 12331673256965427080422 - 1) 28561981528004408409187
      ∧ Nat.Prime 73
      ∧ ((5 : ZMod 28561981528004408409187) ^ ((28561981528004408409187 - 1) / 2415185314392390361)).val = 4384521996493635700731
      ∧ Nat.Coprime (if 4384521996493635700731 = 0 then 28561981528004408409187 - 1 else 4384521996493635700731 - 1) 28561981528004408409187
      := by native_decide
  rcases hall with ⟨hc, hv2, hp2, hr2, hv3, hp3, hr3, hv73, hp73, hr73, hv2415185314392390361, hp2415185314392390361⟩
  refine prime_of_pocklington 28561981528004408409187 5 (by omega) ?_ ?_
  · exact (ZMod.natCast_eq_natCast_iff _ _ 28561981528004408409187).mp (by rw [Nat.cast_pow, Nat.cast_one]; exact hc)
  · intro q hq hq'
    have hq2 : 2 ≤ q := hq'.two_le
    have hfac : q ∣ ((((2 : ℕ) * 3 ^ 4) * 73) * 2415185314392390361) := by
      have hN : ((((2 : ℕ) * 3 ^ 4) * 73) * 2415185314392390361) = 28561981528004408409186 := by norm_num
      rw [hN]; exact hq
    rcases hq'.dvd_mul.mp hfac with h | h
    ·
      rcases hq'.dvd_mul.mp h with h | h
      ·
        rcases hq'.dvd_mul.mp h with h | h
        ·
          have hqi : q ∣ 2 := h
          have hpr : Nat.Prime 2 := hr2
          have hq1 : q = 2 := by
            have := hpr.eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 28561981528004408409187 5 ((28561981528004408409187 - 1) / 2) 28561981528004408409186 (by omega) (by omega) hv2 hp2
        ·
          have hqi : q ∣ 3 := hq'.dvd_of_dvd_pow h
          have hpr : Nat.Prime 3 := hr3
          have hq1 : q = 3 := by
            have := hpr.eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 28561981528004408409187 5 ((28561981528004408409187 - 1) / 3) 21563727113187383714953 (by omega) (by omega) hv3 hp3
      ·
        have hqi : q ∣ 73 := h
        have hpr : Nat.Prime 73 := hr73
        have hq1 : q = 73 := by
          have := hpr.eq_one_or_self_of_dvd q hqi
          rcases this with h' | h' <;> omega
        subst hq1
        exact coprime_of_zmod_val_ne_one 28561981528004408409187 5 ((28561981528004408409187 - 1) / 73) 12331673256965427080422 (by omega) (by omega) hv73 hp73
    ·
      have hqi : q ∣ 2415185314392390361 := h
      have hpr : Nat.Prime 2415185314392390361 := depP2415185314392390361
      have hq1 : q = 2415185314392390361 := by
        have := hpr.eq_one_or_self_of_dvd q hqi
        rcases this with h' | h' <;> omega
      subst hq1
      exact coprime_of_zmod_val_ne_one 28561981528004408409187 5 ((28561981528004408409187 - 1) / 2415185314392390361) 4384521996493635700731 (by omega) (by omega) hv2415185314392390361 hp2415185314392390361

theorem primeP8846882400486017455380964652337821473 : Nat.Prime 8846882400486017455380964652337821473 := by
  have hall : (5 : ZMod 8846882400486017455380964652337821473) ^ (8846882400486017455380964652337821473 - 1) = 1
      ∧ ((5 : ZMod 8846882400486017455380964652337821473) ^ ((8846882400486017455380964652337821473 - 1) / 2)).val = 8846882400486017455380964652337821472
      ∧ Nat.Coprime (if 8846882400486017455380964652337821472 = 0 then 8846882400486017455380964652337821473 - 1 else 8846882400486017455380964652337821472 - 1) 8846882400486017455380964652337821473
      ∧ Nat.Prime 2
      ∧ ((5 : ZMod 8846882400486017455380964652337821473) ^ ((8846882400486017455380964652337821473 - 1) / 3)).val = 6803182307327905068850368969968683371
      ∧ Nat.Coprime (if 6803182307327905068850368969968683371 = 0 then 8846882400486017455380964652337821473 - 1 else 6803182307327905068850368969968683371 - 1) 8846882400486017455380964652337821473
      ∧ Nat.Prime 3
      ∧ ((5 : ZMod 8846882400486017455380964652337821473) ^ ((8846882400486017455380964652337821473 - 1) / 3226492703761)).val = 304638601038515974244635401100229720
      ∧ Nat.Coprime (if 304638601038515974244635401100229720 = 0 then 8846882400486017455380964652337821473 - 1 else 304638601038515974244635401100229720 - 1) 8846882400486017455380964652337821473
      ∧ ((5 : ZMod 8846882400486017455380964652337821473) ^ ((8846882400486017455380964652337821473 - 1) / 28561981528004408409187)).val = 436307535934498279256298074181472385
      ∧ Nat.Coprime (if 436307535934498279256298074181472385 = 0 then 8846882400486017455380964652337821473 - 1 else 436307535934498279256298074181472385 - 1) 8846882400486017455380964652337821473
      := by native_decide
  rcases hall with ⟨hc, hv2, hp2, hr2, hv3, hp3, hr3, hv3226492703761, hp3226492703761, hv28561981528004408409187, hp28561981528004408409187⟩
  refine prime_of_pocklington 8846882400486017455380964652337821473 5 (by omega) ?_ ?_
  · exact (ZMod.natCast_eq_natCast_iff _ _ 8846882400486017455380964652337821473).mp (by rw [Nat.cast_pow, Nat.cast_one]; exact hc)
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
          have hpr : Nat.Prime 2 := hr2
          have hq1 : q = 2 := by
            have := hpr.eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 8846882400486017455380964652337821473 5 ((8846882400486017455380964652337821473 - 1) / 2) 8846882400486017455380964652337821472 (by omega) (by omega) hv2 hp2
        ·
          have hqi : q ∣ 3 := h
          have hpr : Nat.Prime 3 := hr3
          have hq1 : q = 3 := by
            have := hpr.eq_one_or_self_of_dvd q hqi
            rcases this with h' | h' <;> omega
          subst hq1
          exact coprime_of_zmod_val_ne_one 8846882400486017455380964652337821473 5 ((8846882400486017455380964652337821473 - 1) / 3) 6803182307327905068850368969968683371 (by omega) (by omega) hv3 hp3
      ·
        have hqi : q ∣ 3226492703761 := h
        have hpr : Nat.Prime 3226492703761 := depP3226492703761
        have hq1 : q = 3226492703761 := by
          have := hpr.eq_one_or_self_of_dvd q hqi
          rcases this with h' | h' <;> omega
        subst hq1
        exact coprime_of_zmod_val_ne_one 8846882400486017455380964652337821473 5 ((8846882400486017455380964652337821473 - 1) / 3226492703761) 304638601038515974244635401100229720 (by omega) (by omega) hv3226492703761 hp3226492703761
    ·
      have hqi : q ∣ 28561981528004408409187 := h
      have hpr : Nat.Prime 28561981528004408409187 := depP28561981528004408409187
      have hq1 : q = 28561981528004408409187 := by
        have := hpr.eq_one_or_self_of_dvd q hqi
        rcases this with h' | h' <;> omega
      subst hq1
      exact coprime_of_zmod_val_ne_one 8846882400486017455380964652337821473 5 ((8846882400486017455380964652337821473 - 1) / 28561981528004408409187) 436307535934498279256298074181472385 (by omega) (by omega) hv28561981528004408409187 hp28561981528004408409187

