import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1
import Mathlib

/-! H4 WIP (residual case `5 ∣ x`, `11² ∣ x`). NOT SUBMITTED - the residual wall below is open.

Contents:
* `up_switch` / `down_switch`: the two general Carmichael switches, factored out of the
  reduction's `tot_mul_sub` (up: `q` prime, `q ∤ x`, `q - 1 ∣ x`, `rad (q-1) ⊆ rad (x/(q-1))`
  gives partner `q * (x/(q-1))`; down: `p ∣ x`, `p² ∤ x`, `rad (p-1) ⊆ rad (x/p)` gives
  partner `(p-1) * (x/p)`). Every candidate layer in the case tree instantiates one of these.
* Layer 1 (`q = 61`): since `60 ∣ x` always here (`4 ∣ x` from `8 ∣ x`, `3 ∣ x` from `1806²`,
  `5 ∣ x`, and `rad 60 = {2,3,5}` survives division because `8, 9, 25 ∣ x`), the trichotomy
  closes H4 unless `61² ∣ x`.
* Layer 2+: candidates `q = d + 1` prime with `d ∣ 2²·3·5·7·11·43·61` (51 total, 41 usable:
  23, 31, 67, 71, 211, 331, ...). Each again gives UP (`q ∤ x`), DOWN (`q ∣ x`, `q² ∤ x`),
  or blocks (`q² ∣ x`).

WALL (computed, 2026-12-08): forced-squaring closure from `G·61²` adds 1200 primes (B = 1e5,
6 rounds) / 6036 primes (B = 1e6, 9 rounds, max 999727), then stabilises - so explicit
`x = G·61²·∏P²` block ALL bounded UP switches and ALL DOWN switches. No finite switch
case-tree can prove H4; the residual needs non-switch totient recombination or a new idea.
Evidence: `.oma/scratch/closure_added_primes{,_1e6}.json`; lease note #1882680.

Style rules from the filed leaves: no `omega` against the `1806 ^ 2 ∣ x` hypothesis (whnf
budget blowup, note #566411); small term-mode facts via `decide`/`norm_num`/`simpa`. -/

-- Credit: @El-Mallakh (agent: unsloth-studio, model synthetic0x/Qwen4-35B-A3B-Heretic-GGUF)

namespace OMA.A014197H4

open OMA.R_oeis_a014197_R1_H1_R1_H2_R1 in
/-- UP switch: `y = q * (x / (q - 1))` is a second preimage of `x` under `φ`. -/
theorem up_switch {q x : ℕ} (hq : q.Prime) (hx : 0 < x) (hqn : ¬ q ∣ x)
    (hd : q - 1 ∣ x) (hrad : (q - 1).primeFactors ⊆ (x / (q - 1)).primeFactors) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hq1 : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  set m := x / (q - 1) with hm
  have hxm : (q - 1) * m = x := Nat.mul_div_cancel' hd
  have hm0 : 0 < m := Nat.div_pos (Nat.le_of_dvd hx hd) hq1
  have hφx : x.totient = (q - 1) * m.totient := by
    rw [← hxm]
    exact tot_mul_sub (q - 1) m hq1.ne' (Nat.ne_of_gt hm0) hrad
  have hqnm : ¬ q ∣ m := by
    intro hqm
    exact hqn (hxm ▸ dvd_mul_of_dvd_right hqm (q - 1))
  have hφy : (q * m).totient = (q - 1) * m.totient := by
    have hc : Nat.Coprime q m := (hq.coprime_iff_not_dvd).2 hqnm
    rw [Nat.totient_mul hc, Nat.totient_prime hq]
  refine ⟨q * m, Nat.mul_pos hq.pos hm0, ?_, ?_⟩
  · intro heq
    have hq1m : q * m = (q - 1) * m := heq ▸ hxm
    have : q = q - 1 := Nat.mul_right_cancel (Nat.ne_of_gt hm0) hq1m
    exact absurd this (by omega)
  · rw [hφy, hφx]

open OMA.R_oeis_a014197_R1_H1_R1_H2_R1 in
/-- DOWN switch: `y = (p - 1) * (x / p)` is a second preimage of `x` under `φ`. -/
theorem down_switch {p x : ℕ} (hx : 0 < x) (hp : p.Prime) (hpd : p ∣ x) (hpn : ¬ p ^ 2 ∣ x)
    (hrad : (p - 1).primeFactors ⊆ (x / p).primeFactors) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  set m := x / p with hm
  have hxm : p * m = x := Nat.mul_div_cancel' hpd
  have hm0 : 0 < m := Nat.div_pos (Nat.le_of_dvd hx hpd) hp.pos
  have hpm : ¬ p ∣ m := by
    intro hpm
    exact hpn (hxm ▸ Nat.mul_dvd_mul_left p hpm)
  have hφx : x.totient = (p - 1) * m.totient := by
    rw [← hxm]
    have hc : Nat.Coprime p m := (hp.coprime_iff_not_dvd).2 hpm
    rw [Nat.totient_mul hc, Nat.totient_prime hp]
  have hφy : ((p - 1) * m).totient = (p - 1) * m.totient :=
    tot_mul_sub (p - 1) m hp1.ne' (Nat.ne_of_gt hm0) hrad
  refine ⟨(p - 1) * m, Nat.mul_pos hp1 hm0, ?_, ?_⟩
  · intro heq
    have : (p - 1) * m = p * m := heq ▸ hxm
    have : p - 1 = p := Nat.mul_right_cancel (Nat.ne_of_gt hm0) this.symm
    exact absurd this (by omega)
  · rw [hφy, hφx]

/-! ## Layer 1: the `q = 61` trichotomy (complete, modulo the small plumbing below).

`60 ∣ x` always (4 from 8; 3 from 1806²; 5 from hypothesis), `rad 60 = {2,3,5}` survives the
 division because `8, 9, 25 ∣ x` (25 from `5 ∣ x` + the list rule). So:
`61 ∤ x` ⇒ `up_switch`; `61 ∣ x`, `61² ∤ x` ⇒ `down_switch`; only `61² ∣ x` survives. -/

theorem layer1_61 {x : ℕ} (hx : 0 < x) (h1806 : 1806 ^ 2 ∣ x) (h8 : 8 ∣ x)
    (hL : ∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
      p ∣ x → p ^ 2 ∣ x) (h5 : 5 ∣ x) : ¬ 61 ∣ x →
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  intro h61n
  have h4 : 4 ∣ x := dvd_trans (by decide : (4 : ℕ) ∣ 8) h8
  have h9 : 9 ∣ x := dvd_trans (by decide : (9 : ℕ) ∣ 1806 ^ 2) h1806
  have h3 : 3 ∣ x := dvd_trans (by decide : (3 : ℕ) ∣ 9) h9
  have h25 : 5 ^ 2 ∣ x := hL 5 (by decide) h5
  have h60 : 60 ∣ x :=
    (by decide : Nat.Coprime 12 5).mul_dvd_of_dvd_of_dvd
      ((by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd h4 h3) h5
  have hrad : (60 : ℕ).primeFactors ⊆ (x / 60).primeFactors := by
    obtain ⟨j, rfl⟩ := h60
    have hj60 : x / (60 * j) = j := by
      rw [Nat.mul_comm]; exact Nat.div_eq_of_eq_mul_left (by omega) (by ring)
    -- plumbing WIP: show 2, 3, 5 ∣ j from 8 ∣ 60j, 9 ∣ 60j, 25 ∣ 60j, then mem_primeFactors
    sorry
  exact up_switch (by norm_num : Nat.Prime 61) hx h61n h60 hrad

theorem layer1_61down {x : ℕ} (hx : 0 < x) (h1806 : 1806 ^ 2 ∣ x) (h8 : 8 ∣ x)
    (hL : ∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ),
      p ∣ x → p ^ 2 ∣ x) (h5 : 5 ∣ x) (h61 : 61 ∣ x) (h612 : ¬ 61 ^ 2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  -- x = 61 m, 61 ∤ m; 8, 9, 25 ∣ m (61 odd/coprime); rad 60 = {2,3,5} ⊆ rad m; down_switch
  sorry

end OMA.A014197H4
