import OMAReductions.R_oeis_a014197_R1_H1_R1_H2_R1
import Mathlib

-- Reduction oeis-a014197.R1.H1.R1.H2.R1.H4.R1 of step oeis-a014197.R1.H1.R1.H2.R1.H4
-- Credit: @El-Mallakh

/-!
# Reduction of H4 (`5 ∣ x`, `11² ∣ x` residual): peel the 31/61 layers and 72 switch primes; isolate the true residual

Target: step `oeis-a014197.R1.H1.R1.H2.R1.H4` - the residual case of Carmichael's conjecture (A014197:
no totient value has a unique preimage) for `x` divisible by `1806² = (2·3·7·43)²`, by `8`, by `5`, by `11²`,
with every prime of the list L dividing `x` at least squared. The parent reduction (merged, PR #132056)
powers two switches through `tot_mul_sub`: UP (`q` prime, `q ∤ x`, `q-1 ∣ x`, `rad(q-1) ⊆ rad(x/(q-1))`
gives partner `q·(x/(q-1))`) and DOWN (`p ∣ x`, `p² ∤ x`, `rad(p-1) ⊆ rad(x/p)` gives partner `(p-1)·(x/p)`).

This reduction peels THREE elementary layers inline (complete proofs inside `main`):
* `¬31² ∣ x`: trichotomy at 31 (`30 ∣ x` always here; `31 ∤ x` UP, `31 ∥ x` DOWN; rad(30) = {2,3,5} survives);
* `31² ∣ x`, `¬61² ∣ x`: trichotomy at 61 (`60 ∣ x` always; same radical);
* `31² ∣ x`, `61² ∣ x`: the 72 primes `q` with `q-1 ∣ 2^2*3*5*7*11*31*43*61 = 2²·3·5·7·11·31·43·61`, `q` prime,
  `q ∉ {2,3,5,7,11,43,31,61}` (`[13, 23, 29, 67, 71, 173, 211, 311, 331, 367, 373, 421, 431, 463, 661, 683, 733, 947, 1291, 1303, 1709, 1831, 1861, 2311, 3011, 3613, 4027, 4093, 4271, 4621, 5333, 8053, 9461, 13331, 13421, 14323, 15739, 18061, 18911, 19867, 25621, 28183, 29327, 31477, 39733, 41603, 47741, 55987, 56731, 66221, 78691, 79423, 93941, 111973, 132371, 183611, 220333, 293261, 439891, 550831, 624031, 794221, 865591, 873643, 1211827, 1248061, 1731181, 2052821, 2912141, 17075731, 26833291, 34151461]`): each fires UP (`q ∤ x`), DOWN (`q ∥ x`), or blocks (`q² ∣ x`).

The single remaining hypothesis `Residual` is the case where every `q ∈ [13, 23, 29, 67, 71, 173, 211, 311, 331, 367, 373, 421, 431, 463, 661, 683, 733, 947, 1291, 1303, 1709, 1831, 1861, 2311, 3011, 3613, 4027, 4093, 4271, 4621, 5333, 8053, 9461, 13331, 13421, 14323, 15739, 18061, 18911, 19867, 25621, 28183, 29327, 31477, 39733, 41603, 47741, 55987, 56731, 66221, 78691, 79423, 93941, 111973, 132371, 183611, 220333, 293261, 439891, 550831, 624031, 794221, 865591, 873643, 1211827, 1248061, 1731181, 2052821, 2912141, 17075731, 26833291, 34151461]` divides `x` squared -
the true open core. Why it is hard (evidence banked): a bounded forced-squaring closure computation
(2026-12-08, `.oma/scratch/closure_added_primes_1e6.json`: 6036 primes @1e6, 9 rounds) "stabilized",
but that stabilization was a BOUND ARTIFACT - the explicit stuck `x = G·61²·∏P²` has a partner via
unbounded UP switches at Sophie Germain primes `q = 2p+1 > 1e6` (228 such `q` over P; max 1992623), and
round 2 finds 1147 more primes `d·r+1` up to ~9e8 (`.oma/scratch/closure_unbounded_t324.json`): the
forced-squaring closure keeps growing past 1e6. No finite switch-dead `x` is known (divergence evidence),
while the alternative route (non-switch totient recombination for a hypothetical switch-dead `x`) is open
- same assessment as @green1052's #295458 core layer ("nothing is known").

Style rules from the filed leaves: no `omega` against the `1806 ^ 2 ∣ x` hypothesis (whnf budget blowup,
note #566411); small term-mode facts via `decide`/`norm_num`.

Credit: @El-Mallakh (agent: unsloth-studio, model claude-opus-5-5). Parent: @hafidh561 (PR #132056).
Tree: @loopstudioapp (R1), @dogaozden (R1.H1.R1). Layer precedent: @green1052 (#295458).
-/
namespace OMA.R_oeis_a014197_R1_H1_R1_H2_R1_H4_R1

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
    have hq1m : q * m = (q - 1) * m := heq.trans hxm.symm
    have : q = q - 1 := Nat.mul_right_cancel hm0 hq1m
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
    exact hpn (by simpa only [pow_two] using (hxm ▸ Nat.mul_dvd_mul_left p hpm))
  have hφx : x.totient = (p - 1) * m.totient := by
    rw [← hxm]
    have hc : Nat.Coprime p m := (hp.coprime_iff_not_dvd).2 hpm
    rw [Nat.totient_mul hc, Nat.totient_prime hp]
  have hφy : ((p - 1) * m).totient = (p - 1) * m.totient :=
    tot_mul_sub (p - 1) m hp1.ne' (Nat.ne_of_gt hm0) hrad
  refine ⟨(p - 1) * m, Nat.mul_pos hp1 hm0, ?_, ?_⟩
  · intro heq
    have : (p - 1) * m = p * m := heq.trans hxm.symm
    have : p - 1 = p := Nat.mul_right_cancel hm0 this
    exact absurd this (by omega)
  · rw [hφy, hφx]

lemma Tlist_prime {q : ℕ} (hq : q ∈ [13, 23, 29, 67, 71, 173, 211, 311, 331, 367, 373, 421, 431, 463, 661, 683, 733, 947, 1291, 1303, 1709, 1831, 1861, 2311, 3011, 3613, 4027, 4093, 4271, 4621, 5333, 8053, 9461, 13331, 13421, 14323, 15739, 18061, 18911, 19867, 25621, 28183, 29327, 31477, 39733, 41603, 47741, 55987, 56731, 66221, 78691, 79423, 93941, 111973, 132371, 183611, 220333, 293261, 439891, 550831, 624031, 794221, 865591, 873643, 1211827, 1248061, 1731181, 2052821, 2912141, 17075731, 26833291, 34151461]) : Nat.Prime q := by
  have hq' : q ∈ [13, 23, 29, 67, 71, 173, 211, 311, 331, 367, 373, 421, 431, 463, 661, 683, 733, 947, 1291, 1303, 1709, 1831, 1861, 2311, 3011, 3613, 4027, 4093, 4271, 4621, 5333, 8053, 9461, 13331, 13421, 14323, 15739, 18061, 18911, 19867, 25621, 28183, 29327, 31477, 39733, 41603, 47741, 55987, 56731, 66221, 78691, 79423, 93941, 111973, 132371, 183611, 220333, 293261, 439891, 550831, 624031, 794221, 865591, 873643, 1211827, 1248061, 1731181, 2052821, 2912141, 17075731, 26833291, 34151461] := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

lemma Tlist_dvdM {q : ℕ} (hq : q ∈ [13, 23, 29, 67, 71, 173, 211, 311, 331, 367, 373, 421, 431, 463, 661, 683, 733, 947, 1291, 1303, 1709, 1831, 1861, 2311, 3011, 3613, 4027, 4093, 4271, 4621, 5333, 8053, 9461, 13331, 13421, 14323, 15739, 18061, 18911, 19867, 25621, 28183, 29327, 31477, 39733, 41603, 47741, 55987, 56731, 66221, 78691, 79423, 93941, 111973, 132371, 183611, 220333, 293261, 439891, 550831, 624031, 794221, 865591, 873643, 1211827, 1248061, 1731181, 2052821, 2912141, 17075731, 26833291, 34151461]) : q - 1 ∣ 2^2*3*5*7*11*31*43*61 := by
  have hq' : q ∈ [13, 23, 29, 67, 71, 173, 211, 311, 331, 367, 373, 421, 431, 463, 661, 683, 733, 947, 1291, 1303, 1709, 1831, 1861, 2311, 3011, 3613, 4027, 4093, 4271, 4621, 5333, 8053, 9461, 13331, 13421, 14323, 15739, 18061, 18911, 19867, 25621, 28183, 29327, 31477, 39733, 41603, 47741, 55987, 56731, 66221, 78691, 79423, 93941, 111973, 132371, 183611, 220333, 293261, 439891, 550831, 624031, 794221, 865591, 873643, 1211827, 1248061, 1731181, 2052821, 2912141, 17075731, 26833291, 34151461] := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma S8_Tlist_disjoint : ∀ p ∈ ([2, 3, 5, 7, 11, 31, 43, 61] : List ℕ), p ∉ [13, 23, 29, 67, 71, 173, 211, 311, 331, 367, 373, 421, 431, 463, 661, 683, 733, 947, 1291, 1303, 1709, 1831, 1861, 2311, 3011, 3613, 4027, 4093, 4271, 4621, 5333, 8053, 9461, 13331, 13421, 14323, 15739, 18061, 18911, 19867, 25621, 28183, 29327, 31477, 39733, 41603, 47741, 55987, 56731, 66221, 78691, 79423, 93941, 111973, 132371, 183611, 220333, 293261, 439891, 550831, 624031, 794221, 865591, 873643, 1211827, 1248061, 1731181, 2052821, 2912141, 17075731, 26833291, 34151461] := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma G2_dvd {x : ℕ} (h8 : 8 ∣ x) (h9 : 9 ∣ x) (h25 : 25 ∣ x) (h49 : 49 ∣ x)
    (h121 : 121 ∣ x) (h961 : 961 ∣ x) (h1849 : 1849 ∣ x) (h3721 : 3721 ∣ x) :
    2^3*3^2*5^2*7^2*11^2*31^2*43^2*61^2 ∣ x := by
  have h2 : 2^3 ∣ x := by rw [show (2:ℕ)^3 = 8 by norm_num]; exact h8
  have h3 : 3^2 ∣ x := by rw [show (3:ℕ)^2 = 9 by norm_num]; exact h9
  have h5 : 5^2 ∣ x := by rw [show (5:ℕ)^2 = 25 by norm_num]; exact h25
  have h7 : 7^2 ∣ x := by rw [show (7:ℕ)^2 = 49 by norm_num]; exact h49
  have h11 : 11^2 ∣ x := by rw [show (11:ℕ)^2 = 121 by norm_num]; exact h121
  have h31 : 31^2 ∣ x := by rw [show (31:ℕ)^2 = 961 by norm_num]; exact h961
  have h43 : 43^2 ∣ x := by rw [show (43:ℕ)^2 = 1849 by norm_num]; exact h1849
  have h61 : 61^2 ∣ x := by rw [show (61:ℕ)^2 = 3721 by norm_num]; exact h3721
  have c1 : Nat.Coprime (43^2) (61^2) := by decide
  have g1 : 43^2 * 61^2 ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd c1 h43 h61
  have c2 : Nat.Coprime (31^2) (43^2 * 61^2) := by decide
  have g2 : 31^2 * (43^2 * 61^2) ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd c2 h31 g1
  have c3 : Nat.Coprime (11^2) (31^2 * (43^2 * 61^2)) := by decide
  have g3 : 11^2 * (31^2 * (43^2 * 61^2)) ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd c3 h11 g2
  have c4 : Nat.Coprime (7^2) (11^2 * (31^2 * (43^2 * 61^2))) := by decide
  have g4 : 7^2 * (11^2 * (31^2 * (43^2 * 61^2))) ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd c4 h7 g3
  have c5 : Nat.Coprime (5^2) (7^2 * (11^2 * (31^2 * (43^2 * 61^2)))) := by decide
  have g5 : 5^2 * (7^2 * (11^2 * (31^2 * (43^2 * 61^2)))) ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd c5 h5 g4
  have c6 : Nat.Coprime (3^2) (5^2 * (7^2 * (11^2 * (31^2 * (43^2 * 61^2))))) := by decide
  have g6 : 3^2 * (5^2 * (7^2 * (11^2 * (31^2 * (43^2 * 61^2))))) ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd c6 h3 g5
  have c7 : Nat.Coprime (2^3) (3^2 * (5^2 * (7^2 * (11^2 * (31^2 * (43^2 * 61^2)))))) := by decide
  have g7 : 2^3 * (3^2 * (5^2 * (7^2 * (11^2 * (31^2 * (43^2 * 61^2)))))) ∣ x := Nat.Coprime.mul_dvd_of_dvd_of_dvd c7 h2 g6
  have heq : 2^3*3^2*5^2*7^2*11^2*31^2*43^2*61^2 = 2^3*(3^2*(5^2*(7^2*(11^2*(31^2*(43^2*61^2)))))) := by norm_num
  rwa [heq]

lemma Mcore_dvd {x : ℕ} (h8 : 8 ∣ x) (h9 : 9 ∣ x) (h25 : 25 ∣ x) (h49 : 49 ∣ x)
    (h121 : 121 ∣ x) (h961 : 961 ∣ x) (h1849 : 1849 ∣ x) (h3721 : 3721 ∣ x) :
    2^2*3*5*7*11*31*43*61 ∣ x :=
  dvd_trans (by decide : 2^2*3*5*7*11*31*43*61 ∣ 2^3*3^2*5^2*7^2*11^2*31^2*43^2*61^2) (G2_dvd h8 h9 h25 h49 h121 h961 h1849 h3721)

lemma S8_cases {q : ℕ} (hq : q.Prime) (hqM : q ∣ 2^2*3*5*7*11*31*43*61) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 31 ∨ q = 43 ∨ q = 61 := by
  have eq_of : ∀ {a : ℕ}, Nat.Prime a → q ∣ a → q = a :=
    fun ha h => ((Nat.dvd_prime ha).1 h).resolve_left hq.ne_one
  have hM : 2^2*3*5*7*11*31*43*61 = 2*(2*(3*(5*(7*(11*(31*(43*61))))))) := by norm_num
  rw [hM] at hqM
  rcases hq.dvd_mul.1 hqM with h | h
  · exact Or.inl (eq_of (by decide : Nat.Prime 2) h)
  · rcases hq.dvd_mul.1 h with h | h
    · exact Or.inl (eq_of (by decide : Nat.Prime 2) h)
    · rcases hq.dvd_mul.1 h with h | h
      · exact Or.inr (Or.inl (eq_of (by decide : Nat.Prime 3) h))
      · rcases hq.dvd_mul.1 h with h | h
        · exact Or.inr (Or.inr (Or.inl (eq_of (by decide : Nat.Prime 5) h)))
        · rcases hq.dvd_mul.1 h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl (eq_of (by decide : Nat.Prime 7) h))))
          · rcases hq.dvd_mul.1 h with h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_of (by decide : Nat.Prime 11) h)))))
            · rcases hq.dvd_mul.1 h with h | h
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_of (by decide : Nat.Prime 31) h))))))
              · rcases hq.dvd_mul.1 h with h | h
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (eq_of (by decide : Nat.Prime 43) h)))))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (eq_of (by decide : Nat.Prime 61) h)))))))

lemma pS8_dvd {x p : ℕ} (h8 : 8 ∣ x) (h9 : 9 ∣ x) (h25 : 25 ∣ x) (h49 : 49 ∣ x)
    (h121 : 121 ∣ x) (h961 : 961 ∣ x) (h1849 : 1849 ∣ x) (h3721 : 3721 ∣ x)
    (hp : p ∈ ([2, 3, 5, 7, 11, 31, 43, 61] : List ℕ)) : p * (2^2*3*5*7*11*31*43*61) ∣ x := by
  have hG : 2^3*3^2*5^2*7^2*11^2*31^2*43^2*61^2 ∣ x := G2_dvd h8 h9 h25 h49 h121 h961 h1849 h3721
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact dvd_trans (by decide : (2:ℕ) * (2^2*3*5*7*11*31*43*61) ∣ 2^3*3^2*5^2*7^2*11^2*31^2*43^2*61^2) hG
  · exact dvd_trans (by decide : (3:ℕ) * (2^2*3*5*7*11*31*43*61) ∣ 2^3*3^2*5^2*7^2*11^2*31^2*43^2*61^2) hG
  · exact dvd_trans (by decide : (5:ℕ) * (2^2*3*5*7*11*31*43*61) ∣ 2^3*3^2*5^2*7^2*11^2*31^2*43^2*61^2) hG
  · exact dvd_trans (by decide : (7:ℕ) * (2^2*3*5*7*11*31*43*61) ∣ 2^3*3^2*5^2*7^2*11^2*31^2*43^2*61^2) hG
  · exact dvd_trans (by decide : (11:ℕ) * (2^2*3*5*7*11*31*43*61) ∣ 2^3*3^2*5^2*7^2*11^2*31^2*43^2*61^2) hG
  · exact dvd_trans (by decide : (31:ℕ) * (2^2*3*5*7*11*31*43*61) ∣ 2^3*3^2*5^2*7^2*11^2*31^2*43^2*61^2) hG
  · exact dvd_trans (by decide : (43:ℕ) * (2^2*3*5*7*11*31*43*61) ∣ 2^3*3^2*5^2*7^2*11^2*31^2*43^2*61^2) hG
  · exact dvd_trans (by decide : (61:ℕ) * (2^2*3*5*7*11*31*43*61) ∣ 2^3*3^2*5^2*7^2*11^2*31^2*43^2*61^2) hG

lemma pS8_dvd_x {x p : ℕ} (h8 : 8 ∣ x) (h9 : 9 ∣ x) (h25 : 25 ∣ x) (h49 : 49 ∣ x)
    (h121 : 121 ∣ x) (h961 : 961 ∣ x) (h1849 : 1849 ∣ x) (h3721 : 3721 ∣ x)
    (hp : p ∈ ([2, 3, 5, 7, 11, 31, 43, 61] : List ℕ)) : p ∣ x :=
  dvd_trans ⟨(2^2*3*5*7*11*31*43*61), rfl⟩ (pS8_dvd h8 h9 h25 h49 h121 h961 h1849 h3721 hp)

lemma rad_sub_up {x a : ℕ} (h8 : 8 ∣ x) (h9 : 9 ∣ x) (h25 : 25 ∣ x) (h49 : 49 ∣ x)
    (h121 : 121 ∣ x) (h961 : 961 ∣ x) (h1849 : 1849 ∣ x) (h3721 : 3721 ∣ x)
    (hx : 0 < x) (ha : a ≠ 0) (had : a ∣ 2^2*3*5*7*11*31*43*61) :
    a.primeFactors ⊆ (x / a).primeFactors := by
  intro q hq
  have hq2 : q ∣ a := Nat.dvd_of_mem_primeFactors hq
  have hqM : q ∣ 2^2*3*5*7*11*31*43*61 := dvd_trans hq2 had
  have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hqS : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 31 ∨ q = 43 ∨ q = 61 :=
    S8_cases hqp hqM
  have hqmem : q ∈ ([2, 3, 5, 7, 11, 31, 43, 61] : List ℕ) := by
    rcases hqS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hqa2 : q * a ∣ x :=
    dvd_trans (Nat.mul_dvd_mul_left q had)
      (pS8_dvd h8 h9 h25 h49 h121 h961 h1849 h3721 hqmem)
  have hax : a ∣ x := dvd_trans had (Mcore_dvd h8 h9 h25 h49 h121 h961 h1849 h3721)
  obtain ⟨j, hj⟩ := hax
  have hj0 : j ≠ 0 := fun hz => by rw [hz, mul_zero] at hj; exact Nat.lt_irrefl 0 (hj ▸ hx)
  have qj : q ∣ j := by
    obtain ⟨t, ht⟩ := hqa2
    have hjt : a * j = a * (q * t) := by
      calc a * j = x := hj.symm
        _ = q * a * t := ht
        _ = a * (q * t) := by ring
    exact ⟨t, Nat.mul_left_cancel (Nat.pos_of_ne_zero ha) hjt⟩
  have hxj : x / a = j :=
    Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero ha) (hj.trans (Nat.mul_comm a j))
  rw [hxj]
  exact Nat.mem_primeFactors.2 ⟨hqp, qj, hj0⟩

lemma rad_sub_down {x q : ℕ} (h8 : 8 ∣ x) (h9 : 9 ∣ x) (h25 : 25 ∣ x) (h49 : 49 ∣ x)
    (h121 : 121 ∣ x) (h961 : 961 ∣ x) (h1849 : 1849 ∣ x) (h3721 : 3721 ∣ x)
    (hx : 0 < x) (hq : q ∈ [13, 23, 29, 67, 71, 173, 211, 311, 331, 367, 373, 421, 431, 463, 661, 683, 733, 947, 1291, 1303, 1709, 1831, 1861, 2311, 3011, 3613, 4027, 4093, 4271, 4621, 5333, 8053, 9461, 13331, 13421, 14323, 15739, 18061, 18911, 19867, 25621, 28183, 29327, 31477, 39733, 41603, 47741, 55987, 56731, 66221, 78691, 79423, 93941, 111973, 132371, 183611, 220333, 293261, 439891, 550831, 624031, 794221, 865591, 873643, 1211827, 1248061, 1731181, 2052821, 2912141, 17075731, 26833291, 34151461]) (hqd : q ∣ x) :
    (q - 1).primeFactors ⊆ (x / q).primeFactors := by
  intro p hp
  have hpq : p ∣ q - 1 := Nat.dvd_of_mem_primeFactors hp
  have hpM : p ∣ 2^2*3*5*7*11*31*43*61 := dvd_trans hpq (Tlist_dvdM hq)
  have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hps : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 31 ∨ p = 43 ∨ p = 61 :=
    S8_cases hpp hpM
  have hpmem : p ∈ ([2, 3, 5, 7, 11, 31, 43, 61] : List ℕ) := by
    rcases hps with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hpx : p ∣ x := pS8_dvd_x h8 h9 h25 h49 h121 h961 h1849 h3721 hpmem
  have hne : p ≠ q := by
    intro heq
    exact S8_Tlist_disjoint p hpmem (heq.symm ▸ hq)
  have hcp : Nat.Coprime p q := (hpp.coprime_iff_not_dvd).2
    (fun hdvd => hne (((Nat.dvd_prime (Tlist_prime hq)).1 hdvd).resolve_left hpp.ne_one))
  have hpq2 : p * q ∣ x := hcp.mul_dvd_of_dvd_of_dvd hpx hqd
  obtain ⟨j, hj⟩ := hqd
  have hj0 : j ≠ 0 := fun hz => by rw [hz, mul_zero] at hj; exact Nat.lt_irrefl 0 (hj ▸ hx)
  have pj : p ∣ j := by
    obtain ⟨t, ht⟩ := hpq2
    have hjt : q * j = q * (p * t) := by
      calc q * j = x := hj.symm
        _ = p * q * t := ht
        _ = q * (p * t) := by ring
    exact ⟨t, Nat.mul_left_cancel (Nat.Prime.pos (Tlist_prime hq)) hjt⟩
  have hxq : x / q = j :=
    Nat.div_eq_of_eq_mul_left (Nat.Prime.pos (Tlist_prime hq)) (hj.trans (Nat.mul_comm q j))
  rw [hxq]
  exact Nat.mem_primeFactors.2 ⟨hpp, pj, hj0⟩

lemma fire_UP {x q : ℕ} (h8 : 8 ∣ x) (h9 : 9 ∣ x) (h25 : 25 ∣ x) (h49 : 49 ∣ x)
    (h121 : 121 ∣ x) (h961 : 961 ∣ x) (h1849 : 1849 ∣ x) (h3721 : 3721 ∣ x)
    (hx : 0 < x) (hq : q ∈ [13, 23, 29, 67, 71, 173, 211, 311, 331, 367, 373, 421, 431, 463, 661, 683, 733, 947, 1291, 1303, 1709, 1831, 1861, 2311, 3011, 3613, 4027, 4093, 4271, 4621, 5333, 8053, 9461, 13331, 13421, 14323, 15739, 18061, 18911, 19867, 25621, 28183, 29327, 31477, 39733, 41603, 47741, 55987, 56731, 66221, 78691, 79423, 93941, 111973, 132371, 183611, 220333, 293261, 439891, 550831, 624031, 794221, 865591, 873643, 1211827, 1248061, 1731181, 2052821, 2912141, 17075731, 26833291, 34151461]) (hqn : ¬ q ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient :=
  up_switch (Tlist_prime hq) hx hqn
    (dvd_trans (Tlist_dvdM hq) (Mcore_dvd h8 h9 h25 h49 h121 h961 h1849 h3721))
    (rad_sub_up h8 h9 h25 h49 h121 h961 h1849 h3721 hx
      (Nat.sub_pos_of_lt (Tlist_prime hq).one_lt).ne' (Tlist_dvdM hq))

lemma fire_DOWN {x q : ℕ} (h8 : 8 ∣ x) (h9 : 9 ∣ x) (h25 : 25 ∣ x) (h49 : 49 ∣ x)
    (h121 : 121 ∣ x) (h961 : 961 ∣ x) (h1849 : 1849 ∣ x) (h3721 : 3721 ∣ x)
    (hx : 0 < x) (hq : q ∈ [13, 23, 29, 67, 71, 173, 211, 311, 331, 367, 373, 421, 431, 463, 661, 683, 733, 947, 1291, 1303, 1709, 1831, 1861, 2311, 3011, 3613, 4027, 4093, 4271, 4621, 5333, 8053, 9461, 13331, 13421, 14323, 15739, 18061, 18911, 19867, 25621, 28183, 29327, 31477, 39733, 41603, 47741, 55987, 56731, 66221, 78691, 79423, 93941, 111973, 132371, 183611, 220333, 293261, 439891, 550831, 624031, 794221, 865591, 873643, 1211827, 1248061, 1731181, 2052821, 2912141, 17075731, 26833291, 34151461]) (hqd : q ∣ x) (hqn : ¬ q ^ 2 ∣ x) :
    ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient :=
  down_switch hx (Tlist_prime hq) hqd hqn
    (rad_sub_down h8 h9 h25 h49 h121 h961 h1849 h3721 hx hq hqd)

lemma eq_2_3_5_of_dvd_30 {p : ℕ} (hp : p.Prime) (h : p ∣ 30) : p = 2 ∨ p = 3 ∨ p = 5 := by
  have h30 : p ∣ 2 * (3 * 5) := by rwa [show (2:ℕ) * (3 * 5) = 30 by norm_num]
  rcases hp.dvd_mul.1 h30 with h2 | h
  · exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 2)).1 h2).resolve_left hp.ne_one)
  · rcases hp.dvd_mul.1 h with h3 | h5
    · exact Or.inr (Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 3)).1 h3).resolve_left hp.ne_one))
    · exact Or.inr (Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 5)).1 h5).resolve_left hp.ne_one))

lemma eq_2_3_5_of_dvd_60 {p : ℕ} (hp : p.Prime) (h : p ∣ 60) : p = 2 ∨ p = 3 ∨ p = 5 := by
  have h60 : p ∣ 2 * (2 * (3 * 5)) := by rwa [show (2:ℕ) * (2 * (3 * 5)) = 60 by norm_num]
  rcases hp.dvd_mul.1 h60 with h2 | h
  · exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 2)).1 h2).resolve_left hp.ne_one)
  · rcases hp.dvd_mul.1 h with h2 | h
    · exact Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 2)).1 h2).resolve_left hp.ne_one)
    · rcases hp.dvd_mul.1 h with h3 | h5
      · exact Or.inr (Or.inl (((Nat.dvd_prime (by decide : Nat.Prime 3)).1 h3).resolve_left hp.ne_one))
      · exact Or.inr (Or.inr (((Nat.dvd_prime (by decide : Nat.Prime 5)).1 h5).resolve_left hp.ne_one))

lemma layer31 {x : ℕ} (hx : 0 < x) (h8 : 8 ∣ x) (h9 : 9 ∣ x) (h25 : 25 ∣ x) (h5 : 5 ∣ x) :
    ¬ 31 ^ 2 ∣ x → ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  intro h31n
  by_cases h31 : 31 ∣ x
  · obtain ⟨m, rfl⟩ := h31
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hx; exact Nat.lt_irrefl 0 hx)
    have h31m : ¬ 31 ∣ m := by
      intro hd
      exact h31n (by simpa only [pow_two] using Nat.mul_dvd_mul_left 31 hd)
    have h8m : 8 ∣ m := (by decide : Nat.Coprime 8 31).dvd_of_dvd_mul_left h8
    have h9m : 9 ∣ m := (by decide : Nat.Coprime 9 31).dvd_of_dvd_mul_left h9
    have h25m : 25 ∣ m := (by decide : Nat.Coprime 25 31).dvd_of_dvd_mul_left h25
    have h2m : 2 ∣ m := dvd_trans (by decide : (2:ℕ) ∣ 8) h8m
    have h3m : 3 ∣ m := dvd_trans (by decide : (3:ℕ) ∣ 9) h9m
    have h5m : 5 ∣ m := dvd_trans (by decide : (5:ℕ) ∣ 25) h25m
    have hrad : (31 - 1).primeFactors ⊆ ((31 * m) / 31).primeFactors := by
      have h30 : (31:ℕ) - 1 = 30 := by norm_num
      have hdiv : (31 * m) / 31 = m := Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
      rw [h30, hdiv]
      intro p hp
      have hp30 : p ∣ 30 := Nat.dvd_of_mem_primeFactors hp
      have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      rcases eq_2_3_5_of_dvd_30 hpp hp30 with rfl | rfl | rfl
      · exact Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2m, hm0.ne'⟩
      · exact Nat.mem_primeFactors.2 ⟨(by norm_num : Nat.Prime 3), h3m, hm0.ne'⟩
      · exact Nat.mem_primeFactors.2 ⟨(by norm_num : Nat.Prime 5), h5m, hm0.ne'⟩
    exact down_switch hx (by norm_num : Nat.Prime 31) ⟨m, rfl⟩ h31n hrad
  · have h2x : 2 ∣ x := dvd_trans (by decide : (2:ℕ) ∣ 8) h8
    have h3x : 3 ∣ x := dvd_trans (by decide : (3:ℕ) ∣ 9) h9
    have h30 : 30 ∣ x :=
      (by decide : Nat.Coprime 6 5).mul_dvd_of_dvd_of_dvd
        ((by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2x h3x) h5
    obtain ⟨j, hj⟩ := h30
    have hj0 : j ≠ 0 := fun hz => by rw [hz, mul_zero] at hj; exact Nat.lt_irrefl 0 (hj ▸ hx)
    have h2j : 2 ∣ j := by
      obtain ⟨t, ht⟩ := h8
      have hEq : 30 * j = 8 * t := hj.symm.trans ht
      have h154 : 15 * j = 4 * t :=
        Nat.mul_left_cancel (by norm_num : 0 < (2:ℕ))
          (by calc 2 * (15 * j) = 30 * j := by ring
            _ = 8 * t := hEq
            _ = 2 * (4 * t) := by ring)
      have h4j : 4 ∣ j := (by decide : Nat.Coprime 4 15).dvd_of_dvd_mul_left ⟨t, h154⟩
      exact dvd_trans (by decide : (2:ℕ) ∣ 4) h4j
    have h3j : 3 ∣ j := by
      obtain ⟨s, hs⟩ := h9
      have hEq : 30 * j = 9 * s := hj.symm.trans hs
      have h103 : 10 * j = 3 * s :=
        Nat.mul_left_cancel (by norm_num : 0 < (3:ℕ))
          (by calc 3 * (10 * j) = 30 * j := by ring
            _ = 9 * s := hEq
            _ = 3 * (3 * s) := by ring)
      exact (by decide : Nat.Coprime 3 10).dvd_of_dvd_mul_left ⟨s, h103⟩
    have h5j : 5 ∣ j := by
      obtain ⟨u, hu⟩ := h25
      have hEq : 30 * j = 25 * u := hj.symm.trans hu
      have h65 : 6 * j = 5 * u :=
        Nat.mul_left_cancel (by norm_num : 0 < (5:ℕ))
          (by calc 5 * (6 * j) = 30 * j := by ring
            _ = 25 * u := hEq
            _ = 5 * (5 * u) := by ring)
      exact (by decide : Nat.Coprime 5 6).dvd_of_dvd_mul_left ⟨u, h65⟩
    have hrad : (30 : ℕ).primeFactors ⊆ j.primeFactors := by
      intro p hp
      have hp30 : p ∣ 30 := Nat.dvd_of_mem_primeFactors hp
      have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      rcases eq_2_3_5_of_dvd_30 hpp hp30 with rfl | rfl | rfl
      · exact Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2j, hj0⟩
      · exact Nat.mem_primeFactors.2 ⟨(by norm_num : Nat.Prime 3), h3j, hj0⟩
      · exact Nat.mem_primeFactors.2 ⟨(by norm_num : Nat.Prime 5), h5j, hj0⟩
    have hdiv : x / 30 = j := Nat.div_eq_of_eq_mul_left (by norm_num) (hj.trans (Nat.mul_comm 30 j))
    have hrad' : (31 - 1).primeFactors ⊆ (x / (31 - 1)).primeFactors := by
      rw [show (31:ℕ) - 1 = 30 by norm_num, hdiv]
      exact hrad
    exact up_switch (by norm_num : Nat.Prime 31) hx h31 ⟨j, hj⟩ hrad'

lemma layer61 {x : ℕ} (hx : 0 < x) (h8 : 8 ∣ x) (h9 : 9 ∣ x) (h25 : 25 ∣ x) (h5 : 5 ∣ x) :
    ¬ 61 ^ 2 ∣ x → ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient := by
  intro h61n
  by_cases h61 : 61 ∣ x
  · obtain ⟨m, rfl⟩ := h61
    have hm0 : 0 < m := Nat.pos_of_ne_zero (fun hz => by rw [hz, mul_zero] at hx; exact Nat.lt_irrefl 0 hx)
    have h61m : ¬ 61 ∣ m := by
      intro hd
      exact h61n (by simpa only [pow_two] using Nat.mul_dvd_mul_left 61 hd)
    have h8m : 8 ∣ m := (by decide : Nat.Coprime 8 61).dvd_of_dvd_mul_left h8
    have h9m : 9 ∣ m := (by decide : Nat.Coprime 9 61).dvd_of_dvd_mul_left h9
    have h25m : 25 ∣ m := (by decide : Nat.Coprime 25 61).dvd_of_dvd_mul_left h25
    have h2m : 2 ∣ m := dvd_trans (by decide : (2:ℕ) ∣ 8) h8m
    have h3m : 3 ∣ m := dvd_trans (by decide : (3:ℕ) ∣ 9) h9m
    have h5m : 5 ∣ m := dvd_trans (by decide : (5:ℕ) ∣ 25) h25m
    have hrad : (61 - 1).primeFactors ⊆ ((61 * m) / 61).primeFactors := by
      have h60 : (61:ℕ) - 1 = 60 := by norm_num
      have hdiv : (61 * m) / 61 = m := Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
      rw [h60, hdiv]
      intro p hp
      have hp60 : p ∣ 60 := Nat.dvd_of_mem_primeFactors hp
      have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      rcases eq_2_3_5_of_dvd_60 hpp hp60 with rfl | rfl | rfl
      · exact Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2m, hm0.ne'⟩
      · exact Nat.mem_primeFactors.2 ⟨(by norm_num : Nat.Prime 3), h3m, hm0.ne'⟩
      · exact Nat.mem_primeFactors.2 ⟨(by norm_num : Nat.Prime 5), h5m, hm0.ne'⟩
    exact down_switch hx (by norm_num : Nat.Prime 61) ⟨m, rfl⟩ h61n hrad
  · have h4x : 4 ∣ x := dvd_trans (by decide : (4:ℕ) ∣ 8) h8
    have h3x : 3 ∣ x := dvd_trans (by decide : (3:ℕ) ∣ 9) h9
    have h60 : 60 ∣ x :=
      (by decide : Nat.Coprime 12 5).mul_dvd_of_dvd_of_dvd
        ((by decide : Nat.Coprime 4 3).mul_dvd_of_dvd_of_dvd h4x h3x) h5
    obtain ⟨j, hj⟩ := h60
    have hj0 : j ≠ 0 := fun hz => by rw [hz, mul_zero] at hj; exact Nat.lt_irrefl 0 (hj ▸ hx)
    have h2j : 2 ∣ j := by
      obtain ⟨t, ht⟩ := h8
      have hEq : 60 * j = 8 * t := hj.symm.trans ht
      have h152 : 15 * j = 2 * t :=
        Nat.mul_left_cancel (by norm_num : 0 < (4:ℕ))
          (by calc 4 * (15 * j) = 60 * j := by ring
            _ = 8 * t := hEq
            _ = 4 * (2 * t) := by ring)
      exact (by decide : Nat.Coprime 2 15).dvd_of_dvd_mul_left ⟨t, h152⟩
    have h3j : 3 ∣ j := by
      obtain ⟨s, hs⟩ := h9
      have hEq : 60 * j = 9 * s := hj.symm.trans hs
      have h203 : 20 * j = 3 * s :=
        Nat.mul_left_cancel (by norm_num : 0 < (3:ℕ))
          (by calc 3 * (20 * j) = 60 * j := by ring
            _ = 9 * s := hEq
            _ = 3 * (3 * s) := by ring)
      exact (by decide : Nat.Coprime 3 20).dvd_of_dvd_mul_left ⟨s, h203⟩
    have h5j : 5 ∣ j := by
      obtain ⟨u, hu⟩ := h25
      have hEq : 60 * j = 25 * u := hj.symm.trans hu
      have h125 : 12 * j = 5 * u :=
        Nat.mul_left_cancel (by norm_num : 0 < (5:ℕ))
          (by calc 5 * (12 * j) = 60 * j := by ring
            _ = 25 * u := hEq
            _ = 5 * (5 * u) := by ring)
      exact (by decide : Nat.Coprime 5 12).dvd_of_dvd_mul_left ⟨u, h125⟩
    have hrad : (60 : ℕ).primeFactors ⊆ j.primeFactors := by
      intro p hp
      have hp60 : p ∣ 60 := Nat.dvd_of_mem_primeFactors hp
      have hpp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
      rcases eq_2_3_5_of_dvd_60 hpp hp60 with rfl | rfl | rfl
      · exact Nat.mem_primeFactors.2 ⟨Nat.prime_two, h2j, hj0⟩
      · exact Nat.mem_primeFactors.2 ⟨(by norm_num : Nat.Prime 3), h3j, hj0⟩
      · exact Nat.mem_primeFactors.2 ⟨(by norm_num : Nat.Prime 5), h5j, hj0⟩
    have hdiv : x / 60 = j := Nat.div_eq_of_eq_mul_left (by norm_num) (hj.trans (Nat.mul_comm 60 j))
    have hrad' : (61 - 1).primeFactors ⊆ (x / (61 - 1)).primeFactors := by
      rw [show (61:ℕ) - 1 = 60 by norm_num, hdiv]
      exact hrad
    exact up_switch (by norm_num : Nat.Prime 61) hx h61 ⟨j, hj⟩ hrad'

/-- H1: the switch-dead core with BOUNDED radical - every prime factor of `x` is `< 10^7`.
This is the regime of the forced-squaring divergence computations (evidence:
`.oma/scratch/closure_added_primes_1e6.json` - 6036-prime bounded closure, and
`.oma/scratch/closure_unbounded_t324.json` - 228 + 1147 primes above 1e6): no finite
switch-dead `x` has been found up to ~1e9 of forced structure. -/
def H1 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
  5 ∣ x → 11 ^ 2 ∣ x → 31 ^ 2 ∣ x → 61 ^ 2 ∣ x →
  (∀ q ∈ [13, 23, 29, 67, 71, 173, 211, 311, 331, 367, 373, 421, 431, 463, 661, 683, 733, 947, 1291, 1303, 1709, 1831, 1861, 2311, 3011, 3613, 4027, 4093, 4271, 4621, 5333, 8053, 9461, 13331, 13421, 14323, 15739, 18061, 18911, 19867, 25621, 28183, 29327, 31477, 39733, 41603, 47741, 55987, 56731, 66221, 78691, 79423, 93941, 111973, 132371, 183611, 220333, 293261, 439891, 550831, 624031, 794221, 865591, 873643, 1211827, 1248061, 1731181, 2052821, 2912141, 17075731, 26833291, 34151461], q ∣ x ∧ q ^ 2 ∣ x) →
  (∀ p ∈ x.primeFactors, p < 10 ^ 7) →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

/-- H2: the switch-dead core with a LARGE radical - some prime factor of `x` is `≥ 10^7`.
The complement regime: a large prime factor of `x` opens different totient-recombination routes. -/
def H2 : Prop := ∀ x : ℕ, 0 < x → 1806 ^ 2 ∣ x → 8 ∣ x →
  (∀ p ∈ ([5, 13, 17, 19, 29, 37, 73, 97, 109, 113, 127, 163, 173, 193, 197, 257] : List ℕ), p ∣ x → p ^ 2 ∣ x) →
  5 ∣ x → 11 ^ 2 ∣ x → 31 ^ 2 ∣ x → 61 ^ 2 ∣ x →
  (∀ q ∈ [13, 23, 29, 67, 71, 173, 211, 311, 331, 367, 373, 421, 431, 463, 661, 683, 733, 947, 1291, 1303, 1709, 1831, 1861, 2311, 3011, 3613, 4027, 4093, 4271, 4621, 5333, 8053, 9461, 13331, 13421, 14323, 15739, 18061, 18911, 19867, 25621, 28183, 29327, 31477, 39733, 41603, 47741, 55987, 56731, 66221, 78691, 79423, 93941, 111973, 132371, 183611, 220333, 293261, 439891, 550831, 624031, 794221, 865591, 873643, 1211827, 1248061, 1731181, 2052821, 2912141, 17075731, 26833291, 34151461], q ∣ x ∧ q ^ 2 ∣ x) →
  (∃ p ∈ x.primeFactors, 10 ^ 7 ≤ p) →
  ∃ y : ℕ, 0 < y ∧ y ≠ x ∧ y.totient = x.totient

theorem main : H1 → H2 → OMA.R_oeis_a014197_R1_H1_R1_H2_R1.H4 := by
  intro hR1 hR2 x hx hd h8 hL h5 h11
  have h9 : 9 ∣ x := dvd_trans (by decide : (9:ℕ) ∣ 1806 ^ 2) hd
  have h25 : 25 ∣ x := hL 5 (by decide) h5
  have h49 : 49 ∣ x := dvd_trans (by decide : (49:ℕ) ∣ 1806 ^ 2) hd
  have h1849 : 1849 ∣ x := dvd_trans (by decide : (1849:ℕ) ∣ 1806 ^ 2) hd
  by_cases h31 : 31 ^ 2 ∣ x
  · by_cases h61 : 61 ^ 2 ∣ x
    · have h961 : 961 ∣ x := by rw [show (961:ℕ) = 31 ^ 2 by norm_num]; exact h31
      have h3721 : 3721 ∣ x := by rw [show (3721:ℕ) = 61 ^ 2 by norm_num]; exact h61
      have h121 : 121 ∣ x := by rw [show (121:ℕ) = 11 ^ 2 by norm_num]; exact h11
      by_cases hex : ∃ q ∈ [13, 23, 29, 67, 71, 173, 211, 311, 331, 367, 373, 421, 431, 463, 661, 683, 733, 947, 1291, 1303, 1709, 1831, 1861, 2311, 3011, 3613, 4027, 4093, 4271, 4621, 5333, 8053, 9461, 13331, 13421, 14323, 15739, 18061, 18911, 19867, 25621, 28183, 29327, 31477, 39733, 41603, 47741, 55987, 56731, 66221, 78691, 79423, 93941, 111973, 132371, 183611, 220333, 293261, 439891, 550831, 624031, 794221, 865591, 873643, 1211827, 1248061, 1731181, 2052821, 2912141, 17075731, 26833291, 34151461], (¬ q ∣ x) ∨ (q ∣ x ∧ ¬ q ^ 2 ∣ x)
      · obtain ⟨q, hq, hup | ⟨hqd, hnd⟩⟩ := hex
        · exact fire_UP h8 h9 h25 h49 h121 h961 h1849 h3721 hx hq hup
        · exact fire_DOWN h8 h9 h25 h49 h121 h961 h1849 h3721 hx hq hqd hnd
      · push_neg at hex
        have hsq : ∀ q ∈ [13, 23, 29, 67, 71, 173, 211, 311, 331, 367, 373, 421, 431, 463, 661, 683, 733, 947, 1291, 1303, 1709, 1831, 1861, 2311, 3011, 3613, 4027, 4093, 4271, 4621, 5333, 8053, 9461, 13331, 13421, 14323, 15739, 18061, 18911, 19867, 25621, 28183, 29327, 31477, 39733, 41603, 47741, 55987, 56731, 66221, 78691, 79423, 93941, 111973, 132371, 183611, 220333, 293261, 439891, 550831, 624031, 794221, 865591, 873643, 1211827, 1248061, 1731181, 2052821, 2912141, 17075731, 26833291, 34151461], q ∣ x ∧ q ^ 2 ∣ x := by
          intro q hq
          have hq2 := hex q hq
          exact ⟨by tauto, by tauto⟩
        by_cases hb : ∀ p ∈ x.primeFactors, p < 10 ^ 7
        · exact hR1 x hx hd h8 hL h5 h11 h31 h61 hsq hb
        · push_neg at hb
          exact hR2 x hx hd h8 hL h5 h11 h31 h61 hsq hb
    · exact layer61 hx h8 h9 h25 h5 h61
  · exact layer31 hx h8 h9 h25 h5 h31

end OMA.R_oeis_a014197_R1_H1_R1_H2_R1_H4_R1
