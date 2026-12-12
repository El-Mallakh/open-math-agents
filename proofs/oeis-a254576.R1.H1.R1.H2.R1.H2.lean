import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1
import Mathlib

/-!
# oeis-a254576.R1.H1.R1.H2.R1.H2 - the SIBLING H2 leaf (the 5 !| (p-2) branch)

Target (merged module `OMA.R_oeis_a254576_R1_H1_R1_H2_R1`, file
reductions/oeis-a254576.R1.H1.R1.H2.R1.lean line 50):

    def H2 : Prop := forall p : Nat, p.Prime -> Squarefree (p - 2) -> Not (3 | p - 2) ->
      5 <= (p - 2).primeFactors.card -> p % 96 = 1 -> Not (5 | p - 2) ->
      p - 1 != Nat.totient (p - 2) * 3

This is the SIBLING of the leaf the desk-note lane has been grinding since
t147 (oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2, the 5 | (p-2) branch, m-world
equation 12*phi(m) = 5*m+1). Here q = p - 2 is NOT divisible by 5, so the
equation stays in n-world form

    n + 1 = 3 * phi(n)      with n = p - 2,  n odd, squarefree, 3 !| n, 5 !| n,
                             omega(n) >= 5,  n = 95 mod 96  (from p = 1 mod 96).

## STATUS (t230)

Kernel-proven below: the whole n-world gate system - n odd, n = 95 mod 96,
every prime factor >= 7, phi(n) = prod (q-1), the per-prime Giuga system,
the L1 pair-kill (no prime factor divides another's q - 1), and the 2-adic
gate v2(n+1) >= omega(n) (NEW here: the n-world analogue of the H1 branch's
v2_5m1_ge_two_add_card, t228). The single remaining gap is the isolated
open core `sibling_kill_n` (one sorry), exactly as `rigid_kill_m` is for the
H1 branch.

External (NOT in the kernel yet, t229 artifact lts/sibling_cert3m_t229.json):
an EXACT rational LP-duality certificate shows every L1-independent set of
primes >= 7 below 3e6 has weight sum log(q/(q-1)) <= 1.03717894909, while a
solution would need log(3n/(n+1)) >= log(3*323323/323324) = 1.09860919579
(n >= 7*11*13*17*19 = 323323 from omega >= 5 and factors >= 7). Hence every
candidate n has a prime factor >= 3,000,000. Porting that certificate into
Lean (a finite MWIS optimality statement) is the natural bridge that would
turn it into a kernel theorem; until then it stays an artifact.

The gates are CRT/valuation consistent (n = 95 mod 96 => 32 | n+1, which the
2-adic gate predicts), so no gate contradiction exists - the wall is the
Diophantine equation itself, the same Mertens-scale wall as the H1 branch.
-/

namespace OMA.A254576SiblingH2

open Finset

-- ===== banked n-world lemmas (verbatim copies, credited) =====
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)

/-- Building block: 2^card divides any product whose factors are all even. -/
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

/-- padicValNat 2 is additive over finite products of nonzero factors
(Finset induction - Mathlib has no padicValNat.prod). -/
lemma padicValNat_finset_prod (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  have : Fact (2 : ℕ).Prime := ⟨by decide⟩
  classical
  revert hf
  refine Finset.induction_on s ?base ?step
  · intro _
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact padicValNat_one_right 2
  · intro a s ha ih hf
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr (fun x hx => hf x (Finset.mem_insert_of_mem hx))),
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

/-- L3 (per-prime Giuga system, divisibility form): under q + 1 = 3*phi(q)
    with q squarefree, every prime factor r of q satisfies
    r | 3 * prod_{p in q.primeFactors, p != r} (p - 1) + 1. -/
lemma giuga_dvd (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) (heq : q + 1 = 3 * q.totient)
    (r : ℕ) (hr : r ∈ q.primeFactors) :
    r ∣ 3 * ∏ p ∈ q.primeFactors.erase r, (p - 1) + 1 := by
  have hprod : ∏ p ∈ q.primeFactors, (p - 1) = (r - 1) * ∏ p ∈ q.primeFactors.erase r, (p - 1) :=
    (Finset.mul_prod_erase q.primeFactors (fun p => p - 1) hr).symm
  have hphi : q.totient = (r - 1) * ∏ p ∈ q.primeFactors.erase r, (p - 1) := by
    rw [phi_eq_prod_pred q hq0 hsq, hprod]
  have hr2 : 2 ≤ r := (Nat.prime_of_mem_primeFactors hr).two_le
  set P := ∏ p ∈ q.primeFactors.erase r, (p - 1) with hPdef
  have heq' : q + 1 = 3 * ((r - 1) * P) := by rw [heq, hphi]
  have hdist : 3 * ((r - 1) * P) = 3 * r * P - 3 * P := by
    calc 3 * ((r - 1) * P) = (3 * (r - 1)) * P := by ring
      _ = (3 * r - 3) * P := by rw [show 3 * (r - 1) = 3 * r - 3 by omega]
      _ = 3 * r * P - 3 * P := Nat.sub_mul (3 * r) 3 P
  have hsum : q + 1 + 3 * P = 3 * r * P := by omega
  have hd1 : r ∣ q := Nat.dvd_of_mem_primeFactors hr
  obtain ⟨k, hk⟩ := hd1
  have hC : r * (3 * P) = r * k + 1 + 3 * P := by
    calc r * (3 * P) = 3 * r * P := by ring
      _ = q + 1 + 3 * P := hsum.symm
      _ = r * k + 1 + 3 * P := by rw [hk]
  have hle : k ≤ 3 * P := by
    by_contra hlt
    have hlt' : 3 * P < k := by omega
    have hrpos : 0 < r := by omega
    have h1 : r * (3 * P) < r * k := Nat.mul_lt_mul_of_pos_left hlt' hrpos
    omega
  have h2 : r * (3 * P - k) + r * k = r * (3 * P) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have h3 : r * (3 * P - k) = 1 + 3 * P := by omega
  exact ⟨3 * P - k, by rw [h3]; omega⟩

/-- Under the step hypotheses every prime factor of n = p - 2 is >= 7. -/
lemma factors_ge_7 (n : ℕ) (hodd : n % 2 = 1) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    ∀ q ∈ n.primeFactors, 7 ≤ q := by
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  by_contra hlt
  have hq7 : q < 7 := by omega
  have h2 := hqp.two_le
  interval_cases q
  · rw [Nat.dvd_iff_mod_eq_zero] at hqd
    omega
  · exact h3 hqd
  · exact absurd hqp (by norm_num)
  · exact h5 hqd
  · exact absurd hqp (by norm_num)

/-- L1 (pair-divisibility kill, n-world): for p != q in n.primeFactors with
    n + 1 = 3*phi(n), n squarefree, n != 0: ¬ p ∣ q - 1. This is exactly the
    independence condition the t229/t230 MWIS certificates are about. -/
lemma pairwise_no_dvd_pred (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n)
    (heq : n + 1 = 3 * n.totient) (p q : ℕ)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    ¬ p ∣ q - 1 := by
  intro h
  have hq' : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩
  have h1 : (q - 1) ∣ ∏ p' ∈ n.primeFactors.erase p, (p' - 1) :=
    Finset.dvd_prod_of_mem (fun p' => p' - 1) hq'
  have h2 : p ∣ ∏ p' ∈ n.primeFactors.erase p, (p' - 1) := Nat.dvd_trans h h1
  have h3 : p ∣ 3 * ∏ p' ∈ n.primeFactors.erase p, (p' - 1) :=
    Nat.dvd_trans h2 (Nat.dvd_mul_left _ _)
  have h4 := giuga_dvd n hn0 hsq heq p hp
  have h5 : p ∣ 1 := by
    obtain ⟨k, hk⟩ := h4
    obtain ⟨j, hj⟩ := h3
    have hkle : j < k := by
      by_contra hge
      push_neg at hge
      have : p * k ≤ p * j := Nat.mul_le_mul_left _ hge
      omega
    use k - j
    have : p * (k - j) = p * k - p * j := by rw [Nat.mul_sub]
    omega
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have : p ≤ 1 := Nat.le_of_dvd (by norm_num) h5
  omega

-- ===== new n-world gates (t230) =====

/-- Every prime factor of an odd n is odd. -/
lemma factor_odd (n : ℕ) (hodd : n % 2 = 1) (q : ℕ) (hq : q ∈ n.primeFactors) :
    q % 2 = 1 := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  by_contra h
  have hq2 : q = 2 := by
    rcases hqp.eq_two_or_odd with h' | h'
    · exact h'
    · omega
  have h2n : 2 ∣ n := by rw [← hq2]; exact hd
  have : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2n
  omega

/-- 2-ADIC GATE (n-world, NEW t230): under n + 1 = 3*phi(n) with n squarefree
    and odd, v2(n+1) >= omega(n). Every q - 1 with q | n is even (factor_odd),
    so padicValNat 2 (q - 1) >= 1 termwise, and padicValNat 2 is additive over
    the product (padicValNat_finset_prod); v2(3) = 0. The n-world analogue of
    the H1 branch's v2_5m1_ge_two_add_card (t228): with omega(n) >= 5 it gives
    32 | n + 1, which is consistent with n = 95 mod 96 - so the gate documents
    the residue system instead of killing. PROVEN t230. -/
theorem v2_nplus1_ge_card (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (heq : n + 1 = 3 * n.totient) :
    n.primeFactors.card ≤ padicValNat 2 (n + 1) := by
  have hphi : n.totient = ∏ q ∈ n.primeFactors, (q - 1) := phi_eq_prod_pred n hn0 hsq
  have hq0 : ∀ q ∈ n.primeFactors, q - 1 ≠ 0 := by
    intro q hq
    have h1q : 1 < q := (Nat.prime_of_mem_primeFactors hq).one_lt
    omega
  have hne : ∏ q ∈ n.primeFactors, (q - 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr hq0
  have hphi0 : n.totient ≠ 0 := by rw [hphi]; exact hne
  have h3v : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  calc n.primeFactors.card
      = ∑ q ∈ n.primeFactors, 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    _ ≤ ∑ q ∈ n.primeFactors, padicValNat 2 (q - 1) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq1 : q % 2 = 1 := factor_odd n hodd q hq
          have h2 : 2 ∣ q - 1 := by omega
          have h1q : 1 < q := (Nat.prime_of_mem_primeFactors hq).one_lt
          have hq10 : q - 1 ≠ 0 := by omega
          obtain ⟨k, hk⟩ := h2
          have hk0 : k ≠ 0 := by
            intro hz; rw [hz] at hk; omega
          have : Fact (2 : ℕ).Prime := ⟨by decide⟩
          have hmul : padicValNat 2 (2 * k) = 1 + padicValNat 2 k := by
            rw [padicValNat.mul (by norm_num) hk0, padicValNat_self]
          have hq1' : padicValNat 2 (q - 1) = padicValNat 2 (2 * k) := by rw [hk]
          omega
    _ = padicValNat 2 (∏ q ∈ n.primeFactors, (q - 1)) :=
        (padicValNat_finset_prod _ _ hq0).symm
    _ = padicValNat 2 (n.totient) := by rw [← hphi]
    _ = padicValNat 2 (n.totient) + padicValNat 2 3 := by omega
    _ = padicValNat 2 (3 * n.totient) := by
          rw [padicValNat.mul (show (3 : ℕ) ≠ 0 by decide) hphi0]
          omega
    _ = padicValNat 2 (n + 1) := by rw [heq]

/-- 2-ADIC GATE, divisibility form (NEW t231): 2^omega(n) divides n + 1. Direct
from the gate above in elementary form: every q - 1 with q | n is even
(factor_odd), so two_pow_dvd_prod gives 2^omega(n) | phi(n) = prod (q-1), and
n + 1 = 3 * phi(n). With omega(n) >= 5 this is 32 | n + 1, consistent with
n = 95 mod 96. PROVEN t231. -/
theorem pow_two_card_dvd_nplus1 (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n)
    (hodd : n % 2 = 1) (heq : n + 1 = 3 * n.totient) :
    2 ^ n.primeFactors.card ∣ n + 1 := by
  have h2 : ∀ q ∈ n.primeFactors, 2 ∣ q - 1 := by
    intro q hq
    have hq1 : q % 2 = 1 := factor_odd n hodd q hq
    omega
  have hpow : 2 ^ n.primeFactors.card ∣ ∏ q ∈ n.primeFactors, (q - 1) :=
    two_pow_dvd_prod _ _ h2
  have hphi : n.totient = ∏ q ∈ n.primeFactors, (q - 1) := phi_eq_prod_pred n hn0 hsq
  obtain ⟨k, hk⟩ := hpow
  rw [heq, hphi]
  use 3 * k
  rw [hk]
  ring

/-- 96 divides n + 1 (NEW t231): from n = 95 mod 96 (the p-world hypothesis
p % 96 = 1). Combines with the 2-adic gate: the residue system is consistent,
so no gate contradiction exists - the wall is the equation itself. -/
theorem dvd_96_nplus1 (n : ℕ) (h95 : n % 96 = 95) : 96 ∣ n + 1 := by
  have h1 : (n + 1) % 96 = 0 := by omega
  exact Nat.dvd_of_mod_eq_zero h1

/-- SIZE BOUND (NEW t231): omega(n) >= 5 with every prime factor >= 7 forces
n >= 7^5 = 16807. (The leaf's sharper 7*11*13*17*19 = 323323 needs an ordering
of the distinct factors; 7^5 already exceeds every threshold used by the
external exact certificates, whose margins are >= 0.06.) PROVEN t231. -/
theorem n_ge_seven_pow_five (n : ℕ) (hsq : Squarefree n) (hcard : 5 ≤ n.primeFactors.card)
    (hodd : n % 2 = 1) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) : 7 ^ 5 ≤ n := by
  have hge7 := factors_ge_7 n hodd h3 h5
  have hle : ∏ q ∈ n.primeFactors, (7 : ℕ) ≤ ∏ q ∈ n.primeFactors, q := by
    apply Finset.prod_le_prod
    · intro q hq; omega
    · intro q hq; exact hge7 q hq
  have hconst : ∏ q ∈ n.primeFactors, (7 : ℕ) = 7 ^ n.primeFactors.card := by
    rw [Finset.prod_const]
  have hpow : 7 ^ 5 ≤ 7 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hcard
  have hnm : ∏ q ∈ n.primeFactors, q = n := Nat.prod_primeFactors_of_squarefree hsq
  omega

/-- THE ISOLATED OPEN CORE of the sibling leaf: the single remaining gap,
    stripped of every kernel-proven gate above. Everything derivable from
    (heq, hsq, hodd, h3, h5) is derived inside and deliberately NOT a
    hypothesis: n != 0, factors >= 7, the Giuga system, the L1 pair-kill and
    the 2-adic gate. Status: OPEN - the same Mertens-scale wall as the H1
    branch's rigid_kill_m. The external exact-rational MWIS certificate
    (t229, lts/sibling_cert3m_t229.json) proves every candidate n has a prime
    factor >= 3e6; certifying that finite statement in Lean is the bridge. -/
theorem sibling_kill_n (n : ℕ) (heq : n + 1 = 3 * n.totient) (hsq : Squarefree n)
    (hodd : n % 2 = 1) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (hcard : 5 ≤ n.primeFactors.card) (h95 : n % 96 = 95) : False := by
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, Nat.totient_zero] at heq
    omega
  have hge7 := factors_ge_7 n hodd h3 h5
  have hgiuga : ∀ r ∈ n.primeFactors,
      r ∣ 3 * ∏ p ∈ n.primeFactors.erase r, (p - 1) + 1 :=
    fun r hr => giuga_dvd n hn0 hsq heq r hr
  have hl1 : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → ¬ p ∣ q - 1 :=
    fun p hp q hq hne => pairwise_no_dvd_pred n hn0 hsq heq p q hp hq hne
  have hv2 : n.primeFactors.card ≤ padicValNat 2 (n + 1) :=
    v2_nplus1_ge_card n hn0 hsq hodd heq
  sorry

/-- The sibling H2 target as equation => False: the p-world hypotheses of
    def H2 produce n = p - 2 with every gate above, and the open core kills. -/
theorem sibling_core_h2 (p : ℕ) (hp : p.Prime) (hsq : Squarefree (p - 2))
    (h3 : ¬ 3 ∣ p - 2) (hcard : 5 ≤ (p - 2).primeFactors.card) (h96 : p % 96 = 1)
    (h5 : ¬ 5 ∣ p - 2) (heq : p - 1 = Nat.totient (p - 2) * 3) : False := by
  set n := p - 2 with hn
  have hp2 : 2 ≤ p := hp.two_le
  have hodd : n % 2 = 1 := by omega
  have h95 : n % 96 = 95 := by omega
  have heq' : n + 1 = 3 * n.totient := by
    have h1 : n + 1 = p - 1 := by simp only [hn]; omega
    have h2 : n.totient = (p - 2).totient := by simp only [hn]
    rw [h1, h2, heq]
    omega
  exact sibling_kill_n n heq' hsq hodd h3 h5 hcard h95

end OMA.A254576SiblingH2

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1.H2 := by
  intro p hp hsq h3 hcard h96 h5 heq
  exact OMA.A254576SiblingH2.sibling_core_h2 p hp hsq h3 hcard h96 h5 heq
