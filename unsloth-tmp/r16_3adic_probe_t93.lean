import Mathlib

/-! probe t93 r2 (R16): the case-B 3-adic layer.
    r1 LESSONS: (a) omega dies on the NEGATED hypothesis q % 5 ≠ 1 in the
    mod-60 pin - take positive disjunctions (the package's support premise
    is already disjunctive q % 5 = 2 ∨ 3 ∨ 4); (b) ext+simp leaves the
    propositional skeleton - finish with tauto; (c) Nat.ModEq.prod needs
    an ascribed typed have first (card_even template); (d) NEVER
    `rw [← hsplit] at h` - it rewrites inside m.primeFactors; go
    goal-directed; (e) Nat.dvd_prime for the prime divisor split.
    P1/P2: witness mod-60 pins. P3: filter product split.
    P4: the parity law. P5: two_pow engine. -/

namespace ProbeR16T93

-- P1: B 3-adic witness pinned mod 60
lemma witness_mod60_B_probe (q : ℕ) (hodd : q % 2 = 1)
    (h15 : q % 15 = 4 ∨ q % 15 = 7 ∨ q % 15 = 13) :
    q % 60 = 7 ∨ q % 60 = 13 ∨ q % 60 = 19 ∨ q % 60 = 37 ∨
    q % 60 = 43 ∨ q % 60 = 49 := by omega

-- P2: t%4=2 branch (all factors 3 mod 4): witness in {7,19,43}
lemma witness_mod60_B_t42_probe (q : ℕ) (hodd : q % 2 = 1)
    (h15 : q % 15 = 4 ∨ q % 15 = 7 ∨ q % 15 = 13) (h4 : q % 4 = 3) :
    q % 60 = 7 ∨ q % 60 = 19 ∨ q % 60 = 43 := by omega

-- P3: product split over filter/complement (stable union route)
lemma prod_split_probe (s : Finset ℕ) :
    (∏ p ∈ s.filter (fun q => q % 3 = 2), p) *
      (∏ p ∈ s.filter (fun q => ¬ q % 3 = 2), p) = ∏ p ∈ s, p := by
  have hun : s.filter (fun q => q % 3 = 2) ∪
      s.filter (fun q => ¬ q % 3 = 2) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdis : Disjoint (s.filter (fun q => q % 3 = 2))
      (s.filter (fun q => ¬ q % 3 = 2)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_filter.mp hx').2 (Finset.mem_filter.mp hx).2
  rw [← Finset.prod_union hdis, hun]

-- P5 (stated first, P4 uses it): 2^k % 3 = 1 -> k even
lemma two_pow_mod3_even_probe (k : ℕ) (h : 2 ^ k % 3 = 1) : k % 2 = 0 := by
  by_contra hodd
  have hodd' : k % 2 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  have hpow : (2:ℕ) ^ (2 * j + 1) % 3 = 2 := by
    have h4 : (4:ℕ) ≡ 1 [MOD 3] := by decide
    have h4j : (4:ℕ) ^ j ≡ 1 [MOD 3] := by simpa using h4.pow j
    have h2j : (4:ℕ) ^ j * 2 ≡ 1 * 2 [MOD 3] := h4j.mul_right 2
    have e : (2:ℕ) ^ (2 * j + 1) = 4 ^ j * 2 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [e]
    exact h2j
  rw [hj] at h
  omega

-- P4: THE PARITY LAW. squarefree m, m = 1 mod 3, no factor = 3:
-- the number of factors q = 2 mod 3 is EVEN.
lemma parity_B_probe (m : ℕ) (hsq : Squarefree m) (hmg : m % 3 = 1)
    (hne3 : ∀ q ∈ m.primeFactors, q ≠ 3) :
    (m.primeFactors.filter (fun q => q % 3 = 2)).card % 2 = 0 := by
  have hpm : ∏ p ∈ m.primeFactors, p = m :=
    Nat.prod_primeFactors_of_squarefree hsq
  have hsplit : (∏ p ∈ m.primeFactors.filter (fun q => q % 3 = 2), p) *
      (∏ p ∈ m.primeFactors.filter (fun q => ¬ q % 3 = 2), p) = m := by
    rw [prod_split_probe]; exact hpm
  have hme2 : (∏ p ∈ m.primeFactors.filter (fun q => q % 3 = 2), p) ≡
      (∏ _x ∈ m.primeFactors.filter (fun q => q % 3 = 2), (2:ℕ)) [MOD 3] :=
    Nat.ModEq.prod (fun p hp => by
      have h2 := (Finset.mem_filter.mp hp).2
      show p % 3 = 2 % 3
      omega)
  rw [Finset.prod_const] at hme2
  have hme1 : (∏ p ∈ m.primeFactors.filter (fun q => ¬ q % 3 = 2), p) ≡
      (∏ _x ∈ m.primeFactors.filter (fun q => ¬ q % 3 = 2), (1:ℕ)) [MOD 3] :=
    Nat.ModEq.prod (fun p hp => by
      have hq := (Finset.mem_filter.mp hp).2
      have hm := (Finset.mem_filter.mp hp).1
      have hne := hne3 p hm
      have hpr := Nat.prime_of_mem_primeFactors hm
      have hq3 : p % 3 ≠ 0 := by
        intro h0
        have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases (Nat.dvd_prime hpr).mp hd with h1 | h1
        · omega
        · omega
      show p % 3 = 1 % 3
      omega)
  rw [Finset.prod_const, one_pow] at hme1
  have e1 : (2:ℕ) ^ (m.primeFactors.filter (fun q => q % 3 = 2)).card * 1 =
      (2:ℕ) ^ (m.primeFactors.filter (fun q => q % 3 = 2)).card := Nat.mul_one _
  have hcomb : m ≡ (2:ℕ) ^ (m.primeFactors.filter (fun q => q % 3 = 2)).card
      [MOD 3] := by
    have h := hme2.mul hme1
    rw [e1] at h
    rw [hsplit] at h
    exact h
  have h2 : m % 3 = (2 ^ (m.primeFactors.filter (fun q => q % 3 = 2)).card) % 3 :=
    hcomb
  rw [hmg] at h2
  exact two_pow_mod3_even_probe _ h2.symm

end ProbeR16T93
