import Mathlib

/-!
# L1b - mod-4 parity rigidity (turn 83, equation-core child oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2)

Every solution n of the pinned Giuga-type equation n + 1 = 3*phi(n)
(squarefree, odd, omega(n) >= 2) has an ODD number of prime factors
q = 3 (mod 4).

Proof: 4 | n + 1 (2-adic rigidity: each odd prime factor contributes a 2
to phi, and omega >= 2 gives 4 | phi) => n = 3 (mod 4). Each odd prime is
1 or 3 (mod 4), so n = 3^k (mod 4) with k = #{q | n : q = 3 (mod 4)}.
Since 3^even = 1 and 3^odd = 3 (mod 4), k is odd. (closes)

Empirically validated 4/4 on the Mersenne family n = 2^N - 1
(N = 4, 8, 16, 32; premise 2*phi(n) = n + 1 with v2(n+1) >= 2):
k = 1 (odd) in all four. See unsloth-tmp/verify_saturation_t82.py.

Integration plan: this statement is a rigidity lemma for ANY solution of
the core equation (hypotheses here are strictly weaker than the step
hypotheses omega >= 97 used by rigid_two_adic), so once main_H2's
omega >= 845 core falls, L1b comes along as a documented byproduct.
Standalone (imports Mathlib only) so it can compile independently of the
1430-line draft; on RC=0 it gets folded into E254576_H2_draft.lean
(namespace OMA.A254576E97) and the draft recompiled.
-/

open Finset

namespace OMA.L1b

/-- Bridge: for squarefree q != 0, phi(q) = prod over prime factors of (p - 1).
(Copy of the draft's phi_eq_prod_pred.) -/
lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

/-- 2^|s| divides prod_{x in s} f x when 2 | f x on s.
(Copy of the draft's two_pow_dvd_prod.) -/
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

/-- Cast-commutes-with-product helper (induction proof, avoids cast_prod name risk). -/
lemma cast_prod_nat (s : Finset ℕ) (f : ℕ → ℕ) :
    ((∏ x ∈ s, f x : ℕ) : ZMod 4) = ∏ x ∈ s, (f x : ZMod 4) := by
  classical
  refine Finset.induction_on s ?base ?step
  · simp
  · intro a s ha ih
    simp only [Finset.prod_insert ha]
    rw [Nat.cast_mul, ih]

/-- Reduce a natural cast into ZMod 4 through the residue. -/
lemma cast_mod_four (x : ℕ) : (x : ZMod 4) = ((x % 4 : ℕ) : ZMod 4) := by
  have h4z : ((4 : ℕ) : ZMod 4) = 0 := by decide
  have e : (x : ZMod 4) = ((x % 4 : ℕ) : ZMod 4) + ((4 : ℕ) : ZMod 4) * ((x / 4 : ℕ) : ZMod 4) := by
    have := congrArg (fun n : ℕ => (n : ZMod 4)) ((Nat.mod_add_div x 4).symm)
    rw [Nat.cast_add, Nat.cast_mul] at this
    exact this
  rw [e, h4z]
  simp

/-- Product of ZMod 4 residues: if every p in s is 1 or 3 mod 4, the product
of the casts equals 3^k where k counts the factors that are 3 mod 4. -/
lemma prod_zmod_four (s : Finset ℕ) :
    (∀ p ∈ s, p % 4 = 1 ∨ p % 4 = 3) →
    (∏ p ∈ s, (p : ZMod 4)) = (3 : ZMod 4) ^ (s.filter (fun p => p % 4 = 3)).card := by
  classical
  refine Finset.induction_on s ?base ?step
  · intro _; simp
  · intro a s ha ih hs
    have ha4 : a % 4 = 1 ∨ a % 4 = 3 := hs a (Finset.mem_insert_self a s)
    have hs4 : ∀ p ∈ s, p % 4 = 1 ∨ p % 4 = 3 :=
      fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, ih hs4]
    rcases ha4 with h1 | h3
    · -- a = 1 (mod 4): filter unchanged, factor is 1
      have ha1 : (a : ZMod 4) = 1 := by rw [cast_mod_four a, h1]; decide
      have hf : (insert a s).filter (fun p => p % 4 = 3)
          = s.filter (fun p => p % 4 = 3) := by
        ext x
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hx, hx3⟩
          · exfalso; omega
          · exact ⟨hx, hx3⟩
        · rintro ⟨hx, hx3⟩
          exact ⟨Or.inr hx, hx3⟩
      rw [hf, ha1, one_mul]
    · -- a = 3 (mod 4): filter gains a; factor is 3
      have ha3 : (a : ZMod 4) = 3 := by rw [cast_mod_four a, h3]; decide
      have hnf : a ∉ s.filter (fun p => p % 4 = 3) :=
        fun h => ha ((Finset.mem_filter.mp h).1)
      have hf : (insert a s).filter (fun p => p % 4 = 3)
          = insert a (s.filter (fun p => p % 4 = 3)) := by
        ext x
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hx, hx3⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hx3⟩
        · rintro (rfl | ⟨hx, hx3⟩)
          · exact ⟨Or.inl rfl, h3⟩
          · exact ⟨Or.inr hx, hx3⟩
      rw [hf, ha3, Finset.card_insert_of_notMem hnf, pow_succ]
      ring

/-- odd prime factors are 1 or 3 mod 4 (helper used twice below). -/
lemma odd_prime_mod_four (q : ℕ) (hodd : q % 2 = 1) (p : ℕ) (hp : p ∈ q.primeFactors) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hodd' : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2' | h2'
    · exfalso
      have hdvd : 2 ∣ q := by rw [← h2']; exact Nat.dvd_of_mem_primeFactors hp
      rw [Nat.dvd_iff_mod_eq_zero] at hdvd
      omega
    · exact h2'
  have hlt : p % 4 < 4 := Nat.mod_lt p (by decide)
  have hne0 : p % 4 ≠ 0 := by
    intro h
    have hd : 2 ∣ p := Nat.dvd_trans (by decide) (Nat.dvd_of_mod_eq_zero h)
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    omega
  have hne2 : p % 4 ≠ 2 := by
    intro h
    have : p % 2 = 0 := by omega
    omega
  omega

/-- L1b (mod-4 parity rigidity): q odd, squarefree, q != 0, q + 1 = 3*phi(q),
omega(q) >= 2  =>  #{p in primeFactors(q) : p = 3 (mod 4)} is odd. -/
theorem odd_count_three_mod_four (q : ℕ) (hq0 : q ≠ 0) (hodd : q % 2 = 1)
    (hsq : Squarefree q) (hcard : 2 ≤ q.primeFactors.card) (heq : q + 1 = 3 * q.totient) :
    Odd (q.primeFactors.filter (fun p => p % 4 = 3)).card := by
  -- Step 1: 4 | q + 1 (two 2-adic factors in phi(q))
  have h2 : ∀ p ∈ q.primeFactors, 2 ∣ p - 1 := by
    intro p hp
    have hres4 := odd_prime_mod_four q hodd p hp
    have hodd' : p % 2 = 1 := by omega
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hphi : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := phi_eq_prod_pred q hq0 hsq
  have h4q : 4 ∣ q + 1 := by
    have h4 : 4 ∣ ∏ p ∈ q.primeFactors, (p - 1) :=
      Nat.dvd_trans (pow_dvd_pow 2 (by omega))
        (two_pow_dvd_prod q.primeFactors (fun p => p - 1) h2)
    rw [← hphi] at h4
    rw [heq]
    exact Nat.dvd_trans h4 (Nat.dvd_mul_left q.totient 3)
  have hq4 : q % 4 = 3 := by
    have h0 : (q + 1) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h4q
    have := Nat.mod_add_div q 4
    omega
  -- Step 2: residues in ZMod 4
  have hres : ∀ p ∈ q.primeFactors, p % 4 = 1 ∨ p % 4 = 3 :=
    fun p hp => odd_prime_mod_four q hodd p hp
  have hqz : (q : ZMod 4) = 3 := by rw [cast_mod_four q, hq4]; decide
  have hprodz : (∏ p ∈ q.primeFactors, (p : ZMod 4)) = 3 := by
    have e : (∏ p ∈ q.primeFactors, (p : ZMod 4))
        = ((∏ p ∈ q.primeFactors, p : ℕ) : ZMod 4) :=
      (cast_prod_nat q.primeFactors (fun p => p)).symm
    rw [e, Nat.prod_primeFactors_of_squarefree hsq]
    exact hqz
  -- Step 3: 3^k = 3 in ZMod 4 forces k odd
  have hmain := prod_zmod_four q.primeFactors hres
  rw [hmain] at hprodz
  set k := (q.primeFactors.filter (fun p => p % 4 = 3)).card
  have h32 : (3 : ZMod 4) ^ 2 = 1 := by decide
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · exfalso
    have e : (3 : ZMod 4) ^ k = 1 := by
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
      rw [ht, pow_mul, h32, one_pow]
    rw [e] at hprodz
    exact (by decide : (1 : ZMod 4) ≠ 3) hprodz
  · exact Nat.odd_iff.mpr h

end OMA.L1b
