import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Step H2 of reduction oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 - the EQUATION-LEVEL CORE

Statement (n-world): no n with n != 0, Squarefree n, n = 95 mod 96, coprime to 15,
omega(n) >= 98, |{q in primeFactors : q > 541}| >= 113 satisfies n + 1 = 3*phi(n).

Plan (desk note 2626313):
  1. n-world gates: factors >= 7 (factor_ge_7, kernel-checked this turn); 2-adic
     2^omega | phi(n) => n = 3 mod 4; MOD-4 PARITY: #{q = 3 mod 4} is ODD
     (mod4_parity, kernel-checked this turn - the banked t82 rigidity);
  2. internally |L| >= 845 via the banked omega98_large_cap_cert_B14 certificate
     (14-clause B14 = 1.4127299852, margin 4.85e-5 - copy from the merged omega=97
     proof, ns OMA.A254576E97; makes the |L| >= 113 hypothesis redundant) - TODO;
  3. equation-level kill on the omega >= 845 constrained family - OPEN (t82:
     congruence content exhausted, saturation real at |L|=845, landing width ~1e-2700;
     vectors: exact-invariant search over the pinned tree, pinned-residue counting
     with the mod-4 parity filter).

Banked lemmas below are copies of kernel-checked results from the merged omega=97
proof (proofs/oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean, ns OMA.A254576E97).
-/

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

-- ============ banked copies (merged omega=97 proof, ns OMA.A254576E97) ============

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

-- ============ new this turn (probe-verified, compile_log_probe_mod4_r1.log RC=0) ============

/-- Every prime factor of n is >= 7 (n = 95 mod 96, coprime to 15). -/
lemma factor_ge_7 (n : ℕ) (h95 : n % 96 = 95) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (q : ℕ) (hq : q ∈ n.primeFactors) : 7 ≤ q := by
  have hpp := Nat.prime_of_mem_primeFactors hq
  have hpd := Nat.dvd_of_mem_primeFactors hq
  have hodd : n % 2 = 1 := by omega
  have hq2 : q % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2' | h2'
    · exfalso
      have hdvd : 2 ∣ n := by rw [← h2']; exact hpd
      rw [Nat.dvd_iff_mod_eq_zero] at hdvd
      omega
    · exact h2'
  have hq3 : q ≠ 3 := by
    intro h
    rw [h] at hpd
    exact h3 hpd
  have hq5 : q ≠ 5 := by
    intro h
    rw [h] at hpd
    exact h5 hpd
  have := hpp.two_le
  omega

/-- MOD-4 PARITY (banked t82, formalized): any solution n of n + 1 = 3*phi(n)
with n squarefree, n = 95 mod 96, omega(n) >= 2 has an ODD number of prime
factors q = 3 mod 4. Proof: 2^omega | phi(n) = prod(q-1), omega >= 2 =>
4 | n+1 => n = 3 mod 4; n = prod q (squarefree), each odd q = 1 or 3 mod 4
=> n = 3^k mod 4 with k = #{q = 3 mod 4}; 3^k = 3 mod 4 iff k odd
(9 = 1 mod 4, period 2). -/
lemma mod4_parity (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (h95 : n % 96 = 95)
    (hcard : 2 ≤ n.primeFactors.card) (heq : n + 1 = 3 * n.totient) :
    (n.primeFactors.filter (fun q => q % 4 = 3)).card % 2 = 1 := by
  -- Step 1: 4 | n + 1 (2-adic gate: 2^omega | phi(n), omega >= 2)
  have hodd : n % 2 = 1 := by omega
  have h2 : ∀ p ∈ n.primeFactors, 2 ∣ p - 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hodd' : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h2' | h2'
      · exfalso
        have hdvd : 2 ∣ n := by rw [← h2']; exact hpd
        rw [Nat.dvd_iff_mod_eq_zero] at hdvd
        omega
      · exact h2'
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h3 : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (p - 1) :=
    two_pow_dvd_prod n.primeFactors (fun p => p - 1) h2
  have h4 : 2 ^ 2 ∣ ∏ p ∈ n.primeFactors, (p - 1) :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h3
  rw [← phi_eq_prod_pred n hn0 hsq] at h4
  have h5 : 4 ∣ n + 1 := by
    rw [heq, Nat.mul_comm]
    exact h4.mul_right 3
  have h6 : n % 4 = 3 := by
    have h7 : (n + 1) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h5
    omega
  -- Step 2: n = prod of prime factors (squarefree)
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  -- Step 3: split primeFactors into q = 1 mod 4 and q = 3 mod 4 parts
  have hodd4 : ∀ q ∈ n.primeFactors, q % 4 = 1 ∨ q % 4 = 3 := by
    intro q hq
    have hpp := Nat.prime_of_mem_primeFactors hq
    have hpd := Nat.dvd_of_mem_primeFactors hq
    have : q % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h2' | h2'
      · exfalso
        have hdvd : 2 ∣ n := by rw [← h2']; exact hpd
        rw [Nat.dvd_iff_mod_eq_zero] at hdvd
        omega
      · exact h2'
    omega
  set A := n.primeFactors.filter (fun q => q % 4 = 1)
  set B := n.primeFactors.filter (fun q => q % 4 = 3)
  have hunion : A ∪ B = n.primeFactors := by
    ext q
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hq, -⟩ | ⟨hq, -⟩) <;> exact hq
    · intro hq
      rcases hodd4 q hq with h1 | h3'
      · exact Or.inl ⟨hq, h1⟩
      · exact Or.inr ⟨hq, h3'⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 : q % 4 = 1 := (Finset.mem_filter.mp hq1).2
    have h3 : q % 4 = 3 := (Finset.mem_filter.mp hq2).2
    omega
  have hA : ∏ q ∈ A, q ≡ 1 [MOD 4] := by
    apply Nat.ModEq.prod_one
    intro q hq
    have h1 : q % 4 = 1 := (Finset.mem_filter.mp hq).2
    show q % 4 = 1 % 4
    omega
  have hB : ∏ q ∈ B, q ≡ 3 ^ B.card [MOD 4] := by
    have h1 : ∏ q ∈ B, q ≡ ∏ q ∈ B, (3 : ℕ) [MOD 4] := by
      apply Nat.ModEq.prod
      intro q hq
      have h3 : q % 4 = 3 := (Finset.mem_filter.mp hq).2
      show q % 4 = 3 % 4
      omega
    rwa [Finset.prod_const] at h1
  have hstep : n ≡ 3 ^ B.card [MOD 4] := by
    rw [← hprod, ← hunion, Finset.prod_union hdisj]
    simpa using Nat.ModEq.mul hA hB
  have hfin : 3 ^ B.card % 4 = 3 := by
    have hmod : n % 4 = (3 ^ B.card) % 4 := hstep
    omega
  -- Step 4: 3^k % 4 = 3 forces k odd (else k = 2t, 3^k = 9^t = 1 mod 4)
  by_contra h
  have h2' : B.card % 2 = 0 := by omega
  obtain ⟨t, ht⟩ : ∃ t, B.card = 2 * t := ⟨B.card / 2, by omega⟩
  have h91 : (9 : ℕ) ≡ 1 [MOD 4] := by decide
  have hpow : 3 ^ B.card % 4 = 1 := by
    rw [ht, pow_mul, show (3 : ℕ) ^ 2 = 9 by rfl]
    have h9t : 9 ^ t ≡ 1 [MOD 4] := by
      have := Nat.ModEq.pow t h91
      rwa [one_pow] at this
    have hmod : 9 ^ t % 4 = 1 % 4 := h9t
    omega
  omega

-- ============ solution skeleton ============

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro n hn0 hsq h95 h3 h5 _hge98 _hL113 heq
  -- banked this turn (application sites typecheck):
  have _hpar : (n.primeFactors.filter (fun q => q % 4 = 3)).card % 2 = 1 :=
    mod4_parity n hn0 hsq h95 (by omega) heq
  have _hge7 : ∀ q ∈ n.primeFactors, 7 ≤ q :=
    fun q hq => factor_ge_7 n h95 h3 h5 q hq
  -- step 2 (next turn): |L| >= 845 via the banked omega98_large_cap_cert_B14
  -- certificate (copy from the merged omega=97 proof, ns OMA.A254576E97);
  -- the |L| >= 113 hypothesis is then redundant.
  have _h845 : 845 ≤ (n.primeFactors.filter (fun q => 541 < q)).card := by
    sorry
  -- step 3 (OPEN): equation-level kill on the omega >= 845 constrained family.
  sorry
