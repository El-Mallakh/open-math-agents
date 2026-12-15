import Mathlib

/-!
# m-world core split (t223, Route-B port step 1)

m-world analog of `core_split` (E254576_H2_draft.lean:536, n-world, equation
n + 1 = 3*phi(n)). The Y2 leaf's equation after bridge_m_world is
12 * phi(m) = 5*m + 1; splitting off a prime factor r with
B = m.primeFactors.erase r, R = prod B, M = prod (q-1 over B):

  * 5*R*r + 1 = 12*M*(r-1)               (the equation, split)
  * r * (12*M - 5*R) = 12*M + 1          (D' := 12*M - 5*R)
  * 1 <= 12*M - 5*R                      (positivity via the same size kill)
  * (r-1) * (12*M - 5*R) = 5*R + 1

The n-world split needs a size lemma (R < 3*M) before D := 3*M - R is usable;
the m-world analogue 5*R < 12*M is proved here by the same by-contraction-size
pattern (if 12*M <= 5*R then 12*M*(r-1) = 5*R*r + 1 >= 12*M*r + 1 > 12*M*r >=
12*M*(r-1), contradiction). D' >= 1 then holds with NO ratio input, so the
m-world split is strictly cleaner than the n-world one. Downstream Route-B
consumers (ratio bound min_at_96_smallest_cross, pairwise Giuga, window
machinery) take D' in place of D.

Caution (draft docstring, t81/t82/t99): the m-world smoothness route does NOT
inherit n-world smooth_le_3507 for free - the n-world argument needs
3*M - R >= (3*m96 - 1)*R with 3*m96 > 1 (M/R slightly ABOVE 1/3, e1_cert),
while the m-world D' = 12*M - 5R >= (12*m96 - 5)*R has 12*m96 - 5 < 0, so the
ratio lower bound alone gives no growth of D'; the equation itself (D' >= 1,
i.e. M/R > 5/12 + 1/(12R)) is the only source of positivity. The port must
therefore re-derive any bound from the equation, not from the ratio.
-/

namespace OMA.A254576YH2.T223Port

open Finset

/-- Bridge: for squarefree q != 0, phi(q) = prod over prime factors of (p - 1).
    (Verbatim copy of the vehicle's banked lemma - standalone-probe pattern.) -/
lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

/-- m-world core split: under 12*phi(m) = 5*m+1 (m squarefree, m != 0), for
    every prime factor r of m, with the erase-r products R (identity) and M
    (pred), the three split identities hold. Mirrors n-world core_split with
    (3,1) -> (12,5) constants; D' positivity via the same size kill. -/
lemma core_split_m (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1)
    (r : ℕ) (hr : r ∈ m.primeFactors) :
    r * (12 * (∏ q ∈ m.primeFactors.erase r, (q - 1)) - 5 * (∏ q ∈ m.primeFactors.erase r, q)) =
        12 * (∏ q ∈ m.primeFactors.erase r, (q - 1)) + 1 ∧
      1 ≤ 12 * (∏ q ∈ m.primeFactors.erase r, (q - 1)) - 5 * (∏ q ∈ m.primeFactors.erase r, q) ∧
      (r - 1) * (12 * (∏ q ∈ m.primeFactors.erase r, (q - 1)) - 5 * (∏ q ∈ m.primeFactors.erase r, q)) =
        5 * (∏ q ∈ m.primeFactors.erase r, q) + 1 := by
  set B := m.primeFactors.erase r with hBdef
  set R := ∏ q ∈ B, q with hRdef
  set M := ∏ q ∈ B, (q - 1) with hMdef
  have hr1 : 1 ≤ r := by
    have := (Nat.prime_of_mem_primeFactors hr).two_le
    omega
  -- m = R * r
  have hnr : m = R * r := by
    have h1 : ∏ q ∈ m.primeFactors, q = m := Nat.prod_primeFactors_of_squarefree hsq
    have h2 : ∏ q ∈ m.primeFactors, q = r * ∏ q ∈ m.primeFactors.erase r, q := by
      have := (Finset.mul_prod_erase m.primeFactors id hr).symm
      simpa using this
    calc m = ∏ q ∈ m.primeFactors, q := h1.symm
      _ = r * ∏ q ∈ m.primeFactors.erase r, q := h2
      _ = r * R := by rw [hRdef]
      _ = R * r := Nat.mul_comm r R
  -- phi(m) = M * (r - 1)
  have hphi : m.totient = M * (r - 1) := by
    rw [phi_eq_prod_pred m hm0 hsq]
    have h1 : ∏ p ∈ m.primeFactors, (p - 1)
        = (r - 1) * ∏ p ∈ m.primeFactors.erase r, (p - 1) :=
      (Finset.mul_prod_erase m.primeFactors (fun p => p - 1) hr).symm
    rw [h1, hMdef]
    ring
  -- the equation, split: 5*R*r + 1 = 12*(M*(r-1))
  have h1 : 5 * R * r + 1 = 12 * (M * (r - 1)) := by
    have h2 : 12 * (M * (r - 1)) = 5 * m + 1 := by rw [← hphi]; exact heq
    have h3 : 5 * m + 1 = 5 * (R * r) + 1 := by rw [hnr]
    have h4 : 5 * (R * r) = 5 * R * r := by ring
    omega
  -- 5*R < 12*M (else the split equation fails by size)
  have h5Rlt : 5 * R < 12 * M := by
    by_contra hge
    push_neg at hge  -- 12*M <= 5*R
    have h1n : 5 * R * r + 1 = (12 * M) * (r - 1) := by
      have : 12 * (M * (r - 1)) = (12 * M) * (r - 1) := by ring
      omega
    have h2 : (12 * M) * (r - 1) ≤ (5 * R) * (r - 1) := Nat.mul_le_mul hge le_rfl
    have h3 : (5 * R) * (r - 1) = 5 * R * r - 5 * R := by rw [Nat.mul_sub, Nat.mul_one]
    omega
  have hD : 1 ≤ 12 * M - 5 * R := by omega
  -- the three claims
  have heq' : r * (12 * M - 5 * R) = 12 * M + 1 := by
    set D := 12 * M - 5 * R with hDdef
    have h12M : 5 * R + D = 12 * M := by rw [hDdef]; omega
    have h1n : 5 * R * r + 1 = (12 * M) * (r - 1) := by
      have : 12 * (M * (r - 1)) = (12 * M) * (r - 1) := by ring
      omega
    have h1' : 5 * R * r + 1 = (5 * R + D) * (r - 1) := by rw [h12M]; exact h1n
    have h2 : (5 * R + D) * (r - 1) = 5 * R * r + D * r - 5 * R - D := by
      have hr1' : 1 ≤ r := by omega
      rw [Nat.mul_sub, Nat.add_mul, Nat.mul_one]
      omega
    rw [h2] at h1'
    have h3 : D * r = D + 5 * R + 1 := by omega
    have h4 : r * D = D * r := Nat.mul_comm r D
    omega
  have hdvd : (r - 1) * (12 * M - 5 * R) = 5 * R + 1 := by
    set D := 12 * M - 5 * R with hDdef
    have h5 : D * r = 12 * M + 1 := by
      have h := heq'
      rw [Nat.mul_comm] at h
      exact h
    have h6 : (r - 1) * D = D * r - D := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm r D]
    omega
  exact ⟨heq', hD, hdvd⟩

end OMA.A254576YH2.T223Port
