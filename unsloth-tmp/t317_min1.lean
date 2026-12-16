import Mathlib
open Nat
open Set Real
theorem totientProduct {n : ℕ} (sf : Squarefree n) (hn : 0 < n) :
    n.totient = ∏ q ∈ n.primeFactors, (q-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree sf,
    Nat.div_self hn, one_mul]
