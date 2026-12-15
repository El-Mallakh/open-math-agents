import Mathlib
open Nat
#check @Squarefree
example (r m : ℕ) (hr : r.Prime) (hsq : Squarefree (r * m)) (hne : r ∣ m) : False := by
  obtain ⟨k, hk⟩ := hne
  have h1 : r * r ∣ r * m := by
    use k
    rw [hk, Nat.mul_assoc]
  have h2 := hsq
  rw [Squarefree] at h2
  have h3 := h2 (r * r) h1
  rw [Nat.isUnit_iff] at h3
  have := hr.two_le
  omega
#check @Nat.isUnit_iff
#check @Finset.card_pos
#check @Finset.nonempty_of_ne_empty
