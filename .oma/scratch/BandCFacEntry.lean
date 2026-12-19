import Mathlib
-- BandCFacEntry.lean (t387) -- proof-carrying gap-node factorization entry.
-- Shared home for the 36 table parts + the FacTableAll lookup file (no imports:
-- pure core structure; hprime carries the FacP prime certificates, heq pins
-- N0 = 4*(D*Q)^2 - k*(2*D*Q+1) by rfl on literals).
structure BandCFacEntry where
  C : ℕ
  D : ℕ
  P : ℕ
  Q : ℕ
  lo : ℕ
  hi : ℕ
  k : ℕ
  N0 : ℕ
  pe : List (ℕ × ℕ)
  hprime : ∀ q e, (q, e) ∈ pe → Nat.Prime q
  heq : N0 = 4 * (D * Q) ^ 2 - k * (2 * D * Q + 1)
