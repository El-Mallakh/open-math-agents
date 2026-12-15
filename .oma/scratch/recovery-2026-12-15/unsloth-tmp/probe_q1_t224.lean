import Mathlib

namespace ProbeQ

lemma gate_mod5_case (x : ℕ) (h1 : 1 = (4 * x) % 5) (hx : x < 5) : x = 4 := by
  omega
end ProbeQ
