import Mathlib

namespace ProbeT224
open Finset

lemma key_full_gate (r j : ℕ) (hr : r < 2^98) (hj : 5 * r + 1 = 2^98 * j) : j = 4 := by
  have hpow : (2 : ℕ) ^ 98 = 316912650057057350374175801344 := by norm_num
  rw [hpow] at hr hj
  rcases j with _ | _ | _ | _ | _ | k
  · omega
  · omega
  · omega
  · omega
  · rfl
  · exfalso
    omega
end ProbeT224
