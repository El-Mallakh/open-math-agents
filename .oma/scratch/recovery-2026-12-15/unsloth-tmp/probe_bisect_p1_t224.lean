import Mathlib

namespace ProbeT224
open Finset

lemma key_full_final (r : ℕ) (hr : r < 2^98) (hj : 5 * r + 1 = 2^98 * 4) :
    r = 253530120045645880299340641075 := by
  have hpow : (2 : ℕ) ^ 98 = 316912650057057350374175801344 := by norm_num
  rw [hpow] at hr hj
  omega
end ProbeT224
