-- probe_t383_native.lean -- native_decide feasibility for 123-bit ZMod checks (t18).
import Mathlib

-- (1) full congruence check a^(p-1) = 1 [MOD p] via ZMod pow (modular, GMP)
example : (2 : ZMod 8425757095895122845293894923180813813) ^ (8425757095895122845293894923180813812) = 1 := by
  native_decide

-- (2) intermediate residue a^((p-1)/2) = -1 [MOD p]
example : (2 : ZMod 8425757095895122845293894923180813813) ^ (4212878547947561422646947461590406906) = -1 := by
  native_decide

-- (3) coprime check with PRECOMPUTED residue literal: gcd(v-1, p) = 1, v = p-1
example : Nat.Coprime (8425757095895122845293894923180813811) 8425757095895122845293894923180813813 := by
  native_decide

-- (4) the ModEq form needed by prime_of_pocklington, bridged from ZMod
example : (2 : ℕ) ^ (8425757095895122845293894923180813812) ≡ 1 [MOD 8425757095895122845293894923180813813] :=
  (ZMod.natCast_eq_natCast_iff _ _ 8425757095895122845293894923180813813).mp (by
    rw [Nat.cast_pow, Nat.cast_one]
    native_decide)
