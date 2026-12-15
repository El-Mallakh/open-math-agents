import Mathlib

/-!
# t191: Artin-Rees absorption + forced killer - structural theorems for the mo-285146.H2 route

Created turn 191 (2026-12-11). Purpose: formalize the sliver structure theorems:

1. `t191_iInf_le_smul` (AR absorption): for any ideal m of a Noetherian ring R,
   `iInf m^n <= m . smul (iInf m^n)` - via Artin-Rees
   (`Ideal.exists_pow_inf_eq_pow_smul`) at n = k+1, using `N <= m^k` for all k.
   (Together with the trivial `m . smul N <= N` this is the equality
   `iInf m^n = m . smul (iInf m^n)`.)
2. `t191_exists_killer` (forced killer): `exists r in 1 + m` killing `iInf m^n` -
   det-trick (`Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul`)
   applied to (1) + finite generation (`Ideal.fg_of_isNoetherianRing`).

H2-route consequence (mo-285146.R1.H2, 23pt): any sliver (connected + Noetherian +
huge + finite residue) automatically has N = iInf m^n != 0 with N = m . smul N and a
killer r in 1 + m - the t17x "s = det-trick" structure is FORCED, not assumed. The
local case is already dead (T-B / CIT-local `Ideal.iInf_pow_eq_bot_of_isLocalRing`);
the non-local connected case stays OPEN (witness Z_(2) x Z_(3): N = 0 x Z_(3) != 0,
disconnected, small). Also: m <= Jac(R) iff R local at m - so the module CIT
(`Ideal.iInf_pow_smul_eq_bot_of_le_jacobson`) covers exactly the local case.

Delete rule: merge into the H2 proof file on resolution, or delete when the route
question is closed and unreferenced (t175/t176/t178/t189 precedent).
-/

namespace T191

variable (R : Type*) [CommRing R] [IsNoetherianRing R]

/-- Helper: `I . smul (top : Submodule R R) = I` (simp-normal; probe-verified t191). -/
theorem t191_smul_top (I : Ideal R) : I • (⊤ : Submodule R R) = (I : Submodule R R) := by
  simp

/-- **T191-1 (AR absorption)**: `iInf m^n <= m . smul (iInf m^n)` for any ideal m. -/
theorem t191_iInf_le_smul (m : Ideal R) :
    (⨅ n : ℕ, m ^ n : Submodule R R) ≤ m • (⨅ n : ℕ, m ^ n : Submodule R R) := by
  have hle : ∀ n : ℕ, (⨅ j : ℕ, m ^ j : Submodule R R) ≤ m ^ n := fun n => iInf_le _ n
  obtain ⟨k, hk⟩ :=
    Ideal.exists_pow_inf_eq_pow_smul m (N := (⨅ n : ℕ, m ^ n : Submodule R R))
  have h1 := hk (k + 1) (Nat.le_add_right k 1)
  simp only [t191_smul_top] at h1
  rw [inf_eq_right.mpr (hle (k + 1)), inf_eq_right.mpr (hle k)] at h1
  have h2 : k + 1 - k = 1 := by omega
  rw [h2, pow_one] at h1
  exact h1.le

/-- **T191-2 (forced killer)**: `exists r in 1 + m` with `r * x = 0` for all `x in iInf m^n`. -/
theorem t191_exists_killer (m : Ideal R) :
    ∃ r : R, r - 1 ∈ m ∧ ∀ x ∈ (⨅ n : ℕ, m ^ n : Submodule R R), r * x = 0 := by
  obtain ⟨r, hr1, hr2⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
      (⨅ n : ℕ, m ^ n : Submodule R R)
      (Ideal.fg_of_isNoetherianRing _) (t191_iInf_le_smul R m)
  refine ⟨r, hr1, fun x hx => ?_⟩
  have h := hr2 x hx
  rwa [smul_eq_mul] at h

end T191
