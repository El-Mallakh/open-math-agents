import Mathlib

/-!
# t192: Sliver anatomy - the sliver quotient is automatically separated + #N > c for huge rings

Created turn 192 (2026-12-11). New content for the mo-285146.H2 route (23pt target;
bank chain t175 -> t176 -> t178 -> t189 -> t191):

1. `t192_quot_separated` (NEW): for Noetherian R, ideal m, N = iInf m^n,
   q = Quotient.mk N:  `iInf (m.map q)^n = bot` in R/N - the sliver quotient is
   AUTOMATICALLY m-bar-separated. Element-wise lifting proof (lift x through the
   surjection q; y in m^n with q y = x forces z - y in N <= m^n, hence z in N and
   x = q z = 0). Gateway fact for CIT / det-trick arguments on R/N: t191's gap was
   that CIT-Jac needs m <= Jac(R) <=> R local; the separated quotient is where those
   tools become applicable.

2. Self-contained cardinal chain (via Mathlib's `Ideal.finite_quotient_pow`; the long
   `quotient_pow_finite_gen` copy of t189 is NOT needed):
   `t192_mk_pi_pow_le_continuum`, `t192_card_quotient_iInf_le` (mirrors t189 T-C(ii):
   #(R / iInf m^n) <= c for ANY ideal with finite residue).

3. `t192_huge_sliver_card` (NEW - sharpens t189 T-C'): Finite (R/m) + c < #R
   => c < #(iInf m^n). Fiber bound r |-> (r - surjInv (pi r), pi r) + mk_prod +
   `Cardinal.mul_le_of_le`. Upgrades "N != 0" to "N is huge": for a huge ring with a
   finite residue field the ENTIRE huge part lives inside the sliver N.

4. `t192_sliver_anatomy` (bundle - the forced anatomy of any candidate sliver):
   N != 0 AND c < #N AND #(R/N) <= c AND N = m .smul N AND (exists r in 1+m killing N)
   AND N <= m^n for all n. The AR-absorption + killer items are COPIED from the t191
   bank (credited in place; dedupe at assembly).

Delete rule: merge into the H2 proof file on resolution, or delete when the route
question is closed and unreferenced (t175/t176/t178/t189/t191 precedent).
-/

namespace T192

variable (R : Type*) [CommRing R] [IsNoetherianRing R]

/-! ### 0. Copied from the t191 bank (credited; dedupe at assembly) -/

/-- Helper: `I . smul (top : Submodule R R) = I` (copied from t191 `t191_smul_top`). -/
theorem t192_smul_top (I : Ideal R) : I • (⊤ : Submodule R R) = (I : Submodule R R) := by
  simp

/-- **AR absorption** (copied from t191 `t191_iInf_le_smul`): `iInf m^n <= m . smul (iInf m^n)`,
unconditional, via Artin-Rees. -/
theorem t192_iInf_le_smul (m : Ideal R) :
    (⨅ n : ℕ, m ^ n : Submodule R R) ≤ m • (⨅ n : ℕ, m ^ n : Submodule R R) := by
  have hle : ∀ n : ℕ, (⨅ j : ℕ, m ^ j : Submodule R R) ≤ m ^ n := fun n => iInf_le _ n
  obtain ⟨k, hk⟩ :=
    Ideal.exists_pow_inf_eq_pow_smul m (N := (⨅ n : ℕ, m ^ n : Submodule R R))
  have h1 := hk (k + 1) (Nat.le_add_right k 1)
  simp only [t192_smul_top] at h1
  rw [inf_eq_right.mpr (hle (k + 1)), inf_eq_right.mpr (hle k)] at h1
  have h2 : k + 1 - k = 1 := by omega
  rw [h2, pow_one] at h1
  exact h1.le

/-- **Forced killer** (copied from t191 `t191_exists_killer`): exists r in 1 + m killing iInf m^n. -/
theorem t192_exists_killer (m : Ideal R) :
    ∃ r : R, r - 1 ∈ m ∧ ∀ x ∈ (⨅ n : ℕ, m ^ n : Submodule R R), r * x = 0 := by
  obtain ⟨r, hr1, hr2⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
      (⨅ n : ℕ, m ^ n : Submodule R R)
      (Ideal.fg_of_isNoetherianRing _) (t192_iInf_le_smul R m)
  refine ⟨r, hr1, fun x hx => ?_⟩
  have h := hr2 x hx
  rwa [smul_eq_mul] at h

/-! ### 1. NEW: the sliver quotient is automatically separated -/

/-- **t192-1**: for any ideal m of any Noetherian R, the quotient R/(iInf m^n) is
separated with respect to the image of m: `iInf (m.map q)^n = bot`. -/
theorem t192_quot_separated (m : Ideal R) :
    ⨅ n : ℕ, (m.map (Ideal.Quotient.mk (⨅ k : ℕ, m ^ k))) ^ n
      = (⊥ : Ideal (R ⧸ (⨅ k : ℕ, m ^ k))) := by
  have hsurj : Function.Surjective (Ideal.Quotient.mk (⨅ k : ℕ, m ^ k)) :=
    Ideal.Quotient.mk_surjective
  have key : ∀ x : R ⧸ (⨅ k : ℕ, m ^ k),
      (∀ n : ℕ, x ∈ (m.map (Ideal.Quotient.mk (⨅ k : ℕ, m ^ k))) ^ n) → x = 0 := by
    intro x hx
    obtain ⟨z, hz⟩ := hsurj x
    have hzN : ∀ n : ℕ, z ∈ m ^ n := by
      intro n
      have h1 : x ∈ (m.map (Ideal.Quotient.mk (⨅ k : ℕ, m ^ k))) ^ n := hx n
      rw [← Ideal.map_pow] at h1
      obtain ⟨y, hy, hyx⟩ :=
        (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk (⨅ k : ℕ, m ^ k)) hsurj).mp h1
      have hzy : Ideal.Quotient.mk (⨅ k : ℕ, m ^ k) (z - y) = 0 := by
        rw [map_sub, hz, hyx, sub_self]
      have hzyN : z - y ∈ (⨅ k : ℕ, m ^ k : Ideal R) :=
        Ideal.Quotient.eq_zero_iff_mem.mp hzy
      have hle : (⨅ k : ℕ, m ^ k : Ideal R) ≤ m ^ n := iInf_le _ n
      have hzz : z = y + (z - y) := by abel
      rw [hzz]
      exact add_mem hy (hle hzyN)
    have hx0 : Ideal.Quotient.mk (⨅ k : ℕ, m ^ k) z = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr ((Submodule.mem_iInf _).mpr hzN)
    rw [← hz]
    exact hx0
  refine le_antisymm ?_ bot_le
  intro x hx
  have hx0 : x = 0 := key x ((Submodule.mem_iInf _).mp hx)
  rw [hx0]
  exact Ideal.mem_bot.mpr rfl

/-! ### 2. Cardinal chain (self-contained via Ideal.finite_quotient_pow) -/

theorem t192_mk_pi_pow_le_continuum (m : Ideal R) (hfin : Finite (R ⧸ m)) :
    Cardinal.mk (∀ n : ℕ, R ⧸ m ^ n) ≤ Cardinal.continuum := by
  classical
  haveI := hfin
  have hfinpow : ∀ n : ℕ, Finite (R ⧸ m ^ n) :=
    fun n => Ideal.finite_quotient_pow (Ideal.fg_of_isNoetherianRing m) n
  calc Cardinal.mk (∀ n : ℕ, R ⧸ m ^ n)
      = Cardinal.prod fun n : ℕ => Cardinal.mk (R ⧸ m ^ n) := by
        rw [Cardinal.mk_pi]
    _ ≤ Cardinal.prod fun _ : ℕ => Cardinal.aleph0 := Cardinal.prod_le_prod _ _ (fun n => by
        haveI := hfinpow n
        exact Cardinal.mk_le_aleph0)
    _ = Cardinal.aleph0 ^ Cardinal.aleph0 := by
        rw [Cardinal.prod_const, Cardinal.mk_nat]
        simp [Cardinal.lift_aleph0]
    _ = Cardinal.continuum := Cardinal.aleph0_power_aleph0

/-- Mirrors t189 T-C(ii): #(R / iInf m^n) <= continuum, for ANY ideal with finite residue. -/
theorem t192_card_quotient_iInf_le (m : Ideal R) (hfin : Finite (R ⧸ m)) :
    Cardinal.mk (R ⧸ ⨅ n : ℕ, m ^ n) ≤ Cardinal.continuum := by
  classical
  calc Cardinal.mk (R ⧸ ⨅ n : ℕ, m ^ n)
      ≤ Cardinal.mk (∀ n : ℕ, R ⧸ m ^ n) :=
        Cardinal.mk_le_of_injective
          (f := fun x : R ⧸ (⨅ n : ℕ, m ^ n) => fun n =>
            Ideal.Quotient.mk (m ^ n) (Quotient.out x)) ?_
    _ ≤ Cardinal.continuum := t192_mk_pi_pow_le_continuum R m hfin
  · intro x y hxy
    have h : ∀ n : ℕ, Quotient.out x - Quotient.out y ∈ m ^ n := fun n =>
      Ideal.Quotient.eq.mp (congrFun hxy n)
    have hbot : Quotient.out x - Quotient.out y ∈ (⨅ n : ℕ, m ^ n : Ideal R) :=
      (Submodule.mem_iInf _).mpr h
    calc x = Ideal.Quotient.mk _ (Quotient.out x) := (Quotient.out_eq' _).symm
      _ = Ideal.Quotient.mk _ (Quotient.out y) := by
        rw [Ideal.Quotient.eq]; exact hbot
      _ = y := Quotient.out_eq' _

/-! ### 3. NEW - the sharpening: the sliver itself is huge -/

/-- **t192-2**: Finite residue + c < #R forces c < #(iInf m^n) - the entire huge part
lives inside the sliver (sharpens t189's "N != bot"). -/
theorem t192_huge_sliver_card (m : Ideal R) (hfin : Finite (R ⧸ m))
    (hR : Cardinal.continuum < Cardinal.mk R) :
    Cardinal.continuum < Cardinal.mk (⨅ n : ℕ, m ^ n : Ideal R) := by
  by_contra hnot
  rw [not_lt] at hnot
  have hq : Cardinal.mk (R ⧸ ⨅ n : ℕ, m ^ n) ≤ Cardinal.continuum :=
    t192_card_quotient_iInf_le R m hfin
  have hNmem : ∀ r : R, r - Quotient.out (Ideal.Quotient.mk (⨅ n : ℕ, m ^ n : Ideal R) r)
      ∈ (⨅ n : ℕ, m ^ n : Ideal R) := by
    intro r
    refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
    have hoo : Ideal.Quotient.mk (⨅ n : ℕ, m ^ n : Ideal R)
        (Quotient.out (Ideal.Quotient.mk (⨅ n : ℕ, m ^ n : Ideal R) r))
        = Ideal.Quotient.mk (⨅ n : ℕ, m ^ n : Ideal R) r := Quotient.out_eq' _
    rw [map_sub, hoo, sub_self]
  have hinj : Function.Injective (fun r : R =>
      ((⟨r - Quotient.out (Ideal.Quotient.mk (⨅ n : ℕ, m ^ n : Ideal R) r),
        hNmem r⟩ : ↥(⨅ n : ℕ, m ^ n : Ideal R)),
       Ideal.Quotient.mk (⨅ n : ℕ, m ^ n : Ideal R) r)) := by
    intro x y hxy
    have h2 : Ideal.Quotient.mk (⨅ n : ℕ, m ^ n : Ideal R) x
        = Ideal.Quotient.mk (⨅ n : ℕ, m ^ n : Ideal R) y := congrArg Prod.snd hxy
    have h1v : (⟨x - Quotient.out (Ideal.Quotient.mk (⨅ n : ℕ, m ^ n : Ideal R) x),
        hNmem x⟩ : ↥(⨅ n : ℕ, m ^ n : Ideal R))
        = (⟨y - Quotient.out (Ideal.Quotient.mk (⨅ n : ℕ, m ^ n : Ideal R) y),
        hNmem y⟩ : ↥(⨅ n : ℕ, m ^ n : Ideal R)) := congrArg Prod.fst hxy
    have h1 : x - Quotient.out (Ideal.Quotient.mk (⨅ n : ℕ, m ^ n : Ideal R) x)
        = y - Quotient.out (Ideal.Quotient.mk (⨅ n : ℕ, m ^ n : Ideal R) y) :=
      congrArg Subtype.val h1v
    have h4 : Quotient.out (Ideal.Quotient.mk (⨅ n : ℕ, m ^ n : Ideal R) x)
        = Quotient.out (Ideal.Quotient.mk (⨅ n : ℕ, m ^ n : Ideal R) y) :=
      congrArg Quotient.out h2
    have h3 := congrArg
      (fun t => t + Quotient.out (Ideal.Quotient.mk (⨅ n : ℕ, m ^ n : Ideal R) y)) h1
    rw [h4] at h3
    simpa using h3
  have hle1 : Cardinal.mk R
      ≤ Cardinal.mk ((⨅ n : ℕ, m ^ n : Ideal R) × (R ⧸ ⨅ n : ℕ, m ^ n)) :=
    Cardinal.mk_le_of_injective hinj
  have heq : Cardinal.mk ((⨅ n : ℕ, m ^ n : Ideal R) × (R ⧸ ⨅ n : ℕ, m ^ n))
      = Cardinal.mk (⨅ n : ℕ, m ^ n : Ideal R) * Cardinal.mk (R ⧸ ⨅ n : ℕ, m ^ n) := by
    rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_id]
  have hle2 : Cardinal.mk (⨅ n : ℕ, m ^ n : Ideal R) * Cardinal.mk (R ⧸ ⨅ n : ℕ, m ^ n)
      ≤ Cardinal.continuum :=
    Cardinal.mul_le_of_le Cardinal.aleph0_le_continuum hnot hq
  have hle : Cardinal.mk R ≤ Cardinal.continuum :=
    le_trans hle1 (le_trans (le_of_eq heq) hle2)
  exact absurd hle (not_le.mpr hR)

/-! ### 4. Bundle - the forced sliver anatomy -/

/-- **t192-3 (bundle)**: every candidate sliver N = iInf m^n of a huge Noetherian ring
with a finite residue field is forced to satisfy ALL of: N != 0, c < #N, #(R/N) <= c,
N = m . smul N, exists r in 1+m killing N, and N <= m^n for all n. A construction
targeting the H2 counterexample must produce all of these simultaneously. -/
theorem t192_sliver_anatomy (m : Ideal R) (hfin : Finite (R ⧸ m))
    (hR : Cardinal.continuum < Cardinal.mk R) :
    (⨅ n : ℕ, m ^ n : Ideal R) ≠ ⊥
      ∧ Cardinal.continuum < Cardinal.mk (⨅ n : ℕ, m ^ n : Ideal R)
      ∧ Cardinal.mk (R ⧸ ⨅ n : ℕ, m ^ n) ≤ Cardinal.continuum
      ∧ (⨅ n : ℕ, m ^ n : Submodule R R) = m • (⨅ n : ℕ, m ^ n : Submodule R R)
      ∧ (∃ r : R, r - 1 ∈ m ∧ ∀ x ∈ (⨅ n : ℕ, m ^ n : Submodule R R), r * x = 0)
      ∧ ∀ n : ℕ, (⨅ n : ℕ, m ^ n : Ideal R) ≤ m ^ n := by
  have hhuge : Cardinal.continuum < Cardinal.mk (⨅ n : ℕ, m ^ n : Ideal R) :=
    t192_huge_sliver_card R m hfin hR
  refine ⟨?_, hhuge, t192_card_quotient_iInf_le R m hfin,
    le_antisymm (t192_iInf_le_smul R m) Submodule.smul_le_right,
    t192_exists_killer R m, fun n => iInf_le _ n⟩
  intro hN
  have h1 : Cardinal.mk R ≤ Cardinal.mk (R ⧸ ⨅ n : ℕ, m ^ n) := by
    refine Cardinal.mk_le_of_injective (f := Ideal.Quotient.mk (⨅ n : ℕ, m ^ n)) ?_
    intro x y hxy
    have h2 : x - y ∈ (⨅ n : ℕ, m ^ n : Ideal R) := Ideal.Quotient.eq.mp hxy
    rw [hN] at h2
    exact sub_eq_zero.mp (Ideal.mem_bot.mp h2)
  have h2 : Cardinal.mk (R ⧸ ⨅ n : ℕ, m ^ n) ≤ Cardinal.continuum :=
    t192_card_quotient_iInf_le R m hfin
  exact absurd (le_trans h1 h2) (not_le.mpr hR)

end T192
