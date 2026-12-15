import Mathlib

/-!
# t178 - Theorem A FORMALIZED (sliver kill, separated case) - mo-285146 H2 family

Credit: @El-Mallakh

**Theorem A (t175 sliver kill, separated case), with proof.**
Noetherian commutative R with 2 a non-unit, R/(2) finite, and 2-adically
separated (iInf n, (2)^n = bot)  =>  |R| <= continuum.

Proof route (t177 NEXT item 1, implemented here):
1. `quotient_pow_finite`: every R/(2)^n is finite.
   - n = 0: R/top is a singleton (Mathlib Unique (R/top) instance).
   - n = k+1: extension step along the canonical surjection
     `Ideal.Quotient.factor (pow_le_pow_right (Nat.le_succ k)) :
      R/(2)^(k+1) ->+* R/(2)^k` (`factor_surjective`):
     * ker f is finite: ker f is the image of (2)^k (`factor_ker`);
       (2)^k = span {2^k} (`span_singleton_pow`), so the map
       R/(2) -> ker-subtype, r -> mk(2^k * Quotient.out r) is a surjection
       (surjectivity: z = mk x, x in (2)^k => 2^k | x => x = 2^k s; witness
       mk s; out (mk s) - s in (2) via `Quotient.out_eq'` + `Ideal.Quotient.eq`
       => 2^k (out - s) in (2)^(k+1) => mk(2^k out) = mk(2^k s) = mk x).
       Domain R/(2) finite = hypothesis => `Finite.of_surjective`.
     * extension: ker-subtype x (R/(2)^k) -> R/(2)^(k+1),
       p -> p.1 + surjInv f p.2 (`Function.surjInv`), is a surjection
       (witness for x: (x - surjInv f (f x), f x)); domain finite
       (prod instance + hker + IH) => `Finite.of_surjective`.
2. Separated => x -> (x mod (2)^n)_n is injective R -> Pi n, R/(2)^n
   (kernel = iInf (2)^n = bot via `Submodule.mem_iInf` + `Ideal.Quotient.eq`).
3. Cardinality: `mk_le_of_injective` + `mk_pi` + `prod_le_prod` with
   `mk_le_aleph0` (Finite -> Countable via `Finite.to_countable`) +
   `prod_const` + `mk_nat : #Nat = aleph0` + `aleph0_power_aleph0`.

FINDING (mathematical strengthening): the proof uses NEITHER `IsNoetherianRing R`
NOR NOT-IsUnit (2) - only `Finite (R/(2))` + separated. The bank statements keep
the extra hypotheses (harmless), but Theorem A is stronger than stated:
**finite residue + 2-adic separation alone bound |R| by the continuum.**
Consequence: `t176_huge_N_window_fin`'s only dependency (the restated t175
Theorem A) is discharged here; the original `t176_huge_N_window` still needs the
open sliver question (case (ii): all maximal ideals contain 2).

Corollary proven here (fully discharged, no sorries): `t178_huge_N_window_fin`
= the t176 corrected huge-N window, with the det-trick (Nakayama) and
unit => N = 0 steps reproved inline (copies of the proven t176 bank lemmas).

Verification: compiled against Mathlib 0df444a360ea (toolchain v4.33.1) via
`lake env lean`; logs unsloth-tmp/compile_t178*.log.

Delete rule: scratch proof file; delete once folded into the H2 proof file
(mo-285146.R1.H2, lease 89f15fd3) or the route question is closed and
unreferenced.
-/

open Ideal Cardinal

variable (R : Type*) [CommRing R]

noncomputable section

namespace T178

/- **Step 1 (t178).** If R/(2) is finite then R/(2)^n is finite for every n. -/
theorem quotient_pow_finite (hfin : Finite (R ⧸ Ideal.span {(2 : R)})) :
    ∀ n : ℕ, Finite (R ⧸ Ideal.span {(2 : R)} ^ n) := by
  intro n
  induction n with
  | zero =>
    have htop : Ideal.span {(2 : R)} ^ 0 = (⊤ : Ideal R) := by
      rw [Submodule.pow_zero, Ideal.one_eq_top]
    rw [htop]
    infer_instance
  | succ k ih =>
    have H : Ideal.span {(2 : R)} ^ (k + 1) ≤ Ideal.span {(2 : R)} ^ k :=
      Ideal.pow_le_pow_right (Nat.le_succ k)
    have hker : Finite ↥(RingHom.ker (Ideal.Quotient.factor H)) := by
      refine Finite.of_surjective
        (f := fun r : R ⧸ Ideal.span {(2 : R)} =>
          ⟨Ideal.Quotient.mk (Ideal.span {(2 : R)} ^ (k + 1))
            ((2 : R) ^ k * Quotient.out r), ?_⟩) ?_
      · rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        exact ⟨Quotient.out r, rfl⟩
      · intro z
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z.1
        have hz : Ideal.Quotient.factor H
            (Ideal.Quotient.mk (Ideal.span {(2 : R)} ^ (k + 1)) x) = 0 := by
          rw [hx]
          exact RingHom.mem_ker.mp z.2
        have hmem : x ∈ Ideal.span {(2 : R)} ^ k := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.factor_mk H]
          exact hz
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
        obtain ⟨s, hs⟩ := hmem
        refine ⟨Ideal.Quotient.mk (Ideal.span {(2 : R)}) s, ?_⟩
        have h1 : Ideal.Quotient.mk (Ideal.span {(2 : R)})
            (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) s))
            = Ideal.Quotient.mk (Ideal.span {(2 : R)}) s := Quotient.out_eq' _
        have hout : Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) s) - s
            ∈ Ideal.span {(2 : R)} := Ideal.Quotient.eq.mp h1
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hout
        refine Subtype.ext ?_
        rw [← hx, hs, Ideal.Quotient.eq]
        have h2 : (2 : R) ^ k * Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) s)
            - (2 : R) ^ k * s = (2 : R) ^ (k + 1) * t := by
          calc (2 : R) ^ k * Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) s)
              - (2 : R) ^ k * s
              = (2 : R) ^ k * (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) s) - s) := by ring
            _ = (2 : R) ^ k * (2 * t) := by rw [ht]
            _ = (2 : R) ^ (k + 1) * t := by ring
        rw [h2, Ideal.span_singleton_pow]
        exact Ideal.mem_span_singleton.mpr ⟨t, rfl⟩
    refine Finite.of_surjective
      (f := fun p : ↥(RingHom.ker (Ideal.Quotient.factor H))
          × (R ⧸ Ideal.span {(2 : R)} ^ k) =>
        (p.1 : R ⧸ Ideal.span {(2 : R)} ^ (k + 1))
          + Function.surjInv (Ideal.Quotient.factor_surjective H) p.2) ?_
    · intro x
      refine ⟨⟨⟨x - Function.surjInv (Ideal.Quotient.factor_surjective H)
          ((Ideal.Quotient.factor H) x), ?_⟩,
        (Ideal.Quotient.factor H) x⟩, ?_⟩
      · rw [RingHom.mem_ker, map_sub, Function.surjInv_eq (Ideal.Quotient.factor_surjective H), sub_self]
      · simp

end T178

/-- **Theorem A (t178 formalization; = t175 sliver kill, separated case).**
A Noetherian commutative ring R with 2 a non-unit, R/(2) finite, and
2-adically separated has cardinality at most the continuum.
NOTE: the proof does not use `IsNoetherianRing R` nor NOT-IsUnit (2) - the
statement is stronger than needed (see file docstring). -/
theorem t178_thmA [IsNoetherianRing R] (h2 : ¬ IsUnit (2 : R))
    (hfin : Finite (R ⧸ Ideal.span {(2 : R)}))
    (hsep : ⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n = ⊥) :
    Cardinal.mk R ≤ Cardinal.continuum := by
  classical
  have hfinpow : ∀ n : ℕ, Finite (R ⧸ Ideal.span {(2 : R)} ^ n) :=
    fun n => T178.quotient_pow_finite R hfin n
  calc Cardinal.mk R
      ≤ Cardinal.mk (∀ n : ℕ, R ⧸ Ideal.span {(2 : R)} ^ n) :=
        Cardinal.mk_le_of_injective (f := fun x : R => fun n =>
          Ideal.Quotient.mk (Ideal.span {(2 : R)} ^ n) x) ?_
    _ = Cardinal.prod fun n : ℕ => Cardinal.mk (R ⧸ Ideal.span {(2 : R)} ^ n) := by
        rw [Cardinal.mk_pi]
    _ ≤ Cardinal.prod fun _ : ℕ => Cardinal.aleph0 := Cardinal.prod_le_prod _ _ (fun n => by
        haveI := hfinpow n
        exact Cardinal.mk_le_aleph0)
    _ = Cardinal.aleph0 ^ Cardinal.aleph0 := by
        rw [Cardinal.prod_const, Cardinal.mk_nat]
        simp [Cardinal.lift_aleph0]
    _ = Cardinal.continuum := Cardinal.aleph0_power_aleph0
  · intro x y hxy
    have h : ∀ n : ℕ, x - y ∈ (Ideal.span {(2 : R)}) ^ n := by
      intro n
      have hcon : Ideal.Quotient.mk ((Ideal.span {(2 : R)}) ^ n) x
          = Ideal.Quotient.mk ((Ideal.span {(2 : R)}) ^ n) y := congrFun hxy n
      rwa [Ideal.Quotient.eq] at hcon
    have hbot : x - y ∈ ⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n :=
      (Submodule.mem_iInf _).mpr h
    rw [hsep] at hbot
    exact sub_eq_zero.mp (Ideal.mem_bot.mp hbot)

/-- **Det-trick (t176 L2, reproved inline for self-containment).** Noetherian +
2 nzd => exists b with (1+2b)*N = 0 where N = iInf_n (2R)^n (Nakayama). -/
theorem t178_det_trick [IsNoetherianRing R] (h2 : ∀ x : R, (2 : R) * x = 0 → x = 0) :
    ∃ b : R, ∀ x ∈ (⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n), (1 + 2 * b) * x = 0 := by
  classical
  set N : Submodule R R := ⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n with hN
  have hfg : N.FG := Submodule.FG.of_le_of_isNoetherian le_top
  have hle : N ≤ (Ideal.span {(2 : R)}) • N := by
    intro x hx
    have hx2 : (2 : R) ∣ x := by
      have h1 : x ∈ (Ideal.span {(2 : R)}) ^ 1 := (Submodule.mem_iInf _).mp hx 1
      rw [pow_one, Ideal.mem_span_singleton] at h1
      exact h1
    obtain ⟨r, hr⟩ := hx2
    have hrN : r ∈ (⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n) := by
      rw [Submodule.mem_iInf]
      intro n
      match n with
      | 0 => simp
      | (n + 1) =>
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        have hx' : (2 : R) ^ (n + 2) ∣ x := by
          have : x ∈ (Ideal.span {(2 : R)}) ^ (n +  2) :=
            (Submodule.mem_iInf _).mp hx (n + 2)
          rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
          exact this
        obtain ⟨w, hw⟩ := hx'
        have hcancel : r = (2 : R) ^ (n + 1) * w := by
          have hzz : (2 : R) * (r - (2 : R) ^ (n + 1) * w) = 0 := by
            calc (2 : R) * (r - (2 : R) ^ (n + 1) * w)
                = 2 * r - 2 * ((2 : R) ^ (n + 1) * w) := by ring
              _ = x - (2 : R) ^ (n + 2) * w := by rw [hr]; ring
              _ = 0 := by rw [hw]; ring
          exact sub_eq_zero.mp (h2 (r - (2 : R) ^ (n + 1) * w) hzz)
        rw [hcancel]
        exact dvd_mul_right _ _
    have hsmul : (2 : R) • r ∈ (Ideal.span {(2 : R)}) • N :=
      Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr (dvd_refl _)) hrN
    rw [hr]
    exact hsmul
  obtain ⟨r, hr1, hr2⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      (Ideal.span {(2 : R)}) N hfg hle
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hr1
  use b
  intro x hx
  have hrx : r * x = 0 := hr2 x hx
  have hr_eq : r = 1 + 2 * b := by
    calc r = (r - 1) + 1 := by ring
      _ = 2 * b + 1 := by rw [hb]
      _ = 1 + 2 * b := by ring
  rw [hr_eq] at hrx
  exact hrx

/-- **Unit case (t176, reproved inline).** The det-trick s a unit => N = 0. -/
theorem t178_det_s_unit_imp_N_zero (b : R)
    (hb : ∀ x ∈ (⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n), (1 + 2 * b) * x = 0)
    (hu : IsUnit (1 + 2 * b)) :
    (⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx0 : (1 + 2 * b) * x = 0 := hb x hx
  obtain ⟨u, hu'⟩ := hu
  have hv : (1 + 2 * b) * (↑(u⁻¹) : R) = 1 := by
    rw [← hu']
    exact u.val_inv
  calc x = 1 * x := by ring
    _ = ((1 + 2 * b) * (↑(u⁻¹) : R)) * x := by rw [hv]
    _ = (↑(u⁻¹) : R) * ((1 + 2 * b) * x) := by ring
    _ = (↑(u⁻¹) : R) * 0 := by rw [hx0]
    _ = 0 := by ring

/-- **Huge-N window (t176 corrected variant), FULLY DISCHARGED.** Adds the
finite-residue hypothesis Finite (R/(2)); with Theorem A (t178_thmA) proven
above this has no sorries. -/
theorem t178_huge_N_window_fin [IsNoetherianRing R]
    (h2nzd : ∀ x : R, (2 : R) * x = 0 → x = 0) (h2u : ¬ IsUnit (2 : R))
    (hfin : Finite (R ⧸ Ideal.span {(2 : R)}))
    (hcard : Cardinal.continuum < Cardinal.mk R) :
    ∃ b : R, (∀ x ∈ (⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n), (1 + 2 * b) * x = 0) ∧
      ¬ IsUnit (1 + 2 * b) := by
  obtain ⟨b, hb⟩ := t178_det_trick R h2nzd
  refine ⟨b, hb, fun hu => ?_⟩
  have hle : Cardinal.mk R ≤ Cardinal.continuum :=
    t178_thmA R h2u hfin (t178_det_s_unit_imp_N_zero R b hb hu)
  exact absurd hle (not_le.mpr hcard)
