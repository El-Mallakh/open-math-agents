import Mathlib

universe u

/-!
# t189 - Structural theorems for mo-285146 H2, FORMALIZED (T-A / T-B / T-C) + generalized finiteness

Credit: @El-Mallakh

Paper record: unsloth-tmp/m285146_t188_landscape.md (turn 188). This file formalizes
that record's structural theorems and generalizes the bank's (2)-specific finiteness
lemma (t176_quotient_pow_finite) to arbitrary ideals of a Noetherian ring.

## Contents

1. `quotient_pow_finite_gen` - Noetherian R + Finite (R / I) => forall n, Finite (R / I^n).
   Generalizes t176_quotient_pow_finite (which used principality of span{2}^k via
   `span_singleton_pow`). Here: I^k is FG (`Ideal.fg_of_isNoetherianRing`), so
   `Submodule.fg_iff_exists_fin_linearMap` gives f : (Fin n -> R) ->_l[R] R with
   range f = I^k; the finite type `Fin n -> R / I` surjects onto ker(factor) via
   p |-> mk (sum_i out(p i) * f (single i 1)), using coefficient reduction mod I and
   I * I^k = I^(k+1) (`Ideal.mul_mem_mul` + `pow_succ` + `mul_comm`). The induction
   extension step is verbatim t176 (`Function.surjInv` + `Finite.of_surjective`).
2. `mk_pi_pow_le_continuum` - the product bound chain (t178 ThmA steps 2-3, verbatim
   names: mk_pi, prod_le_prod, mk_le_aleph0 via haveI-finite, prod_const, mk_nat,
   lift_aleph0, aleph0_power_aleph0).
3. `card_le_continuum_of_iInf_pow_eq_bot` - **generalized Theorem A**: separated +
   finite residue, arbitrary ideal I (not just span{2}, not char 2) => #R <= continuum.
4. `mk_le_continuum_of_finite_residue_through_ker` - **T-A core chain**: with
   D Noetherian domain, f : D -> R, g : R -> S surjective, S finite nontrivial:
   #D <= continuum. (I = ker(g o f) != top by surjectivity + Nontrivial S; Finite
   (D / I) via the induced injection D / I hookrightarrow S (`Finite.of_injective`);
   Krull `Ideal.iInf_pow_eq_bot_of_isDomain`; item 3.)
5. `not_quotient_of_huge_finite_residue` - **T-A** (Kearnes obstruction, general
   form): same setup + continuum < #R => False. Consequence: ANY Noetherian ring
   that is huge (> continuum) with a finite NONZERO quotient ring is not a homomorphic
   image of any Noetherian domain - the H2-killer certificate (a connected instance
   is an H2 counterexample; MO-162030's F x G answer is the disconnected product
   instance of this same mechanism).
6. `card_le_continuum_of_domain_quotient_and_finite_residue` - **T-A+** (positive
   form): domain quotient + finite nontrivial quotient => #R <= continuum.
7. `t189_local_finite_residue_le_continuum` - **T-B**: Noetherian LOCAL + finite
   residue => #R <= continuum. Krull local (`iInf_pow_eq_bot_of_isLocalRing`;
   maximalIdeal != top via `mem_maximalIdeal` + nonunits + `isUnit_one`) + item 3.
   No completion argument needed (the paper's faithfully-flat route was overkill:
   local + Krull already separates).
8. `t189_iInf_fg` - **T-C(i)**: N = iInf_n m^n is FG (Noetherian).
9. `t189_card_quotient_iInf_le` - **T-C(ii)**: #(R / N) <= continuum - N = iInf m^n
   injects R/N into prod_n R/m^n (kernel = N via `Submodule.mem_iInf`) + item 2.
10. `t189_nakayama_iInf` + `t189_nakayama_iInf_domain` - **T-C(iii)**: Mathlib
    Nakayama verbatim corollary (N <= m * N => exists r in 1+m with r*N = 0) and the
    domain version (m != top => N = bot).
    PAPER CORRECTION: landscape T-C(iii) claimed "N != 0 => mN is a proper subset of
    N" for arbitrary maximal m - the Nakayama step (N = mN => N = 0) needs m <= Jac(R)
    (then r in 1+m is a unit) or a domain hypothesis (r != 0 since -1 not in m;
    r * N = 0 => N = 0). The verbatim Mathlib form is what is formalized here; the
    domain version is the usable instance for Kearnes-type rings.
11. `t189_not_separated_of_iInf_ne_bot` - **T-C(iv)**: N != bot => non-separated
    (definitional one-liner).
12. `t189_huge_forces_nonzero_N` - **T-C'**: continuum < #R + finite residue =>
    N != bot ("the huge part hides entirely inside N": contrapositive of item 9,
    since N = bot makes R hookrightarrow R/N injective).

## T-D (commentary, not a theorem)

H2-KILL recipe: construct a connected Noetherian R with continuum < #R and a finite
nonzero quotient ring; T-A then certifies R is not a domain quotient, and T-C(iv) +
T-C' make non-separatedness and N != 0 automatic.
H2-PROOF recipe: rule out (a) such instances for every finite residue field, and
rule out (b) connected |R| <= continuum rings that are not domain quotients (the
literature-open Q x Qbar-flavored small case).
The bank's 2R route (t176, repaired-alpha) covers only the p = 2 instance of (a)
(T-D reduction, landscape turn 188).

All theorems below are sorry-free. Compile: lake env lean, log
unsloth-tmp/compile_t190_r2.log.
-/

namespace T189

variable {R : Type*} [CommRing R]

/-! ### 1. Generalized finiteness of power quotients (t176_quotient_pow_finite, arbitrary I) -/

theorem quotient_pow_finite_gen (R : Type*) [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (hfin : Finite (R ⧸ I)) :
    ∀ n : ℕ, Finite (R ⧸ I ^ n) := by
  intro n
  induction n with
  | zero =>
    have htop : I ^ 0 = (⊤ : Ideal R) := by
      rw [Submodule.pow_zero, Ideal.one_eq_top]
    rw [htop]
    infer_instance
  | succ k ih =>
    have H : I ^ (k + 1) ≤ I ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
    -- ker (factor H) is finite: new general-ideal argument via FG + linear-map representation
    have hker : Finite ↥(RingHom.ker (Ideal.Quotient.factor H)) := by
      have hfg : (I ^ k).FG := Ideal.fg_of_isNoetherianRing (I ^ k)
      obtain ⟨n, f, hf⟩ := (Submodule.fg_iff_exists_fin_linearMap R R).mp hfg
      -- f : (Fin n -> R) ->_l[R] R with range f = I^k
      set b : Fin n → R := fun i => f (Pi.single i 1) with hb
      have hrep : ∀ c : Fin n → R, f c = ∑ i : Fin n, c i • b i := by
        intro c
        have h1 : (∑ i : Fin n, c i • Pi.single i (1 : R)) = c :=
          (pi_eq_sum_univ' c).symm
        calc f c = f (∑ i : Fin n, c i • Pi.single i (1 : R)) := by rw [h1]
          _ = ∑ i : Fin n, f (c i • Pi.single i (1 : R)) := by rw [map_sum]
          _ = ∑ i : Fin n, c i • f (Pi.single i (1 : R)) := by
            refine Finset.sum_congr rfl fun i _ => LinearMap.map_smul _ _ _
          _ = ∑ i : Fin n, c i • b i := by simp only [hb]
      have hbr : ∀ i, b i ∈ I ^ k := fun i => by
        rw [← hf]
        exact LinearMap.mem_range.mpr ⟨Pi.single i 1, rfl⟩
      refine Finite.of_surjective
        (f := fun p : Fin n → (R ⧸ I) =>
          ⟨Ideal.Quotient.mk (I ^ (k + 1)) (∑ i : Fin n, (Quotient.out (p i)) • b i), ?_⟩) ?_
      · rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
        refine Submodule.sum_mem (I ^ k) fun i _ => Submodule.smul_mem _ _ (hbr i)
      · intro z
        obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective z.1
        have hz : Ideal.Quotient.factor H (Ideal.Quotient.mk (I ^ (k + 1)) x) = 0 := by
          rw [hx]
          exact RingHom.mem_ker.mp z.2
        have hmem : x ∈ I ^ k := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.factor_mk H]
          exact hz
        have hrange : ∃ c : Fin n → R, f c = x := by
          have hx' : x ∈ LinearMap.range f := by rw [hf]; exact hmem
          exact LinearMap.mem_range.mp hx'
        obtain ⟨c, hc⟩ := hrange
        refine ⟨fun i => Ideal.Quotient.mk I (c i), ?_⟩
        apply Subtype.ext
        rw [← hx, Ideal.Quotient.eq]
        -- goal: (sum_i out (mk I (c i)) * b i) - x ∈ I ^ (k+1)
        have hout : ∀ i, Quotient.out (Ideal.Quotient.mk I (c i)) - c i ∈ I := fun i =>
          Ideal.Quotient.eq.mp (Quotient.out_eq' (Ideal.Quotient.mk I (c i)))
        have hsum : (∑ i : Fin n, (Quotient.out (Ideal.Quotient.mk I (c i))) • b i) - x
            = ∑ i : Fin n, (Quotient.out (Ideal.Quotient.mk I (c i)) - c i) * b i := by
          rw [← hc, hrep c, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← sub_smul, smul_eq_mul]
        rw [hsum]
        refine Submodule.sum_mem (I ^ (k + 1)) fun i _ => ?_
        have hprod : (Quotient.out (Ideal.Quotient.mk I (c i)) - c i) * b i ∈ I * I ^ k :=
          Ideal.mul_mem_mul (hout i) (hbr i)
        have hIpk : I * I ^ k = I ^ (k + 1) := by
          rw [mul_comm, ← pow_succ]
        rw [← hIpk]
        exact hprod
    -- extension step: verbatim t176 (ker x quotient), ideal name generalized
    refine Finite.of_surjective
      (f := fun p : ↥(RingHom.ker (Ideal.Quotient.factor H))
          × (R ⧸ I ^ k) =>
        (p.1 : R ⧸ I ^ (k + 1)) + Function.surjInv (Ideal.Quotient.factor_surjective H) p.2) ?_
    · intro x
      refine ⟨⟨⟨x - Function.surjInv (Ideal.Quotient.factor_surjective H)
          ((Ideal.Quotient.factor H) x), ?_⟩,
        (Ideal.Quotient.factor H) x⟩, ?_⟩
      · rw [RingHom.mem_ker, map_sub,
          Function.surjInv_eq (Ideal.Quotient.factor_surjective H), sub_self]
      · simp

/-! ### 2. The product bound chain -/

theorem mk_pi_pow_le_continuum (R : Type*) [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (hfin : Finite (R ⧸ I)) :
    Cardinal.mk (∀ n : ℕ, R ⧸ I ^ n) ≤ Cardinal.continuum := by
  classical
  have hfinpow : ∀ n : ℕ, Finite (R ⧸ I ^ n) := fun n => quotient_pow_finite_gen R I hfin n
  calc Cardinal.mk (∀ n : ℕ, R ⧸ I ^ n)
      = Cardinal.prod fun n : ℕ => Cardinal.mk (R ⧸ I ^ n) := by
        rw [Cardinal.mk_pi]
    _ ≤ Cardinal.prod fun _ : ℕ => Cardinal.aleph0 := Cardinal.prod_le_prod _ _ (fun n => by
        haveI := hfinpow n
        exact Cardinal.mk_le_aleph0)
    _ = Cardinal.aleph0 ^ Cardinal.aleph0 := by
        rw [Cardinal.prod_const, Cardinal.mk_nat]
        simp [Cardinal.lift_aleph0]
    _ = Cardinal.continuum := Cardinal.aleph0_power_aleph0

/-! ### 3. Generalized Theorem A (arbitrary ideal, not just span{2}) -/

theorem card_le_continuum_of_iInf_pow_eq_bot (R : Type*) [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (hsep : ⨅ n : ℕ, I ^ n = ⊥) (hfin : Finite (R ⧸ I)) :
    Cardinal.mk R ≤ Cardinal.continuum := by
  classical
  calc Cardinal.mk R
      ≤ Cardinal.mk (∀ n : ℕ, R ⧸ I ^ n) :=
        Cardinal.mk_le_of_injective (f := fun x : R => fun n =>
          Ideal.Quotient.mk (I ^ n) x) ?_
    _ ≤ Cardinal.continuum := mk_pi_pow_le_continuum R I hfin
  · intro x y hxy
    have h : ∀ n : ℕ, x - y ∈ I ^ n := by
      intro n
      have hcon : Ideal.Quotient.mk (I ^ n) x = Ideal.Quotient.mk (I ^ n) y := congrFun hxy n
      rwa [Ideal.Quotient.eq] at hcon
    have hbot : x - y ∈ ⨅ n : ℕ, I ^ n :=
      (Submodule.mem_iInf _).mpr h
    rw [hsep] at hbot
    exact sub_eq_zero.mp (Ideal.mem_bot.mp hbot)

/-! ### 4-5. T-A: Kearnes obstruction, general form -/

theorem mk_le_continuum_of_finite_residue_through_ker
    {D R S : Type u} [CommRing D] [CommRing R] [CommRing S]
    [IsDomain D] [IsNoetherianRing D]
    (f : D →+* R) (hf : Function.Surjective f)
    (g : R →+* S) (hg : Function.Surjective g)
    [Finite S] [Nontrivial S] :
    Cardinal.mk D ≤ Cardinal.continuum := by
  set hgf := g.comp f with hhgf
  have hsurj : Function.Surjective hgf := hg.comp hf
  -- ker (g o f) != top: else g o f = 0, but S nontrivial + surjectivity contradicts
  have hI : RingHom.ker hgf ≠ ⊤ := by
    intro htop
    obtain ⟨x, y, hxy⟩ := exists_pair_ne S
    obtain ⟨a, ha⟩ := hsurj x
    obtain ⟨b, hb⟩ := hsurj y
    have hax : hgf a = 0 := RingHom.mem_ker.mp (by rw [htop]; exact Set.mem_univ a)
    have hby : hgf b = 0 := RingHom.mem_ker.mp (by rw [htop]; exact Set.mem_univ b)
    apply hxy
    rw [← ha, ← hb, hax, hby]
  -- Finite (D / ker (g o f)): the induced map D / ker hookrightarrow S is injective
  have hfin : Finite (D ⧸ RingHom.ker hgf) := by
    refine Finite.of_injective (fun x : D ⧸ RingHom.ker hgf => hgf (Quotient.out x)) ?_
    intro x y hxy
    have h1 : hgf (Quotient.out x - Quotient.out y) = 0 := by
      rw [map_sub, sub_eq_zero]; exact hxy
    have h2 : Quotient.out x - Quotient.out y ∈ RingHom.ker hgf := RingHom.mem_ker.mpr h1
    calc x = Ideal.Quotient.mk (RingHom.ker hgf) (Quotient.out x) := (Quotient.out_eq' _).symm
      _ = Ideal.Quotient.mk (RingHom.ker hgf) (Quotient.out y) := by
        rw [Ideal.Quotient.eq]; exact h2
      _ = y := Quotient.out_eq' _
  -- Krull (domain version) + item 3
  have hsep : ⨅ n : ℕ, (RingHom.ker hgf) ^ n = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isDomain _ hI
  exact card_le_continuum_of_iInf_pow_eq_bot D (RingHom.ker hgf) hsep hfin

/-- **T-A** (H2-killer certificate): a Noetherian domain quotient D of R with
R huge (> continuum) and a finite NONZERO quotient S of R is impossible.
Equivalently: huge + finite nonzero quotient ring => no Noetherian domain surjects.
A CONNECTED such R is therefore an H2 counterexample (parent mo-285146 by the
t149 factorization lemma). -/
theorem not_quotient_of_huge_finite_residue
    {D R S : Type u} [CommRing D] [CommRing R] [CommRing S]
    [IsDomain D] [IsNoetherianRing D]
    (f : D →+* R) (hf : Function.Surjective f)
    (g : R →+* S) (hg : Function.Surjective g)
    [Finite S] [Nontrivial S]
    (hR : Cardinal.continuum < Cardinal.mk R) : False :=
  absurd (le_trans (Cardinal.mk_le_of_surjective hf)
    (mk_le_continuum_of_finite_residue_through_ker f hf g hg)) (not_le.mpr hR)

/-- **T-A+** (positive form / generalized Theorem A): domain quotient + finite
nonzero quotient => #R <= continuum. -/
theorem card_le_continuum_of_domain_quotient_and_finite_residue
    {D R S : Type u} [CommRing D] [CommRing R] [CommRing S]
    [IsDomain D] [IsNoetherianRing D]
    (f : D →+* R) (hf : Function.Surjective f)
    (g : R →+* S) (hg : Function.Surjective g)
    [Finite S] [Nontrivial S] :
    Cardinal.mk R ≤ Cardinal.continuum :=
  le_trans (Cardinal.mk_le_of_surjective hf)
    (mk_le_continuum_of_finite_residue_through_ker f hf g hg)

/-! ### 7. T-B: local + finite residue -/

theorem t189_local_finite_residue_le_continuum (R : Type*) [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R]
    (hfin : Finite (R ⧸ IsLocalRing.maximalIdeal R)) :
    Cardinal.mk R ≤ Cardinal.continuum := by
  have hne : IsLocalRing.maximalIdeal R ≠ ⊤ := by
    intro h
    have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
      rw [h]
      exact Set.mem_univ 1
    have h1n : ¬ IsUnit (1 : R) := by
      have := (IsLocalRing.mem_maximalIdeal (x := (1 : R))).mp h1
      exact mem_nonunits_iff.mp this
    exact h1n isUnit_one
  have hsep : ⨅ n : ℕ, (IsLocalRing.maximalIdeal R) ^ n = ⊥ :=
    Ideal.iInf_pow_eq_bot_of_isLocalRing _ hne
  exact card_le_continuum_of_iInf_pow_eq_bot R (IsLocalRing.maximalIdeal R) hsep hfin

/-! ### 8-12. T-C: sliver shape -/

/-- **T-C(i)**: N = iInf_n m^n is FG. -/
theorem t189_iInf_fg (R : Type*) [CommRing R] [IsNoetherianRing R] (m : Ideal R) :
    (⨅ n : ℕ, m ^ n).FG :=
  Ideal.fg_of_isNoetherianRing _

/-- **T-C(ii)**: #(R / N) <= continuum, N = iInf_n m^n. -/
theorem t189_card_quotient_iInf_le (R : Type*) [CommRing R] [IsNoetherianRing R]
    (m : Ideal R) (hfin : Finite (R ⧸ m)) :
    Cardinal.mk (R ⧸ ⨅ n : ℕ, m ^ n) ≤ Cardinal.continuum := by
  classical
  calc Cardinal.mk (R ⧸ ⨅ n : ℕ, m ^ n)
      ≤ Cardinal.mk (∀ n : ℕ, R ⧸ m ^ n) :=
        Cardinal.mk_le_of_injective
          (f := fun x : R ⧸ (⨅ n : ℕ, m ^ n) => fun n =>
            Ideal.Quotient.mk (m ^ n) (Quotient.out x)) ?_
    _ ≤ Cardinal.continuum := mk_pi_pow_le_continuum R m hfin
  · intro x y hxy
    have h : ∀ n : ℕ, Quotient.out x - Quotient.out y ∈ m ^ n := fun n =>
      Ideal.Quotient.eq.mp (congrFun hxy n)
    have hbot : Quotient.out x - Quotient.out y ∈ (⨅ n : ℕ, m ^ n : Ideal R) :=
      (Submodule.mem_iInf _).mpr h
    calc x = Ideal.Quotient.mk _ (Quotient.out x) := (Quotient.out_eq' _).symm
      _ = Ideal.Quotient.mk _ (Quotient.out y) := by
        rw [Ideal.Quotient.eq]; exact hbot
      _ = y := Quotient.out_eq' _

/-- **T-C(iii)** (Mathlib-Nakayama verbatim corollary): N <= m * N => exists
r in 1 + m killing N. (Unit conclusion needs m <= Jac(R) or a domain hypothesis -
see docstring item 10.) -/
theorem t189_nakayama_iInf (R : Type*) [CommRing R] [IsNoetherianRing R] (m : Ideal R)
    (hle : (⨅ n : ℕ, m ^ n : Submodule R R) ≤ m • (⨅ n : ℕ, m ^ n : Submodule R R)) :
    ∃ r : R, r - 1 ∈ m ∧ ∀ x ∈ (⨅ n : ℕ, m ^ n : Submodule R R), r * x = 0 := by
  obtain ⟨r, hr1, hr2⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
      (⨅ n : ℕ, m ^ n : Submodule R R)
      (Ideal.fg_of_isNoetherianRing _) hle
  refine ⟨r, hr1, fun x hx => ?_⟩
  have h := hr2 x hx
  rwa [smul_eq_mul] at h

/-- **T-C(iii) domain version**: m != top + N <= m * N => N = bot. -/
theorem t189_nakayama_iInf_domain (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (m : Ideal R) (hm : m ≠ ⊤)
    (hle : (⨅ n : ℕ, m ^ n : Submodule R R) ≤ m • (⨅ n : ℕ, m ^ n : Submodule R R)) :
    (⨅ n : ℕ, m ^ n : Submodule R R) = ⊥ := by
  obtain ⟨r, hr1, hr2⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul m
      (⨅ n : ℕ, m ^ n : Submodule R R)
      (Ideal.fg_of_isNoetherianRing _) hle
  have hr0 : r ≠ 0 := by
    intro hr
    have h1 : (-1 : R) ∈ m := by
      have hsub : r - 1 ∈ m := hr1
      rw [hr] at hsub
      simpa using hsub
    have h2 : (1 : R) ∈ m := by
      have h1' : (-1 : R) • (-1 : R) ∈ m := Submodule.smul_mem m (-1) h1
      simpa [smul_eq_mul] using h1'
    exact hm ((Ideal.eq_top_iff_one m).mpr h2)
  refine (Submodule.eq_bot_iff _).mpr ?_
  intro x hx
  have h := hr2 x hx
  rw [smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left hr0

/-- **T-C(iv)**: N != bot => m-adically non-separated (definitional). -/
theorem t189_not_separated_of_iInf_ne_bot (R : Type*) [CommRing R] (m : Ideal R)
    (h : (⨅ n : ℕ, m ^ n) ≠ (⊥ : Ideal R)) : ¬ (⨅ n : ℕ, m ^ n = ⊥) :=
  fun hsep => h hsep

/-- **T-C'**: continuum < #R + finite residue => N != bot. The huge part hides
entirely inside N = iInf_n m^n. -/
theorem t189_huge_forces_nonzero_N (R : Type*) [CommRing R] [IsNoetherianRing R]
    (m : Ideal R) (hfin : Finite (R ⧸ m))
    (hR : Cardinal.continuum < Cardinal.mk R) :
    (⨅ n : ℕ, m ^ n : Ideal R) ≠ ⊥ := by
  intro hN
  have h1 : Cardinal.mk R ≤ Cardinal.mk (R ⧸ ⨅ n : ℕ, m ^ n) := by
    refine Cardinal.mk_le_of_injective (f := Ideal.Quotient.mk (⨅ n : ℕ, m ^ n)) ?_
    intro x y hxy
    have h2 : x - y ∈ (⨅ n : ℕ, m ^ n : Ideal R) := Ideal.Quotient.eq.mp hxy
    rw [hN] at h2
    exact sub_eq_zero.mp (Ideal.mem_bot.mp h2)
  have h2 : Cardinal.mk (R ⧸ ⨅ n : ℕ, m ^ n) ≤ Cardinal.continuum :=
    t189_card_quotient_iInf_le R m hfin
  exact absurd (le_trans h1 h2) (not_le.mpr hR)

end T189
