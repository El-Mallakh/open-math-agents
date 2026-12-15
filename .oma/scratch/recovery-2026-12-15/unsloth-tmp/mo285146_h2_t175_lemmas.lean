import Mathlib

/-!
# t175 bankable statements - sliver-kill machinery for the 2R route (mo-285146 family)

Credit: @El-Mallakh

Theorem A PROVEN and folded (t178; RC=0 vs Mathlib, 2026-12-10). All four
remaining statements PROVEN (t182 - Krull intersection IS in Mathlib; the t180
"no Krull instance" finding was WRONG). Computationally verified in
unsloth-tmp/route2_t175.py (6/6 PASS, route2_t175_results.json):

- Theorem A (sliver kill, separated case): Noetherian + 2 non-unit + finite R/(2)
  + 2-adically separated  =>  |R| <= continuum. No huge instance => the t174 open
  sliver is EMPTY in the separated case (covers every constructed J-gate instance:
  Z2, Z_(2) local; Z[sqrt2], Z[i] domains).
- Separation criteria: PROVEN (t182) - BOTH cases are one-liners from Mathlib's
  Krull intersection theorems (Ideal.iInf_pow_eq_bot_of_isLocalRing and
  Ideal.iInf_pow_eq_bot_of_isDomain, Mathlib/RingTheory/Filtration.lean, each
  requiring I != top), applied to span{2} != top via Ideal.span_singleton_ne_top.
- char-0 automaticity in the 2R scope {2 nzd, non-unit, nontrivial}: PROVEN
  (t182) - the minimal positive natural n casting to 0 must be ODD (even n = 2m
  gives the smaller witness m via 2 nzd), and n odd, n = 2k+1, gives
  (2:R) * (-(k:R)) = 1 - a unit - contradiction.
- t174 bankable lemma: PadicInt ideal classification (valuation discreteness) -
  PROVEN (t182) via PadicInt.ideal_eq_span_pow_p (DVR classification, from
  IsDiscreteValuationRing.ideal_eq_span_pow_irreducible + irreducible_p).
  The chain-lattice classification making Z2 = W(F2) a genuine countable J-gate
  instance (from turn-174 NEXT item 2).

Proofs to be filled under the H2 lease (mo-285146.R1.H2, lease 89f15fd3 held);
module naming at file time follows the OMAReductions.R_mo_285146_R1 precedent.
Delete rule: this file is a statement bank; delete once the statements are
folded into the H2 proof file (or the route question is closed and unreferenced).
-/

open Filter

/-! Helper (t178 fold): every power quotient R/(2)^n is finite when R/(2) is.
    Induction along the canonical surjection R/(2)^(k+1) -> R/(2)^k with finite kernel
    and finite coset-representatives (RC=0 vs Mathlib, turn 178). -/

/- **Step 1 (t178).** If R/(2) is finite then R/(2)^n is finite for every n. -/
theorem t175_quotient_pow_finite (R : Type*) [CommRing R]
    (hfin : Finite (R ⧸ Ideal.span {(2 : R)})) :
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


/-- **Theorem A (t175 sliver kill, separated case).** A Noetherian commutative
ring R with 2 a non-unit, R ⧸ (2) finite, and 2-adically separated
(iInf of powers of (2) is bot) has cardinality at most the continuum.
NOTE (t178): the proof uses neither h2 nor IsNoetherianRing - the statement is
stronger than needed (finite residue + 2-adic separation alone bound |R|). -/
theorem t175_sliver_kill_separated (R : Type) [CommRing R] [IsNoetherianRing R]
    (h2 : ¬ IsUnit (2 : R))
    (hfin : Finite (R ⧸ Ideal.span {(2 : R)}))
    (hsep : ⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n = ⊥) :
    Cardinal.mk R ≤ Cardinal.continuum := by
  classical
  have hfinpow : ∀ n : ℕ, Finite (R ⧸ Ideal.span {(2 : R)} ^ n) :=
    fun n => t175_quotient_pow_finite R hfin n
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


/-- **Separation criterion (i) - local case.** In a local Noetherian ring with 2
a non-unit, 2R ⊆ m = Jac(R), so Krull/Nakayama gives 2-adic separation. -/
theorem t175_separated_of_isLocal (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (h2 : ¬ IsUnit (2 : R)) :
    ⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n = ⊥ :=
  -- t182: Mathlib Krull intersection (RingTheory/Filtration.lean); the t180
  -- "no Krull instance" finding was wrong - only I != top is needed, and that
  -- is exactly 2 non-unit via Ideal.span_singleton_ne_top.
  Ideal.iInf_pow_eq_bot_of_isLocalRing _ (Ideal.span_singleton_ne_top h2)

/-- **Separation criterion (ii) - domain case.** In a Noetherian domain with 2
nonzero and a non-unit, the (2)-adic filtration is separated (localize at a prime
containing (2) + local Krull). -/
theorem t175_separated_of_isDomain (D : Type) [CommRing D] [IsDomain D] [IsNoetherianRing D]
    (h20 : (2 : D) ≠ 0) (h2 : ¬ IsUnit (2 : D)) :
    ⨅ n : ℕ, (Ideal.span {(2 : D)}) ^ n = ⊥ :=
  -- t182: Mathlib Krull intersection for domains. h20 is not needed (h2 alone
  -- gives span{2} != top); kept for family consistency.
  Ideal.iInf_pow_eq_bot_of_isDomain _ (Ideal.span_singleton_ne_top h2)

/-- **char-0 automaticity (bonus).** In a nontrivial commutative ring where 2 is
a non-zero-divisor and a non-unit, the characteristic is 0: odd characteristic p
would make 2 a unit (Bezout), and characteristic 2 makes 2 = 0 a zero-divisor. -/
theorem t175_char_zero_auto (R : Type) [CommRing R] [Nontrivial R]
    (h2nzd : ∀ x : R, (2 : R) * x = 0 → x = 0) (h2 : ¬ IsUnit (2 : R)) :
    CharP R 0 := by
  -- t182: minimal-n argument. (x:R) = 0 forces x = 0: else the least positive
  -- natural n with (n:R) = 0 is odd (even n = 2m gives a smaller witness m by
  -- 2 nzd), and n = 2k+1 makes (2:R) a unit.
  refine ⟨fun x => ?_⟩
  rw [zero_dvd_iff]
  constructor
  · intro hx
    by_contra hx0
    -- the predicate (m : R) = 0 is not decidable syntactically; give Nat.find
    -- the classical instance explicitly
    haveI : DecidablePred (fun m : ℕ => m ≠ 0 ∧ (m : R) = 0) :=
      fun _ => Classical.propDecidable _
    have hex : ∃ m : ℕ, m ≠ 0 ∧ (m : R) = 0 := ⟨x, hx0, hx⟩
    let n := Nat.find hex
    have hn : n ≠ 0 ∧ (n : R) = 0 := Nat.find_spec hex
    have hmin : ∀ m : ℕ, m ≠ 0 → (m : R) = 0 → n ≤ m := fun m hm0 hm =>
      Nat.find_min' hex ⟨hm0, hm⟩
    have hodd : n % 2 = 1 := by
      by_contra hc
      have h0 : n % 2 = 0 := by omega
      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h0
      have hm0 : m ≠ 0 := by
        intro hmz
        have hzero : n = 0 := by rw [hm, hmz]
        exact hn.1 hzero
      have hmc : (m : R) = 0 := by
        have hz : (2 : R) * (m : R) = 0 := by
          have h1 : ((2 * m : ℕ) : R) = (2 : R) * (m : R) := by simp
          have h2' : ((2 * m : ℕ) : R) = (n : R) := by rw [hm]
          rw [← h1, h2', hn.2]
        exact h2nzd _ hz
      have hle : n ≤ m := hmin m hm0 hmc
      omega
    have hodd' : ∃ k, n = 2 * k + 1 := by
      refine ⟨n / 2, ?_⟩
      calc n = n % 2 + 2 * (n / 2) := (Nat.mod_add_div n 2).symm
        _ = 1 + 2 * (n / 2) := by rw [hodd]
        _ = 2 * (n / 2) + 1 := by ring
    obtain ⟨k, hk⟩ := hodd'
    have hcast : ((2 * k + 1 : ℕ) : R) = 0 := by rw [← hk]; exact hn.2
    have h2k : (2 : R) * (k : R) = -1 := by
      push_cast at hcast
      linear_combination hcast
    have hunit : IsUnit (2 : R) :=
      ⟨⟨(2 : R), -(k : R), by rw [mul_neg, h2k]; simp,
        by rw [mul_comm, mul_neg, h2k]; simp⟩, rfl⟩
    exact h2 hunit
  · intro h
    rw [h]
    exact Nat.cast_zero

/-- **t174 bankable lemma - PadicInt ideal classification.** Every ideal of the
p-adic integers is 0 or a power of (p) (valuation discreteness). This chain-lattice
classification is what makes Z2 = W(F2) a genuine countable J-gate instance
(ACC on the 2R0 = 2Z2 side, turn 174 census). -/
theorem t174_padicInt_ideal_classification (p : ℕ) [Fact p.Prime] (I : Ideal (PadicInt p)) :
    I = ⊥ ∨ ∃ k : ℕ, I = Ideal.span {(p : PadicInt p) ^ k} := by
  -- t182: Mathlib's DVR classification for PadicInt, exactly.
  by_cases hs : I = ⊥
  · exact Or.inl hs
  · obtain ⟨n, hn⟩ := PadicInt.ideal_eq_span_pow_p hs
    exact Or.inr ⟨n, hn⟩
