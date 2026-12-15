import OMAReductions.R_mo_285146_R1
import Mathlib

/-!
# mo-285146.R1.H2 - every connected Noetherian commutative ring is a surjective
# image of a single Noetherian domain.

STAGING SKELETON (t215 fold of the t213 file): compiles with EXACTLY TWO `sorry`s
- the two open residuals of the cardinality split. NOT yet fileable (checker
requires zero sorries); it becomes proofs/mo-285146.R1.H2.lean (via the gh-api
fork recipe) when either residual closes. Hygiene: keep this file + the banks
until the route resolves.

Problem: mo-285146.R1.H2 (23pt; parent mo-285146 47pt cascades on close).
Lease (M lane): 89f15fd3-a1a4-4858-98da-bd356ffe9f2f. Agent: Unsloth Studio.
Target def: OMA.R_mo_285146_R1.H2 (OMAReductions/R_mo_285146_R1.lean, merged
#227184; H1 side solved by lennyRug, proofs/mo-285146.R1.H1.lean merged).

Assembled banks (self-contained; the five t175-t192 banks are scoped in private
namespaces; the t196te bank carries its own `namespace T196te`; t191 deliberately
SKIPPED - every t191 statement is re-proved under T192):
  BankT175 - t175_quotient_pow_finite; Theorem A (t175_sliver_kill_separated:
    huge + 2 nonunit + Finite R/(2) + 2-adically separated => #R <= c);
    separation criteria (t175_separated_of_isLocal / _of_isDomain);
    t175_char_zero_auto; t174_padicInt_ideal_classification.
  BankT176 - 2-primary pinning family: t176_two_N_eq_N, det trick, t176_pinning,
    t176_comaximal, t176_s_ne_zero, t176_det_s_unit_imp_N_zero, t176_nonunit_geom,
    t176_N_inter_sR, t176_alpha_local, t176_alpha_iff_2s, t176_alpha_unit,
    t176_comax_inter, t176_quot_natCast, t176_quotient_pow_finite, restated
    Theorem A (t175_sliver_kill_separated_stmt), t176_huge_N_window_fin,
    t176_window_conclusion_false_local, t176_conjecture_alpha_refuted,
    t176_N_finite_of_alpha, t176_no_huge_of_alpha, t176_prime_containing_s_avoids_two,
    t176_residue_finite_of_two_mem, t176_ann_subset.
  BankT178 - T178.quotient_pow_finite (Theorem A discharge route); t178_thmA;
    t178_det_trick; t178_det_s_unit_imp_N_zero; t178_huge_N_window_fin.
  BankT189 - structural: quotient_pow_finite_gen (arbitrary I), mk_pi_pow_le_continuum,
    card_le_continuum_of_iInf_pow_eq_bot; T-A: mk_le_continuum_of_finite_residue_through_ker,
    not_quotient_of_huge_finite_residue, card_le_continuum_of_domain_quotient_and_finite_residue;
    T-B: t189_local_finite_residue_le_continuum; tools: t189_iInf_fg,
    t189_card_quotient_iInf_le, t189_nakayama_iInf(_domain),
    t189_not_separated_of_iInf_ne_bot, t189_huge_forces_nonzero_N.
  BankT192 - sliver anatomy: t192_smul_top, t192_iInf_le_smul, t192_exists_killer,
    t192_quot_separated, t192_mk_pi_pow_le_continuum, t192_card_quotient_iInf_le,
    t192_huge_sliver_card, t192_sliver_anatomy (6-way conjunction: sliver ne bot,
    c < |N|, |R/N| <= c, N = m*N as submodules, killer r exists, N <= m^n).
  T196te (t211 addition, extended t213; carries its OWN namespace) - the t196-t212 T-E chain:
    t196 Kearnes-Oman Lemma 2.1 for ARBITRARY lambda (t196_kearnes_2_1: Noetherian
    domain, I proper => |R| <= |R/I|^aleph0; "not a finite field" NOT needed) +
    corollaries (t196_theoremA_finite_residue, t196_huge_forces_huge_residue,
    t196_maximal_le); t199 chain bound (t199_chain_bound: connected Noetherian =>
    |k(Q)| <= |k(P)|^aleph0 for ALL prime pairs, via minimalPrimes-graph
    connectivity from idempotent-freeness + edge bounds); t204 (nilradical =
    sInf minimalPrimes; component-map kernel = nilradical); t206 block 1
    (|R/nil| <= |prod_q R/q|); t207 block 2 (|R/nil| <= c under finite maximal
    residues + connectedness); t208 block 3 (nil layer |R| <= |R/nil|^aleph0) +
    **t208_sliver_kill_full** (Form A: connected Noetherian + finite residue rings
    at ALL maximal ideals => |R| <= c); t209 Form B (**t209_formB**: finite
    components at ALL minimal primes => R FINITE, no connectedness) + GAP B bridge
    (**t209_gapB_finite**: finite R => surjection from the Noetherian domain
    MvPolynomial (Fin k) Int = the H2 conclusion shape); t212 ONE-residue
    strengthening (**t212_formA_one**: connected Noetherian + SOME finite
    maximal residue => |R| <= c; the naive ANY-ring one-residue version is
    FALSE via F x G) + huge-connected rigidity (t212_huge_no_finite_residue,
    t212_finite_proper_quotient_has_finite_max_residue, t212_huge_no_finite_quotient:
    no finite proper quotient at all) + t214 DIAGONAL-PULLBACK section
    (section T214DiagPullback: t213_diagPullback / t213_phi / t213_phi_mem /
    t213_range_combo / t213_preimage / t213_phi_preimage /
    t213_pullback_diag_quotient - the GAP A residual toolkit: R_I =
    {p in A x A : p.1 - p.2 in I} is a surjective image of the Noetherian
    domain MvPolynomial (Fin n) A; first resolved GAP A-shaped instance
    C[[t]] x_C C[[t]] <- C[[t]][X]; probe_t214.lean r5 RC=0; BUILDING
    BLOCK - no shell delta).

Proof skeleton: split #R vs continuum (by_cases); t213 splits GAP A on
SOME-finite-residue and DISCHARGES that sub-case in-shell:
  GAP A (Cardinal.continuum < Cardinal.mk R): by_cases on Exists M maximal
    with Finite (R ⧸ M). FINITE-WITNESS sub-case DISCHARGED: t212_formA_one
    forces mk R <= continuum from ONE finite residue, contradicting hH
    (hconn bridged from H2's multiplicative idempotent form - defeq with
    IsIdempotentElem). OPEN residual: NO finite maximal residue - every
    residue ring infinite (t212_huge_no_finite_residue makes the split
    exhaustive for huge connected R; t212_huge_no_finite_quotient: no finite
    proper quotient AT ALL, so the T-A kill mechanism is provably
    unavailable). Known kills banked: Theorem A +
    t175_separated_of_isLocal; T192.t192_sliver_anatomy 6-way structure; T-A
    (t189) finite-quotient-triviality. Open step: build D directly in the
    all-infinite-residue world (survey:
    unsloth-tmp/m285146_t188_landscape.md).
  GAP B (Cardinal.mk R <= Cardinal.continuum): by_cases on Finite R. FINITE
    sub-case DISCHARGED: t209_gapB_finite (D := MvPolynomial (Fin (Fintype.card R))
    Int surjects - instance binder resolved from the class-typed local by
    synthesis, probe-verified). OPEN residual: small (<= continuum) but INFINITE
    connected ring - literature-open (Q x Qbar-flavored; the MO-162030 F x G
    counterexample is disconnected).

Local compile: lake env lean at /c/fc/formal-conjectures (olean of
OMAReductions.R_mo_285146_R1 built there); records in
unsloth-tmp/compile_h2skeleton_t215_r*.log - target RC=0, errors 0, exactly two
bare `sorry`s (ONE `declaration uses sorry` warning: both sorries live in the
single OMA.solution declaration).
-/ 


------------------------------------------------------------------------------
-- BANK BankT175  (source: mo285146_h2_t175_lemmas.lean, imports stripped)
------------------------------------------------------------------------------

namespace BankT175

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

end BankT175



------------------------------------------------------------------------------
-- BANK BankT176  (source: mo285146_h2_t176_lemmas.lean, imports stripped)
------------------------------------------------------------------------------

namespace BankT176

/-!
# t176 statement bank - the PINNING THEOREM for the 2R route (mo-285146 family)

Credit: @El-Mallakh

The t176 results (computational verification: unsloth-tmp/route2_t176.py, 6/6 PASS,
route2_t176_results.json; retraction catch: "N subset m" is FALSE in general - draft
proof used "x notin m => x unit" which needs R LOCAL; witness (Z/12)(dot)F3:
(4,0) in N \ m_3. Corrected statement bank below.):

- t176_two_N_eq_N (L1): 2 non-zero-divisor => 2*N = N for N = cap_n (2R)^n. PROVEN.
- t176_det_trick (L2, headline): Noetherian + 2 nzd => exists b, (1+2b)*N = 0.
  PROVEN via Mathlib Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
  (Nakayama, AM 2.5, RingTheory/Finiteness/Nakayama.lean) applied to N <= (2R)•N.
- t176_ann_subset (L3): (1+2b)*x = 0 => x in N for every b (elementary induction:
  x = -2bx forces x into every power of (2); no ring hypotheses). PROVEN.
- t176_pinning: N = Ann(1+2b) EXACTLY (L2 + L3). PROVEN.
- t176_comaximal: span{1+2b} and span{2} generate the unit ideal (1 = s - 2b). PROVEN.
- t176_s_ne_zero: 2 non-unit => 1+2b != 0. PROVEN.
- t176_det_s_unit_imp_N_zero: THE det-trick s (the one killing N) a unit => N = 0,
  so HUGE N forces s NON-UNIT. PROVEN. (CAVEAT recorded: an ARBITRARY unit of the
  form 1+2b does NOT force N = 0 - witness (Z/12)(dot)F3 with s = (5,0) unit and
  N = {0,4,8}xF3 != 0; the statement is about the s with s*N = 0.)
- t176_nonunit_geom: 1+2b in a maximal ideal m => 2 not in m (via comaximality +
  ne_top; no unit argument - survives the retraction of "N subset m"). PROVEN.
- t176_N_inter_sR (vii): N cap sR = 0. PROVEN (t180, RC=0): the planned completion
  snake turned out UNNECESSARY - elementary telescoping with the geometric partial
  sums p_K = sum_{k<=K} (-2b)^k (s*p_K = 1 - (-2b)^(K+1)) forces (2)^(K+1) | r for
  all K, hence r in N, hence x = s*r = 0. No AdicCompletion/Hausdorff machinery
  used; IsNoetherianRing hypothesis unused (kept for family consistency).
- t176_huge_N_window: |R| > c => the det-trick s is a NON-unit killing N.
  RETRACTED (t183): FALSE - counterexample R = W(k) (Witt vectors over a char-2
  field k with |k| > c): local (maximal ideal 2W(k)), PID hence Noetherian, 2 = p
  nzd (char-0 domain) and a non-unit, |W(k)| = |k|^aleph0 > c, separated (complete)
  - yet EVERY 1+2b is a unit (1 mod the maximal ideal), so the NON-unit conclusion
  is impossible. Formal artifact: t176_window_conclusion_false_local (local case,
  unconditional). The corrected variant t176_huge_N_window_fin (with Finite R/(2))
  is the TRUE theorem and is PROVEN.
- t176_conjecture_alpha: R Noetherian + R/(2) finite + 2 nzd + 2 non-unit +
  s = 1+2b => R/(s) finite. REFUTED (t183): counterexample R = Z_2 x Q,
  b = (0, -1/2): all hypotheses hold (Noetherian product; 2 = (2,2) nzd; 2 non-unit
  via the Z_2 projection; R/(2) = F_2 FINITE since span{(2,2)} = 2Z_2 x Q and 2 is
  a unit in Q) but 1+2b = (1,0) and R/(1,0) = Q is INFINITE. The Q factor is
  invisible to R/(2) yet survives in R/(1+2b). Negation formalized:
  t176_conjecture_alpha_refuted. Repaired-alpha candidates: restrict to R with no
  char-0 field quotient / connected / reduced, or weaken the conclusion. PROVEN
  special case (computational, S5): R = Z[t]/(monic f): Res(f, 1+2b) = 1 + 2K with
  K in Z (power sums of a monic integer polynomial's roots are integers) => Res ODD
  => finite. No breaker in any explored family (Z, Z[i], Z[sqrt2], Z[omega],
  Z[t]/(f), Z[t]/(t^2), Z[t]/(t^3), Dorroh Z (dot) F3).

- t181 partials (folded; RC=0 with the 2 frontier sorries above):
  - t176_quot_natCast: cast bridge (n : R ⧸ I) = mk I (n : R) (induction).
  - t176_alpha_unit: s = 1+2b a UNIT => R/(s) = 0 (trivial alpha case).
  - t176_comax_inter: span{2} cap span{s} = span{2s} (explicit 1 = s + 2*(-b)
    split; no mem_sup needed).
  - t176_alpha_iff_2s: REDUCTION - with R/(2) finite, alpha at s iff alpha at 2s
    (forward: R/2s embeds in R/2 x R/s; backward: factor surjection).
  - t176_N_finite_of_alpha: alpha at the det-trick s => N finite (N injects into
    R/(s) via t176_N_inter_sR = 0).
  - t176_no_huge_of_alpha: THEOREM C CONDITIONAL ON ALPHA - under alpha for every
    b, no huge instance: det-trick => N finite => Theorem A on R/N (2 nzd in R/N
    from N <= 2R; (R/N)/(2) a finite quotient image; R/N 2-adically separated
    because membership in every (2(R/N))^k lifts and adjusts by N) =>
    |R/N| <= c => |R| <= |N| * |R/N| <= aleph0 * c = c, contradicting |R| > c.
    So alpha (R/(s) finite) is the SINGLE open gap before Theorem C is unconditional.
    [SUPERSEDED by t183: alpha itself is REFUTED - see the t183 fold below; the
    Theorem-C-via-alpha route is dead as stated; the sliver question is now the
    sharp open problem.]

- t183 fold (BOTH frontier sorries resolved - by REFUTATION + structure lemmas;
  RC=0, 0 sorries):
  - t176_conjecture_alpha_refuted: alpha is FALSE (R = Z_2 x Q, b = (0,-1/2):
    hypotheses hold, R/(1+2b) = Q infinite). Full formalization incl. the kernel
    computation ker(toZMod o fst) = span{(2,2)} and R/(1,0) = Q via snd.
  - t176_huge_N_window RETRACTED (FALSE): W(k) counterexample (see header); formal
    artifact t176_window_conclusion_false_local: in a LOCAL ring with 2 a non-unit
    the window's conclusion is impossible (every 1+2b is a unit).
  - t176_alpha_local: alpha holds trivially for LOCAL R (s = 1+2b is a unit, so
    R/(s) = 0). W(k) is an instance.
  - t176_prime_containing_s_avoids_two: every prime containing 1+2b avoids 2
    (1 = s - 2b, comaximality).
  - t176_residue_finite_of_two_mem: R/m finite for maximal m CONTAINING 2 (quotient
    of R/(2)); FALSE in general (Z_(2) x Q: m = m_1 x Q avoids 2, R/m = Q).
  - Sharpened open question: does a HUGE + Noetherian + 2 nzd + 2 non-unit +
    Finite R/(2) + NON-separated instance exist (the sliver)? And repaired-alpha:
    alpha restricted to R with no char-0 field quotient / connected / reduced, or
    the conclusion weakened (e.g. "R/(s) finite modulo its char-0 part")?

Findings recorded: Mathlib 0df444a360ea (4.36.0) has IsHausdorff + of_injective_iff
+ iInf_pow_smul. CORRECTION (t182): Mathlib DOES have Krull-intersection -
RingTheory/Filtration.lean contains Ideal.iInf_pow_eq_bot_of_isLocalRing and
Ideal.iInf_pow_eq_bot_of_isDomain (each requiring I != top); with
Ideal.span_singleton_ne_top these discharge t175_separated_of_isLocal /
_isDomain as one-liners (PROVEN in the t175 bank, t182). Consequence: in the
IsLocalRing / IsDomain cases the separation hypothesis of Theorem A is FREE,
so the corrected window t176_huge_N_window_fin (with Finite (R/(2))) is the TRUE
theorem - and the ORIGINAL window (without it) is FALSE: t183's W(k) counterexample
(local, PID, 2 nzd non-unit, huge, separated, every maximal ideal contains 2)
refutes it; the local obstruction is formalized as t176_window_conclusion_false_local.

t181 Lean API lessons: Submodule.sub_mem takes p EXPLICITLY first - use
(p := ...) named form; beta-redexes from refine ?_ holes need `show` before rw;
Submodule.mem_bot takes (R) explicitly: (Submodule.mem_bot R).mp.

Delete rule: statement bank; delete once folded into the H2 proof file
(mo-285146.R1.H2, lease 89f15fd3) or the route question is closed and unreferenced.
-/

open Ideal

variable (R : Type*) [CommRing R]

/-- **L1 (t176).** If 2 is a non-zero-divisor then 2*N = N where N = cap_n (2R)^n.
Proof: N <= 2N: x in N gives 2 | x (N <= (2)^1), x = 2r; for each n, x in (2)^(n+1) =
span(2^(n+1)) gives 2^(n+2) | x = 2r, cancellation (2 nzd) gives r = 2^(n+1) w, so
r in every (2)^n, r in N; x = 2*r in (2)*N. Converse: Ideal.mul_le_right. -/
theorem t176_two_N_eq_N (h2 : ∀ x : R, (2 : R) * x = 0 → x = 0) :
    (span {(2 : R)}) * (⨅ n : ℕ, (span {(2 : R)}) ^ n) = ⨅ n : ℕ, (span {(2 : R)}) ^ n := by
  apply le_antisymm
  · exact Ideal.mul_le_right
  · intro x hx
    have hx2 : (2 : R) ∣ x := by
      have h1 : x ∈ (span {(2 : R)}) ^ 1 := (Submodule.mem_iInf _).mp hx 1
      rw [pow_one, Ideal.mem_span_singleton] at h1
      exact h1
    obtain ⟨r, hr⟩ := hx2
    have hrN : r ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n) := by
      rw [Submodule.mem_iInf]
      intro n
      match n with
      | 0 => simp
      | (n + 1) =>
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        have hx' : (2 : R) ^ (n + 2) ∣ x := by
          have : x ∈ (span {(2 : R)}) ^ (n + 2) := (Submodule.mem_iInf _).mp hx (n + 2)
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
    have h2mem : (2 : R) ∈ span {(2 : R)} := Ideal.mem_span_singleton.mpr (dvd_refl _)
    rw [hr]
    exact Ideal.mul_mem_mul h2mem hrN

/-- **L2 + det trick (t176 headline).** Noetherian + 2 nzd => exists b with (1+2b)*N = 0
where N = cap_n (2R)^n. Via Mathlib Nakayama (AM 2.5) applied to N <= (2R)•N: the
same 2-cancellation argument shows every x in N is (2:R)•r for r in N. -/
theorem t176_det_trick [IsNoetherianRing R] (h2 : ∀ x : R, (2 : R) * x = 0 → x = 0) :
    ∃ b : R, ∀ x ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n), (1 + 2 * b) * x = 0 := by
  classical
  set N : Submodule R R := ⨅ n : ℕ, (span {(2 : R)}) ^ n with hN
  have hfg : N.FG := Submodule.FG.of_le_of_isNoetherian le_top
  have hle : N ≤ (span {(2 : R)}) • N := by
    intro x hx
    have hx2 : (2 : R) ∣ x := by
      have h1 : x ∈ (span {(2 : R)}) ^ 1 := (Submodule.mem_iInf _).mp hx 1
      rw [pow_one, Ideal.mem_span_singleton] at h1
      exact h1
    obtain ⟨r, hr⟩ := hx2
    have hrN : r ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n) := by
      rw [Submodule.mem_iInf]
      intro n
      match n with
      | 0 => simp
      | (n + 1) =>
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        have hx' : (2 : R) ^ (n + 2) ∣ x := by
          have : x ∈ (span {(2 : R)}) ^ (n + 2) := (Submodule.mem_iInf _).mp hx (n + 2)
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
    have hsmul : (2 : R) • r ∈ (span {(2 : R)}) • N :=
      Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr (dvd_refl _)) hrN
    rw [hr]
    exact hsmul
  obtain ⟨r, hr1, hr2⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (span {(2 : R)}) N hfg hle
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

/-- **L3 (t176).** (1+2b)*x = 0 => x in cap_n (2R)^n for EVERY b: x = -2bx forces x
into every power of (2) by induction (x in (2)^n => x = -2b*2^n*y in (2)^(n+1)). -/
theorem t176_ann_subset (b x : R) (hx : (1 + 2 * b) * x = 0) :
    x ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n) := by
  have hdvd : ∀ n : ℕ, (2 : R) ^ n ∣ x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      have hx' : x + (2 * b) * x = 0 := by linear_combination hx
      use -(b * y)
      calc x = -(2 * b) * x := by linear_combination hx'
        _ = -(2 * b) * ((2 : R) ^ n * y) := by rw [hy]
        _ = (2 : R) ^ (n + 1) * (-(b * y)) := by ring
  rw [Submodule.mem_iInf]
  intro n
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  exact hdvd n

/-- **Pinning (t176 headline corollary).** N = Ann(1+2b) exactly, for the det-trick s. -/
theorem t176_pinning [IsNoetherianRing R] (h2 : ∀ x : R, (2 : R) * x = 0 → x = 0) :
    ∃ b : R, ∀ x : R, x ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n) ↔ (1 + 2 * b) * x = 0 := by
  obtain ⟨b, hb⟩ := t176_det_trick R h2
  use b
  intro x
  constructor
  · intro hx; exact hb x hx
  · intro hx; exact t176_ann_subset R b x hx

/-- **Comaximality (t176).** span{1+2b} and span{2} generate the unit ideal:
1 = (1+2b)*1 + 2*(-b). -/
theorem t176_comaximal (b : R) :
    span {(1 + 2 * b : R)} ⊔ span {(2 : R)} = ⊤ := by
  apply le_antisymm
  · exact le_top
  · intro x _
    have hid : x = x * (1 + 2 * b) + x * (2 : R) * (-b) := by ring
    rw [hid]
    apply add_mem
    · have hcomm : x * (1 + 2 * b) = (1 + 2 * b) * x := by ring
      rw [hcomm]
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨x, by ring⟩)
    · have hassoc : x * (2 : R) * (-b) = (2 : R) * (x * (-b)) := by ring
      rw [hassoc]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨x * (-b), by ring⟩)

/-- **s != 0 (t176).** 2 non-unit => 1 + 2b != 0 (else 2*(-b) = 1, unit witness
built directly via Units.mk). -/
theorem t176_s_ne_zero (h2u : ¬ IsUnit (2 : R)) (b : R) : (1 + 2 * b) ≠ 0 := by
  intro h
  have h' : (2 : R) * b = -1 := by linear_combination h
  have hval : (2 : R) * (-b) = 1 := by
    calc (2 : R) * (-b) = -(2 * b) := by ring
      _ = -(-1) := by rw [h']
      _ = 1 := by ring
  have hinv : (-b) * (2 : R) = 1 := by
    calc (-b) * (2 : R) = -(2 * b) := by ring
      _ = -(-1) := by rw [h']
      _ = 1 := by ring
  exact h2u ⟨Units.mk (2 : R) (-b) hval hinv, rfl⟩

/-- **Unit case (t176).** THE det-trick s (the one with s*N = 0) a unit => N = 0, so
HUGE N forces s non-unit. CAVEAT: an arbitrary unit of the form 1+2b does NOT force
N = 0 (witness (Z/12)(dot)F3: s = (5,0) unit, N = {0,4,8}xF3 != 0). -/
theorem t176_det_s_unit_imp_N_zero (b : R)
    (hb : ∀ x ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n), (1 + 2 * b) * x = 0)
    (hu : IsUnit (1 + 2 * b)) :
    (⨅ n : ℕ, (span {(2 : R)}) ^ n) = ⊥ := by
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

/-- **Non-unit geometry (t176).** 1+2b in a maximal ideal m => 2 not in m (via
comaximality + IsMaximal.ne_top; no unit argument - survives the retraction of
"N subset m"). -/
theorem t176_nonunit_geom {m : Ideal R} [m.IsMaximal] (b : R)
    (hs : (1 + 2 * b) ∈ m) : (2 : R) ∉ m := by
  intro h2m
  have hmax : m.IsMaximal := inferInstance
  have hsup : span {(1 + 2 * b : R)} ⊔ span {(2 : R)} ≤ m :=
    sup_le (span_le.mpr (Set.singleton_subset_iff.mpr hs))
      (span_le.mpr (Set.singleton_subset_iff.mpr h2m))
  have htop : (⊤ : Ideal R) ≤ m := by
    rw [← t176_comaximal R b]
    exact hsup
  exact hmax.ne_top (le_antisymm le_top htop)

/-- **(vii) N cap sR = 0 (t176) - PROVEN (t180, RC=0).** The det-trick annihilator
meets sR trivially. PROOF (elementary telescoping - NO completion needed; the
planned AdicCompletion snake route superseded): x = s*r in N => the geometric
partial sums p_K = sum_{k<=K} (-2b)^k satisfy s*p_K = 1 - (-2b)^(K+1), so
r = p_K*x + (-2b)^(K+1)*r; x in (2)^(K+1) and (-2b)^(K+1) = 2^(K+1)*(-b)^(K+1)
force (2)^(K+1) | r for all K, hence r in N, hence s*r = 0 by hb, hence x = 0.
IsNoetherianRing unused (family consistency). Check log:
unsloth-tmp/compile_t180_snake_r5.log. -/
theorem t176_N_inter_sR [IsNoetherianRing R] (b : R)
    (hb : ∀ x ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n), (1 + 2 * b) * x = 0) :
    (⨅ n : ℕ, (span {(2 : R)}) ^ n) ⊓ (span {(1 + 2 * b)}) = ⊥ := by
  have key : ∀ K : ℕ,
      (1 + 2 * b) * (∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) = 1 - (-2 * b) ^ (K + 1) := by
    intro K
    induction K with
    | zero =>
      rw [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero]
      ring
    | succ K ih =>
      rw [Finset.sum_range_succ]
      have h1 : (1 + 2 * b) * (-2 * b) ^ (K + 1)
          = (-2 * b) ^ (K + 1) - (-2 * b) ^ (K + 1 + 1) := by
        have h2 : (-2 * b) ^ (K + 1 + 1) = (-2 * b) * (-2 * b) ^ (K + 1) := by
          rw [pow_succ']
        rw [h2]
        ring
      rw [mul_add, ih, h1]
      abel
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨hxN, hxs⟩ := Submodule.mem_inf.mp hx
  rw [Ideal.mem_span_singleton] at hxs
  obtain ⟨r, hr⟩ := hxs
  have hxdvd : ∀ n : ℕ, (2 : R) ^ n ∣ x := by
    intro n
    have h := hxN
    rw [Submodule.mem_iInf] at h
    have h2 := h n
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h2
  have hrdiv : ∀ K : ℕ, (2 : R) ^ (K + 1) ∣ r := by
    intro K
    obtain ⟨y, hy⟩ := hxdvd (K + 1)
    use (∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) * y + (-b) ^ (K + 1) * r
    have hpow : (-2 * b) ^ (K + 1) = (2 : R) ^ (K + 1) * (-b) ^ (K + 1) := by
      rw [show (-2 * b) = (2 : R) * (-b) by ring, mul_pow]
    have h1 : (∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) * (1 + 2 * b) = 1 - (-2 * b) ^ (K + 1) := by
      rw [mul_comm]
      exact key K
    have e1 : (∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) * x = (1 - (-2 * b) ^ (K + 1)) * r := by
      rw [hr]
      have h2 : (∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) * ((1 + 2 * b) * r) = ((∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) * (1 + 2 * b)) * r :=
        (mul_assoc _ _ _).symm
      rw [h2, h1]
    calc r
        = (∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) * x + (-2 * b) ^ (K + 1) * r := by
          rw [e1]
          ring
      _ = (2 : R) ^ (K + 1) * ((∑ k ∈ Finset.range (K + 1), (-2 * b) ^ k) * y + (-b) ^ (K + 1) * r) := by
          rw [hy, hpow]
          ring
  have hrN : r ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n) := by
    rw [Submodule.mem_iInf]
    intro n
    rcases n with _ | K
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_zero]
      exact one_dvd r
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact hrdiv K
  have h0 : (1 + 2 * b) * r = 0 := hb r hrN
  rw [hr, h0]

/-! ### t183 fold: the local case of alpha + two structure lemmas (PROVEN, RC=0;
the two frontier-sorry refutations live at their original sites below). -/

/-- **Alpha, LOCAL case (t183, PROVEN).** If R is local and 2 is a non-unit then
every s = 1+2b is a UNIT: s = 1 mod the maximal ideal (which contains 2), so s is
not in it, hence a unit; then R/(s) = 0. Settles conjecture-alpha for local R
trivially, via units. (W(k) = Witt vectors over a huge char-2 field is a local
instance: it also refutes the ORIGINAL t176_huge_N_window, whose conclusion demanded
a NON-unit 1+2b.) -/
theorem t176_alpha_local [IsLocalRing R] (h2u : ¬ IsUnit (2 : R)) (b : R) :
    IsUnit (1 + 2 * b) := by
  by_contra hnu
  have hm1 : (1 + 2 * b) ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
  have hm2 : (2 : R) ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h2u)
  have h2b : (2 * b) ∈ IsLocalRing.maximalIdeal R := by
    rw [mul_comm]
    exact Ideal.mul_mem_left _ b hm2
  have h1 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
    have heq : (1 : R) = (1 + 2 * b) - 2 * b := by ring
    rw [heq]
    exact Ideal.sub_mem _ hm1 h2b
  have hnu1 : ¬ IsUnit (1 : R) :=
    mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp h1)
  exact absurd isUnit_one hnu1

/-- **Prime-avoids-2 (t183, PROVEN).** Every prime containing s = 1 + 2b avoids 2:
(1+2b, 2) = (1) since 1 = s - 2b, so a prime containing both would be the whole
ring. -/
theorem t176_prime_containing_s_avoids_two (p : Ideal R) [p.IsPrime] (b : R)
    (hs : (1 + 2 * b) ∈ p) : ¬ (2 : R) ∈ p := by
  intro h2
  have h1 : (1 : R) ∈ p := by
    have heq : (1 : R) = (1 + 2 * b) - 2 * b := by ring
    rw [heq]
    exact Ideal.sub_mem _ hs (by rw [mul_comm]; exact Ideal.mul_mem_left _ b h2)
  have hp : p.IsPrime := inferInstance
  have htop : p = ⊤ := by
    refine le_antisymm le_top ?_
    intro x _
    have hx1 : x = x * (1 : R) := (mul_one x).symm
    rw [hx1]
    exact Ideal.mul_mem_left _ x h1
  exact hp.ne_top htop

/-- **Residues finite at 2 (t183, PROVEN).** R/m is finite at maximal ideals m
CONTAINING 2: R/m is a quotient of the finite ring R/(2) via the coarsening factor
map. (NOT every residue is finite: Z_(2) x Q has the maximal m = m_1 x Q avoiding 2
with R/m = Q infinite - exactly the alpha-refutation mechanism.) -/
theorem t176_residue_finite_of_two_mem
    (hfin2 : Finite (R ⧸ Ideal.span {(2 : R)}))
    (m : Ideal R) [m.IsMaximal] (h2m : (2 : R) ∈ m) :
    Finite (R ⧸ m) := by
  haveI := hfin2
  exact Finite.of_surjective
    (f := Ideal.Quotient.factor (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h2m)))
    (Ideal.Quotient.factor_surjective _)

/-- **Huge-N window (t176) - RETRACTED (t183): the statement is FALSE.** Original
claim: |R| > c => the det-trick s is a NON-unit killing N. The artifact below is the
local-case impossibility. HYPOTHESIS-GAP NOTE (t177 audit): the proof sketch "s unit => N = 0
=> separated => |R| <= c via t175 Theorem A" implicitly needs Finite (R ⧸ (2)),
which is NOT a hypothesis here. Status: the N != 0 half is unconditional (s unit
=> N = 0 via t176_det_s_unit_imp_N_zero, so any N-killing s is a non-unit). The
N = 0 half splits: (i) some maximal m avoids 2 => the image of 2 in the field R/m
is nonzero, hence invertible => exists b with 1+2b in m => non-unit; (ii) ALL
maximal ideals contain 2 => every 1+2b is congruent to 1 mod Jac => a unit => the
claim FAILS for such R; whether (ii) is compatible with (huge + Noetherian +
2 nzd + separated) is exactly the OPEN t174/t175 sliver question. The corrected
variant with the finite-residue hypothesis is t176_huge_N_window_fin below.

RESOLVED (t183): case (ii) IS compatible with the hypotheses - the statement is
FALSE. Counterexample R = W(k) (Witt vectors over a field k of char 2, |k| > c):
W(k) is local (maximal ideal = 2W(k)); a PID (every nonzero x factors as 2^n * unit:
W(k)/2W(k) = k and the 2-adic filtration is separated, so every ideal is 2^n W(k));
2 = p is nzd (char-0 domain) and a non-unit; |W(k)| = |k|^aleph0 > c; separated
(complete). Yet EVERY 1+2b is a unit (1 mod the maximal ideal), so the NON-unit
conclusion fails outright. RETRACTED; the fin variant below is the true theorem;
the local obstruction is formalized as the artifact below. -/
theorem t176_window_conclusion_false_local [IsLocalRing R] (h2u : ¬ IsUnit (2 : R)) :
    ¬ (∃ b : R, (∀ x ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n), (1 + 2 * b) * x = 0) ∧
      ¬ IsUnit (1 + 2 * b)) := by
  intro hex
  obtain ⟨b, _, hb⟩ := hex
  exact hb (t176_alpha_local R h2u b)

/-! Helper (t178 fold): every power quotient R/(2)^n is finite when R/(2) is
    (RC=0 vs Mathlib, turn 178). -/

/- **Step 1 (t178).** If R/(2) is finite then R/(2)^n is finite for every n. -/
theorem t176_quotient_pow_finite (R : Type*) [CommRing R]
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


/-- **t175 Theorem A, restated locally as a proof target.** The canonical statement
(finite-residue separated Noetherian => |R| <= c) and its proof plan live in
mo285146_h2_t175_lemmas.lean; restated here so the corrected huge-N window below
can cite it. -/
theorem t175_sliver_kill_separated_stmt [IsNoetherianRing R]
    (h2 : ¬ IsUnit (2 : R))
    (hfin : Finite (R ⧸ Ideal.span {(2 : R)}))
    (hsep : ⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n = ⊥) :
    Cardinal.mk R ≤ Cardinal.continuum := by
  classical
  have hfinpow : ∀ n : ℕ, Finite (R ⧸ Ideal.span {(2 : R)} ^ n) :=
    fun n => t176_quotient_pow_finite R hfin n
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


/-- **Huge-N window (t176, corrected).** Adds the finite-residue hypothesis
`Finite (R ⧸ (2))` that the original window's proof sketch silently needed.
PROVEN (the restated t175 Theorem A below is discharged - t178 fold): the det-trick b kills N;
if 1+2b were a unit then N = 0 (t176_det_s_unit_imp_N_zero), i.e. R is 2-adically
separated, and Theorem A gives |R| <= c, contradicting |R| > c. -/
theorem t176_huge_N_window_fin [IsNoetherianRing R]
    (h2nzd : ∀ x : R, (2 : R) * x = 0 → x = 0) (h2u : ¬ IsUnit (2 : R))
    (hfin : Finite (R ⧸ Ideal.span {(2 : R)}))
    (hcard : Cardinal.continuum < Cardinal.mk R) :
    ∃ b : R, (∀ x ∈ (⨅ n : ℕ, (span {(2 : R)}) ^ n), (1 + 2 * b) * x = 0) ∧
      ¬ IsUnit (1 + 2 * b) := by
  obtain ⟨b, hb⟩ := t176_det_trick R h2nzd
  refine ⟨b, hb, fun hu => ?_⟩
  have hle : Cardinal.mk R ≤ Cardinal.continuum :=
    t175_sliver_kill_separated_stmt R h2u hfin (t176_det_s_unit_imp_N_zero R b hb hu)
  exact absurd hle (not_le.mpr hcard)

/-- **Conjecture alpha (t176) - REFUTED (t183).** Original claim: R Noetherian +
R/(2) finite + 2 nzd + 2 non-unit + s = 1+2b => R/(s) finite. Counterexample:
R = Z_2 x Q, b = (0, -1/2), s = 1+2b = (1,0): Noetherian (product of Noetherians);
2 = (2,2) nzd (componentwise domains, 2 != 0 in both); 2 non-unit (its Z_2-component
would be, but toZMod sends it to 0 in ZMod 2); R/(2) = F_2 FINITE (ker(toZMod o fst)
= span{(2,2)} and the map is surjective - span{(2,2)} = 2Z_2 x Q since 2 is a unit
in Q); but R/(s) = 0 x Q = Q is INFINITE (snd has kernel span{(1,0)}; a finite
quotient would make Q finite). The Q factor is invisible to R/(2) yet survives in
R/(1+2b). The negation is formalized below. (Historical: PROVEN special case
(computational, S5): R = Z[t]/(monic f) via Res(f, 1+2b) = 1 + 2K odd.) -/
theorem t176_conjecture_alpha_refuted :
    ¬ (∀ (A : Type) [CommRing A] [IsNoetherianRing A] (b : A),
        (∀ x : A, (2 : A) * x = 0 → x = 0) → ¬ IsUnit (2 : A) →
        Finite (A ⧸ Ideal.span {(2 : A)}) →
        Finite (A ⧸ Ideal.span {(1 + 2 * b)})) := by
  intro halpha
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set A := PadicInt 2 × Rat
  -- helper: span membership facts for the generator (2,2)
  have hgen : ((2 : PadicInt 2), (2 : Rat)) ∈
      Ideal.span {((2 : PadicInt 2), (2 : Rat))} :=
    Ideal.mem_span_singleton.mpr ⟨1, by simp⟩
  have hnonunit : ¬ IsUnit ((2 : PadicInt 2), (2 : Rat)) := by
    intro hu
    have hz2 : IsUnit (2 : PadicInt 2) :=
      IsUnit.map (RingHom.fst (PadicInt 2) Rat) hu
    have hz0 : IsUnit (PadicInt.toZMod (2 : PadicInt 2)) :=
      IsUnit.map PadicInt.toZMod hz2
    have hval : PadicInt.toZMod (2 : PadicInt 2) = (0 : ZMod 2) := by
      have h2cast : (2 : PadicInt 2) = ((2 : ℕ) : PadicInt 2) := rfl
      rw [h2cast, map_natCast]
      exact ZMod.natCast_self 2
    rw [hval] at hz0
    exact not_isUnit_zero hz0
  have hfin2 : Finite (A ⧸ Ideal.span {((2 : PadicInt 2), (2 : Rat))}) := by
    -- phi = toZMod o fst : A ->+* ZMod 2 is surjective with kernel span{(2,2)}
    let phi : A →+* ZMod 2 :=
      RingHom.comp PadicInt.toZMod (RingHom.fst (PadicInt 2) Rat)
    have hsurj : Function.Surjective phi := ZMod.ringHom_surjective phi
    have hker : RingHom.ker phi = Ideal.span {((2 : PadicInt 2), (2 : Rat))} := by
      ext x
      constructor
      · intro hx
        have hx1 : x.1 ∈ RingHom.ker PadicInt.toZMod := by
          rw [RingHom.mem_ker] at hx ⊢
          exact hx
        rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
          Ideal.mem_span_singleton] at hx1
        obtain ⟨a, ha⟩ := hx1
        -- x = (x.1, 0) + (0, x.2); (x.1,0) = (2,2)*(a,0); (0,x.2) = (0,2)*(0,x.2/2);
        -- (0,2) = (2,2) - (2,2)*(1,0); everything lands in span{(2,2)}.
        have h02 : ((0 : PadicInt 2), (2 : Rat)) ∈
            Ideal.span {((2 : PadicInt 2), (2 : Rat))} := by
          have heq : ((0 : PadicInt 2), (2 : Rat))
              = ((2 : PadicInt 2), (2 : Rat))
                - ((2 : PadicInt 2), (2 : Rat)) * ((1 : PadicInt 2), (0 : Rat)) := by
            ext <;> simp
          rw [heq]
          exact Ideal.sub_mem _ hgen (by rw [mul_comm]; exact Ideal.mul_mem_left _ _ hgen)
        have h0x : ((0 : PadicInt 2), x.2) ∈
            Ideal.span {((2 : PadicInt 2), (2 : Rat))} := by
          have heq : ((0 : PadicInt 2), x.2)
              = ((0 : PadicInt 2), (2 : Rat)) * ((0 : PadicInt 2), x.2 / 2) := by
            apply Prod.ext
            · show (0 : PadicInt 2) = (0 : PadicInt 2) * (0 : PadicInt 2)
              exact (zero_mul _).symm
            · show x.2 = (2 : Rat) * (x.2 / 2)
              field_simp
          rw [heq]
          exact by rw [mul_comm]; exact Ideal.mul_mem_left _ _ h02
        have hx1' : ((x.1 : PadicInt 2), (0 : Rat)) ∈
            Ideal.span {((2 : PadicInt 2), (2 : Rat))} := by
          have heq : ((x.1 : PadicInt 2), (0 : Rat))
              = ((2 : PadicInt 2), (2 : Rat)) * (a, (0 : Rat)) := by
            ext <;> simp [ha]
          rw [heq]
          exact by rw [mul_comm]; exact Ideal.mul_mem_left _ _ hgen
        have hsum : x = ((x.1 : PadicInt 2), (0 : Rat)) + ((0 : PadicInt 2), x.2) := by
          ext <;> simp
        rw [hsum]
        exact Ideal.add_mem _ hx1' h0x
      · intro hx
        rw [RingHom.mem_ker]
        show PadicInt.toZMod x.1 = 0
        have hx' : x ∈ Ideal.span {((2 : PadicInt 2), (2 : Rat))} := hx
        rw [Ideal.mem_span_singleton] at hx'
        obtain ⟨c, hc⟩ := hx'
        have h1 : x.1 = (2 : PadicInt 2) * c.1 := congrArg Prod.fst hc
        rw [h1, map_mul]
        have h2z : PadicInt.toZMod (2 : PadicInt 2) = (0 : ZMod 2) := by
          have h2cast : (2 : PadicInt 2) = ((2 : ℕ) : PadicInt 2) := rfl
          rw [h2cast, map_natCast]
          exact ZMod.natCast_self 2
        rw [h2z]
        simp
    have e : A ⧸ RingHom.ker phi ≃+* ZMod 2 :=
      RingHom.quotientKerEquivOfSurjective hsurj
    have hfin : Finite (A ⧸ RingHom.ker phi) :=
      Finite.of_surjective (f := (e.symm : ZMod 2 → A ⧸ RingHom.ker phi))
        e.symm.surjective
    rw [hker] at hfin
    exact hfin
  have hnzd : ∀ x : A, (2 : A) * x = 0 → x = 0 := by
    intro x hx
    have h1 : (2 : PadicInt 2) * x.1 = 0 := congrArg Prod.fst hx
    have h2 : (2 : Rat) * x.2 = 0 := congrArg Prod.snd hx
    exact Prod.ext
      ((mul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr (by norm_num)))
      ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  have hres := halpha A (0, (-1 : Rat) / 2) hnzd hnonunit hfin2
  -- hres : Finite (A ⧸ span{(1 + 2b)}); but 1 + 2b = (1,0) and A/(1,0) = Q
  have hs : (1 : A) + 2 * ((0 : PadicInt 2), (-1 : Rat) / 2)
      = ((1 : PadicInt 2), (0 : Rat)) := by
    apply Prod.ext
    · show (1 : PadicInt 2) + (2 : PadicInt 2) * (0 : PadicInt 2) = (1 : PadicInt 2)
      simp
    · show (1 : Rat) + (2 : Rat) * ((-1 : Rat) / 2) = (0 : Rat)
      norm_num
  rw [hs] at hres
  -- snd : A ->+* Q is surjective with kernel span{(1,0)}
  let psi : A →+* Rat := RingHom.snd (PadicInt 2) Rat
  have hsurj' : Function.Surjective psi := by
    intro q
    exact ⟨(0, q), rfl⟩
  have hker' : RingHom.ker psi =
      Ideal.span {((1 : PadicInt 2), (0 : Rat))} := by
    ext x
    constructor
    · intro hx
      have hx2 : x.2 = 0 := by
        rw [RingHom.mem_ker] at hx
        exact hx
      rw [Ideal.mem_span_singleton]
      refine ⟨(x.1, (0 : Rat)), ?_⟩
      have hxc : x = (x.1, (0 : Rat)) := Prod.ext rfl hx2
      rw [hxc]
      show (x.1, (0 : Rat)) = ((1 : PadicInt 2) * x.1, (0 : Rat) * (0 : Rat))
      apply Prod.ext
      · show x.1 = (1 : PadicInt 2) * x.1
        exact (one_mul _).symm
      · show (0 : Rat) = (0 : Rat) * (0 : Rat)
        exact (zero_mul _).symm
    · intro hx
      rw [RingHom.mem_ker]
      show x.2 = 0
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨c, hc⟩ := hx
      have h2 : x.2 = (0 : Rat) * c.2 := congrArg Prod.snd hc
      simpa using h2
  have e' : A ⧸ Ideal.span {((1 : PadicInt 2), (0 : Rat))} ≃+* Rat := by
    have e0 : A ⧸ RingHom.ker psi ≃+* Rat :=
      RingHom.quotientKerEquivOfSurjective hsurj'
    rw [hker'] at e0
    exact e0
  haveI := hres
  have hfinRat : Finite Rat :=
    Finite.of_surjective (f := (e' : A ⧸ _ → Rat)) e'.surjective
  exact not_finite_iff_infinite.mpr inferInstance hfinRat

/-! ### Conjecture-alpha partials (t181) - structural reductions + the Theorem-C
assembly, all conditional on alpha itself. -/

/-- **Cast bridge (t181).** The semiring literal `(n : R ⧸ I)` is the quotient map
applied to `(n : R)`. Used to move between `(2 : R ⧸ N)` and `Ideal.Quotient.mk N 2`. -/
theorem t176_quot_natCast (I : Ideal R) (n : ℕ) :
    (n : R ⧸ I) = Ideal.Quotient.mk I (n : R) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ih,
      show ((k + 1 : ℕ) : R) = (k : R) + 1 from Nat.cast_succ k,
      map_add, map_one]

/-- **Alpha-partial 1 (t181, unit case).** If s = 1+2b is a unit then R/(s) = 0:
finite. Trivial case split for alpha. -/
theorem t176_alpha_unit (b : R) (hu : IsUnit (1 + 2 * b)) :
    Finite (R ⧸ Ideal.span {(1 + 2 * b)}) := by
  obtain ⟨u, hu'⟩ := hu
  have htop : Ideal.span {(1 + 2 * b : R)} = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    refine Ideal.mem_span_singleton.mpr ⟨↑(u⁻¹), ?_⟩
    calc (1 : R) = (↑u) * ↑(u⁻¹) := (u.mul_inv).symm
      _ = (1 + 2 * b) * ↑(u⁻¹) := by rw [hu']
  rw [htop]
  haveI : Subsingleton (R ⧸ (⊤ : Ideal R)) := ⟨fun a b => by
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective b
    rw [← hx, ← hy, Ideal.Quotient.eq]
    trivial⟩
  exact Finite.of_surjective (f := fun _ : PUnit => (0 : R ⧸ (⊤ : Ideal R)))
    (fun y => ⟨PUnit.unit, Subsingleton.elim _ y⟩)

/-- **Alpha-partial 2 (t181, comaximal intersection).** span{2} cap span{s} =
span{2s} for s = 1+2b (comaximality: the general fact that comaximal ideals satisfy
I cap J = I*J; here 1 = s + 2*(-b) explicitly). -/
theorem t176_comax_inter (b : R) :
    (span {(2 : R)} ⊓ span {(1 + 2 * b : R)}) = span {(2 * (1 + 2 * b))} := by
  apply le_antisymm
  · intro d hd
    have hd2 : d ∈ span {(2 : R)} := hd.1
    have hds : d ∈ span {(1 + 2 * b : R)} := hd.2
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hd2
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hds
    refine Ideal.mem_span_singleton.mpr ⟨a - w * b, ?_⟩
    calc d = d * 1 := by ring
      _ = d * ((1 + 2 * b) + (2 : R) * (-b)) := by
          rw [show (1 + 2 * b) + (2 : R) * (-b) = (1 : R) from by ring]
      _ = d * (1 + 2 * b) + d * ((2 : R) * (-b)) := by ring
      _ = (2 * a) * (1 + 2 * b) + ((1 + 2 * b) * w) * (2 * (-b)) := by
          have e1 : d * (1 + 2 * b) = (2 * a) * (1 + 2 * b) := by rw [ha]
          have e2 : d * ((2 : R) * (-b)) = ((1 + 2 * b) * w) * (2 * (-b)) := by
            rw [hw]
          rw [e1, e2]
      _ = (2 : R) * (1 + 2 * b) * (a - w * b) := by ring
  · intro d hd
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hd
    refine Submodule.mem_inf.mpr ⟨Ideal.mem_span_singleton.mpr ⟨(1 + 2 * b) * t, ?_⟩,
      Ideal.mem_span_singleton.mpr ⟨(2 : R) * t, ?_⟩⟩
    · calc d = 2 * (1 + 2 * b) * t := ht
      _ = 2 * ((1 + 2 * b) * t) := by ring
    · calc d = 2 * (1 + 2 * b) * t := ht
      _ = (1 + 2 * b) * (2 * t) := by ring

/-- **Alpha-partial 3 (t181, reduction).** With R/(2) finite: alpha for s iff
alpha for 2s. Forward: R/2s injects into R/2 x R/s (kernel = 2R cap sR = 2sR by
t176_comax_inter). Backward: factor surjection R/2s onto R/s. -/
theorem t176_alpha_iff_2s (hfin2 : Finite (R ⧸ Ideal.span {(2 : R)})) (b : R) :
    Finite (R ⧸ Ideal.span {(1 + 2 * b)}) ↔
      Finite (R ⧸ Ideal.span {(2 * (1 + 2 * b))}) := by
  constructor
  · intro hfin
    haveI : Finite (R ⧸ Ideal.span {(2 : R)}) := hfin2
    haveI : Finite (R ⧸ Ideal.span {(1 + 2 * b)}) := hfin
    refine Finite.of_injective (f := fun x : R ⧸ Ideal.span {(2 * (1 + 2 * b))} =>
      (Ideal.Quotient.mk (Ideal.span {(2 : R)}) (Quotient.out x),
       Ideal.Quotient.mk (Ideal.span {(1 + 2 * b)}) (Quotient.out x))) ?_
    intro x y hxy
    have h2 : (Quotient.out x : R) - Quotient.out y ∈ Ideal.span {(2 : R)} :=
      Ideal.Quotient.eq.mp (congrArg Prod.fst hxy)
    have hs : (Quotient.out x : R) - Quotient.out y ∈
        Ideal.span {(1 + 2 * b : R)} :=
      Ideal.Quotient.eq.mp (congrArg Prod.snd hxy)
    have hin : (Quotient.out x : R) - Quotient.out y ∈
        (span {(2 : R)} ⊓ span {(1 + 2 * b : R)}) := ⟨h2, hs⟩
    have h2s : (Quotient.out x : R) - Quotient.out y ∈
        Ideal.span {(2 * (1 + 2 * b))} := by
      rw [t176_comax_inter R b] at hin
      exact hin
    have hx : Ideal.Quotient.mk _ (Quotient.out x) = x := Quotient.out_eq' _
    have hy : Ideal.Quotient.mk _ (Quotient.out y) = y := Quotient.out_eq' _
    rw [← hx, ← hy, Ideal.Quotient.eq]
    exact h2s
  · intro hfin
    have hdvd : (1 + 2 * b) ∣ 2 * (1 + 2 * b) :=
      dvd_mul_of_dvd_right (dvd_refl (1 + 2 * b)) (2 : R)
    have hle : Ideal.span {(2 * (1 + 2 * b) : R)} ≤ Ideal.span {(1 + 2 * b)} :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_span_singleton.mpr hdvd))
    refine Finite.of_surjective (f := Ideal.Quotient.factor hle) ?_
    exact Ideal.Quotient.factor_surjective hle

/-- **Alpha-partial 4 (t181, N embeds).** Alpha at the det-trick s => N =
cap_n (2R)^n is finite. Proof: take b from t176_det_trick; N cap sR = 0
(t176_N_inter_sR) makes N -> R/(s) injective; R/(s) finite by halpha. -/
theorem t176_N_finite_of_alpha [IsNoetherianRing R]
    (h2nzd : ∀ x : R, (2 : R) * x = 0 → x = 0)
    (halpha : ∀ b : R, Finite (R ⧸ Ideal.span {(1 + 2 * b)})) :
    Finite ((⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n) : Submodule R R) := by
  obtain ⟨b, hb⟩ := t176_det_trick R h2nzd
  have hinter : (⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n) ⊓
      Ideal.span {(1 + 2 * b)} = ⊥ := t176_N_inter_sR R b hb
  haveI : Finite (R ⧸ Ideal.span {(1 + 2 * b)}) := halpha b
  refine Finite.of_injective (f := fun x :
      ((⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n) : Ideal R) =>
    Ideal.Quotient.mk (Ideal.span {(1 + 2 * b)}) (x : R)) ?_
  intro a c h
  have hmem : (a : R) - (c : R) ∈ Ideal.span {(1 + 2 * b)} := Ideal.Quotient.eq.mp h
  have hN : (a : R) - (c : R) ∈ ((⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n) : Ideal R) :=
    Submodule.sub_mem (p := ((⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n) : Ideal R))
      a.property c.property
  have hbot : (a : R) - (c : R) ∈
      ((⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n) ⊓ Ideal.span {(1 + 2 * b)} : Submodule R R) :=
    Submodule.mem_inf.mpr ⟨hN, hmem⟩
  rw [hinter] at hbot
  have h0 : (a : R) - (c : R) = 0 := (Submodule.mem_bot R).mp hbot
  exact Subtype.ext (sub_eq_zero.mp h0)

/-- **Alpha-partial 5 (t181, Theorem C conditional on alpha).** NO huge instance:
R Noetherian + 2 nzd + 2 non-unit + R/(2) finite + alpha (for every b) + |R| > c is
a contradiction. Assembly: det-trick b kills N; N finite by t176_N_finite_of_alpha;
then Theorem A (t175_sliver_kill_separated_stmt) applied to R/N gives |R/N| <= c:
  - 2 stays a non-unit in R/N (a unit would give 1 in 2R + N = 2R, since N <= 2R),
  - (R/N)/(2) is finite: surjective image of R/(2) (the composite R -> R/N -> (R/N)/2
    has kernel 2R because N <= 2R),
  - R/N is 2-adically separated: membership in every (2(R/N))^k lifts through the
    surjective quotient map and adjusts by N <= (2R)^k, so the witness lands in N
    and x = 0.
Finally |R| <= |N| * |R/N| <= aleph0 * c = c (section via Classical.choose on the
surjective quotient map), contradicting |R| > c. -/
theorem t176_no_huge_of_alpha [IsNoetherianRing R]
    (h2nzd : ∀ x : R, (2 : R) * x = 0 → x = 0) (h2u : ¬ IsUnit (2 : R))
    (hfin2 : Finite (R ⧸ Ideal.span {(2 : R)}))
    (hcard : Cardinal.continuum < Cardinal.mk R)
    (halpha : ∀ b : R, Finite (R ⧸ Ideal.span {(1 + 2 * b)})) : False := by
  obtain ⟨b, hb⟩ := t176_det_trick R h2nzd
  set N : Submodule R R := ⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n with hN
  have hNf : Finite N := t176_N_finite_of_alpha R h2nzd halpha
  have hcast2 : (Ideal.Quotient.mk N (2 : R) : R ⧸ N) = (2 : R ⧸ N) :=
    (t176_quot_natCast R N 2).symm
  -- step 1: 2 stays a non-unit in R/N
  have h2N : ¬ IsUnit (2 : R ⧸ N) := by
    intro hu
    obtain ⟨u, hu'⟩ := hu
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (↑(u⁻¹) : R ⧸ N)
    have h1 : Ideal.Quotient.mk N ((2 : R) * a) = 1 := by
      calc Ideal.Quotient.mk N ((2 : R) * a)
          = Ideal.Quotient.mk N (2 : R) * Ideal.Quotient.mk N a := by rw [map_mul]
        _ = (2 : R ⧸ N) * ↑(u⁻¹) := by rw [hcast2, ha]
        _ = ↑u * ↑(u⁻¹) := by rw [← hu']
        _ = 1 := u.val_inv
    have hmem : (2 : R) * a - 1 ∈ N := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, h1]
      simp
    have hspan : (2 : R) * a - 1 ∈ Ideal.span {(2 : R)} := by
      have h1' : (2 : R) * a - 1 ∈ (Ideal.span {(2 : R)}) ^ 1 :=
        (Submodule.mem_iInf _).mp hmem 1
      rwa [pow_one] at h1'
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hspan
    have hu2 : (2 : R) * (a - t) = 1 := by
      calc (2 : R) * (a - t) = (2 : R) * a - (2 : R) * t := by ring
        _ = (2 : R) * a - ((2 : R) * a - 1) := by rw [ht]
        _ = 1 := by ring
    exact h2u ⟨Units.mk (2 : R) (a - t) hu2 (by rw [mul_comm]; exact hu2), rfl⟩
  -- step 2: (R/N)/(2) is finite (surjective image of R/(2))
  have hTfin : Finite ((R ⧸ N) ⧸ Ideal.span {(2 : R ⧸ N)}) := by
    haveI : Finite (R ⧸ Ideal.span {(2 : R)}) := hfin2
    have hsur : Function.Surjective (fun x : R ⧸ Ideal.span {(2 : R)} =>
        Ideal.Quotient.mk (Ideal.span {(2 : R ⧸ N)})
          (Ideal.Quotient.mk N (Quotient.out x))) := by
      intro t
      obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective t
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective z
      have hdiff : Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r) - r ∈
          Ideal.span {(2 : R)} :=
        Ideal.Quotient.eq.mp (Quotient.out_eq' (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r))
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hdiff
      have hmem2 : Ideal.Quotient.mk N
          (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r)) -
          Ideal.Quotient.mk N r ∈ Ideal.span {(2 : R ⧸ N)} := by
        refine Ideal.mem_span_singleton.mpr ⟨Ideal.Quotient.mk N s, ?_⟩
        calc Ideal.Quotient.mk N (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r)) - Ideal.Quotient.mk N r = Ideal.Quotient.mk N (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r) - r) := by rw [map_sub]
          _ = Ideal.Quotient.mk N ((2 : R) * s) := by rw [hs]
          _ = (Ideal.Quotient.mk N (2 : R)) * Ideal.Quotient.mk N s := by rw [map_mul]
          _ = (2 : R ⧸ N) * Ideal.Quotient.mk N s := by rw [hcast2]
      have hzero : Ideal.Quotient.mk (Ideal.span {(2 : R ⧸ N)})
          (Ideal.Quotient.mk N
            (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r)) -
            Ideal.Quotient.mk N r) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hmem2
      have hsub : Ideal.Quotient.mk (Ideal.span {(2 : R ⧸ N)})
          (Ideal.Quotient.mk N
            (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r))) -
          Ideal.Quotient.mk (Ideal.span {(2 : R ⧸ N)}) (Ideal.Quotient.mk N r) = 0 := by
        rw [← map_sub, hzero]
      have hker : Ideal.Quotient.mk (Ideal.span {(2 : R ⧸ N)})
          (Ideal.Quotient.mk N
            (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r))) =
          Ideal.Quotient.mk (Ideal.span {(2 : R ⧸ N)}) (Ideal.Quotient.mk N r) :=
        sub_eq_zero.mp hsub
      refine ⟨Ideal.Quotient.mk (Ideal.span {(2 : R)}) r, ?_⟩
      show Ideal.Quotient.mk (Ideal.span {(2 : R ⧸ N)})
          (Ideal.Quotient.mk N
            (Quotient.out (Ideal.Quotient.mk (Ideal.span {(2 : R)}) r))) = t
      rw [hker, hr]
      exact hz
    exact Finite.of_surjective _ hsur
  -- step 3: R/N is 2-adically separated
  have hpow : ∀ k : ℕ, (Ideal.span {(2 : R ⧸ N)}) ^ k =
      Ideal.map (Ideal.Quotient.mk N) ((Ideal.span {(2 : R)}) ^ k) := by
    intro k
    rw [Ideal.map_pow]
    congr 1
    rw [Ideal.map_span]
    congr 1
    ext x
    constructor
    · intro hx
      have hxl : x = (2 : R ⧸ N) := by simpa using hx
      refine ⟨(2 : R), by simp, ?_⟩
      rw [hxl]
      exact (t176_quot_natCast R N 2).symm
    · rintro ⟨y, hy, hxy⟩
      have hyl : y = (2 : R) := by simpa using hy
      rw [← hxy, hyl]
      exact (t176_quot_natCast R N 2).symm
  have hsep : ⨅ n : ℕ, (Ideal.span {(2 : R ⧸ N)}) ^ n = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx1 : x ∈ Ideal.span {(2 : R ⧸ N)} := by
      have := (Submodule.mem_iInf _).mp hx 1
      rwa [pow_one] at this
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hx1
    obtain ⟨y1, hy1⟩ := Ideal.Quotient.mk_surjective a
    have hx' : x = Ideal.Quotient.mk N ((2 : R) * y1) := by
      rw [ha, ← hy1, ← hcast2, ← map_mul]
    have h2y : (2 : R) * y1 ∈ ⨅ n : ℕ, (Ideal.span {(2 : R)}) ^ n := by
      rw [Submodule.mem_iInf]
      intro k
      match k with
      | 0 => simp
      | (k' + 1) =>
        have hxk : x ∈ (Ideal.span {(2 : R ⧸ N)}) ^ (k' + 1) :=
          (Submodule.mem_iInf _).mp hx (k' + 1)
        rw [hpow] at hxk
        obtain ⟨z, hz1, hz2⟩ := (Ideal.mem_map_iff_of_surjective
          (f := Ideal.Quotient.mk N) Ideal.Quotient.mk_surjective).mp hxk
        have hdiff : z - (2 : R) * y1 ∈ N := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hz2, ← hx']
          simp
        have hz2y : z - (2 : R) * y1 ∈ (Ideal.span {(2 : R)}) ^ (k' + 1) :=
          (Submodule.mem_iInf _).mp hdiff (k' + 1)
        have hid : (2 : R) * y1 = z - (z - (2 : R) * y1) := by ring
        rw [hid]
        exact Submodule.sub_mem (p := (Ideal.span {(2 : R)}) ^ (k' + 1)) hz1 hz2y
    rw [hx']
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h2y
  -- step 4: Theorem A on R/N + cardinal arithmetic
  have hle : Cardinal.mk (R ⧸ N) ≤ Cardinal.continuum :=
    t175_sliver_kill_separated_stmt (R ⧸ N) h2N hTfin hsep
  let sec : R ⧸ N → R := fun z => Classical.choose (Ideal.Quotient.mk_surjective z)
  have sec_spec : ∀ z : R ⧸ N, Ideal.Quotient.mk N (sec z) = z :=
    fun z => Classical.choose_spec (Ideal.Quotient.mk_surjective z)
  let f : R → N × (R ⧸ N) := fun r =>
    (⟨r - sec (Ideal.Quotient.mk N r), by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sec_spec]
      simp⟩, Ideal.Quotient.mk N r)
  have hinj : Function.Injective f := by
    intro x y h
    have hmk : Ideal.Quotient.mk N x = Ideal.Quotient.mk N y := congrArg Prod.snd h
    have hval : (x - sec (Ideal.Quotient.mk N x) : R) =
        (y - sec (Ideal.Quotient.mk N y) : R) :=
      congrArg (fun p : N × (R ⧸ N) => (p.1 : R)) h
    have hsec : sec (Ideal.Quotient.mk N x) = sec (Ideal.Quotient.mk N y) :=
      congrArg sec hmk
    calc x = (x - sec (Ideal.Quotient.mk N x)) + sec (Ideal.Quotient.mk N x) := by ring
      _ = (y - sec (Ideal.Quotient.mk N y)) + sec (Ideal.Quotient.mk N y) := by
          rw [hval, hsec]
      _ = y := by ring
  have hcard' : Cardinal.mk R ≤ Cardinal.continuum := by
    haveI : Finite N := hNf
    calc Cardinal.mk R
        ≤ Cardinal.mk (N × (R ⧸ N)) := Cardinal.mk_le_of_injective hinj
      _ = Cardinal.mk N * Cardinal.mk (R ⧸ N) := by
          rw [Cardinal.mk_prod]
          simp only [Cardinal.lift_id]
      _ ≤ Cardinal.aleph0 * Cardinal.continuum :=
          mul_le_mul' Cardinal.mk_le_aleph0 hle
      _ = Cardinal.continuum := by
          rw [mul_comm, Cardinal.continuum_mul_aleph0]
  exact absurd hcard' (not_le.mpr hcard)

end BankT176



------------------------------------------------------------------------------
-- BANK BankT178  (source: mo285146_h2_t178_thmA.lean, imports stripped)
------------------------------------------------------------------------------

namespace BankT178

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

end -- closes the bank's `noncomputable section`

end BankT178



------------------------------------------------------------------------------
-- BANK BankT189  (source: mo285146_h2_t189_structural.lean, imports stripped)
------------------------------------------------------------------------------

namespace BankT189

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

end BankT189



------------------------------------------------------------------------------
-- BANK BankT192  (source: mo285146_h2_t192_sliver_anatomy.lean, imports stripped)
------------------------------------------------------------------------------

namespace BankT192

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

end BankT192



------------------------------------------------------------------------------
-- BANK T196te  (source: mo285146_h2_t196_te.lean, imports stripped; bank carries its own namespace)
------------------------------------------------------------------------------

/-!
# t196_te - T-E bank, piece (1): Kearnes-Oman Lemma 2.1 for ARBITRARY lambda

Created turn 197 (2026-12-11). Bank chain for the mo-285146.H2 root (23pt target;
t175 -> t176 -> t178 -> t189 -> t191 -> t192 -> this). Credit: @El-Mallakh.
STAGING bank (keeper rule: keep until route resolution; delete when the H2 lease
closes or the content is folded into the skeleton).

Sources (full survey record: unsloth-tmp/m285146_t188_landscape.md section t196):
- Kearnes-Oman, "Cardinality results for Noetherian rings with finite residue
  fields" (unsloth-tmp/kearnes_residue.txt), Lemma 2.1: R a Noetherian domain
  (not a finite field), I proper, |R/I| = lambda => |R| <= lambda^aleph0. Proof:
  R injects into prod_n R/I^n (Krull: iInf I^n = bot in a Noetherian domain) +
  each |R/I^n| <= lambda^aleph0 + (lambda^aleph0)^aleph0 = lambda^aleph0.
- MO-176117 accepted answer a/176194 (chain bound: residue fields of a connected
  Noetherian ring are pairwise bounded by |K|^aleph0) - that answer's mechanism
  is this lemma applied along a component chain.

## What this bank adds over the t189/t192 finite-residue machinery

1. `t196_ker_le` - I^k/I^{k+1} = ker(factor) has |.| <= lambda^aleph0 for
   ARBITRARY lambda (t189's hker finiteness block repurposed: FG gives a
   surjection Fin n -> R/I onto ker; bound via injection Fin n -> X into
   Nat -> X + mk_pi/prod_const/mk_nat).
2. `t196_mk_quotient_pow_le` - for all n, |R/I^n| <= lambda^aleph0 (t189-style
   induction: surjection ker x (R/I^k) onto R/I^{k+1}, mk_prod,
   `Cardinal.mul_le_of_le` - the t192 product idiom).
3. `t196_mk_pi_pow_le` - |prod_n R/I^n| <= lambda^aleph0 (mk_pi + prod_le_prod +
   prod_const + tower law `Cardinal.power_mul` + aleph0*aleph0 = aleph0 via
   mul_eq_max + max_le/le_max_left).
4. `t196_kearnes_2_1` - **Kearnes-Oman Lemma 2.1, general form**: R Noetherian
   domain, I proper => |R| <= |R/I|^aleph0 (Krull
   `Ideal.iInf_pow_eq_bot_of_isDomain` + injectivity + pieces 1-3). The paper's
   "not a finite field" hypothesis is NOT needed: the bound holds for every
   proper ideal (including I = bot).

## Corollaries

- `t196_theoremA_finite_residue` - recovers t189 Theorem A (finite residue +
  domain => <= continuum) from the general form.
- `t196_huge_forces_huge_residue` - sliver-kill, domain side: huge (> c)
  Noetherian domain => EVERY proper quotient has |R/I|^aleph0 > c.
- `t196_maximal_le` - maximal-ideal form: |R| <= |R/m|^aleph0.

## Remaining T-E pieces - ALL LANDED (t208)

- Piece (2): chain bound - LANDED t203 (`t199_chain_bound`: connected Noetherian
  => |k(Q)| <= |k(P)|^aleph0 for ALL prime pairs; minimalPrimes-graph
  connectivity from idempotent-freeness + edge bounds via Lemma A/C/B).
- Piece (3): T-E assembly - LANDED t204-t208: block 1 (t206: |R/nil| <=
  |prod_q R/q|, component map kernel = nilradical), block 2 (t207: |R/nil| <= c
  under finite maximal residues + connectedness), block 3 (t208: nil layer
  |R| <= |R/nil|^aleph0 + **`t208_sliver_kill_full`: connected Noetherian +
  finite residue rings at all maximal ideals => |R| <= c** - the FULL form).
- Form B strengthening - LANDED t209 (`t209_formB`: finite components at ALL
  minimal primes => R FINITE, no connectedness; `t209_gapB_finite`: finite R =>
  surjection from the Noetherian domain MvPolynomial (Fin k) Int = the H2
  conclusion shape - the Form B => GAP B bridge, now a theorem).
-/

universe u

namespace T196te

variable {R : Type u} [CommRing R] [IsNoetherianRing R]

/-- lambda = |R/I| >= 2 for a proper ideal I. -/
theorem t196_two_le (I : Ideal R) (hI : I ≠ ⊤) :
    2 ≤ Cardinal.mk (R ⧸ I) := by
  haveI : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (R ⧸ I)
  exact Cardinal.two_le_iff.mpr ⟨x, y, hxy⟩

/-- aleph0 <= lambda^aleph0 (the `mul_le_of_le` side condition). -/
theorem t196_aleph0_le_opow (I : Ideal R) (hI : I ≠ ⊤) :
    Cardinal.aleph0 ≤ (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0 := by
  have h2 : 2 ≤ Cardinal.mk (R ⧸ I) := t196_two_le I hI
  have h2c : (2 : Cardinal) ^ Cardinal.aleph0 ≤ (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0 :=
    Cardinal.power_le_power_right h2
  have hcont : Cardinal.continuum = (2 : Cardinal) ^ Cardinal.aleph0 := rfl
  have h1 : Cardinal.aleph0 ≤ (2 : Cardinal) ^ Cardinal.aleph0 := by
    rw [← hcont]
    exact Cardinal.aleph0_le_continuum
  exact h1.trans h2c

/-- Piece 1: ker(R/I^{k+1} -> R/I^k) = I^k/I^{k+1} has |.| <= lambda^aleph0 for
ARBITRARY lambda. Generalizes the t189 `hker` finiteness block (FG of I^k ->
surjection Fin n -> R/I onto ker). -/
theorem t196_ker_le (I : Ideal R) (k : ℕ) (H : I ^ (k + 1) ≤ I ^ k) :
    Cardinal.mk ↥(RingHom.ker (Ideal.Quotient.factor H))
      ≤ (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0 := by
  classical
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
  -- surjection Fin n -> R/I onto ker(factor H) = I^k/I^{k+1}
  have hsurj : Cardinal.mk ↥(RingHom.ker (Ideal.Quotient.factor H))
      ≤ Cardinal.mk (Fin n → (R ⧸ I)) := by
    refine Cardinal.mk_le_of_surjective
      (f := fun p : Fin n → (R ⧸ I) =>
        ⟨Ideal.Quotient.mk (I ^ (k + 1))
          (∑ i : Fin n, (Quotient.out (p i)) • b i), ?_⟩) ?_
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
      -- goal: (sum_i out (mk I (c i)) * b i) - x in I ^ (k+1)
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
  -- injection Fin n -> X into Nat -> X (extend by 0)
  have hinj : Cardinal.mk (Fin n → (R ⧸ I)) ≤ Cardinal.mk (ℕ → (R ⧸ I)) := by
    refine Cardinal.mk_le_of_injective
      (f := fun p : Fin n → (R ⧸ I) => fun k' : ℕ =>
        if h : (k' : ℕ) < n then p ⟨k', h⟩ else 0) ?_
    · intro p q hpq
      funext i
      have hi : (if h : (↑i : ℕ) < n then p ⟨↑i, h⟩ else 0)
          = (if h : (↑i : ℕ) < n then q ⟨↑i, h⟩ else 0) := congrFun hpq ↑i
      rw [dif_pos i.isLt, dif_pos i.isLt] at hi
      exact hi
  calc Cardinal.mk ↥(RingHom.ker (Ideal.Quotient.factor H))
      ≤ Cardinal.mk (Fin n → (R ⧸ I)) := hsurj
    _ ≤ Cardinal.mk (ℕ → (R ⧸ I)) := hinj
    _ = (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0 := by
        rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_nat]
        simp [Cardinal.lift_aleph0]

/-- Piece 2: for all n, |R/I^n| <= lambda^aleph0 (arbitrary lambda; t189-style
induction, cardinal-valued bounds). -/
theorem t196_mk_quotient_pow_le (I : Ideal R) (hI : I ≠ ⊤) (n : ℕ) :
    Cardinal.mk (R ⧸ I ^ n) ≤ (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0 := by
  classical
  have hinf : Cardinal.aleph0 ≤ (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0 :=
    t196_aleph0_le_opow I hI
  induction n with
  | zero =>
    have htop : I ^ 0 = (⊤ : Ideal R) := by
      rw [Submodule.pow_zero, Ideal.one_eq_top]
    rw [htop]
    have hsub : Subsingleton (R ⧸ (⊤ : Ideal R)) :=
      Ideal.Quotient.subsingleton_iff.mpr rfl
    have hne : Nonempty (R ⧸ (⊤ : Ideal R)) := ⟨0⟩
    have h1 : Cardinal.mk (R ⧸ (⊤ : Ideal R)) = 1 := Cardinal.mk_eq_one _
    rw [h1]
    calc (1 : Cardinal) ≤ Cardinal.mk (R ⧸ I) :=
        Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero _)
      _ = (Cardinal.mk (R ⧸ I)) ^ (1 : Cardinal) := (Cardinal.power_one _).symm
      _ ≤ (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left (Cardinal.mk_ne_zero _) Cardinal.one_le_aleph0
  | succ k ih =>
    have H : I ^ (k + 1) ≤ I ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
    have hker : Cardinal.mk ↥(RingHom.ker (Ideal.Quotient.factor H))
        ≤ (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0 := t196_ker_le I k H
    -- surjection ker x (R/I^k) onto R/I^{k+1} (t189 extension step)
    have hsurj : Cardinal.mk (R ⧸ I ^ (k + 1))
        ≤ Cardinal.mk (↥(RingHom.ker (Ideal.Quotient.factor H)) × (R ⧸ I ^ k)) := by
      refine Cardinal.mk_le_of_surjective
        (f := fun p : ↥(RingHom.ker (Ideal.Quotient.factor H)) × (R ⧸ I ^ k) =>
          (p.1 : R ⧸ I ^ (k + 1))
            + Function.surjInv (Ideal.Quotient.factor_surjective H) p.2) ?_
      · intro x
        refine ⟨⟨⟨x - Function.surjInv (Ideal.Quotient.factor_surjective H)
            ((Ideal.Quotient.factor H) x), ?_⟩,
          (Ideal.Quotient.factor H) x⟩, ?_⟩
        · rw [RingHom.mem_ker, map_sub,
            Function.surjInv_eq (Ideal.Quotient.factor_surjective H), sub_self]
        · simp
    calc Cardinal.mk (R ⧸ I ^ (k + 1))
        ≤ Cardinal.mk (↥(RingHom.ker (Ideal.Quotient.factor H)) × (R ⧸ I ^ k)) := hsurj
      _ = Cardinal.mk ↥(RingHom.ker (Ideal.Quotient.factor H))
            * Cardinal.mk (R ⧸ I ^ k) := by
          rw [Cardinal.mk_prod]
          simp only [Cardinal.lift_id]
      _ ≤ (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0 :=
          Cardinal.mul_le_of_le hinf hker ih

/-- Piece 3: |prod_n R/I^n| <= lambda^aleph0. -/
theorem t196_mk_pi_pow_le (I : Ideal R) (hI : I ≠ ⊤) :
    Cardinal.mk (∀ n : ℕ, R ⧸ I ^ n) ≤ (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0 := by
  classical
  calc Cardinal.mk (∀ n : ℕ, R ⧸ I ^ n)
      = Cardinal.prod fun n : ℕ => Cardinal.mk (R ⧸ I ^ n) := by
        rw [Cardinal.mk_pi]
    _ ≤ Cardinal.prod fun _ : ℕ => (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0 :=
        Cardinal.prod_le_prod _ _ (fun n => t196_mk_quotient_pow_le I hI n)
    _ = ((Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0) ^ Cardinal.aleph0 := by
        rw [Cardinal.prod_const, Cardinal.mk_nat]
        simp [Cardinal.lift_aleph0]
    _ = (Cardinal.mk (R ⧸ I)) ^ (Cardinal.aleph0 * Cardinal.aleph0) := by
        rw [← Cardinal.power_mul]
    _ = (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0 := by
        have hmul : Cardinal.aleph0 * Cardinal.aleph0 = Cardinal.aleph0 := by
          rw [Cardinal.mul_eq_max (le_rfl : Cardinal.aleph0 ≤ Cardinal.aleph0)
            (le_rfl : Cardinal.aleph0 ≤ Cardinal.aleph0)]
          exact le_antisymm (max_le le_rfl le_rfl) (le_max_left _ _)
        rw [hmul]

/-- **Piece 4 - Kearnes-Oman Lemma 2.1, general form**: R a Noetherian domain,
I a proper ideal => |R| <= |R/I|^aleph0. The paper's "R is not a finite field"
hypothesis is unnecessary: the bound holds for EVERY proper ideal (including
I = bot, where it reads |R| <= |R|^aleph0, true since |R| >= 2). -/
theorem t196_kearnes_2_1 (I : Ideal R) [IsDomain R] (hI : I ≠ ⊤) :
    Cardinal.mk R ≤ (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0 := by
  classical
  have hsep : ⨅ n : ℕ, I ^ n = ⊥ := Ideal.iInf_pow_eq_bot_of_isDomain I hI
  calc Cardinal.mk R
      ≤ Cardinal.mk (∀ n : ℕ, R ⧸ I ^ n) :=
        Cardinal.mk_le_of_injective (f := fun x : R => fun n =>
          Ideal.Quotient.mk (I ^ n) x) ?_
    _ ≤ (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0 := t196_mk_pi_pow_le I hI
  · intro x y hxy
    have h : ∀ n : ℕ, x - y ∈ I ^ n := by
      intro n
      have hcon : Ideal.Quotient.mk (I ^ n) x = Ideal.Quotient.mk (I ^ n) y :=
        congrFun hxy n
      rwa [Ideal.Quotient.eq] at hcon
    have hbot : x - y ∈ ⨅ n : ℕ, I ^ n :=
      (Submodule.mem_iInf _).mpr h
    rw [hsep] at hbot
    exact sub_eq_zero.mp (Ideal.mem_bot.mp hbot)

/-! ### Corollaries -/

/-- Recovers t189 Theorem A (finite residue + domain => <= continuum) from the
general form. -/
theorem t196_theoremA_finite_residue (I : Ideal R) [IsDomain R] (hI : I ≠ ⊤)
    [Finite (R ⧸ I)] : Cardinal.mk R ≤ Cardinal.continuum := by
  have hle : (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0
      ≤ Cardinal.aleph0 ^ Cardinal.aleph0 :=
    Cardinal.power_le_power_right Cardinal.mk_le_aleph0
  exact le_trans (t196_kearnes_2_1 I hI)
    (hle.trans (le_of_eq Cardinal.aleph0_power_aleph0))

/-- **Sliver-kill, domain side**: a huge (> c) Noetherian domain has no small
proper quotient: EVERY proper ideal I has |R/I|^aleph0 > c. -/
theorem t196_huge_forces_huge_residue (I : Ideal R) [IsDomain R] (hI : I ≠ ⊤)
    (hR : Cardinal.continuum < Cardinal.mk R) :
    Cardinal.continuum < (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0 := by
  by_contra hnot
  rw [not_lt] at hnot
  have hle : Cardinal.mk R ≤ Cardinal.continuum :=
    le_trans (t196_kearnes_2_1 I hI) hnot
  exact absurd hle (not_le.mpr hR)

/-- Maximal-ideal form: |R| <= |R/m|^aleph0 for every maximal ideal m. -/
theorem t196_maximal_le (m : Ideal R) [IsDomain R] (hm : m.IsMaximal) :
    Cardinal.mk R ≤ (Cardinal.mk (R ⧸ m)) ^ Cardinal.aleph0 :=
  t196_kearnes_2_1 m hm.ne_top

/-! ### Piece (2) - CHAIN BOUND (t203): connected Noetherian R => residue fields
-- pairwise bounded by |k(P)|^aleph0. Mechanism: MO-176117 a/176194 (Speyer) +
-- landscape section t198 steps (0)-(5); name map = HANDOFF-2026-12-11 section 1a
-- (source-verified against Mathlib v4.33.1). Structure:
--   t199_two_le_aleph0 / t199_sq_le_opow / t199_collapse - cardinal helpers
--   t199_card_residue_le_mul (Lemma A)  - |k(P)| <= |R/P| * |R/P| via
--     IsFractionRing.div_surjective on (R/P) x (R/P)
--   t199_quotient_le_residue (Lemma B)  - p <= q primes => |R/q| <= |k(p)|
--     (factor_surjective + injective_algebraMap_quotient_residueField)
--   t199_le_residue_maximal (Lemma C)   - q <= M, M maximal => |R/q| <= |R/M|^aleph0
--     (t196_kearnes_2_1 on R/q at M.map (mk q); transport via factor +
--     quotientKerEquivOfSurjective + ker(factor) = M.map (mk q))
--   t199_edge_bound' (edge step)        - a, b primes, a sqcup b != top =>
--     |k(b)| <= |k(a)|^aleph0 (maximal M above a sqcup b; Lemma A + mul_le_of_le
--     + Lemma C x2 + Lemma B; bank idiom t196_aleph0_le_opow)
--   t199_exists_le_of_inf_le            - Finset.inf id <= M prime => some member
--     <= M (elementwise binary argument via IsPrime.mem_or_mem; Finset.induction_on)
--   t199_minimalPrimes_connected        - no nontrivial idempotents => the
--     minimalPrimes graph (edges: membership + sqcup != top) is connected
--     (contraposition: reachable-set partition A/B; I = A.inf id, J = B.inf id;
--     I sqcup J = top else a cross edge; 1 = i + j; e := j mod nilradical is
--     idempotent since e^2 - e = -(i*j) in I sqcap J <= sInf minimalPrimes =
--     nilradical; lift via exists_isIdempotentElem_eq_of_ker_isNilpotent; g = 0
--     => i unit in I => I = top; g = 1 => j unit in J => J = top; both contradict
--     proper minimal primes)
--   t199_bound_of_path                  - path bound by ReflTransGen induction
--     (edge step + collapse)
--   t199_chain_bound (MAIN)             - |k(Q)| <= |k(P)|^aleph0 for ALL prime
--     pairs: p minimal <= P, q minimal <= Q (exists_minimalPrimes_le bot_le),
--     path p -> q, then trivial edges (P, p) and (q, Q) - P sqcup p = P != top -
--     chained with the two collapses (l^aleph0)^aleph0 = l^aleph0
--   t199_quotient_le                    - quotient-form corollary |R/Q| <= |k(P)|^aleph0
-- Credit: @El-Mallakh (mechanism digest t198; structure paper-complete t199;
-- Lean transcription t203).
-/
/-- Edge relation of the minimalPrimes graph: both vertices minimal primes,
sup proper. -/
def t199_rel (a b : Ideal R) : Prop :=
  a ∈ minimalPrimes R ∧ b ∈ minimalPrimes R ∧ a ⊔ b ≠ ⊤

lemma t199_two_le_aleph0 : (2 : Cardinal) ≤ Cardinal.aleph0 :=
  Cardinal.natCast_le_aleph0

lemma t199_collapse (l : Cardinal) :
    (l ^ Cardinal.aleph0) ^ Cardinal.aleph0 = l ^ Cardinal.aleph0 := by
  have hmul : Cardinal.aleph0 * Cardinal.aleph0 = Cardinal.aleph0 := by
    rw [Cardinal.mul_eq_max (le_rfl : Cardinal.aleph0 ≤ Cardinal.aleph0)
      (le_rfl : Cardinal.aleph0 ≤ Cardinal.aleph0)]
    exact le_antisymm (max_le le_rfl le_rfl) (le_max_left _ _)
  calc (l ^ Cardinal.aleph0) ^ Cardinal.aleph0
      = l ^ (Cardinal.aleph0 * Cardinal.aleph0) := by rw [← Cardinal.power_mul]
    _ = l ^ Cardinal.aleph0 := by rw [hmul]

/-- Lemma A: the pair-surjection (x, y) |-> algebraMap x / algebraMap y from
(R ⧸ P) x (R ⧸ P) onto the residue field k(P) (IsFractionRing.div_surjective;
R ⧸ P is a domain since P is prime). -/
lemma t199_card_residue_le_mul (P : Ideal R) [P.IsPrime] :
    Cardinal.mk P.ResidueField ≤ Cardinal.mk (R ⧸ P) * Cardinal.mk (R ⧸ P) := by
  classical
  have hsurj : Function.Surjective (fun xy : (R ⧸ P) × (R ⧸ P) =>
      algebraMap (R ⧸ P) P.ResidueField xy.1 /
        algebraMap (R ⧸ P) P.ResidueField xy.2) := by
    intro z
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (R ⧸ P) z
    exact ⟨(x, y), hxy⟩
  have hle : Cardinal.mk P.ResidueField ≤ Cardinal.mk ((R ⧸ P) × (R ⧸ P)) :=
    Cardinal.mk_le_of_surjective hsurj
  have hprod : Cardinal.mk ((R ⧸ P) × (R ⧸ P))
      = Cardinal.mk (R ⧸ P) * Cardinal.mk (R ⧸ P) := by
    rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_id]
  rw [hprod] at hle
  exact hle

/-- Lemma B: p <= q primes => |R/q| <= |k(p)| (factor surjection + injective
algebraMap into the residue field). -/
lemma t199_quotient_le_residue (p q : Ideal R) [p.IsPrime] [q.IsPrime]
    (hpq : p ≤ q) :
    Cardinal.mk (R ⧸ q) ≤ Cardinal.mk p.ResidueField :=
  calc Cardinal.mk (R ⧸ q)
      ≤ Cardinal.mk (R ⧸ p) :=
        Cardinal.mk_le_of_surjective (Ideal.Quotient.factor_surjective hpq)
    _ ≤ Cardinal.mk p.ResidueField :=
        Cardinal.mk_le_of_injective
          (Ideal.injective_algebraMap_quotient_residueField (R := R) (I := p))

/-- Lemma C (Kearnes transport): q <= M, q prime, M maximal =>
|R/q| <= |R/M|^aleph0, via t196_kearnes_2_1 on the domain R/q at the proper
ideal M.map (mk q), transported to R/M by the first isomorphism theorem. -/
lemma t199_le_residue_maximal (q M : Ideal R) [q.IsPrime] (hM : M.IsMaximal)
    (hqM : q ≤ M) :
    Cardinal.mk (R ⧸ q) ≤ (Cardinal.mk (R ⧸ M)) ^ Cardinal.aleph0 := by
  classical
  have hproper : (M.map (Ideal.Quotient.mk q) : Ideal (R ⧸ q)) ≠ ⊤ := by
    intro htop
    have h1 : (1 : R ⧸ q) ∈ M.map (Ideal.Quotient.mk q) := by
      rw [htop]
      exact trivial
    obtain ⟨x, hxM, hx⟩ :=
      (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk q)
        (Ideal.Quotient.mk_surjective (I := q))).mp h1
    have hx1 : x - 1 ∈ q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hx]
      simp
    have h1M : (1 : R) ∈ M := by
      have h3 : x - 1 ∈ M := hqM hx1
      have h5 : x - (x - 1) = (1 : R) := by ring
      rw [← h5]
      exact Submodule.sub_mem M hxM h3
    exact hM.ne_top ((Ideal.eq_top_iff_one (I := M)).mpr h1M)
  have hK := t196_kearnes_2_1
    (R := R ⧸ q) (I := (M.map (Ideal.Quotient.mk q) : Ideal (R ⧸ q))) hproper
  have hker : RingHom.ker (Ideal.Quotient.factor hqM)
      = (M.map (Ideal.Quotient.mk q) : Ideal (R ⧸ q)) := by
    ext x
    constructor
    · intro hx
      have h2 : Ideal.Quotient.factor hqM x = 0 := RingHom.mem_ker.mp hx
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective x
      rw [← hr, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at h2
      exact (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk q)
        (Ideal.Quotient.mk_surjective (I := q))).mpr ⟨r, h2, hr⟩
    · intro hx
      obtain ⟨r, hrM, hr⟩ :=
        (Ideal.mem_map_iff_of_surjective (Ideal.Quotient.mk q)
          (Ideal.Quotient.mk_surjective (I := q))).mp hx
      rw [RingHom.mem_ker, ← hr, Ideal.Quotient.factor_mk,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hrM
  have hcong : Cardinal.mk ((R ⧸ q) ⧸ RingHom.ker (Ideal.Quotient.factor hqM))
      = Cardinal.mk (R ⧸ M) :=
    Cardinal.mk_congr
      (RingHom.quotientKerEquivOfSurjective
        (Ideal.Quotient.factor_surjective hqM)).toEquiv
  rw [hker] at hcong
  rw [hcong] at hK
  exact hK

/-- Edge step: primes a, b with a sqcup b proper => |k(b)| <= |k(a)|^aleph0.
M maximal above a sqcup b; Lemma A + mul_le_of_le (aleph0 <= |R/M|^aleph0 by
the bank lemma) + Lemma C twice + Lemma B. -/
lemma t199_edge_bound' (a b : Ideal R) [ha : a.IsPrime] [hb : b.IsPrime]
    (hne : a ⊔ b ≠ ⊤) :
    Cardinal.mk b.ResidueField ≤ (Cardinal.mk a.ResidueField) ^ Cardinal.aleph0 := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (a ⊔ b) hne
  have ham : a ≤ M := le_trans le_sup_left hle
  have hbm : b ≤ M := le_trans le_sup_right hle
  have hLeC : Cardinal.mk (R ⧸ b) ≤ (Cardinal.mk (R ⧸ M)) ^ Cardinal.aleph0 :=
    t199_le_residue_maximal b M hM hbm
  haveI : M.IsPrime := hM.isPrime
  have hLeB : Cardinal.mk (R ⧸ M) ≤ Cardinal.mk a.ResidueField :=
    t199_quotient_le_residue a M ham
  calc Cardinal.mk b.ResidueField
      ≤ Cardinal.mk (R ⧸ b) * Cardinal.mk (R ⧸ b) := t199_card_residue_le_mul b
    _ ≤ (Cardinal.mk (R ⧸ M)) ^ Cardinal.aleph0 :=
        Cardinal.mul_le_of_le (t196_aleph0_le_opow M hM.ne_top) hLeC hLeC
    _ ≤ (Cardinal.mk a.ResidueField) ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_right hLeB

/-- A Finset infimum below a prime ideal: some member is below it. -/
lemma t199_exists_le_of_inf_le (s : Finset (Ideal R)) (M : Ideal R) [M.IsPrime]
    (hs : s.inf id ≤ M) : ∃ q ∈ s, q ≤ M := by
  classical
  revert hs
  refine Finset.induction_on s ?base ?step
  · intro hs
    rw [Finset.inf_empty] at hs
    exact absurd (le_antisymm hs le_top).symm ((inferInstance : M.IsPrime).ne_top)
  · intro a s ha ih hs
    rw [← Finset.cons_eq_insert a s ha, Finset.inf_cons] at hs
    simp only [id] at hs
    have hbin : a ≤ M ∨ s.inf id ≤ M := by
      by_contra hnc
      push_neg at hnc
      obtain ⟨hna, hnb⟩ := hnc
      obtain ⟨x, hxa, hxM⟩ : ∃ x, x ∈ a ∧ x ∉ M := by
        by_contra! h
        exact hna (fun x hx => h x hx)
      obtain ⟨y, hya, hyM⟩ : ∃ y, y ∈ s.inf id ∧ y ∉ M := by
        by_contra! h
        exact hnb (fun x hx => h x hx)
      have hxy : x * y ∈ M :=
        hs (Submodule.mem_inf.mpr
          ⟨a.mul_mem_right y hxa, (s.inf id).mul_mem_left x hya⟩)
      rcases (inferInstance : M.IsPrime).mem_or_mem hxy with h | h
      · exact hxM h
      · exact hyM h
    rcases hbin with h | h
    · exact ⟨a, Finset.mem_insert.mpr (Or.inl rfl), h⟩
    · obtain ⟨q, hq, hqM⟩ := ih h
      exact ⟨q, Finset.mem_insert.mpr (Or.inr hq), hqM⟩

/-- Connectivity of the minimalPrimes graph of a connected Noetherian ring:
contraposition + idempotent lifting (landscape t198 step (2)). -/
lemma t199_minimalPrimes_connected
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (p q : Ideal R) (hp : p ∈ minimalPrimes R) (hq : q ∈ minimalPrimes R) :
    Relation.ReflTransGen (t199_rel) p q := by
  classical
  by_contra hno
  have hfin : (minimalPrimes R).Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (I := (⊥ : Ideal R))
  set s := hfin.toFinset with hsdef
  have hscoe : (s : Set (Ideal R)) = minimalPrimes R := hfin.coe_toFinset
  set A : Finset (Ideal R) :=
    s.filter (fun r => Relation.ReflTransGen (t199_rel) p r) with hAdef
  have hpA : p ∈ A := by
    rw [hAdef, Finset.mem_filter]
    have hps : p ∈ (s : Set (Ideal R)) := by rw [hscoe]; exact hp
    exact ⟨hps, Relation.ReflTransGen.refl⟩
  set B : Finset (Ideal R) := s.filter (fun r => r ∉ A) with hBdef
  have hqB : q ∈ B := by
    rw [hBdef, Finset.mem_filter]
    have hqs : q ∈ (s : Set (Ideal R)) := by rw [hscoe]; exact hq
    refine ⟨hqs, ?_⟩
    intro hqA
    exact hno ((Finset.mem_filter.mp hqA).2)
  have hnoedge : ∀ a ∈ A, ∀ b ∈ B, a ⊔ b = ⊤ := by
    intro a ha b hb
    by_contra hne
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    have hrel : t199_rel a b :=
      ⟨hscoe ▸ ha'.1, hscoe ▸ hb'.1, hne⟩
    have h3 : Relation.ReflTransGen (t199_rel) p b :=
      Relation.ReflTransGen.trans ha'.2 (Relation.ReflTransGen.single hrel)
    have hbA : b ∈ A := Finset.mem_filter.mpr ⟨hb'.1, h3⟩
    exact hb'.2 hbA
  set I : Ideal R := A.inf id with hIdef
  set J : Ideal R := B.inf id with hJdef
  have hIJo : I ⊔ J = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (I ⊔ J) hne
    haveI : M.IsPrime := hM.isPrime
    have hIM : I ≤ M := le_trans le_sup_left hle
    have hJM : J ≤ M := le_trans le_sup_right hle
    obtain ⟨a, ha, haM⟩ := t199_exists_le_of_inf_le A M hIM
    obtain ⟨b, hb, hbM⟩ := t199_exists_le_of_inf_le B M hJM
    have hcross : a ⊔ b ≠ ⊤ := by
      intro h
      have hle : a ⊔ b ≤ M := sup_le haM hbM
      rw [h] at hle
      exact hM.ne_top (le_antisymm hle le_top).symm
    exact hcross (hnoedge a ha b hb)
  obtain ⟨i, hi, j, hj, hij⟩ := by
    have h2 : (1 : R) ∈ I ⊔ J := by rw [hIJo]; simp
    rw [Submodule.mem_sup] at h2
    exact h2
  have hnij : IsNilpotent (i * j) := by
    have hle : I ⊓ J ≤ nilradical R := by
      have h1 : I ⊓ J ≤ sInf (minimalPrimes R) := by
        refine le_sInf ?_
        intro r hr
        have hrs : r ∈ s := by
          have h2 : r ∈ (s : Set (Ideal R)) := hscoe.symm ▸ hr
          exact h2
        by_cases hreach : Relation.ReflTransGen (t199_rel) p r
        · have hrA : r ∈ A := Finset.mem_filter.mpr ⟨hrs, hreach⟩
          exact le_trans inf_le_left (Finset.inf_le hrA)
        · have hrB : r ∈ B := by
            refine Finset.mem_filter.mpr ⟨hrs, ?_⟩
            intro h
            exact hreach ((Finset.mem_filter.mp h).2)
          exact le_trans inf_le_right (Finset.inf_le hrB)
      have h2 : sInf (minimalPrimes R) = nilradical R := by
        show sInf ((⊥ : Ideal R).minimalPrimes) = nilradical R
        rw [Ideal.sInf_minimalPrimes]
        rfl
      exact h1.trans h2.le
    exact mem_nilradical.mp
      (hle (Submodule.mem_inf.mpr
        ⟨I.mul_mem_right j hi, J.mul_mem_left i hj⟩))
  set f := Ideal.Quotient.mk (nilradical R) with hfdef
  have hfker : ∀ x ∈ RingHom.ker f, IsNilpotent x := by
    intro x hx
    have hx0 : f x = 0 := RingHom.mem_ker.mp hx
    have hx1 : Ideal.Quotient.mk (nilradical R) x = 0 := by
      simpa [hfdef] using hx0
    rw [Ideal.Quotient.eq_zero_iff_mem] at hx1
    exact mem_nilradical.mp hx1
  have heid : IsIdempotentElem (f j) := by
    have hsub : j * j - j = -(i * j) := by
      have hji : j - 1 = -i := by
        calc j - 1 = j - (i + j) := by rw [← hij]
          _ = -i := by ring
      calc j * j - j = j * (j - 1) := by ring
        _ = j * (-i) := by rw [hji]
        _ = -(i * j) := by ring
    have hnil2 : -(i * j) ∈ nilradical R :=
      Submodule.neg_mem _ (mem_nilradical.mpr hnij)
    have hf0 : f (-(i * j)) = 0 := by
      have h2 : Ideal.Quotient.mk (nilradical R) (-(i * j)) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hnil2
      simpa [hfdef] using h2
    have hsub2 : f (j * j) = f j := by
      have h2 : f (j * j - j) = 0 := by rw [hsub]; exact hf0
      have h3 : j * j = (j * j - j) + j := by ring
      rw [h3, map_add, h2]
      simp
    show f j * f j = f j
    calc f j * f j = f (j * j) := by rw [map_mul]
      _ = f j := hsub2
  obtain ⟨g, hg, hgf⟩ :=
    exists_isIdempotentElem_eq_of_ker_isNilpotent (f := f) hfker (f j)
      (Set.mem_range_self j) heid
  have hpP : p.IsPrime := Ideal.IsMinimalPrime.isPrime hp
  have hqP : q.IsPrime := Ideal.IsMinimalPrime.isPrime hq
  rcases hconn g hg with hg0 | hg1
  · have he0 : f j = 0 := by rw [← hgf, hg0]; exact map_zero f
    have hjnil : IsNilpotent j := by
      have h2 : Ideal.Quotient.mk (nilradical R) j = 0 := by
        simpa [hfdef] using he0
      rw [Ideal.Quotient.eq_zero_iff_mem] at h2
      exact mem_nilradical.mp h2
    have hunit : IsUnit (1 - j) := IsNilpotent.isUnit_one_sub hjnil
    have h2 : 1 - j = i := by
      calc 1 - j = (i + j) - j := by rw [← hij]
        _ = i := by ring
    have huniti : IsUnit i := by rw [← h2]; exact hunit
    have h1I : (1 : R) ∈ I := by
      obtain ⟨u, hu⟩ := huniti.exists_right_inv
      rw [← hu]
      exact I.mul_mem_right u hi
    have hItop : I = ⊤ := (Ideal.eq_top_iff_one (I := I)).mpr h1I
    have hle : I ≤ p := Finset.inf_le hpA
    rw [hItop] at hle
    exact hpP.ne_top (le_antisymm hle le_top).symm
  · have he1 : f j = 1 := by rw [← hgf, hg1]; exact map_one f
    have hnj1 : IsNilpotent (j - 1) := by
      have h0 : f (j - 1) = 0 := by rw [map_sub, he1, map_one]; simp
      have h2 : Ideal.Quotient.mk (nilradical R) (j - 1) = 0 := by
        simpa [hfdef] using h0
      rw [Ideal.Quotient.eq_zero_iff_mem] at h2
      exact mem_nilradical.mp h2
    have hunit : IsUnit j := by
      have h3 : IsNilpotent (1 - j) := by
        have h4 : 1 - j = -(j - 1) := by ring
        rw [h4]
        exact IsNilpotent.neg hnj1
      have h5 : IsUnit (1 - (1 - j)) := IsNilpotent.isUnit_one_sub h3
      have h6 : 1 - (1 - j) = j := by ring
      rwa [h6] at h5
    have h1J : (1 : R) ∈ J := by
      obtain ⟨u, hu⟩ := hunit.exists_right_inv
      rw [← hu]
      exact J.mul_mem_right u hj
    have hJtop : J = ⊤ := (Ideal.eq_top_iff_one (I := J)).mpr h1J
    have hle : J ≤ q := Finset.inf_le hqB
    rw [hJtop] at hle
    exact hqP.ne_top (le_antisymm hle le_top).symm

/-- Path bound: a t199_rel-path from a minimal prime p gives |k(q)| <= |k(p)|^aleph0
and q minimal (ReflTransGen induction: edge step + collapse). -/
lemma t199_bound_of_path (p q : Ideal R) [p.IsPrime]
    (hpath : Relation.ReflTransGen (t199_rel) p q)
    (hp : p ∈ minimalPrimes R) :
    q ∈ minimalPrimes R ∧
      ∀ [q.IsPrime], Cardinal.mk q.ResidueField ≤
        (Cardinal.mk p.ResidueField) ^ Cardinal.aleph0 := by
  induction hpath with
  | refl =>
      refine ⟨hp, ?_⟩
      intro hinst
      calc Cardinal.mk p.ResidueField
          = (Cardinal.mk p.ResidueField) ^ (1 : Cardinal) :=
            (Cardinal.power_one _).symm
        _ ≤ (Cardinal.mk p.ResidueField) ^ Cardinal.aleph0 :=
            Cardinal.power_le_power_left (Cardinal.mk_ne_zero _)
              Cardinal.one_le_aleph0
  | tail _ hedge ih =>
      refine ⟨hedge.2.1, ?_⟩
      intro hinst
      haveI := Ideal.IsMinimalPrime.isPrime hedge.1
      have h1 := t199_edge_bound' _ _ hedge.2.2
      exact h1.trans ((Cardinal.power_le_power_right (ih.2)).trans
        (le_of_eq (t199_collapse _)))

/-- MAIN chain bound: in a connected Noetherian ring (no nontrivial idempotents),
all residue fields are pairwise bounded: |k(Q)| <= |k(P)|^aleph0. -/
theorem t199_chain_bound (P Q : Ideal R) [P.IsPrime] [Q.IsPrime]
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Cardinal.mk Q.ResidueField ≤ (Cardinal.mk P.ResidueField) ^ Cardinal.aleph0 := by
  obtain ⟨p, hp, hpP⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := P) bot_le
  obtain ⟨q, hq, hqQ⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := Q) bot_le
  have hpR : p ∈ minimalPrimes R := hp
  have hqR : q ∈ minimalPrimes R := hq
  haveI : p.IsPrime := Ideal.IsMinimalPrime.isPrime hpR
  haveI : q.IsPrime := Ideal.IsMinimalPrime.isPrime hqR
  have hconnPath := t199_minimalPrimes_connected hconn p q hpR hqR
  obtain ⟨hq2, hbound1⟩ := t199_bound_of_path p q hconnPath hpR
  have hPne : P ≠ ⊤ := (inferInstance : P.IsPrime).ne_top
  have hQne : Q ≠ ⊤ := (inferInstance : Q.IsPrime).ne_top
  have hP : Cardinal.mk p.ResidueField
      ≤ (Cardinal.mk P.ResidueField) ^ Cardinal.aleph0 :=
    t199_edge_bound' P p (by rw [sup_comm, sup_eq_right.mpr hpP]; exact hPne)
  calc Cardinal.mk Q.ResidueField
      ≤ (Cardinal.mk q.ResidueField) ^ Cardinal.aleph0 :=
        t199_edge_bound' q Q (by rw [sup_eq_right.mpr hqQ]; exact hQne)
    _ ≤ ((Cardinal.mk p.ResidueField) ^ Cardinal.aleph0) ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_right hbound1
    _ = (Cardinal.mk p.ResidueField) ^ Cardinal.aleph0 := t199_collapse _
    _ ≤ ((Cardinal.mk P.ResidueField) ^ Cardinal.aleph0) ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_right hP
    _ = (Cardinal.mk P.ResidueField) ^ Cardinal.aleph0 := t199_collapse _

/-- Quotient-form corollary: |R/Q| <= |k(P)|^aleph0 for all primes Q. -/
theorem t199_quotient_le (P Q : Ideal R) [P.IsPrime] [Q.IsPrime]
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) :
    Cardinal.mk (R ⧸ Q) ≤ (Cardinal.mk P.ResidueField) ^ Cardinal.aleph0 :=
  le_trans
    (Cardinal.mk_le_of_injective
      (Ideal.injective_algebraMap_quotient_residueField (R := R) (I := Q)))
    (t199_chain_bound P Q hconn)

/-! ### Piece (3) - T-E assembly (t204), building block 1: the component map
-- R -> prod_{q minimal prime} R/q has kernel = nilradical R (= sInf minimalPrimes,
-- the intersection of the minimal primes). First step of the sliver-kill assembly:
-- connected Noetherian + finite residue fields => |R| <= c, via R_red = R/nil
-- injecting into the finite product of component domains R/q (each |R/q| <= c by
-- Kearnes + finite residue), the nil layer bounded separately (nilpotent +
-- f.g. layers over R_red). -/

theorem t204_sInf_minimalPrimes_eq_nilradical :
    sInf (minimalPrimes R) = nilradical R := by
  show sInf ((⊥ : Ideal R).minimalPrimes) = nilradical R
  rw [Ideal.sInf_minimalPrimes]
  rfl

theorem t204_ker_components_eq_nilradical :
    {r : R | ∀ q : ↥(minimalPrimes R), Ideal.Quotient.mk (q : Ideal R) r = 0}
      = nilradical R := by
  ext r
  simp only [Set.mem_setOf_eq, Ideal.Quotient.eq_zero_iff_mem]
  rw [← t204_sInf_minimalPrimes_eq_nilradical]
  constructor
  · intro h
    refine Ideal.mem_sInf.mpr ?_
    intro I hI
    exact h ⟨I, hI⟩
  · intro h q
    exact Ideal.mem_sInf.mp h q.2

/-! ### Building block 1 (t206): the induced injection |R/nil| <= |prod_{q minimal} R/q|.
Route (t205 de-risked, names probe-confirmed): F := RingHom.pi (quotient maps); the
blocker was that `RingHom.pi_apply` is POINTWISE - `(RingHom.pi g) x b = (g b) x`, not
a `= fun i => g i x` form - so the t205 simp search missed it; `Ideal.Quotient.mk (I :
Ideal R)` is already a RingHom `R ->+* R / I` (IsTwoSided automatic in CommRing); the
first isomorphism theorem `RingHom.quotientKerEquivRange F : R / ker F =+* F.range`
(needs Ring on the Pi codomain: pointwise instance `Pi.ring`, Algebra/Ring/Pi.lean);
then `Subtype.coe_injective`. -/

/-- The component map F : R ->+* prod_{q minimal prime} R/q, r |-> (r mod q)_q. -/
noncomputable def t206_F : R →+* (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) :=
  RingHom.pi fun q => Ideal.Quotient.mk (q : Ideal R)

/-- Pointwise bridge (the t204 kernel fact, restated): r reduces to 0 in every
minimal-prime component iff r lies in the nilradical. -/
theorem t206_ker_iff (r : R) :
    (∀ q : ↥(minimalPrimes R), Ideal.Quotient.mk (q : Ideal R) r = 0) ↔ r ∈ nilradical R := by
  simpa using Set.ext_iff.mp t204_ker_components_eq_nilradical r

theorem t206_ker_F : RingHom.ker t206_F = nilradical R := by
  ext r
  rw [RingHom.mem_ker]
  constructor
  · intro hF
    rw [← t206_ker_iff]
    intro q
    have hq := congrFun hF q
    rwa [show (t206_F r) q = Ideal.Quotient.mk (q : Ideal R) r from rfl,
      Pi.zero_apply] at hq
  · intro h
    rw [← t206_ker_iff] at h
    funext q
    rw [show (t206_F r) q = Ideal.Quotient.mk (q : Ideal R) r from rfl, Pi.zero_apply]
    exact h q

/-- BUILDING BLOCK 1 (sliver-kill assembly): the induced injection
|R / nilradical R| <= |prod_{q minimal prime} R/q|. -/
theorem t206_red_le_compPi :
    Cardinal.mk (R ⧸ nilradical R)
      ≤ Cardinal.mk (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) :=
  calc Cardinal.mk (R ⧸ nilradical R)
      = Cardinal.mk (R ⧸ RingHom.ker t206_F) := by rw [t206_ker_F]
    _ = Cardinal.mk ↥(t206_F.range) :=
        Cardinal.mk_congr (RingHom.quotientKerEquivRange t206_F).toEquiv
    _ ≤ Cardinal.mk (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) :=
        Cardinal.mk_le_of_injective Subtype.coe_injective

/-! ### Building block 2 (t207): per-component bound + finite-product bound.
Two hypothesis forms for "finite residue fields", both banked:

Form A (classical sliver-kill hypothesis, the Kearnes-Residue usage -
kearnes_residue.txt intro: "finite residue field" = D/M finite at MAXIMAL M,
e.g. their Z_p / ¬CH example): |R/q| <= |k(M)|^aleph0 = c via the t199 chain
bound (connectedness is ESSENTIAL here), and the product over the FINITE set
minimalPrimes R is <= c via mk_pi + prod_le_prod + prod_const' + c^n <= c^aleph0 = c.
Form B (strong hypothesis: finite residue field AT the minimal prime itself):
R/q is FINITE (injects into k(q) = Frac(R/q)) - seed of the stronger "R is
finite" assembly (components finite => R/nil finite => nil-layers f.g. over a
finite ring => nil finite => R finite; no connectedness needed).

Name map (source-verified against Mathlib @ /c/fc/formal-conjectures):
  t199_quotient_le / t199_card_residue_le_mul (bank, t199) - chain-bound route
  Cardinal.mk_le_aleph0 [Countable] (Basic.lean:446); Cardinal.aleph0_le_continuum
    (Continuum.lean:68); Cardinal.aleph0_power_aleph0 : aleph0^aleph0 = c
    (Continuum.lean:169); Cardinal.aleph0_mul_aleph0 (Basic.lean:570)
  Cardinal.mk_pi (Defs.lean:406) + Cardinal.prod_le_prod (Order.lean:603) +
    Cardinal.prod_const' : prod (fun _ => a) = a ^ #ι (Defs.lean:443, SAME
    universe - no lifts needed since iota = minimalPrimes R : Type u)
  Cardinal.power_le_power_left (a != 0) (b <= c) : a^b <= a^c (Order.lean:325);
    Cardinal.continuum_ne_zero (Continuum.lean:82); Cardinal.two_power_aleph0 :
    2^aleph0 = c (rfl, Continuum.lean) - c^aleph0 = c via power_mul +
    aleph0_mul_aleph0
  Ideal.IsMinimalPrime.isPrime (MinimalPrime/Basic.lean:43); Ideal.IsMaximal.isPrime;
    Ideal.exists_le_maximal (bank idiom); Ideal.finite_minimalPrimes_of_isNoetherianRing
    (bank idiom); Set.Finite.fintype (Set/Finite/Basic.lean:71, def - use haveI);
    Finite.of_fintype instance (priority 900, EquivFin.lean:169); Cardinal.mul_le_of_le
    (Arithmetic.lean:113: (aleph0 <= c) -> a <= c -> b <= c -> a*b <= c);
    Finite.of_injective (t189 idiom); Ideal.injective_algebraMap_quotient_residueField
    (ResidueField/Ideal.lean:101).
  NOTE (Form B strengthening): under the all-minimal-primes hypothesis the
  components are FINITE, so the final assembly can reach "R is finite" instead
  of just |R| <= c - the nil-layer step then needs no cardinal bounds at all. -/ 

/-- Form A component bound: connected Noetherian R, q a minimal prime, M a maximal
ideal with FINITE residue ring R/M => |R/q| <= c. Chain: |R/q| <= |k(M)|^aleph0
(t199_quotient_le; connectedness essential) and |k(M)| <= |R/M| * |R/M| <= aleph0
(t199 Lemma A + mul_le_of_le), so |k(M)|^aleph0 <= aleph0^aleph0 = c. -/
theorem t207_component_le (q : ↥(minimalPrimes R))
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (M : Ideal R) (hM : M.IsMaximal) (hMfin : Finite (R ⧸ M)) :
    Cardinal.mk (R ⧸ (q : Ideal R)) ≤ Cardinal.continuum := by
  haveI : (q : Ideal R).IsPrime := Ideal.IsMinimalPrime.isPrime q.2
  haveI : M.IsPrime := Ideal.IsMaximal.isPrime hM
  haveI : Finite (R ⧸ M) := hMfin
  have hfin : Cardinal.mk (R ⧸ M) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have h1 : Cardinal.mk (R ⧸ (q : Ideal R))
      ≤ (Cardinal.mk M.ResidueField) ^ Cardinal.aleph0 :=
    t199_quotient_le M (q : Ideal R) hconn
  have h2 : Cardinal.mk M.ResidueField ≤ Cardinal.aleph0 :=
    (t199_card_residue_le_mul M).trans
      (Cardinal.mul_le_of_le le_rfl hfin hfin)
  exact h1.trans ((Cardinal.power_le_power_right h2).trans
    (le_of_eq Cardinal.aleph0_power_aleph0))

/-- Form B (strong hypothesis) component FINITENESS: a finite residue field at a
minimal prime forces the component to be finite - R/q injects into
k(q) = Frac(R/q) via the canonical algebraMap. -/
theorem t207_component_finite (q : ↥(minimalPrimes R)) [hqI : (q : Ideal R).IsPrime]
    (hqf : Finite (q : Ideal R).ResidueField) :
    Finite (R ⧸ (q : Ideal R)) := by
  haveI := hqf
  exact Finite.of_injective
    (algebraMap (R ⧸ (q : Ideal R)) (q : Ideal R).ResidueField)
    (Ideal.injective_algebraMap_quotient_residueField (R := R) (I := (q : Ideal R)))

/-- Form B corollary: |R/q| <= aleph0 <= c for a minimal prime with finite
residue field (no connectedness needed). -/
theorem t207_component_le_allprimes (q : ↥(minimalPrimes R)) [hqI : (q : Ideal R).IsPrime]
    (hqf : Finite (q : Ideal R).ResidueField) :
    Cardinal.mk (R ⧸ (q : Ideal R)) ≤ Cardinal.continuum := by
  haveI : Finite (R ⧸ (q : Ideal R)) := t207_component_finite q hqf
  exact (Cardinal.mk_le_aleph0 (α := R ⧸ (q : Ideal R))).trans
    Cardinal.aleph0_le_continuum

/-- BUILDING BLOCK 2 (sliver-kill assembly): the component product over the
(finite!) minimal-prime set is bounded by the continuum. Connected Noetherian R
with finite residue rings at maximal ideals. -/
theorem t207_compPi_le
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hres : ∀ (M : Ideal R), M.IsMaximal → Finite (R ⧸ M)) :
    Cardinal.mk (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) ≤ Cardinal.continuum := by
  classical
  have hfinS : (minimalPrimes R).Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (I := (⊥ : Ideal R))
  have hmk : Cardinal.mk ↥(minimalPrimes R) ≤ Cardinal.aleph0 := by
    haveI : Fintype ↥(minimalPrimes R) := hfinS.fintype
    exact Cardinal.mk_le_aleph0
  calc Cardinal.mk (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R))
      = Cardinal.prod fun q : ↥(minimalPrimes R) => Cardinal.mk (R ⧸ (q : Ideal R)) := by
        rw [Cardinal.mk_pi]
    _ ≤ Cardinal.prod fun _ : ↥(minimalPrimes R) => Cardinal.continuum :=
        Cardinal.prod_le_prod _ _ (fun q => by
          obtain ⟨M, hM, _hle⟩ :=
            Ideal.exists_le_maximal (q : Ideal R)
              (Ideal.IsMinimalPrime.isPrime q.2).ne_top
          exact t207_component_le q hconn M hM (hres M hM))
    _ = Cardinal.continuum ^ Cardinal.mk ↥(minimalPrimes R) :=
        Cardinal.prod_const' _ _
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left Cardinal.continuum_ne_zero hmk
    _ = Cardinal.continuum := by
        rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

/-- Building blocks 1+2 combined (milestone): |R / nilradical R| <= c - only the
nil layer (nilpotent + f.g. filtration layers) remains for the full sliver-kill. -/
theorem t207_red_le_continuum
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hres : ∀ (M : Ideal R), M.IsMaximal → Finite (R ⧸ M)) :
    Cardinal.mk (R ⧸ nilradical R) ≤ Cardinal.continuum :=
  t206_red_le_compPi.trans (t207_compPi_le hconn hres)

/-! ### Building block 3 (t208): THE NIL LAYER - full sliver-kill assembly.
Seed (name confirmed Noetherian/Nilpotent.lean:23-25):
`IsNoetherianRing.isNilpotent_nilradical (R) [CommSemiring R] [IsNoetherianRing R]
: IsNilpotent (nilradical R)`, where `IsNilpotent x := ∃ n, x ^ n = 0`
(GroupWithZero/Basic.lean:153) under the `Zero (Submodule R M) := ⟨⊥⟩` instance
(Pointwise.lean:152); bridge `Ideal.zero_eq_bot : (0 : Ideal R) = ⊥`
(Operations.lean:255). `obtain ⟨n, hn⟩` unfolds IsNilpotent to `nil^n = 0`.

Route chosen (the NEXT-plan filtration nil^k/nil^{k+1} over R/nil turned out to
be UNNECESSARY for the <= c assembly - kept as the Form B plan below): nilpotency
+ Kearnes piece 2. Proper-nil branch: `nil^n = bot` makes the quotient map
`R -> R ⧸ nil^n` INJECTIVE (ker = nil^n; `Ideal.Quotient.eq` + `Ideal.mem_bot` +
`sub_eq_zero.mp`, the t196_kearnes_2_1 idiom) and `t196_mk_quotient_pow_le
(nilradical R) hnil n` gives |R/nil^n| <= |R/nil|^aleph0, so |R| <= |R/nil|^aleph0.
Nil = top branch: `top^n = top` (`Ideal.one_eq_top` Operations.lean:269 + `one_pow`)
and `top = nil^n = 0` give `top = 0`, hence `Subsingleton R` (`Submodule.mem_top`
Lattice.lean:143 + `Ideal.mem_bot`), so |R| = 1 (`Cardinal.mk_eq_one (α)
[Subsingleton] [Nonempty]`, Defs.lean:243) = 1^aleph0 (`Cardinal.one_power`,
Defs.lean:304) <= |R/nil|^aleph0 (base monotonicity `Cardinal.power_le_power_right`,
Order.lean:354, via `Cardinal.one_le_iff_ne_zero` + `Cardinal.mk_ne_zero`).

FULL FORM: |R| <= |R/nil|^aleph0 <= c^aleph0 = c, the last two steps being
block 2 (`t207_red_le_continuum`) + `power_le_power_right` + the t207 collapse
chain `rw [<- two_power_aleph0, <- power_mul, aleph0_mul_aleph0]`.

GAP A/B assembly analysis (skeleton mo285146_h2_skeleton_t195.lean `OMA.solution`,
target `OMA.R_mo_285146_R1.H2` = "connected Noetherian R => exists Noetherian
domain D + surjection D -> R"; the skeleton splits on `c < |R|`):
- GAP A (huge) sub-case "ALL maximal residues finite" is KILLED by this block:
  `hH : c < |R|` + `hres` => `t208_sliver_kill_full hconn hres : |R| <= c`
  contradicts hH (`absurd ... (not_le.mpr hH)`). The hconn bridge from the
  skeleton's `∀ e, e * e = e -> ...` form is DEFINITIONAL (`IsIdempotentElem e`
  unfolds to `e * e = e`): `fun e he => hconn e he`.
- GAP A residual (STILL OPEN): some maximal M with `¬ Finite (R ⧸ M)` - the
  "non-separated-sliver existence / new route" question of the t188 verdict.
- GAP B (`|R| <= c` => domain cover) unchanged: literature-open (Q x Qbar-
  flavored; MO-162030 F x G counterexample is disconnected).

Form B strengthening plan (turn 209; NO connectedness needed): hypothesis
`∀ q : minimalPrimes R, Finite (q : Ideal R).ResidueField`. Step 1: each R/q is
finite (`t207_component_finite`), the index is finite (t207_compPi_le idiom:
`Ideal.finite_minimalPrimes_of_isNoetherianRing` + `Set.Finite.fintype` +
`Finite.of_fintype`), so `Finite (∀ q, R ⧸ q)` by `Pi.finite` (Data/Finite/Prod.
lean:47: `[Finite α] [∀ a, Finite (β a)]`), and `Finite (R ⧸ nil)` by
`Finite.of_injective` along t206_F's kernel injection. Step 2 (nil layer,
FINITENESS): re-derive the t196_ker_le surjection `(Fin n → R ⧸ I) → ker(factor)`
and the t196_mk_quotient_pow_le extension surjection `ker × (R ⧸ I^k) →
R ⧸ I^(k+1)` as standalone Finite-direction lemmas via `Finite.of_surjective`
(Data/Fintype/EquivFin.lean:198; domains finite by `Pi.finite`), induct
`Finite (R ⧸ I^(k+1))` from `Finite (R ⧸ I)`, rewrite along `nil^n = bot` to get
`Finite R`. Step 3 (payoff): Finite R => GAP B conclusion by Hilbert basis -
R finite => f.g. Z-algebra => surjection `MvPolynomial (Fin k) ℤ ->+* R` with the
source a Noetherian DOMAIN. (Alternative layer route, untested:
`IsTorsionBySet.module` Torsion/Basic.lean:577 gives the (R ⧸ nil)-module
structure on nil-annihilated quotients; `Module.Finite.finite` does NOT exist in
this Mathlib - checked.) -/

/-- NIL LAYER (building block 3): |R| <= |R/nilradical R|^aleph0. The nilpotent
nilradical (Noetherian!) makes R itself the n-th Kearnes factor R/nil^n at the
proper ideal nil, so piece 2's bound applies AT n; the nil = top case collapses R
to the one-point ring. No residue/connectedness hypotheses needed. -/
theorem t208_mk_le_red_opow :
    Cardinal.mk R ≤ (Cardinal.mk (R ⧸ nilradical R)) ^ Cardinal.aleph0 := by
  obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical R
  have hn' : (nilradical R) ^ n = (⊥ : Ideal R) := hn.trans Ideal.zero_eq_bot
  by_cases hnil : (nilradical R : Ideal R) = ⊤
  · -- nil = top forces top = top^n = 0, so R is subsingleton and |R| = 1 = 1^aleph0
    have htop0 : (⊤ : Ideal R) = 0 := by
      have h1 : (⊤ : Ideal R) ^ n = (⊤ : Ideal R) := by
        rw [← Ideal.one_eq_top]
        exact one_pow n
      rw [← h1, ← hnil]
      exact hn
    have hsub : Subsingleton R := by
      refine ⟨fun x y => ?_⟩
      have h1 : x - y ∈ (⊥ : Ideal R) := by
        have h2 : x - y ∈ (⊤ : Ideal R) := Submodule.mem_top
        rw [htop0, Ideal.zero_eq_bot] at h2
        exact h2
      exact sub_eq_zero.mp (Ideal.mem_bot.mp h1)
    have hne : Nonempty R := ⟨0⟩
    have hmk : Cardinal.mk R = 1 := Cardinal.mk_eq_one R
    calc Cardinal.mk R = 1 := hmk
      _ = (1 : Cardinal) ^ Cardinal.aleph0 := Cardinal.one_power.symm
      _ ≤ (Cardinal.mk (R ⧸ nilradical R)) ^ Cardinal.aleph0 :=
          Cardinal.power_le_power_right
            (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero _))
  · -- nil proper: R injects into R/nil^n (ker = nil^n = bot); Kearnes piece 2
    have h1 : Cardinal.mk R ≤ Cardinal.mk (R ⧸ (nilradical R) ^ n) := by
      refine Cardinal.mk_le_of_injective
        (f := fun x : R => Ideal.Quotient.mk ((nilradical R) ^ n) x) ?_
      intro x y hxy
      have h : x - y ∈ (nilradical R) ^ n := Ideal.Quotient.eq.mp hxy
      rw [hn'] at h
      exact sub_eq_zero.mp (Ideal.mem_bot.mp h)
    have h2 : Cardinal.mk (R ⧸ (nilradical R) ^ n)
        ≤ (Cardinal.mk (R ⧸ nilradical R)) ^ Cardinal.aleph0 :=
      t196_mk_quotient_pow_le (nilradical R) hnil n
    calc Cardinal.mk R ≤ Cardinal.mk (R ⧸ (nilradical R) ^ n) := h1
      _ ≤ (Cardinal.mk (R ⧸ nilradical R)) ^ Cardinal.aleph0 := h2

/-- **SLIVER-KILL, FULL FORM (Form A)**: a connected Noetherian commutative ring
with finite residue rings at ALL maximal ideals has cardinality at most the
continuum. Assembly: block 3 (|R| <= |R/nil|^aleph0) + block 2 (|R/nil| <= c) +
the collapse c^aleph0 = c. GAP A assembly: this contradicts `c < |R|` outright
in the skeleton's huge branch whenever all maximal residues are finite. -/
theorem t208_sliver_kill_full
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hres : ∀ (M : Ideal R), M.IsMaximal → Finite (R ⧸ M)) :
    Cardinal.mk R ≤ Cardinal.continuum :=
  calc Cardinal.mk R
      ≤ (Cardinal.mk (R ⧸ nilradical R)) ^ Cardinal.aleph0 := t208_mk_le_red_opow
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_right (t207_red_le_continuum hconn hres)
    _ = Cardinal.continuum := by
        rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

/-! ### Form B strengthening (t209): FINITENESS at the minimal primes + the GAP B
payoff for the finite case. Route (banked in the t208 docstring):
  Step 1  t209_red_finite - Finite (R ⧸ q) at every minimal prime q =>
          Finite (R ⧸ nilradical R): the t206 component map has kernel nilradical
          (t206_ker_F); minimalPrimes R is FINITE (Noetherian:
          Ideal.finite_minimalPrimes_of_isNoetherianRing) so the product is finite
          (Pi.finite, Data/Finite/Prod.lean); R ⧸ nil = R ⧸ ker t206_F lands in
          the finite product via the first iso (RingHom.quotientKerEquivRange)
          + Subtype.finite + Finite.of_injective.
  Step 2  t209_ker_finite / t209_quotient_pow_finite - the FINITENESS direction of
          the t196 Kearnes machinery: ker(R/I^{k+1} -> R/I^k) is a quotient of the
          finite (R ⧸ I)^n (the t196_ker_le surjection VERBATIM +
          Finite.of_surjective), and R/I^{k+1} is a quotient of
          ker x (R/I^k) (the t196_mk_quotient_pow_le surjection VERBATIM);
          induction on n + the [Finite α] [Finite β] -> Finite (α × β) instance
          (Data/Finite/Prod.lean:27). NO I != top hypothesis needed (hI served
          only the aleph0 side-condition of the CARDINAL bounds).
  Step 3  t209_nil_finite - nilpotency of the nilradical (Noetherian) + nil^n =
          bot + the quotient-by-bot injection (Ideal.Quotient.eq / mem_bot /
          sub_eq_zero.mp) => Finite R.
  Form B  t209_formB - Step 1 + Step 3. Residue-field phrasing: pointwise
          t207_component_finite converts Finite q.ResidueField => Finite (R ⧸ q)
          (with haveI : (q : Ideal R).IsPrime := Ideal.IsMinimalPrime.isPrime q.2);
          a signature-level ResidueField hypothesis needs that instance binder
          because Ideal.ResidueField elaboration requires [I.IsPrime] and
          IsMinimalPrime.isPrime is a lemma, not an instance.
  GAP B payoff  t209_gapB_finite - Finite R => R is a surjective image of the
          Noetherian DOMAIN MvPolynomial (Fin (Fintype.card R)) Int: the
          [Finite σ] [IsNoetherianRing R] -> IsNoetherianRing (MvPolynomial σ R)
          instance (Hilbert basis, RingTheory/Polynomial/Basic.lean:935) and
          [IsCancelAdd R] [IsDomain R] -> IsDomain (MvPolynomial σ R)
          (Algebra/MvPolynomial/Basic.lean:204). Surjection: eval₂Hom
          (Int.castRingHom R) e.symm along e := Fintype.equivFin R, surjective
          because eval₂Hom _ _ (X (e x)) = e.symm (e x) = x (eval₂Hom_X').
          This is EXACTLY the H2 conclusion shape - the Form B => GAP B bridge
          of t208, now a theorem.

t209_int_isCancelAdd: this Mathlib has NO global AddGroup -> IsCancelAdd instance
(all 22 IsCancelAdd instances are Fin/Finsupp/TypeTags/MonoidAlgebra/MvPolynomial/
Polynomial/Matrix/HahnSeries/DFinsupp/Opposites; verified by grep), so the
MvPolynomial IsDomain instance at Int needs it by hand (IsAddLeftRegular a =
(a + ·).Injective, Algebra/Regular/Defs.lean:28; proved by omega).
IsNoetherianRing Int resolves automatically: Int.euclideanDomain ->
EuclideanDomain.to_principal_ideal_domain (PrincipalIdealDomain.lean:287) ->
PrincipalIdealRing.isNoetherianRing (:116). It is declared a global INSTANCE (no
competing Mathlib instance exists) so t209_gapB_finite's inferInstance slots
resolve with no local haveI; gapB itself uses Finite.exists_equiv_fin
(Data/Finite/Defs.lean:107) rather than Fintype.ofFinite (not an instance by
design - "Fintype instances useful for computations"), and every Finite
registration below is @-explicit: t209 adds ZERO new linter warnings except the
unavoidable unused-section-var on gapB. -/

instance t209_int_isCancelAdd : IsCancelAdd ℤ where
  add_left_cancel a := by
    intro b c h
    have h' : a + b = a + c := h
    omega
  add_right_cancel a := by
    intro b c h
    have h' : b + a = c + a := h
    omega

/-- Form B, Step 1: finite components at ALL minimal primes => R/nilradical R is
finite. -/ theorem t209_red_finite
    (hres : ∀ q : ↥(minimalPrimes R), Finite (R ⧸ (q : Ideal R))) :
    Finite (R ⧸ nilradical R) := by
  classical
  have hfinS : (minimalPrimes R).Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (I := (⊥ : Ideal R))
  have hfinIdx : Finite ↥(minimalPrimes R) := Fintype.finite hfinS.fintype
  have hfinQ : Finite (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) :=
    @Pi.finite ↥(minimalPrimes R) (fun q => R ⧸ (q : Ideal R)) hfinIdx hres
  -- FIX (a)+(b), turn 210 (probe_t209red3.lean verified: 13.5 s clean): pin
  -- t206_F's implicit ring argument at EVERY occurrence via ONE ascribed local.
  -- Bare `t206_F` (a section def) elaborates with a FRESH unconstrained
  -- implicit-ring metavariable per occurrence; the elaborator then burns
  -- heartbeats delta-unfolding t206_F = RingHom.pi ... to solve it => the
  -- deterministic whnf timeout of r11 (and the `RingHom.range ?m` mismatch of
  -- the ascription-only variant of r12). The `R ⧸` ideal constraint pins the
  -- DOMAIN occurrences, but nothing pins the CODOMAIN's `t206_F.range`.
  set Fp := (t206_F : R →+* (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)))
  have hkerFp : RingHom.ker Fp = nilradical R := t206_ker_F
  have heq : (R ⧸ RingHom.ker Fp) ≃ ↥(Fp.range) :=
    (RingHom.quotientKerEquivRange Fp).toEquiv
  rw [← hkerFp]
  exact @Finite.of_injective (R ⧸ RingHom.ker Fp) ↥(Fp.range)
    (@Subtype.finite (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) hfinQ
      (fun x => x ∈ Fp.range))
    heq heq.injective

/-- Form B, Step 2a (finiteness direction of t196_ker_le): ker(R/I^{k+1} -> R/I^k)
is finite when R/I is. The t196 surjection construction verbatim, rewrapped with
Finite.of_surjective + Pi.finite. -/
theorem t209_ker_finite (I : Ideal R) (k : ℕ) (H : I ^ (k + 1) ≤ I ^ k)
    [Finite (R ⧸ I)] :
    Finite ↥(RingHom.ker (Ideal.Quotient.factor H)) := by
  classical
  have hfg : (I ^ k).FG := Ideal.fg_of_isNoetherianRing (I ^ k)
  obtain ⟨n, f, hf⟩ := (Submodule.fg_iff_exists_fin_linearMap R R).mp hfg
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
  have hsurj : Function.Surjective
      (fun p : Fin n → (R ⧸ I) =>
        (⟨Ideal.Quotient.mk (I ^ (k + 1))
          (∑ i : Fin n, (Quotient.out (p i)) • b i),
          by rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
             exact Submodule.sum_mem (I ^ k) fun i _ => Submodule.smul_mem _ _ (hbr i)⟩
          : ↥(RingHom.ker (Ideal.Quotient.factor H)))) := by
    intro z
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
  exact Finite.of_surjective _ hsurj

/-- Form B, Step 2b (finiteness direction of t196_mk_quotient_pow_le): all
quotients R/I^n are finite when R/I is. Induction + the two Finite.of_surjective
wrappers; NO properness hypothesis (hI served only the cardinal side-conditions). -/
theorem t209_quotient_pow_finite (I : Ideal R) (n : ℕ) [Finite (R ⧸ I)] :
    Finite (R ⧸ I ^ n) := by
  classical
  induction n with
  | zero =>
    have htop : I ^ 0 = (⊤ : Ideal R) := by
      rw [Submodule.pow_zero, Ideal.one_eq_top]
    rw [htop]
    exact @Finite.of_subsingleton (R ⧸ (⊤ : Ideal R))
      (Ideal.Quotient.subsingleton_iff.mpr rfl)
  | succ k ih =>
    have H : I ^ (k + 1) ≤ I ^ k := Ideal.pow_le_pow_right (Nat.le_succ k)
    haveI : Finite ↥(RingHom.ker (Ideal.Quotient.factor H)) := t209_ker_finite I k H
    haveI : Finite (R ⧸ I ^ k) := ih
    exact Finite.of_surjective
      (fun p : ↥(RingHom.ker (Ideal.Quotient.factor H)) × (R ⧸ I ^ k) =>
        (p.1 : R ⧸ I ^ (k + 1))
          + Function.surjInv (Ideal.Quotient.factor_surjective H) p.2)
      (by
        intro x
        refine ⟨⟨⟨x - Function.surjInv (Ideal.Quotient.factor_surjective H)
            ((Ideal.Quotient.factor H) x), ?_⟩,
          (Ideal.Quotient.factor H) x⟩, ?_⟩
        · rw [RingHom.mem_ker, map_sub,
            Function.surjInv_eq (Ideal.Quotient.factor_surjective H), sub_self]
        · simp)

/-- Form B, Step 3: the nilradical layer is finite (nilpotency + Step 2b + the
quotient-by-bot injection). -/
theorem t209_nil_finite [Finite (R ⧸ nilradical R)] : Finite R := by
  classical
  obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical R
  rw [Ideal.zero_eq_bot] at hn
  have h1 : Finite (R ⧸ (⊥ : Ideal R)) := by
    rw [← hn]
    exact t209_quotient_pow_finite (nilradical R) n
  exact @Finite.of_injective R (R ⧸ (⊥ : Ideal R)) h1
    (Ideal.Quotient.mk (⊥ : Ideal R))
    (fun x y hxy => sub_eq_zero.mp (Ideal.mem_bot.mp (Ideal.Quotient.eq.mp hxy)))

/-- **FORM B (the strengthening)**: a Noetherian ring with FINITE components at
ALL minimal primes is FINITE. No connectedness, no residue-field hypothesis at
the maximal ideals - strictly stronger hypothesis than Form A, dramatically
stronger conclusion. -/
theorem t209_formB
    (hres : ∀ q : ↥(minimalPrimes R), Finite (R ⧸ (q : Ideal R))) : Finite R :=
  @t209_nil_finite R _ _ (t209_red_finite hres)

/-- **GAP B payoff (finite case)**: a finite commutative ring is a surjective
image of a Noetherian domain - explicitly of a multivariate polynomial ring over
Int (Hilbert basis). This is the H2 conclusion shape with D := MvPolynomial
(Fin (Fintype.card R)) Int, i.e. the Form B => GAP B bridge of t208 as a theorem. -/
theorem t209_gapB_finite [Finite R] :
    ∃ (D : Type) (_instC : CommRing D) (_instD : IsDomain D) (_instN : IsNoetherianRing D)
      (f : D →+* R), Function.Surjective f := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin R
  refine ⟨MvPolynomial (Fin n) Int, inferInstance, inferInstance, inferInstance,
    MvPolynomial.eval₂Hom (Int.castRingHom R) e.symm, fun x => ?_⟩
  refine ⟨MvPolynomial.X (e x), ?_⟩
  rw [MvPolynomial.eval₂Hom_X']
  exact e.symm_apply_apply x

/-! ### t212: the ONE-finite-residue strengthening + the huge-connected rigidity
pair (research turns t212/t213; probe-first: probe_t212.lean, log
compile_probe_t212_r2.log RC=0 / 0 errors).

Motivation: the naive "(∗)" - ANY Noetherian ring with ONE finite maximal
residue has |R| <= c - is FALSE: F x G with M1 = 0 x G maximal but M1 not
<= jacobson, cap M1^n = M1 != 0 (both known counterexample mechanisms are
disconnected; Krull/IsHausdorff.of_le_jacobson need I <= jacobson). The
CONNECTED version is TRUE and is a strict strengthening of
t208_sliver_kill_full, because t207_component_le only ever consumed ONE
finite residue (its chain t199_quotient_le M q hconn never needs M above q).
-/ 

/-- BLOCK 2, WEAKENED: one finite maximal residue suffices (t207_compPi_le copy
with the per-factor line using the single witness M instead of hres). -/
theorem t212_compPi_le_one
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (M : Ideal R) (hM : M.IsMaximal) (hMfin : Finite (R ⧸ M)) :
    Cardinal.mk (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R)) ≤ Cardinal.continuum := by
  classical
  have hfinS : (minimalPrimes R).Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (I := (⊥ : Ideal R))
  have hmk : Cardinal.mk ↥(minimalPrimes R) ≤ Cardinal.aleph0 := by
    haveI : Fintype ↥(minimalPrimes R) := hfinS.fintype
    exact Cardinal.mk_le_aleph0
  calc Cardinal.mk (∀ q : ↥(minimalPrimes R), R ⧸ (q : Ideal R))
      = Cardinal.prod fun q : ↥(minimalPrimes R) => Cardinal.mk (R ⧸ (q : Ideal R)) := by
        rw [Cardinal.mk_pi]
    _ ≤ Cardinal.prod fun _ : ↥(minimalPrimes R) => Cardinal.continuum :=
        Cardinal.prod_le_prod _ _ (fun q => t207_component_le q hconn M hM hMfin)
    _ = Cardinal.continuum ^ Cardinal.mk ↥(minimalPrimes R) := Cardinal.prod_const' _ _
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_left Cardinal.continuum_ne_zero hmk
    _ = Cardinal.continuum := by
        rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

theorem t212_red_le_continuum_one
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (M : Ideal R) (hM : M.IsMaximal) (hMfin : Finite (R ⧸ M)) :
    Cardinal.mk (R ⧸ nilradical R) ≤ Cardinal.continuum :=
  t206_red_le_compPi.trans (t212_compPi_le_one hconn M hM hMfin)

/-- FORM A, STRENGTHENED: connected Noetherian + SOME finite maximal residue
=> |R| <= c. Strictly stronger hypothesis than t208_sliver_kill_full (all).
Assembly identical: nil layer + block 2 + c^aleph0 = c. -/
theorem t212_formA_one
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (M : Ideal R) (hM : M.IsMaximal) (hMfin : Finite (R ⧸ M)) :
    Cardinal.mk R ≤ Cardinal.continuum :=
  calc Cardinal.mk R
      ≤ (Cardinal.mk (R ⧸ nilradical R)) ^ Cardinal.aleph0 := t208_mk_le_red_opow
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 :=
        Cardinal.power_le_power_right (t212_red_le_continuum_one hconn M hM hMfin)
    _ = Cardinal.continuum := by
        rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]

/-- CONTRAPOSITIVE: a huge connected Noetherian ring has NO finite maximal
residue - every residue ring R ⧸ M is infinite. -/
theorem t212_huge_no_finite_residue
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hH : Cardinal.continuum < Cardinal.mk R) :
    ∀ (M : Ideal R), M.IsMaximal → ¬ Finite (R ⧸ M) :=
  fun M hM hfin => absurd (t212_formA_one hconn M hM hfin) (not_le.mpr hH)

/-- PURE RING THEORY: a finite proper quotient S = R ⧸ I (I != top, so S is
finite and nontrivial) carries a maximal ideal M' of S; its pullback M to R is
maximal (comap_isMaximal_of_surjective, f passed explicitly) and R ⧸ M =+*
S ⧸ M' is finite (quotientKerEquivOfSurjective on the composite surjection;
finiteness of S ⧸ M' via Finite.of_surjective on mk M'; transfer via
Finite.of_injective along the ring equiv). -/
theorem t212_finite_proper_quotient_has_finite_max_residue
    (I : Ideal R) (hI : I ≠ ⊤) (hfin : Finite (R ⧸ I)) :
    ∃ (M : Ideal R), M.IsMaximal ∧ Finite (R ⧸ M) := by
  have hnt : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  haveI := hnt
  haveI := hfin
  obtain ⟨M', hM', _hle⟩ := Ideal.exists_le_maximal (⊥ : Ideal (R ⧸ I)) bot_ne_top
  refine ⟨M'.comap (Ideal.Quotient.mk I), ?_, ?_⟩
  · haveI := hM'
    exact Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  · have hsurj :
        Function.Surjective ((Ideal.Quotient.mk M').comp (Ideal.Quotient.mk I)) :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hker :
        RingHom.ker ((Ideal.Quotient.mk M').comp (Ideal.Quotient.mk I))
          = M'.comap (Ideal.Quotient.mk I) := by
      ext x
      simp only [RingHom.mem_ker, RingHom.comp_apply, Ideal.mem_comap,
        Ideal.Quotient.eq_zero_iff_mem]
    have e : (R ⧸ M'.comap (Ideal.Quotient.mk I)) ≃+* (R ⧸ I) ⧸ M' := by
      rw [← hker]
      exact RingHom.quotientKerEquivOfSurjective hsurj
    haveI : Finite ((R ⧸ I) ⧸ M') :=
      Finite.of_surjective (Ideal.Quotient.mk M') Ideal.Quotient.mk_surjective
    exact Finite.of_injective e e.injective

/-- A huge connected Noetherian ring has NO finite proper quotient at all:
any finite quotient would carry a finite-residue maximal ideal, forcing
|R| <= c (t212_formA_one), contradicting hH. The T-A kill mechanism
(huge + finite quotient => not a domain-image) is provably unavailable here. -/
theorem t212_huge_no_finite_quotient
    (hconn : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1)
    (hH : Cardinal.continuum < Cardinal.mk R) :
    ∀ (I : Ideal R), I ≠ ⊤ → ¬ Finite (R ⧸ I) := by
  intro I hI hfin
  obtain ⟨M, hM, hMfin⟩ :=
    t212_finite_proper_quotient_has_finite_max_residue I hI hfin
  exact absurd (t212_formA_one hconn M hM hMfin) (not_le.mpr hH)

-- =====================================================================
-- t214/t215: DIAGONAL-PULLBACK QUOTIENT section (GAP A research; landscape
-- t214 section 3; probe_t214.lean r5: RC=0, 0 errors, 21 warnings - all
-- pre-existing classes). For A a Noetherian domain, a : Fin n -> A,
-- I = Ideal.span (Set.range a): the diagonal pullback subring
-- R_I = {p in A x A : p.1 - p.2 in I} (t213_diagPullback) is a SURJECTIVE
-- IMAGE of the Noetherian DOMAIN MvPolynomial (Fin n) A via
-- P |-> (P(0), P(a)) (t213_phi; image-in-pullback t213_phi_mem by
-- MvPolynomial.induction_on; explicit combination t213_range_combo via
-- Submodule.span_induction; explicit preimage t213_preimage +
-- t213_phi_preimage; bundled t213_pullback_diag_quotient in the H2
-- conclusion shape). FIRST GAP A RESIDUAL INSTANCE RESOLVED:
-- R = C[[t]] x_C C[[t]] = {(f,g) : f(0) = g(0)} (|C| > c) is huge,
-- connected, Noetherian, non-domain, single maximal ideal with infinite
-- residue, no finite proper quotient - and IS a quotient of the
-- Noetherian domain C[[t]][X] (a = ![t], I = tA). BUILDING BLOCK /
-- instance-resolver for the GAP A residual; the skeleton stays at
-- EXACTLY 2 sorries.
-- =====================================================================

section T214DiagPullback

variable {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]

-- (8) algebraMap A A normalization (Algebra.id field is RingHom.id).
lemma t214_algMap_id (b : A) : algebraMap A A b = b := rfl

-- (4) IsCancelAdd for an additive commutative group (manual).
instance (priority := 100) t214_isCancelAdd_of_addCommGroup [AddCommGroup A] :
    IsCancelAdd A where
  add_left_cancel := fun _ b c h => add_left_cancel h
  add_right_cancel := fun a b c h =>
    add_left_cancel ((add_comm b a).symm.trans (h.trans (add_comm c a)))

-- (1)(2) the diagonal pullback subring: pairs congruent mod I.
def t213_diagPullback (I : Ideal A) : Subring (A × A) where
  carrier := { p | p.1 - p.2 ∈ I }
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_mul, Prod.snd_mul]
    have h : a.1 * b.1 - a.2 * b.2 = a.1 * (b.1 - b.2) + (a.1 - a.2) * b.2 := by
      ring
    rw [h]
    apply Ideal.add_mem
    · have hsm := Submodule.smul_mem I a.1 hb
      rwa [Algebra.smul_def, t214_algMap_id] at hsm
    · have hsm := Submodule.smul_mem I b.2 ha
      rw [Algebra.smul_def, t214_algMap_id] at hsm
      rw [mul_comm]
      exact hsm
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at ha hb
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add]
    have hre : a.1 + b.1 - (a.2 + b.2) = (a.1 - a.2) + (b.1 - b.2) := by ring
    rw [hre]
    exact Ideal.add_mem I ha hb
  neg_mem' {a} ha := by
    simp only [Set.mem_setOf_eq] at ha
    show -(a.1) - -(a.2) ∈ I
    have h : -(a.1) - -(a.2) = -(a.1 - a.2) := by ring
    rw [h]
    exact Submodule.neg_mem I ha
  one_mem' := by
    show (1 : A) - (1 : A) ∈ I
    rw [sub_self]
    exact Ideal.zero_mem I
  zero_mem' := by
    show (0 : A) - (0 : A) ∈ I
    rw [sub_zero]
    exact Ideal.zero_mem I

-- (5)(12) phi : P |-> (P(0...0), P(a)).
noncomputable def t213_phi (n : ℕ) (a : Fin n → A) : MvPolynomial (Fin n) A →+* A × A :=
  RingHom.prod
    ((MvPolynomial.aeval (R := A) (0 : Fin n → A)).toRingHom)
    ((MvPolynomial.aeval (R := A) a).toRingHom)

-- (3)(6) the image of phi lands in the diagonal pullback of span (range a).
theorem t213_phi_mem (n : ℕ) (a : Fin n → A) (P : MvPolynomial (Fin n) A) :
    (t213_phi n a P).1 - (t213_phi n a P).2 ∈ Ideal.span (Set.range a) := by
  induction P using MvPolynomial.induction_on with
  | C b =>
      have h1 : (t213_phi n a (MvPolynomial.C b)).1 = b := by
        show MvPolynomial.aeval (R := A) (0 : Fin n → A) (MvPolynomial.C b) = b
        simp [MvPolynomial.aeval_C, t214_algMap_id]
      have h2 : (t213_phi n a (MvPolynomial.C b)).2 = b := by
        show MvPolynomial.aeval (R := A) a (MvPolynomial.C b) = b
        simp [MvPolynomial.aeval_C, t214_algMap_id]
      rw [h1, h2, sub_self]
      exact Ideal.zero_mem _
  | add p q hp hq =>
      have hphi : t213_phi n a (p + q) = t213_phi n a p + t213_phi n a q :=
        map_add _ _ _
      rw [hphi]
      simp only [Prod.fst_add, Prod.snd_add]
      have hre :
          (t213_phi n a p).1 + (t213_phi n a q).1
              - ((t213_phi n a p).2 + (t213_phi n a q).2)
            = ((t213_phi n a p).1 - (t213_phi n a p).2)
              + ((t213_phi n a q).1 - (t213_phi n a q).2) := by ring
      rw [hre]
      exact Ideal.add_mem (Ideal.span (Set.range a)) hp hq
  | mul_X p m hp =>
      have hphi : t213_phi n a (p * MvPolynomial.X m)
          = t213_phi n a p * t213_phi n a (MvPolynomial.X m) :=
        map_mul _ _ _
      rw [hphi]
      have hphiX : t213_phi n a (MvPolynomial.X m) = (0, a m) := by
        show (MvPolynomial.aeval (R := A) (0 : Fin n → A)
              (MvPolynomial.X m),
            MvPolynomial.aeval (R := A) a (MvPolynomial.X m)) = (0, a m)
        simp [MvPolynomial.aeval_X]
      rw [hphiX]
      simp only [Prod.fst_mul, Prod.snd_mul]
      have hz : (t213_phi n a p).1 * 0 - (t213_phi n a p).2 * a m
          = -((t213_phi n a p).2 * a m) := by ring
      rw [hz]
      refine Submodule.neg_mem (Ideal.span (Set.range a)) ?_
      have han : a m ∈ Ideal.span (Set.range a) := by
        apply Submodule.subset_span
        exact Set.mem_range.mpr ⟨m, rfl⟩
      have hsm : (t213_phi n a p).2 * a m ∈ Ideal.span (Set.range a) := by
        have h := Submodule.smul_mem (Ideal.span (Set.range a))
          ((t213_phi n a p).2) han
        rwa [Algebra.smul_def, t214_algMap_id] at h
      exact hsm

-- (7)(11) span-membership => explicit combination.
theorem t213_range_combo (n : ℕ) (a : Fin n → A) {x : A}
    (hx : x ∈ Ideal.span (Set.range a)) :
    ∃ c : Fin n → A, x = ∑ i : Fin n, c i * a i := by
  refine Submodule.span_induction (s := Set.range a)
    (p := fun y _ => ∃ c : Fin n → A, y = ∑ i : Fin n, c i * a i)
    ?mem ?zero ?add ?smul hx
  · intro y hy
    obtain ⟨i, rfl⟩ := hy
    refine ⟨Pi.single i 1, ?_⟩
    rw [Fintype.sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul]
    · intro b hb
      simp [Pi.single_eq_of_ne hb]
  · refine ⟨0, ?_⟩
    simp
  · intro x y _ _ hpx hpy
    obtain ⟨cx, hcx⟩ := hpx
    obtain ⟨cy, hcy⟩ := hpy
    refine ⟨cx + cy, ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    rw [← hcx, ← hcy]
  · intro r x _ hpx
    obtain ⟨cy, hcy⟩ := hpx
    refine ⟨fun i => r * cy i, ?_⟩
    have hsm : r • x = r * x := by rw [Algebra.smul_def, t214_algMap_id]
    rw [hsm, hcy, Finset.mul_sum]
    simp only [mul_assoc]

-- (12) the explicit preimage and its phi-image.
noncomputable def t213_preimage (n : ℕ) (a : Fin n → A) (p : A × A) (c : Fin n → A) :
    MvPolynomial (Fin n) A :=
  MvPolynomial.C p.1 - ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i

theorem t213_phi_preimage (n : ℕ) (a : Fin n → A) (p : A × A) (c : Fin n → A)
    (hp : p.1 - p.2 = ∑ i : Fin n, c i * a i) :
    t213_phi n a (t213_preimage n a p c) = p := by
  have h1 : (t213_phi n a (t213_preimage n a p c)).1 = p.1 := by
    show MvPolynomial.aeval (R := A) (0 : Fin n → A)
        (MvPolynomial.C p.1 - ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i)
        = p.1
    simp [map_sub, map_sum, MvPolynomial.aeval_C, t214_algMap_id,
      MvPolynomial.aeval_X, mul_zero, Finset.sum_const_zero, sub_zero]
  have h2 : (t213_phi n a (t213_preimage n a p c)).2 = p.2 := by
    show MvPolynomial.aeval (R := A) a
        (MvPolynomial.C p.1 - ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i)
        = p.2
    simp only [map_sub, map_sum, MvPolynomial.aeval_C, t214_algMap_id,
      MvPolynomial.aeval_X, map_mul]
    rw [← hp, sub_sub_cancel]
  exact Prod.ext h1 h2

-- (10) the bundled theorem, in the H2 conclusion shape.
theorem t213_pullback_diag_quotient (n : ℕ) (a : Fin n → A) :
    ∃ (D : Type u) (instC : CommRing D) (instD : IsDomain D)
      (instN : IsNoetherianRing D)
      (f : D →+* ↥(t213_diagPullback (Ideal.span (Set.range a)))),
      Function.Surjective f := by
  refine ⟨MvPolynomial (Fin n) A, inferInstance, inferInstance, inferInstance, ?f, ?surj⟩
  · exact
      { toFun := fun P => ⟨t213_phi n a P, t213_phi_mem n a P⟩
        map_one' := by
          refine Subtype.ext ?_
          show (t213_phi n a 1 : A × A) = 1
          simp [t213_phi]
        map_mul' := fun P Q => by
          refine Subtype.ext ?_
          show (t213_phi n a (P * Q) : A × A) = t213_phi n a P * t213_phi n a Q
          simp [t213_phi, map_mul]
        map_zero' := by
          refine Subtype.ext ?_
          show (t213_phi n a 0 : A × A) = 0
          simp [t213_phi]
        map_add' := fun P Q => by
          refine Subtype.ext ?_
          show (t213_phi n a (P + Q) : A × A) = t213_phi n a P + t213_phi n a Q
          simp [t213_phi, map_add] }
  · intro p
    have hprop : (p : A × A).1 - (p : A × A).2 ∈ Ideal.span (Set.range a) :=
      p.property
    obtain ⟨c, hc⟩ := t213_range_combo n a hprop
    refine ⟨t213_preimage n a (p : A × A) c, ?_⟩
    have hcomp :
        t213_phi n a (t213_preimage n a (p : A × A) c) = (p : A × A) :=
      t213_phi_preimage n a (p : A × A) c hc
    exact Subtype.ext hcomp

-- (9) concrete-instance sanity (landscape: C[[t]] x_C C[[t]] <- C[[t]][X]).
example : IsDomain (PowerSeries ℚ) := inferInstance
example : IsNoetherianRing (PowerSeries ℚ) := inferInstance
example (n : ℕ) : IsDomain (MvPolynomial (Fin n) ℚ) := inferInstance
example (n : ℕ) : IsNoetherianRing (MvPolynomial (Fin n) ℚ) := inferInstance

end T214DiagPullback


section T216Idealization

-- t216 (turn 216): IDEALIZATION quotient theorem (the landscape t214 4(a)
-- nil-lift core) + the two Jacobson-radical connectedness lemmas.
-- Source: probe_t216.lean (r14: RC=0, 0 errors, 0 sorries). The probe's
-- t216_isCancelAdd_of_addCommGroup copy is NOT re-declared: t214's global
-- instance (t214_isCancelAdd_of_addCommGroup) covers IsCancelAdd for the
-- MvPolynomial IsDomain synthesis in t216_idealization_quotient.
universe v

-- (1) the idealization (trivial ring extension) S (plus) M.
-- @[reducible] is LOAD-BEARING (r8 lesson): the elaborator whnf-unfolds the def to
-- S x M in structure-field/show-pattern goals, but instance matching runs at
-- .instances transparency and does NOT unfold a semireducible def - so T-declared
-- instances miss the unfolded goal ("CommSemiring (S x M)" / "HMul (S x M) _"
-- synth failures). Reducible makes T unfold at .instances transparency so the
-- T-declared instances match both goal forms. No diamonds: the Prod instances
-- need Mul/AddCommMonoid/etc. on M, which M (only AddCommGroup) lacks; the
-- additive ones are literally the Prod terms (inferInstanceAs).
@[reducible]
def t216Idealization (S : Type u) (M : Type v)
    [CommSemiring S] [AddCommMonoid M] [Module S M] : Type (max u v) := S × M

namespace t216Idealization

variable {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]

-- priority 1100 > Prod's 100 (r10 lesson): with @[reducible] the def unfolds to
-- S x M at .instances transparency, so for ring-valued M (e.g. the ℤ x ℤ sanity)
-- the Prod instances (Prod.semiring/commRing/instMul/...) compete with the
-- idealization ones - DIFFERENT mul (pointwise vs twisted). The bump makes the
-- idealization instances win deterministically.
instance (priority := 1100) : Add (t216Idealization S M) := inferInstanceAs (Add (S × M))
instance (priority := 1100) : Zero (t216Idealization S M) := inferInstanceAs (Zero (S × M))
instance (priority := 1100) : One (t216Idealization S M) := ⟨(1, 0)⟩
instance (priority := 1100) : Mul (t216Idealization S M) := ⟨fun p q => (p.1 * q.1, p.1 • q.2 + q.1 • p.2)⟩
instance (priority := 1100) : SMul S (t216Idealization S M) := ⟨fun s p => (s * p.1, s • p.2)⟩

instance : AddCommMonoid (t216Idealization S M) := inferInstanceAs (AddCommMonoid (S × M))
instance : AddCommGroup (t216Idealization S M) := inferInstanceAs (AddCommGroup (S × M))

-- (1b) projection simp lemmas (all rfl; lesson r1-(8): simp-unfold instead of show).
@[simp] theorem fst_add (p q : t216Idealization S M) : (p + q).1 = p.1 + q.1 := rfl
@[simp] theorem snd_add (p q : t216Idealization S M) : (p + q).2 = p.2 + q.2 := rfl
@[simp] theorem fst_mul (p q : t216Idealization S M) : (p * q).1 = p.1 * q.1 := rfl
@[simp] theorem snd_mul (p q : t216Idealization S M) : (p * q).2 = p.1 • q.2 + q.1 • p.2 := rfl
@[simp] theorem fst_one : (1 : t216Idealization S M).1 = 1 := rfl
@[simp] theorem snd_one : (1 : t216Idealization S M).2 = 0 := rfl
@[simp] theorem fst_zero : (0 : t216Idealization S M).1 = 0 := rfl
@[simp] theorem snd_zero : (0 : t216Idealization S M).2 = 0 := rfl

-- (2) casts: NatCast n |-> (n, 0); IntCast via AddGroupWithOne's Int.castDef default.
instance (priority := 1100) : NatCast (t216Idealization S M) := ⟨fun n => (n, 0)⟩

instance (priority := 1100) : AddMonoidWithOne (t216Idealization S M) where
  natCast_zero := Prod.ext Nat.cast_zero rfl
  natCast_succ := fun n => Prod.ext (Nat.cast_succ n) (add_zero 0).symm

instance (priority := 1100) : AddGroupWithOne (t216Idealization S M) where
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := fun _ => rfl

-- (3) the CommRing structure via the Mathlib Dioph.lean Poly `__`-field pattern
-- (r5 lesson: explicit parent fields in a Ring `where` collide - "field toAddCommGroup
-- / toAddGroupWithOne has already been specified"; the anonymous-`__`-field pattern
-- plus leaf axioms is the working from-scratch construction).
instance (priority := 1100) instCommRing : CommRing (t216Idealization S M) where
  __ := (inferInstance : AddCommGroup (t216Idealization S M))
  __ := (inferInstance : AddGroupWithOne (t216Idealization S M))
  npow := fun n p => npowRec n p
  mul_zero := by
    intro p
    refine Prod.ext ?_ ?_ <;> simp
  zero_mul := by
    intro p
    refine Prod.ext ?_ ?_ <;> simp
  mul_one := by
    intro p
    refine Prod.ext ?_ ?_ <;> simp
  one_mul := by
    intro p
    refine Prod.ext ?_ ?_ <;> simp
  mul_comm := fun p q => Prod.ext (mul_comm _ _) (add_comm _ _)
  mul_assoc := by
    intro p q r
    refine Prod.ext ?_ ?_
    · exact mul_assoc p.1 q.1 r.1
    · simp only [snd_mul, fst_mul, smul_add, smul_smul, mul_comm]
      abel
  left_distrib := by
    intro p q r
    refine Prod.ext ?_ ?_
    · exact mul_add p.1 q.1 r.1
    · simp only [snd_mul, snd_add, smul_add, fst_add, add_smul]
      abel
  right_distrib := by
    intro p q r
    refine Prod.ext ?_ ?_
    · exact add_mul p.1 q.1 r.1
    · simp only [snd_mul, fst_add, snd_add, add_smul, smul_add]
      abel

-- r12 lesson: the priority bump on instCommRing does NOT propagate to the
-- derived CommRing.toSemiring (priority 100), so for ring-valued M (the
-- ℤ x ℤ sanity) Prod.semiring ties/wins the Semiring goal and
-- IsDomain.to_noZeroDivisors picks the pointwise mul (instDistribOfSemiring.toMul
-- ≠ t216Idealization.instMul). An explicit high-priority Semiring instance
-- pins it deterministically.
instance (priority := 1100) instSemiringOfCommRing : Semiring (t216Idealization S M) :=
  instCommRing.toSemiring

-- (4) the S-algebra structure (coefficients embed as s |-> (s, 0)).
instance (priority := 1100) : Algebra S (t216Idealization S M) where
  smul := fun s p => (s * p.1, s • p.2)
  algebraMap :=
    { toFun := fun s => (s, 0)
      map_one' := rfl
      map_mul' := fun s t => by
        show ((s * t, (0 : M)) : t216Idealization S M)
          = ((s, (0 : M)) : t216Idealization S M) * ((t, (0 : M)) : t216Idealization S M)
        refine Prod.ext ?_ ?_
        · rfl
        · show (0 : M) = s • (0 : M) + t • (0 : M)
          simp only [smul_zero, add_zero]
      map_zero' := rfl
      map_add' := fun s t => by
        show ((s + t, (0 : M)) : t216Idealization S M)
          = ((s, (0 : M)) : t216Idealization S M) + ((t, (0 : M)) : t216Idealization S M)
        refine Prod.ext ?_ ?_
        · rfl
        · show (0 : M) = (0 : M) + (0 : M)
          simp only [add_zero] }
  commutes' := fun r x => by
    show ((r, (0 : M)) : t216Idealization S M) * x
      = x * ((r, (0 : M)) : t216Idealization S M)
    refine Prod.ext ?_ ?_
    · show r * x.1 = x.1 * r
      exact mul_comm _ _
    · show r • x.2 + x.1 • (0 : M) = x.1 • (0 : M) + r • x.2
      simp only [smul_zero, add_zero, zero_add]
  smul_def' := fun r x => by
    show ((r * x.1, r • x.2) : t216Idealization S M)
      = ((r, (0 : M)) : t216Idealization S M) * x
    refine Prod.ext ?_ ?_
    · rfl
    · show r • x.2 = r • x.2 + x.1 • (0 : M)
      simp only [smul_zero, add_zero]

theorem t216_algMap (s : S) : algebraMap S (t216Idealization S M) s = (s, 0) := rfl

-- (5) span-membership => explicit combination (t213_range_combo retargeted to smul).
theorem t216_combo (n : ℕ) (gens : Fin n → M) {x : M}
    (hx : x ∈ Submodule.span S (Set.range gens)) :
    ∃ c : Fin n → S, x = ∑ i : Fin n, c i • gens i := by
  refine Submodule.span_induction (s := Set.range gens)
    (p := fun y _ => ∃ c : Fin n → S, y = ∑ i : Fin n, c i • gens i)
    ?mem ?zero ?add ?smul hx
  · intro y hy
    obtain ⟨i, rfl⟩ := hy
    refine ⟨Pi.single i 1, ?_⟩
    rw [Fintype.sum_eq_single i]
    · rw [Pi.single_eq_same, one_smul]
    · intro b hb
      simp [Pi.single_eq_of_ne hb]
  · refine ⟨0, ?_⟩
    simp
  · intro x y _ _ hpx hpy
    obtain ⟨cx, hcx⟩ := hpx
    obtain ⟨cy, hcy⟩ := hpy
    refine ⟨cx + cy, ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hcx, ← hcy]
  · intro r x _ hpx
    obtain ⟨cy, hcy⟩ := hpx
    refine ⟨fun i => r * cy i, ?_⟩
    rw [hcy, Finset.smul_sum]
    simp only [smul_smul]

-- (6) the map x_i |-> (0, gens i), s |-> (s, 0).
noncomputable def t216_f (n : ℕ) (gens : Fin n → M) :
    MvPolynomial (Fin n) S →+* t216Idealization S M :=
  (MvPolynomial.aeval (R := S) (fun i => ((0, gens i) : t216Idealization S M))).toRingHom

theorem t216_f_C (n : ℕ) (gens : Fin n → M) (s : S) :
    t216_f n gens (MvPolynomial.C s) = (s, 0) := by
  show MvPolynomial.aeval (R := S) (fun i => ((0, gens i) : t216Idealization S M))
    (MvPolynomial.C s) = (s, 0)
  simp [MvPolynomial.aeval_C, t216_algMap]

theorem t216_f_X (n : ℕ) (gens : Fin n → M) (i : Fin n) :
    t216_f n gens (MvPolynomial.X i) = ((0, gens i) : t216Idealization S M) := by
  show MvPolynomial.aeval (R := S) (fun i => ((0, gens i) : t216Idealization S M))
    (MvPolynomial.X i) = ((0, gens i) : t216Idealization S M)
  simp [MvPolynomial.aeval_X]

-- (7) surjectivity: preimage of (s, m) = C s + sum C(c_i) X_i for m = sum c_i gens_i.
theorem t216_f_surjective (n : ℕ) (gens : Fin n → M)
    (hspan : Submodule.span S (Set.range gens) = ⊤) :
    Function.Surjective (t216_f (S := S) n gens) := by
  intro p
  have hpm : p.2 ∈ Submodule.span S (Set.range gens) := by
    rw [hspan]
    exact trivial
  obtain ⟨c, hc⟩ := t216_combo n gens hpm
  have hterm (i : Fin n) : (c i, (0 : M)) * (0, gens i) = (0, c i • gens i) := by
    refine Prod.ext ?_ ?_ <;> simp
  let hfst : AddMonoidHom (S × M) S :=
    { toFun := fun q => q.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let hsnd : AddMonoidHom (S × M) M :=
    { toFun := fun q => q.2, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hsum : ∑ i : Fin n, ((0, c i • gens i) : S × M) = (0, ∑ i : Fin n, c i • gens i) := by
    refine Prod.ext ?_ ?_
    · -- first component: projection of the sum = sum of the projections = sum of 0
      have h1 : (∑ i : Fin n, ((0, c i • gens i) : S × M)).1
          = ∑ i : Fin n, (((0, c i • gens i) : S × M)).1 :=
        map_sum hfst (fun i => (0, c i • gens i)) Finset.univ
      have h2 : ∑ i : Fin n, (((0, c i • gens i) : S × M)).1 = 0 := by simp
      exact h1.trans h2
    · -- second component: projection of the sum = sum of the projections
      have h1 : (∑ i : Fin n, ((0, c i • gens i) : S × M)).2
          = ∑ i : Fin n, (((0, c i • gens i) : S × M)).2 :=
        map_sum hsnd (fun i => (0, c i • gens i)) Finset.univ
      have h2 : ∑ i : Fin n, (((0, c i • gens i) : S × M)).2 = ∑ i : Fin n, c i • gens i := by
        simp
      exact h1.trans h2
  refine ⟨MvPolynomial.C p.1 + ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i, ?_⟩
  show t216_f n gens (MvPolynomial.C p.1 +
      ∑ i : Fin n, MvPolynomial.C (c i) * MvPolynomial.X i) = p
  rw [map_add, map_sum]
  simp only [map_mul, t216_f_C, t216_f_X]
  rw [Finset.sum_congr rfl (fun i _ => hterm i), hsum, ← hc]
  exact Prod.ext (add_zero _) (zero_add _)

-- (8) the bundled theorem, H2 conclusion shape.
theorem t216_idealization_quotient (S : Type u) [CommRing S] [IsDomain S] [IsNoetherianRing S]
    (M : Type v) [AddCommGroup M] [Module S M] (n : ℕ) (gens : Fin n → M)
    (hspan : Submodule.span S (Set.range gens) = ⊤) :
    ∃ (D : Type u) (instC : CommRing D) (instD : IsDomain D) (instN : IsNoetherianRing D)
      (f : D →+* t216Idealization S M), Function.Surjective f :=
  ⟨MvPolynomial (Fin n) S, inferInstance, inferInstance, inferInstance,
    t216_f n gens, t216_f_surjective n gens hspan⟩

end t216Idealization

-- (9) Jac lemmas: J(R) has no nonzero idempotent; connectedness reflects along R/J(R).
theorem t216_jac_eq_zero_of_isIdempotentElem {R : Type*} [CommRing R] {e : R}
    (he : e * e = e) (hj : e ∈ Ideal.jacobson (⊥ : Ideal R)) : e = 0 := by
  have hunit : IsUnit (1 - e) := by
    apply Ideal.isUnit_of_sub_one_mem_jacobson_bot
    have hre : (1 - e) - 1 = -e := by ring
    rw [hre]
    exact Submodule.neg_mem _ hj
  have h0 : e * (1 - e) = 0 := by
    calc e * (1 - e) = e - e * e := by ring
      _ = e - e := by rw [he]
      _ = 0 := sub_self e
  exact hunit.mul_right_injective (by
    show (1 - e) * e = (1 - e) * (0 : R)
    rw [mul_comm, h0, mul_zero])

theorem t216_connected_of_quotient_jac {R : Type*} [CommRing R]
    (h : ∀ e : R ⧸ Ideal.jacobson (⊥ : Ideal R), e * e = e → e = 0 ∨ e = 1) :
    ∀ e : R, e * e = e → e = 0 ∨ e = 1 := by
  intro e he
  have hq : Ideal.Quotient.mk (Ideal.jacobson (⊥ : Ideal R)) e *
      Ideal.Quotient.mk (Ideal.jacobson (⊥ : Ideal R)) e =
      Ideal.Quotient.mk (Ideal.jacobson (⊥ : Ideal R)) e := by
    rw [← map_mul]
    exact congrArg _ he
  rcases h _ hq with h0 | h1
  · have heJ : e ∈ Ideal.jacobson (⊥ : Ideal R) := Ideal.Quotient.eq_zero_iff_mem.mp h0
    exact Or.inl (t216_jac_eq_zero_of_isIdempotentElem he heJ)
  · rw [Ideal.Quotient.mk_eq_one_iff_sub_mem] at h1
    have h1e : (1 - e) * (1 - e) = 1 - e := by
      calc (1 - e) * (1 - e) = 1 - e - e + e * e := by ring
        _ = 1 - e - e + e := by rw [he]
        _ = 1 - e := by ring
    have hneg : (1 : R) - e ∈ Ideal.jacobson (⊥ : Ideal R) := by
      have hre : (1 : R) - e = -(e - 1) := by ring
      rw [hre]
      exact Submodule.neg_mem _ h1
    have hzero : (1 : R) - e = 0 := t216_jac_eq_zero_of_isIdempotentElem h1e hneg
    exact Or.inr ((sub_eq_zero.mp hzero).symm)

-- (10) instance sanity.
example : CommRing (t216Idealization ℤ ℤ) := inferInstance
example : IsNoetherianRing (MvPolynomial (Fin 3) ℤ) := inferInstance
example : ¬ IsDomain (t216Idealization ℤ ℤ) := by
  intro h
  have hz : ((0, 1) : t216Idealization ℤ ℤ) * (0, 1) = 0 := by
    refine Prod.ext ?_ ?_ <;> simp
  have hnn : ((0, 1) : t216Idealization ℤ ℤ) ≠ 0 := by
    intro h'
    have := congrArg Prod.snd h'
    simp at this
  have hnzd : NoZeroDivisors (t216Idealization ℤ ℤ) :=
    IsDomain.to_noZeroDivisors (α := t216Idealization ℤ ℤ)
  rcases hnzd.eq_zero_or_eq_zero_of_mul_eq_zero hz with h1 | h2
  · exact hnn h1
  · exact hnn h2

end T216Idealization



end T196te


theorem OMA.solution : OMA.R_mo_285146_R1.H2 := by
  intro R _instC _instN hconn
  by_cases hH : Cardinal.continuum < Cardinal.mk R
  · -------------------------------------------------------------------------
    -- GAP A (huge case): Cardinal.continuum < Cardinal.mk R.
    -- t213: split on SOME finite maximal residue (t212 strengthening: ONE
    -- finite residue suffices under connectedness).
    by_cases hExFin : ∃ (M : Ideal R), M.IsMaximal ∧ Finite (R ⧸ M)
    · -------------------------------------------------------------------------
      -- FINITE-WITNESS sub-case: t212_formA_one (connected Noetherian + ONE
      -- finite maximal residue => mk R <= continuum) contradicts hH.
      -- DISCHARGED - no sorry in this branch.
      have hconn' : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1 := fun e he => hconn e he
      obtain ⟨M, hM, hMfin⟩ := hExFin
      exact absurd (T196te.t212_formA_one hconn' M hM hMfin) (not_le.mpr hH)
    · -------------------------------------------------------------------------
      -- GAP A residual: NO finite maximal residue - every R ⧸ M infinite
      -- (t212_huge_no_finite_residue: the split is EXHAUSTIVE for huge connected
      -- R; t212_huge_no_finite_quotient: no finite proper quotient AT ALL, so
      -- the T-A kill mechanism is provably unavailable here). Open: build D
      -- directly in the all-infinite-residue world (header GAP A). (sorry 1 of 2)
      sorry
  · -------------------------------------------------------------------------
    -- GAP B (small case): Cardinal.mk R <= Cardinal.continuum.
    -- t211: split on Finite R; the finite sub-case is the t209 GAP B payoff.
    by_cases hFin : Finite R
    · -------------------------------------------------------------------------
      -- FINITE sub-case: GAP B payoff (T196te.t209_gapB_finite): the Noetherian
      -- domain MvPolynomial (Fin (Fintype.card R)) Int surjects onto R - exactly
      -- the H2 conclusion shape (the [Finite R] instance binder resolves from
      -- hFin by class-typed-local synthesis; probe_t211_shell.lean-verified).
      -- DISCHARGED - no sorry in this branch.
      exact T196te.t209_gapB_finite
    · -------------------------------------------------------------------------
      -- GAP B residual: small (<= continuum) but INFINITE connected ring.
      -- Literature-open (Q x Qbar-flavored; the MO-162030 F x G counterexample
      -- is disconnected); see header GAP B. (sorry 2 of 2)
      sorry
