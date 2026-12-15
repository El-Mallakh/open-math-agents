import Mathlib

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
