import Mathlib

-- probe_t317.lean r2: t317 section validation UNDER THE POST-MERGE KIT OPENS.
-- r1 findings: (1) binder token `sf` breaks under `open Nat` (min6/min7 bisect)
-- -> renamed hsf in totientProduct; (2) calc defeq recursion at the
-- (1024*(n+1))^2 vs 1024^2*(n+1)^2 step -> ring step + syntactically exact
-- mul_le_mul_left; (3) 15-digit refutation norm_num -> decide (banked GMP).

open Nat
open Set Real

def wallLp (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun q => 541 < q)

axiom census_of_leaf_Lp (n : ℕ) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (heq : (n : ℝ) + 1 = 3 * (n.totient : ℝ))
    (hbig : 244 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card) :
    34 ≤ (wallLp n).card

-- ============================================================================
-- t317 SECTION (new): leaf instantiation + the 245-refinement first strike.
--
-- (A) leaf_odd_of_96 / leaf_census_inst: census_of_leaf_Lp (t316 milestone)
--     instantiated at leaf oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.
--     Hypothesis sourcing (leaf brief, checked 2026-12-16):
--       hsq  <- leaf hyp 2 (Squarefree n)                     [direct]
--       hodd <- n%96=95 via omega (95 odd)                    [leaf_odd_of_96]
--       h3   <- leaf hyp 4 (also derivable from n%96=95)      [direct]
--       h5   <- leaf hyp 5                                    [direct]
--       h13  <- leaf hyp 7 (13 in primeFactors)               [direct]
--       hmut <- leaf hyp 9 (mutual q % r != 1)                [direct]
--       heq  <- the critical equation n+1 = 3*phi(n) cast to R [exact_mod_cast]
--       hbig <- leaf hyp 8 (244-count, IDENTICAL form)        [direct]
--     (hn0, hcard, heqdiv, hdiv are NOT consumed by the census; they feed
--     the contradiction stage - hn0/hcard by leaf_vbound_245 below; heqdiv/
--     hdiv are AUTOMATIC under the critical equation for squarefree n -
--     parent module's atEachPrime / powDvd, credit @k-karthik-pai.)
--
-- (B) leaf_vbound_245: FIRST STRIKE on the final contradiction n+1 != 3*phi(n).
--     Under eqn + card >= 98 (=> n >= 1024) + the T-ratio bound
--     200*prod_T q <= 493*prod_T (q-1) (the parent's headBound constant at
--     13 in s), the spaced lemma (copied verbatim from the parent module)
--     forces 245 <= card(filter 1024 <=) - one PAST the leaf's own hbig 244.
--     Exact-integer route (t317_precheck.json, zero failures):
--       |v| <= 244 + spaced(1022) + hT
--         => 1022*(200*n)^2 <= 493^2*1510*phi^2
--         => (9*eqn: 9*phi^2 = (n+1)^2) 367920000*n^2 <= 367003990*(n+1)^2
--         => (n >= 1024: 1024*(n+1) <= 1025*n, squared)
--            1024^2*367920000*n^2 <= 367003990*1025^2*n^2
--         => cancel n^2 > 0: 385792081920000 <= 385583566993750  FALSE
--            (exact margin 208514926250).
--     SHARPNESS (precheck): the spaced route STOPS at 245 (at |v| <= 245 the
--     final inequality reverses) - 245 is the sharp threshold of this kernel
--     route. The actual v-product at 244 (1.1472) kills |v| = 244 with wide
--     margin ((493/200)*1.1472 = 2.8278 < 3072/1025 = 2.9971); the spaced
--     bound (1.2155, 12.3% loose) is what makes the kill kernel-provable.
--     The T-bound hT is the parent's private headBound machinery (wheel +
--     screens at 7/11/13 + decide +kernel over range 1024) - copied as
--     t317_headbound_draft.lean for the unconditional assembly (next turn).
--     Parent boundary evidence (precheck): the parent's 599-constant route
--     holds at |v| <= 243 (493^2*1508 = 366517892 < 1022*599^2 = 366694622)
--     and DIES at 244 (367003990 > 366694622) - hence the new route.
-- ============================================================================


-- (copied verbatim from OMAReductions/R_oeis_a254576_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.lean,
-- credit @k-karthik-pai; name-collision-audited against the kit: 0 identifier hits;
-- single/spaced byte-identical; totientProduct = parent body with binder `sf` renamed
-- `hsf` - bare token `sf` breaks binder parsing under the kit's `open Nat`
-- (min6 fails / min7 passes bisect; the parent module has no opens, so it is safe there)

lemma single (b q : ℕ) (h : b+3 ≤ q) :
    b * q^2 ≤ (b+2) * (q-1)^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show b+3+k-1 = b+2+k by omega]
  calc
    _ ≤ b * (b+3+k)^2 + (3*b + 2*b*k + 2*k^2 + 8*k + 8) := Nat.le_add_right _ _
    _ = _ := by ring

lemma spaced (s : Finset ℕ) (b : ℕ)
    (hs : ∀ q ∈ s, b+3 ≤ q ∧ q % 2 = 1) :
    b * (∏ q ∈ s, q)^2 ≤ (b + 2*s.card) * (∏ q ∈ s, (q-1))^2 := by
  induction s using Finset.induction_on_min generalizing b with
  | empty => simp
  | insert q s lt ih =>
    have nq : q ∉ s := fun h => (lt_self_iff_false q).mp (lt q h)
    obtain ⟨lo, res⟩ := hs q (Finset.mem_insert_self _ _)
    have tail := ih (b+2) (by
      intro r hr
      have h := lt r hr
      have hr' := hs r (Finset.mem_insert_of_mem hr)
      exact ⟨by omega, hr'.2⟩)
    rw [Finset.prod_insert nq, Finset.prod_insert nq, Finset.card_insert_of_notMem nq,
        mul_pow, mul_pow, ← mul_assoc]
    calc
      _ ≤ ((b+2)*(q-1)^2) * (∏ r ∈ s, r)^2 :=
        Nat.mul_le_mul_right _ (single b q lo)
      _ = (q-1)^2 * ((b+2) * (∏ r ∈ s, r)^2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ tail
      _ = _ := by ring

theorem totientProduct {n : ℕ} (hsf : Squarefree n) (hn : 0 < n) :
    n.totient = ∏ q ∈ n.primeFactors, (q-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsf,
    Nat.div_self hn, one_mul]

-- (A) the census instantiation at the leaf
theorem leaf_odd_of_96 {n : ℕ} (h96 : n % 96 = 95) : n % 2 = 1 := by omega

theorem leaf_census_inst (n : ℕ) (hsq : Squarefree n) (h96 : n % 96 = 95)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (hbig : 244 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card)
    (eqn : n + 1 = 3 * n.totient) :
    34 ≤ (wallLp n).card :=
  census_of_leaf_Lp n hsq (leaf_odd_of_96 h96) h3 h5 h13 hmut
    (by exact_mod_cast eqn) hbig

-- (B) the 245-refinement: eqn + card >= 98 + the T-bound => 245 <= |v|
theorem leaf_vbound_245 (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (hcard : 98 ≤ n.primeFactors.card)
    (hT : 200 * (∏ q ∈ n.primeFactors.filter (fun q => q < 1024), q)
      ≤ 493 * (∏ q ∈ n.primeFactors.filter (fun q => q < 1024), (q - 1)))
    (eqn : n + 1 = 3 * n.totient) :
    245 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card := by
  by_contra! hneg
  set T := n.primeFactors.filter (fun q => q < 1024) with hTdef
  set v := n.primeFactors.filter (fun q => 1024 ≤ q) with hvdef
  have few : v.card ≤ 244 := by omega
  -- v members: prime, odd, >= 1025
  have hvp : ∀ q ∈ v, q.Prime := fun q hq =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  have hvo : ∀ q ∈ v, q % 2 = 1 := by
    intro q hq
    have hd : q ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hq2 : q ≠ 2 := by
      intro h2
      rw [h2] at hd
      have := Nat.mod_eq_zero_of_dvd hd
      omega
    rcases (hvp q hq).eq_two_or_odd with h2 | h
    · exact absurd h2 hq2
    · exact h
  have hv1025 : ∀ q ∈ v, 1025 ≤ q := by
    intro q hq
    have h1 : 1024 ≤ q := (Finset.mem_filter.mp hq).2
    have h2 : q % 2 = 1 := hvo q hq
    omega
  -- spaced on v, capped at |v| <= 244: 1022 + 2*|v| <= 1510
  have sp' : 1022 * (∏ q ∈ v, q)^2 ≤ 1510 * (∏ q ∈ v, (q-1))^2 :=
    (spaced v 1022 (fun q hq => ⟨hv1025 q hq, hvo q hq⟩)).trans
      (Nat.mul_le_mul_right _ (by omega : 1022 + 2 * v.card ≤ 1510))
  -- hT squared
  have hT2 : (200 * ∏ q ∈ T, q)^2 ≤ (493 * ∏ q ∈ T, (q-1))^2 :=
    Nat.pow_le_pow_left hT 2
  -- the set split: v = pf \ T
  have hvsdiff : v = n.primeFactors \ T := by
    ext q
    simp only [hvdef, hTdef, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      intro h
      obtain ⟨_, h3⟩ := h
      omega
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      by_contra h3
      exact h2 ⟨h1, by omega⟩
  have splitP : n = (∏ q ∈ T, q) * (∏ q ∈ v, q) := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq, hvsdiff,
      ← Finset.prod_sdiff (Finset.filter_subset (fun q => q < 1024) n.primeFactors)]
    ring
  have splitD : n.totient = (∏ q ∈ T, (q-1)) * (∏ q ∈ v, (q-1)) := by
    rw [totientProduct hsq (Nat.pos_of_ne_zero hn0), hvsdiff,
      ← Finset.prod_sdiff (Finset.filter_subset (fun q => q < 1024) n.primeFactors)]
    ring
  -- the key squared bound
  have key : 1022 * (200 * n)^2 ≤ 493^2 * 1510 * n.totient^2 := by
    calc
      1022 * (200 * n)^2
          = (1022 * (∏ q ∈ v, q)^2) * (200 * ∏ q ∈ T, q)^2 := by rw [splitP]; ring
      _ ≤ (1510 * (∏ q ∈ v, (q-1))^2) * (493 * ∏ q ∈ T, (q-1))^2 :=
        Nat.mul_le_mul sp' hT2
      _ = 493^2 * 1510 * ((∏ q ∈ T, (q-1)) * (∏ q ∈ v, (q-1)))^2 := by ring
      _ = 493^2 * 1510 * n.totient^2 := by rw [← splitD]
  -- 9 * eqn: 9 * phi^2 = (n+1)^2
  have h9 : 9 * n.totient^2 = (n+1)^2 := by
    calc
      9 * n.totient^2 = (3 * n.totient)^2 := by ring
      _ = (n+1)^2 := by rw [eqn]
  -- n >= 1024 (parent's big calc, card >= 98 >= 10)
  have big : 1024 ≤ n := by
    calc
      1024 = 2^10 := by decide
      _ ≤ 2^n.primeFactors.card :=
        Nat.pow_le_pow_right (by decide) (by omega)
      _ = ∏ q ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ n.primeFactors, q :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le)
      _ = n := Nat.prod_primeFactors_of_squarefree hsq
  -- 1024 * (n+1) <= 1025 * n, squared
  have hstep : 1024 * (n+1) ≤ 1025 * n := by omega
  have hsq_step : 1024^2 * (n+1)^2 ≤ 1025^2 * n^2 := by
    calc
      1024^2 * (n+1)^2 = (1024 * (n+1))^2 := by ring
      _ ≤ (1025 * n)^2 := Nat.pow_le_pow_left hstep 2
      _ = 1025^2 * n^2 := by ring
  -- chain to the exact-integer contradiction
  have key' : 1022 * 40000 * n^2 ≤ 367003990 * n.totient^2 := by
    calc
      1022 * 40000 * n^2 = 1022 * (200 * n)^2 := by ring
      _ ≤ 493^2 * 1510 * n.totient^2 := key
      _ = 367003990 * n.totient^2 := by norm_num
  have chain0 : 367920000 * n^2 ≤ 367003990 * (n+1)^2 := by
    calc
      367920000 * n^2 = 9 * (1022 * 40000 * n^2) := by ring
      _ ≤ 9 * (367003990 * n.totient^2) := Nat.mul_le_mul_left _ key'
      _ = 367003990 * (9 * n.totient^2) := by ring
      _ = 367003990 * (n+1)^2 := by rw [h9]
  have chain1 : 1024^2 * 367920000 * n^2 ≤ 1024^2 * 367003990 * (n+1)^2 := by
    calc
      1024^2 * 367920000 * n^2 = 1024^2 * (367920000 * n^2) := by ring
      _ ≤ 1024^2 * (367003990 * (n+1)^2) :=
        Nat.mul_le_mul_left _ chain0
      _ = 1024^2 * 367003990 * (n+1)^2 := by ring
  have contra : 1024^2 * 367920000 * n^2 ≤ 367003990 * 1025^2 * n^2 := by
    calc
      1024^2 * 367920000 * n^2 ≤ 1024^2 * 367003990 * (n+1)^2 := chain1
      _ = 367003990 * (1024^2 * (n+1)^2) := by ring
      _ ≤ 367003990 * (1025^2 * n^2) := Nat.mul_le_mul_left _ hsq_step
      _ = 367003990 * 1025^2 * n^2 := by ring
  -- cancel n^2 > 0, then the literals refute
  have npos : 0 < n^2 := by
    rw [pow_two]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hn0) (Nat.pos_of_ne_zero hn0)
  have contra' : 1024^2 * 367920000 ≤ 367003990 * 1025^2 := by
    by_contra hbig
    push Not at hbig
    have := Nat.mul_lt_mul_of_pos_right hbig npos
    omega
  have : ¬(1024^2 * 367920000 ≤ 367003990 * 1025^2) := by decide
  exact this contra'

-- t317 axiom profiles (evidence): expect [propext, Classical.choice, Quot.sound]
-- for single/spaced/totientProduct/leaf_vbound_245; leaf_census_inst additionally
-- shows the kit deps (wallLp, census_of_leaf_Lp - real in the merge).
#print axioms single
#print axioms spaced
#print axioms totientProduct
#print axioms leaf_odd_of_96
#print axioms leaf_census_inst
#print axioms leaf_vbound_245
