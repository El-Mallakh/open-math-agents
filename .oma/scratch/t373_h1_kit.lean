-- t373: H1-step kit for oeis-a215486.R1.H2.R1.H2.R1.H1 (Lehmer's totient problem,
-- band 4 <= omega(n) <= 13). Step not openable yet (reduction PR lefttosolve2#316291
-- pending merge); this kit builds the reusable engines + proof skeleton.
--
-- MATHEMATICAL RECORD (exact rational arithmetic verified, see NOTES t373):
-- n squarefree odd composite, phi(n) | n-1, k := (n-1)/phi(n). Sieve (per prime
-- factor p of n): k * prod_{q | n, q != p} (q-1) == 1 (mod p).
-- BAND A (3 | n, 4 <= w <= 13): mod-3 sieve => no q == 1 (mod 3) among the other
--   factors => each q == 2 (mod 3) => q-1 == 1 => prod == 1 => k == 1 (mod 3).
--   Exact ratio: prod_{p|n} p/(p-1) <= 3.5281 (worst case {3,5,...,43}, 13 primes)
--   < 4 => k <= 3 => k = 1 => phi(n) = n-1 => n prime (w>=2 squarefree: phi<n-1) -- DEAD.
-- BAND B (3 not| n, w <= 6): exact ratio <= 1.9493 ({5,...,19}) < 2 => k = 1 -- DEAD.
-- BAND C (3 not| n, 7 <= w <= 13): exact ratio <= 2.4032 ({5,...,47}) < 3 => k <= 2;
--   k=1 dead; k=2 (n = 2phi(n)+1) is the stubborn literature band: ruled out by
--   Cohen-Hagis 1980 (omega >= 14 for any solution; NOT open access) -- accessible
--   route: BCF 2011 (open access, Eotvos PDF) style finite CRT case analysis, or
--   Renze's notebook (omega >= 15, not located). My same-class shortcut for the
--   5|n branch was FLAWED (the mod-5 sieve constrains only products, not single
--   classes) -- recorded so nobody re-derives it wrongly.
-- CORRECTION banked: 3-not|n omega=9 ratio is 2.1808 > 2 (NOT < 2 as first
-- estimated by hand); Band B ends at omega=6. omega=7 ratio 2.0380 > 2 already.
-- t375/t376: the three exact-ratio bounds are now PROVED in this file via the
-- BaseList/ratio_lt domination machinery (first-m-odd-primes exchange argument);
-- only the Band-C k=2 sorry remains in h1_skeleton.

import Mathlib

namespace OMA.LehmerH1Kit

/-- Base product inequality: nonempty Finset of naturals >= 2: prod(p-1) <= prod(p) - 1. -/
lemma prod_pred_le {s : Finset ℕ} (hn : s.Nonempty) (hs : ∀ p ∈ s, 2 ≤ p) :
    (∏ p ∈ s, (p - 1)) ≤ (∏ p ∈ s, p) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨x, hx⟩ := hn; simp at hx
  | insert a s' ha ih =>
    have ha2 : 2 ≤ a := hs a (Finset.mem_insert_self a s')
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    by_cases hse : s' = ∅
    · subst hse; simp
    · have hs' : ∀ p ∈ s', 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hle : (∏ p ∈ s', (p - 1)) ≤ (∏ p ∈ s', p) - 1 :=
        ih (Finset.nonempty_iff_ne_empty.mpr hse) hs'
      have hPpos : 0 < ∏ p ∈ s', p :=
        Finset.prod_pos (fun p hp => by have := hs' p hp; omega)
      calc (a - 1) * (∏ p ∈ s', (p - 1))
          ≤ (a - 1) * ((∏ p ∈ s', p) - 1) := Nat.mul_le_mul (Nat.le_refl (a - 1)) hle
        _ = a * ((∏ p ∈ s', p) - 1) - ((∏ p ∈ s', p) - 1) := by
            rw [Nat.sub_mul, Nat.one_mul]
        _ = a * (∏ p ∈ s', p) - a - ((∏ p ∈ s', p) - 1) := by
            rw [Nat.mul_sub, Nat.mul_one]
        _ ≤ a * (∏ p ∈ s', p) - a := Nat.sub_le _ _
        _ ≤ a * (∏ p ∈ s', p) - 1 := Nat.sub_le_sub_left (by omega) _

/-- Strict version: at least two elements. -/
lemma prod_pred_lt {s : Finset ℕ} (hs : ∀ p ∈ s, 2 ≤ p) (hc : 2 ≤ s.card) :
    (∏ p ∈ s, (p - 1)) < (∏ p ∈ s, p) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty] at hc; omega
  | insert a s' ha ih =>
    have ha2 : 2 ≤ a := hs a (Finset.mem_insert_self a s')
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    by_cases hse : s' = ∅
    · subst hse; simp at hc
    · have hs' : ∀ p ∈ s', 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hle : (∏ p ∈ s', (p - 1)) ≤ (∏ p ∈ s', p) - 1 :=
        prod_pred_le (Finset.nonempty_iff_ne_empty.mpr hse) hs'
      have hPpos : 0 < ∏ p ∈ s', p :=
        Finset.prod_pos (fun p hp => by have := hs' p hp; omega)
      have hP1 : 1 ≤ ∏ p ∈ s', p := by omega
      have hmul : 2 ≤ a * (∏ p ∈ s', p) :=
        calc (2 : ℕ) = 2 * 1 := by norm_num
          _ ≤ a * (∏ p ∈ s', p) := Nat.mul_le_mul ha2 hP1
      have hle' : a ≤ a * (∏ p ∈ s', p) :=
        calc a = a * 1 := (Nat.mul_one a).symm
          _ ≤ a * (∏ p ∈ s', p) := Nat.mul_le_mul (Nat.le_refl a) hP1
      calc (a - 1) * (∏ p ∈ s', (p - 1))
          ≤ (a - 1) * ((∏ p ∈ s', p) - 1) := Nat.mul_le_mul (Nat.le_refl (a - 1)) hle
        _ = a * ((∏ p ∈ s', p) - 1) - ((∏ p ∈ s', p) - 1) := by
            rw [Nat.sub_mul, Nat.one_mul]
        _ = a * (∏ p ∈ s', p) - a - ((∏ p ∈ s', p) - 1) := by
            rw [Nat.mul_sub, Nat.mul_one]
        _ ≤ a * (∏ p ∈ s', p) - a := Nat.sub_le _ _
        _ < a * (∏ p ∈ s', p) - 1 := by omega

/-- Squarefree totient product identity (PROVED: Mathlib Euler product formula
    `Nat.totient_eq_div_primeFactors_mul` + `Nat.prod_primeFactors_of_squarefree`). -/
lemma totient_eq_prod_pred_of_squarefree {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
    Nat.div_self (Nat.pos_of_ne_zero hn), Nat.one_mul]

/-- Squarefree n = product of its prime factors (PROVED: `Nat.prod_primeFactors_of_squarefree`). -/
lemma prod_primeFactors_eq {n : ℕ} (hsq : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq

/-- Product lemma: a Finset of naturals each = 2 (mod 3) has prod (q - 1) = 1 (mod 3).
    (t374, PROVED standalone in t374_bandA_sieve.lean) -/
lemma prod_pred_mod3 {s : Finset ℕ} (h : ∀ q ∈ s, q % 3 = 2) :
    (∏ q ∈ s, (q - 1)) ≡ 1 [MOD 3] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Nat.ModEq.refl 1
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha]
    have ha2 : a % 3 = 2 := h a (Finset.mem_insert_self a s')
    have h1 : (a - 1) ≡ 1 [MOD 3] := by
      show (a - 1) % 3 = 1 % 3
      norm_num
      omega
    have hP : (∏ q ∈ s', (q - 1)) ≡ 1 [MOD 3] :=
      ih (fun q hq => h q (Finset.mem_insert_of_mem hq))
    have := Nat.ModEq.mul h1 hP
    simpa using this

/-- Band-A sieve (t374, PROVED): squarefree n with 3 | n, 3 <= n and
    n - 1 = k * phi(n) forces k = 1 (mod 3). Math record: phi = 2 * P with
    P = prod over primeFactors.erase 3 (mul_prod_erase); no q | n, q != 3 with
    q = 1 (mod 3) (else 3 | q-1 | P | phi | n-1 while 3 | n, so 3 | 1);
    hence all q = 2 (mod 3), P = 1 (mod 3), and 2k = k*phi = n-1 = 2 (mod 3). -/
lemma bandA_sieve {n k : ℕ} (hn : 3 ≤ n) (hsq : Squarefree n) (h3 : 3 ∣ n)
    (hk : n - 1 = k * Nat.totient n) : k % 3 = 1 := by
  have hφ : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hsq,
      Nat.div_self (by omega : 0 < n), Nat.one_mul]
  have h3mem : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, h3, by omega⟩
  have hφS : Nat.totient n = 2 * ∏ q ∈ n.primeFactors.erase 3, (q - 1) := by
    rw [hφ, ← Finset.mul_prod_erase n.primeFactors (fun p => p - 1) h3mem]
  have hclass : ∀ q ∈ n.primeFactors.erase 3, q % 3 = 2 := by
    intro q hq
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    have hq3 : q ≠ 3 := Finset.ne_of_mem_erase hq
    have hq2 : q % 3 ≠ 0 := by
      intro hz
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero hz
      rcases hqP.eq_one_or_self_of_dvd 3 h3q with h | h <;> omega
    have hmod : q % 3 = 1 ∨ q % 3 = 2 := by
      have := Nat.mod_lt q (by norm_num : 0 < 3)
      omega
    rcases hmod with h1 | h2
    · have hq1 : (q - 1) % 3 = 0 := by omega
      have h3dvd : 3 ∣ q - 1 := Nat.dvd_of_mod_eq_zero hq1
      have h3dvdP : 3 ∣ ∏ x ∈ n.primeFactors.erase 3, (x - 1) :=
        dvd_trans h3dvd (Finset.dvd_prod_of_mem (fun x => x - 1) hq)
      have h3dvdφ : 3 ∣ Nat.totient n := by
        rw [hφS]
        obtain ⟨u, hu⟩ := h3dvdP
        exact ⟨2 * u, by rw [hu]; ring⟩
      obtain ⟨t, ht⟩ := h3dvdφ
      obtain ⟨a, ha⟩ := h3
      have hcontra : n - 1 = 3 * (k * t) := by rw [hk, ht]; ring
      omega
    · exact h2
  have hPmodE : (∏ q ∈ n.primeFactors.erase 3, (q - 1)) ≡ 1 [MOD 3] :=
    prod_pred_mod3 hclass
  have hφE : Nat.totient n ≡ 2 [MOD 3] := by
    rw [hφS]
    have := Nat.ModEq.mul_left 2 hPmodE
    simpa using this
  have hkE : k * Nat.totient n ≡ n - 1 [MOD 3] := by
    rw [hk]
  have hn1E : n - 1 ≡ 2 [MOD 3] := by
    have h0 : n % 3 = 0 := by
      obtain ⟨a, ha⟩ := h3
      omega
    show (n - 1) % 3 = 2 % 3
    norm_num
    omega
  have hfinal : k * 2 ≡ 2 [MOD 3] :=
    (Nat.ModEq.mul_left k hφE).symm.trans (hkE.trans hn1E)
  have hcong : (k * 2) % 3 = 2 % 3 := hfinal
  have hfinal' : (k * 2) % 3 = 2 := by
    rw [hcong]
  omega

/-- k=1 engine: phi(n) = n - 1 impossible for squarefree n with >= 2 prime factors. -/
lemma engine {n : ℕ} (hn : 2 ≤ n) (hsq : Squarefree n) (hc : 2 ≤ n.primeFactors.card)
    (he : Nat.totient n = n - 1) : False := by
  have hφ : Nat.totient n = ∏ p ∈ n.primeFactors, (p - 1) :=
    totient_eq_prod_pred_of_squarefree (by omega) hsq
  have hprod : ∏ p ∈ n.primeFactors, p = n := prod_primeFactors_eq hsq
  have hlt : ∏ p ∈ n.primeFactors, (p - 1) < n - 1 := by
    have h1 := prod_pred_lt (fun p hp => Nat.Prime.two_le (Nat.prime_of_mem_primeFactors hp)) hc
    have h2 : (∏ p ∈ n.primeFactors, p) - 1 = n - 1 := by rw [hprod]
    omega
  omega

-- ==== t375: ratio-bound machinery (standalone copy with clean axiom gate:
-- .oma/scratch/t375_ratio.lean; inlined here for the single-file kit) ====


/-- j-th base odd prime >= 3 (j < 13); 0 for j >= 13. -/
def b3f : ℕ → ℕ
  | 0 => 3 | 1 => 5 | 2 => 7 | 3 => 11 | 4 => 13 | 5 => 17 | 6 => 19 | 7 => 23
  | 8 => 29 | 9 => 31 | 10 => 37 | 11 => 41 | 12 => 43 | _ => 0

/-- j-th base odd prime >= 5 (j < 13); 0 for j >= 13. -/
def b5f : ℕ → ℕ
  | 0 => 5 | 1 => 7 | 2 => 11 | 3 => 13 | 4 => 17 | 5 => 19 | 6 => 23 | 7 => 29
  | 8 => 31 | 9 => 37 | 10 => 41 | 11 => 43 | 12 => 47 | _ => 0

/-- Base-prime-list package: `f` enumerates the first 13 base odd primes >= `lo`;
    `hcomplete`: every odd prime p >= lo below `f j` occurs in the prefix
    `image f (range j)`; `hpos`: all 13 values are >= 2. -/
structure BaseList where
  f : ℕ → ℕ
  lo : ℕ
  hpos : ∀ i < 13, 2 ≤ f i
  hcomplete : ∀ {p j : ℕ}, lo ≤ p → p.Prime → p % 2 = 1 → j < 13 →
    p < f j → p ∈ Finset.image f (Finset.range j)

lemma base3_complete : ∀ {p j : ℕ}, 3 ≤ p → p.Prime → p % 2 = 1 → j < 13 →
    p < b3f j → p ∈ Finset.image b3f (Finset.range j) := by
  intro p j hp3 hpp hpo hj hlt
  interval_cases j
  all_goals first
    | (simp only [b3f] at hlt; omega)
    | (simp only [b3f] at hlt; interval_cases p
       <;> revert hp3 hpp hpo hlt <;> decide)

lemma base5_complete : ∀ {p j : ℕ}, 5 ≤ p → p.Prime → p % 2 = 1 → j < 13 →
    p < b5f j → p ∈ Finset.image b5f (Finset.range j) := by
  intro p j hp5 hpp hpo hj hlt
  interval_cases j
  all_goals first
    | (simp only [b5f] at hlt; omega)
    | (simp only [b5f] at hlt; interval_cases p
       <;> revert hp5 hpp hpo hlt <;> decide)

def base3 : BaseList :=
  { f := b3f, lo := 3,
    hpos := by intro i hi; interval_cases i <;> decide,
    hcomplete := base3_complete }

def base5 : BaseList :=
  { f := b5f, lo := 5,
    hpos := by intro i hi; interval_cases i <;> decide,
    hcomplete := base5_complete }

-- exact rational worst-case bounds, kernel-checked by `decide`

lemma b3_bound : ∀ m ≤ 13, (∏ i ∈ Finset.range m, b3f i)
    < 4 * (∏ i ∈ Finset.range m, (b3f i - 1)) := by
  intro m hm; interval_cases m <;> decide

lemma b5_bound3 : ∀ m ≤ 13, (∏ i ∈ Finset.range m, b5f i)
    < 3 * (∏ i ∈ Finset.range m, (b5f i - 1)) := by
  intro m hm; interval_cases m <;> decide

lemma b5_bound2 : ∀ m ≤ 6, (∏ i ∈ Finset.range m, b5f i)
    < 2 * (∏ i ∈ Finset.range m, (b5f i - 1)) := by
  intro m hm; interval_cases m <;> decide

/-- Injectivity of the sorted enumeration (via `map_rel_iff'` both directions). -/
theorem orderEmb_inj {S : Finset ℕ} {k : ℕ} (h : S.card = k) :
    Function.Injective (S.orderEmbOfFin h) := by
  intro a b hab
  have h1 : a ≤ b := (S.orderEmbOfFin h).map_rel_iff'.mp hab.le
  have h2 : b ≤ a := (S.orderEmbOfFin h).map_rel_iff'.mp hab.symm.le
  exact le_antisymm h1 h2

/-- Reindex: product over S = product over the sorted Fin-enumeration. -/
theorem prod_eq_fin_prod {S : Finset ℕ} {f : ℕ → ℕ} :
    (∏ p ∈ S, f p) = ∏ i : Fin S.card, f (S.orderEmbOfFin (rfl : S.card = S.card) i) :=
  (Finset.prod_bij (fun (i : Fin S.card) _ => S.orderEmbOfFin (rfl : S.card = S.card) i)
    (fun _ _ => Finset.orderEmbOfFin_mem S rfl _)
    (fun a _ b _ hab => orderEmb_inj rfl hab)
    (fun p hp => ⟨(S.orderIsoOfFin (rfl : S.card = S.card)).symm ⟨p, hp⟩, Finset.mem_univ _, by
      have h2 : ↑(S.orderIsoOfFin (rfl : S.card = S.card)
          ((S.orderIsoOfFin (rfl : S.card = S.card)).symm ⟨p, hp⟩)) = p :=
        congrArg Subtype.val (OrderIso.apply_symm_apply _ ⟨p, hp⟩)
      rw [Finset.coe_orderIsoOfFin_apply] at h2
      exact h2⟩)
    (fun _ _ => rfl)).symm

/-- Main domination lemma: S a Finset of odd primes >= `B.lo`, |S| <= K <= 13, and
    exact worst-case rational bound `hc` for the prefix products => prod S < c * prod (S-1). -/
lemma ratio_lt (B : BaseList) {c K : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ B.lo ≤ p ∧ p % 2 = 1)
    (hK : S.card ≤ K) (hK13 : K ≤ 13)
    (hc : ∀ m ≤ K, (∏ i ∈ Finset.range m, B.f i)
      < c * (∏ i ∈ Finset.range m, (B.f i - 1))) :
    (∏ p ∈ S, p) < c * (∏ p ∈ S, (p - 1)) := by
  classical
  have hm13 : S.card ≤ 13 := Nat.le_trans hK hK13
  set e := S.orderEmbOfFin (rfl : S.card = S.card)
  -- domination: every base prefix entry is <= the corresponding sorted element
  have hdom : ∀ i : Fin S.card, B.f i.val ≤ e i := by
    intro i
    by_contra hcon
    push Not at hcon
    have hij : i.val < S.card := i.isLt
    have hinj : Function.Injective (fun k : Fin (i.val + 1) => e (Fin.castLE (m := S.card) (by omega) k)) := by
      intro a b hab
      have hab' : e (Fin.castLE (m := S.card) (by omega) a) = e (Fin.castLE (m := S.card) (by omega) b) := hab
      have h1 : Fin.castLE (m := S.card) (by omega) a = Fin.castLE (m := S.card) (by omega) b := orderEmb_inj rfl hab'
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    have hUcard : (Finset.image (fun k : Fin (i.val + 1) => e (Fin.castLE (m := S.card) (by omega) k))
        Finset.univ).card = i.val + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hUsub : Finset.image (fun k : Fin (i.val + 1) => e (Fin.castLE (m := S.card) (by omega) k)) Finset.univ
        ⊆ (Finset.Iio (B.f i.val)).filter (fun p => p.Prime ∧ B.lo ≤ p ∧ p % 2 = 1) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Iio]
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hp
      refine ⟨?_, hS _ (Finset.orderEmbOfFin_mem S rfl _)⟩
      have hle : e (Fin.castLE (m := S.card) (by omega) k) ≤ e i :=
        e.monotone (Fin.le_def.mpr (by have := k.isLt; simp only [Fin.val_castLE]; omega))
      exact hle.trans_lt hcon
    have hsub2 : (Finset.Iio (B.f i.val)).filter (fun p => p.Prime ∧ B.lo ≤ p ∧ p % 2 = 1)
        ⊆ Finset.image B.f (Finset.range i.val) := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_Iio] at hp
      exact B.hcomplete hp.2.2.1 hp.2.1 hp.2.2.2 (Nat.lt_of_lt_of_le i.isLt hm13) hp.1
    have : i.val + 1 ≤ i.val :=
      calc i.val + 1 = (Finset.image (fun k : Fin (i.val + 1) => e (Fin.castLE (m := S.card) (by omega) k))
          Finset.univ).card := hUcard.symm
        _ ≤ ((Finset.Iio (B.f i.val)).filter (fun p => p.Prime ∧ B.lo ≤ p ∧ p % 2 = 1)).card :=
          Finset.card_le_card hUsub
        _ ≤ (Finset.image B.f (Finset.range i.val)).card := Finset.card_le_card hsub2
        _ ≤ (Finset.range i.val).card := Finset.card_image_le
        _ = i.val := Finset.card_range _
    omega
  -- coordinatewise cross-multiplied inequality
  have hcoord : ∀ i : Fin S.card, e i * (B.f i.val - 1) ≤ (e i - 1) * B.f i.val := by
    intro i
    have hL : B.f i.val ≤ e i := hdom i
    have hL2 : 2 ≤ B.f i.val := B.hpos i.val (Nat.lt_of_lt_of_le i.isLt hm13)
    have h1 : e i * (B.f i.val - 1) = e i * B.f i.val - e i := by
      rw [Nat.mul_sub, Nat.mul_one]
    have h2 : (e i - 1) * B.f i.val = e i * B.f i.val - B.f i.val := by
      rw [Nat.sub_mul, Nat.one_mul]
    rw [h1, h2]
    exact Nat.sub_le_sub_left hL _
  -- split products and apply coordinatewise bound
  have hsplit : (∏ i : Fin S.card, e i) * (∏ i : Fin S.card, (B.f i.val - 1))
      ≤ (∏ i : Fin S.card, (e i - 1)) * (∏ i : Fin S.card, B.f i.val) := by
    simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => hcoord i)
  -- bridge to range products and apply the exact rational bound
  have hN : (∏ i : Fin S.card, B.f i.val) = ∏ i ∈ Finset.range S.card, B.f i :=
    Fin.prod_univ_eq_prod_range B.f S.card
  have hD : (∏ i : Fin S.card, (B.f i.val - 1)) = ∏ i ∈ Finset.range S.card, (B.f i - 1) :=
    Fin.prod_univ_eq_prod_range (fun i => B.f i - 1) S.card
  have hNlt : (∏ i : Fin S.card, B.f i.val) < c * (∏ i : Fin S.card, (B.f i.val - 1)) := by
    rw [hN, hD]; exact hc S.card hK
  have hDpos : 0 < ∏ i : Fin S.card, (B.f i.val - 1) :=
    Finset.prod_pos (fun i _ => by
      have := B.hpos i.val (Nat.lt_of_lt_of_le i.isLt hm13); omega)
  have hB1' : 0 < ∏ p ∈ S, (p - 1) := by
    have h1e : 1 ≤ ∏ p ∈ S, (p - 1) := Finset.one_le_prod' (fun p hp => by
      have := (hS p hp).1.two_le; omega)
    omega
  -- assemble and cancel the positive factor D
  have hmain : (∏ p ∈ S, p) * (∏ i : Fin S.card, (B.f i.val - 1))
      < (c * ∏ p ∈ S, (p - 1)) * (∏ i : Fin S.card, (B.f i.val - 1)) := by
    calc (∏ p ∈ S, p) * (∏ i : Fin S.card, (B.f i.val - 1))
        = (∏ i : Fin S.card, e i) * (∏ i : Fin S.card, (B.f i.val - 1)) := by
          congr 1; exact prod_eq_fin_prod (f := fun p => p)
      _ ≤ (∏ i : Fin S.card, (e i - 1)) * (∏ i : Fin S.card, B.f i.val) := hsplit
      _ = (∏ p ∈ S, (p - 1)) * (∏ i : Fin S.card, B.f i.val) := by
          congr 1; exact (prod_eq_fin_prod (f := fun p => p - 1)).symm
      _ < (∏ p ∈ S, (p - 1)) * (c * ∏ i : Fin S.card, (B.f i.val - 1)) :=
          Nat.mul_lt_mul_of_pos_left hNlt hB1'
      _ = (c * ∏ p ∈ S, (p - 1)) * (∏ i : Fin S.card, (B.f i.val - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmain

/-- H1 skeleton: 4 <= omega <= 13, odd squarefree composite => (n-1) % phi(n) != 0.
    t376 state: totient identities PROVED, engine PROVED, Band-A mod-3 sieve
    PROVED, all three exact-ratio bounds PROVED (t375 domination machinery inlined
    above). The single remaining documented sorry: Band-C k=2 (Cohen-Hagis 1980). -/
lemma h1_skeleton (n : ℕ) (hn3 : 3 ≤ n) (ho : Odd n) (hnp : ¬ n.Prime) (hsq : Squarefree n)
    (hc4 : 4 ≤ n.primeFactors.card) (hc13 : n.primeFactors.card ≤ 13) :
    (n - 1) % Nat.totient n ≠ 0 := by
  intro hmod
  have hdvd : Nat.totient n ∣ n - 1 := Nat.dvd_of_mod_eq_zero hmod
  have engine' : Nat.totient n = n - 1 → False := engine (by omega) hsq (by omega)
  obtain ⟨k, hk⟩ := hdvd
  have hφpos : 0 < Nat.totient n := Nat.totient_pos.mpr (by omega)
  have kpos : 1 ≤ k := by
    by_contra h; push Not at h
    have : k = 0 := by omega
    subst this; simp at hk; omega
  by_cases h3 : 3 ∣ n
  · -- BAND A (3 | n)
    have sieved : k % 3 = 1 := bandA_sieve hn3 hsq h3 (by rw [hk, mul_comm])
    have hoddn : n % 2 = 1 := by rcases ho with ⟨t, ht⟩; omega
    have hSodd : ∀ p ∈ n.primeFactors, p.Prime ∧ 3 ≤ p ∧ p % 2 = 1 := by
      intro p hp
      have hpri : p.Prime := Nat.prime_of_mem_primeFactors hp
      rcases hpri.eq_two_or_odd with h2 | hoddp
      · exfalso
        have h2n : 2 ∣ n := by rw [← h2]; exact (Nat.mem_primeFactors.mp hp).2.1
        omega
      · exact ⟨hpri, by have := hpri.two_le; omega, hoddp⟩
    have kbnd : n < 4 * Nat.totient n := by
      calc n = ∏ p ∈ n.primeFactors, p := (prod_primeFactors_eq hsq).symm
        _ < 4 * (∏ p ∈ n.primeFactors, (p - 1)) :=
          ratio_lt base3 hSodd hc13 (by omega) b3_bound
        _ = 4 * Nat.totient n := by
          rw [totient_eq_prod_pred_of_squarefree (by omega) hsq]
    have klt4 : k < 4 := by
      by_contra hkc; push Not at hkc
      have h4 : 4 * Nat.totient n ≤ k * Nat.totient n := by gcongr
      have h5 : n - 1 ≥ 4 * Nat.totient n := by rw [hk, mul_comm]; exact h4
      omega
    have k1 : k = 1 := by omega
    exact engine' (by rw [hk, k1]; simp)
  · -- BANDS B/C (3 not| n)
    have hoddn : n % 2 = 1 := by rcases ho with ⟨t, ht⟩; omega
    have hS5 : ∀ p ∈ n.primeFactors, p.Prime ∧ 5 ≤ p ∧ p % 2 = 1 := by
      intro p hp
      have hpri : p.Prime := Nat.prime_of_mem_primeFactors hp
      rcases hpri.eq_two_or_odd with h2 | hoddp
      · exfalso
        have h2n : 2 ∣ n := by rw [← h2]; exact (Nat.mem_primeFactors.mp hp).2.1
        omega
      · have hne3 : p ≠ 3 := by
          intro h3p
          exact h3 (by rw [← h3p]; exact (Nat.mem_primeFactors.mp hp).2.1)
        exact ⟨hpri, by have := hpri.two_le; omega, hoddp⟩
    have kbnd3 : n < 3 * Nat.totient n := by
      calc n = ∏ p ∈ n.primeFactors, p := (prod_primeFactors_eq hsq).symm
        _ < 3 * (∏ p ∈ n.primeFactors, (p - 1)) :=
          ratio_lt base5 hS5 hc13 (by omega) b5_bound3
        _ = 3 * Nat.totient n := by
          rw [totient_eq_prod_pred_of_squarefree (by omega) hsq]
    have klt3 : k < 3 := by
      by_contra hkc; push Not at hkc
      have h3' : 3 * Nat.totient n ≤ k * Nat.totient n := by gcongr
      have h5 : n - 1 ≥ 3 * Nat.totient n := by rw [hk, mul_comm]; exact h3'
      omega
    by_cases hc6 : n.primeFactors.card ≤ 6
    · -- BAND B (3 not| n, w <= 6)
      have kbnd2 : n < 2 * Nat.totient n := by
        calc n = ∏ p ∈ n.primeFactors, p := (prod_primeFactors_eq hsq).symm
          _ < 2 * (∏ p ∈ n.primeFactors, (p - 1)) :=
            ratio_lt base5 hS5 hc6 (by omega) b5_bound2
          _ = 2 * Nat.totient n := by
            rw [totient_eq_prod_pred_of_squarefree (by omega) hsq]
      have klt2 : k < 2 := by
        by_contra hkc; push Not at hkc
        have h2' : 2 * Nat.totient n ≤ k * Nat.totient n := by gcongr
        have h5 : n - 1 ≥ 2 * Nat.totient n := by rw [hk, mul_comm]; exact h2'
        omega
      have k1 : k = 1 := by omega
      exact engine' (by rw [hk, k1]; simp)
    · -- BAND C (3 not| n, 7 <= w <= 13): k in {1,2}; k=1 dead; k=2 = literature band
      have : k = 1 ∨ k = 2 := by omega
      rcases this with h1 | h2
      · exact engine' (by rw [hk, h1]; simp)
      · -- k=2: n = 2*phi(n)+1 — ruled out by Cohen-Hagis 1980 (omega >= 14 for any
        -- solution); open-access route: BCF 2011 finite CRT case analysis. See header.
        sorry

end OMA.LehmerH1Kit
