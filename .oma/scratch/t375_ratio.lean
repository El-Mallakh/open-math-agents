-- t375: exact-ratio bounds for the Lehmer-H1 three bands via first-m-odd-primes
-- domination (exchange argument), for oeis-a215486.R1.H2.R1.H2.R1.H1.
--
-- MATHEMATICAL RECORD: For a Finset S of odd primes (each >= lo in {3,5}) with
-- |S| = m <= 13, the ratio prod_{p in S} p/(p-1) is maximized when S consists of
-- the m smallest such primes. Exchange argument: the j-th smallest element s_j of
-- S satisfies s_j >= L_j (L = base list of first 13 odd primes >= lo), else
-- s_0..s_j would be j+1 distinct odd primes < L_j while only the j prefix entries
-- L_0..L_{j-1} are (formalized as BaseList.hcomplete + a card counting clash).
-- Cross-multiplied coordinatewise: s_j*(L_j-1) <= (s_j-1)*L_j from s_j >= L_j.
-- Exact rational worst cases (verified): base3 (3..43), m=13:
-- 5663533044013/1605264998400 ~= 3.528 < 4 (Band A); base5 (5..47), m=13:
-- ~= 2.4032 < 3 (bands B/C outer); base5, m=6: 323323/165888 ~= 1.9490 < 2 (Band B;
-- m=7 gives 2.0376 > 2, which is exactly why Band B stops at omega=6).

import Mathlib

namespace OMA.LehmerRatio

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

#print axioms OMA.LehmerRatio.ratio_lt
#print axioms OMA.LehmerRatio.b3_bound
#print axioms OMA.LehmerRatio.b5_bound3
#print axioms OMA.LehmerRatio.b5_bound2
#print axioms OMA.LehmerRatio.base3
#print axioms OMA.LehmerRatio.base5

end OMA.LehmerRatio
