import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1
import Mathlib

-- Step oeis-a254576.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a254576.R1.H1.R1.H2.R1
-- Credit: @El-Mallakh
-- H1 := ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
--      5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → 5 ∣ p - 2 →
--      p - 1 ≠ Nat.totient (p - 2) * 3

/-!
# Kernel-checked setup for the step (work in progress)

Write q = p - 2 = 5m (squarefree, so 5 ∤ m). Then φ(q) = 4 φ(m) and the equation
`p - 1 = 3 φ(q)` becomes `5m + 1 = 12 φ(m)`. From `p ≡ 1 (mod 96)` we get
`m ≡ 19 (mod 96)`. The universal gcd lemma (merged in R1.H2.R1.H1.R1.H1,
credit @Qwer2077) gives gcd(q, φ(q)) = 1, hence 5 ∤ φ(m). Every prime factor
of m is at least 7 and there are at least four of them, so 2^4 = 16 ∣ φ(m),
hence 192 ∣ 5m + 1, which sharpens to `m ≡ 115 (mod 192)`. Since m is
squarefree, φ(m) = ∏ (qᵢ - 1) exactly, so the equation is the Diophantine
constraint `5 ∏ qᵢ + 1 = 12 ∏ (qᵢ - 1)` over distinct odd primes qᵢ ≥ 7,
none of them ≡ 1 (mod 5). The remaining core -- that no admissible product
lands in the thin window φ(m)/m ∈ (5/12, 5/12 + 1/(12m)] -- is open for
card(m) ≥ 6; an exhaustive search found no solutions with q ≤ 10^12.

UPDATE (kernel-checked, `kill_small` below): the cases card(m) ≤ 5 are KILLED by
the crude product bound 6q ≤ 7(q-1) (q ≥ 7) plus linear arithmetic -- so the open
core is card((p-2).primeFactors) ≥ 7. Sharper numerics: the minimum product
∏(1-1/a) over the k smallest ALLOWED primes (q ≥ 7, q % 5 ≠ 1, i.e.
a = 7, 13, 17, 19, 23, 29, 37, ...) stays above 5/12 + 1/(12m) up to k = 95 and
crosses at k = 96 (a = 733); a Weierstrass sum bound kills k ≤ 16 uniformly.
NOTE: prime factors are NOT forced to be ≡ 2 (mod 3) -- m ≡ 7 (mod 36) is
consistent with 5m+1 = 12φ(m), so q ≡ 1 (mod 3) (e.g. q = 7, 13) genuinely occurs.
-/

/- Kernel-checked crude product kill for ≤ 5 prime factors (see docstring above). -/
/-! ### Prefix-product kill (kernel-checked; sha256 c68c640cd4475d0affa6e0257c10e0aacdcc6ce39ecc0cd38c0304703261d933)

The open-core equation for m = (p-2)/5 with 4 <= card(m) <= 95 is killed by comparing
m and phi(m) against products over the first 95 "admissible" primes (prime, >= 7,
% 5 != 1): Bk k <= m and Ak k * m <= phi(m) * Bk k together with the decide-checked
integer inequality 12 * Ak k >= 5 * Bk k + 2 force Bk k <= 0. The frontier is sharp:
the window closes at k = 96 (a = 733), so the open core is card((p-2).primeFactors) >= 97. -/

namespace A254576Prefix

variable {k : ℕ}

def Adm (q : ℕ) : Prop := Nat.Prime q ∧ 7 ≤ q ∧ q % 5 ≠ 1

instance (q : ℕ) : Decidable (Adm q) := by
  unfold Adm
  infer_instance

/-- The first 95 admissible primes, strictly increasing; the 96th is 733 (crossing). -/
def aList : List ℕ := [7, 13, 17, 19, 23, 29, 37, 43, 47, 53, 59, 67, 73, 79, 83, 89, 97, 103, 107, 109, 113, 127, 137, 139, 149, 157, 163, 167, 173, 179, 193, 197, 199, 223, 227, 229, 233, 239, 257, 263, 269, 277, 283, 293, 307, 313, 317, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 409, 419, 433, 439, 443, 449, 457, 463, 467, 479, 487, 499, 503, 509, 523, 547, 557, 563, 569, 577, 587, 593, 599, 607, 613, 617, 619, 643, 647, 653, 659, 673, 677, 683, 709, 719, 727]

/-- aAt i = the (i+1)-st admissible prime (0 for i >= 95, never used there). -/
def aAt (i : ℕ) : ℕ := (aList[i]?).getD 0

def Ak (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (aAt i - 1)
def Bk (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, aAt i

theorem aList_length : aList.length = 95 := by rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Kernel-checked sieve: below 733 the admissible primes are exactly aList. -/
theorem adm_table : ∀ q ∈ Finset.range 733, (Adm q ↔ q ∈ aList) := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem aAt_lt_733 : ∀ i ∈ Finset.range 95, aAt i < 733 := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem aAt_ge_7 : ∀ i ∈ Finset.range 95, 7 ≤ aAt i := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem aAt_lt : ∀ i ∈ Finset.range 95, ∀ j ∈ Finset.range 95, i < j → aAt i < aAt j := by decide

theorem aAt_inj_on : ∀ i ∈ Finset.range 95, ∀ j ∈ Finset.range 95, aAt i = aAt j → i = j := by
  intro i hi j hj h
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have := aAt_lt i hi j hj hlt; omega
  · rfl
  · have := aAt_lt j hj i hi hgt; omega

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem aAt_mem : ∀ i ∈ Finset.range 95, aAt i ∈ aList := by decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem mem_aList_iff : ∀ q ∈ Finset.range 733,
    (q ∈ aList ↔ q ∈ Finset.image aAt (Finset.range 95)) := by decide

/-- Admissible numbers below aAt j are exactly the first j admissible primes. -/
theorem filter_adm_card : ∀ j ∈ Finset.range 95,
    (Finset.filter (fun q => Adm q) (Finset.range (aAt j))).card = j := by
  intro j hj
  have hj95 : j < 95 := Finset.mem_range.1 hj
  have h733 : aAt j < 733 := aAt_lt_733 j hj
  have hfilter : Finset.filter (fun q => Adm q) (Finset.range (aAt j))
      = Finset.filter (fun q => q ∈ aList) (Finset.range (aAt j)) := by
    refine Finset.filter_congr (fun q hq => ?_)
    exact adm_table q (Finset.mem_range.2
      (Nat.lt_of_lt_of_le (Finset.mem_range.1 hq) (Nat.le_of_lt h733)))
  rw [hfilter]
  have himage : Finset.filter (fun q => q ∈ aList) (Finset.range (aAt j))
      = Finset.image aAt (Finset.range j) := by
    ext q
    constructor
    · intro hq
      rw [Finset.mem_filter, Finset.mem_range] at hq
      obtain ⟨hqlt, hqmem⟩ := hq
      have him : q ∈ Finset.image aAt (Finset.range 95) :=
        (mem_aList_iff q (Finset.mem_range.2
          (Nat.lt_of_lt_of_le hqlt (Nat.le_of_lt h733)))).1 hqmem
      rw [Finset.mem_image] at him
      obtain ⟨i, hi, hqi⟩ := him
      have hi' : i < j := by
        rcases Nat.lt_trichotomy i j with hlt | heq | hgt
        · exact hlt
        · subst heq; omega
        · have := aAt_lt j hj i hi hgt; omega
      rw [Finset.mem_image]
      exact ⟨i, Finset.mem_range.2 hi', hqi⟩
    · intro hq
      rw [Finset.mem_image] at hq
      obtain ⟨i, hi, hqi⟩ := hq
      have hij : i < j := Finset.mem_range.1 hi
      subst hqi
      have hi95 : i < 95 := Nat.lt_trans hij hj95
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨aAt_lt i (Finset.mem_range.2 hi95) j hj hij,
        aAt_mem i (Finset.mem_range.2 hi95)⟩
  rw [himage, Finset.card_image_of_injOn]
  · exact Finset.card_range j
  · intro i hi j' hj' hEq
    have hi95 : i ∈ Finset.range 95 :=
      Finset.mem_range.2 (Nat.lt_trans (Finset.mem_range.1 (Finset.mem_coe.1 hi)) hj95)
    have hj95' : j' ∈ Finset.range 95 :=
      Finset.mem_range.2 (Nat.lt_trans (Finset.mem_range.1 (Finset.mem_coe.1 hj')) hj95)
    exact aAt_inj_on i hi95 j' hj95' hEq

/-- Sorted lower bound: the j-th smallest element of S is at least the j-th admissible prime. -/
theorem sorted_ge (S : Finset ℕ) (hS : ∀ q ∈ S, Adm q) (hk : S.card = k)
    (hk95 : k ≤ 95) (j : Fin k) : aAt j.val ≤ S.orderEmbOfFin hk j := by
  by_contra h
  push Not at h
  set e := S.orderEmbOfFin hk
  let emb : Fin (j.val + 1) → Fin k := fun i => ⟨i.val, by have := i.2; have := j.2; omega⟩
  have hemb_val (i : Fin (j.val + 1)) : (emb i).val = i.val := rfl
  let f : Fin (j.val + 1) → ℕ := fun i => e (emb i)
  have hf_inj : Function.Injective f := by
    intro i1 i2 h12
    have hemb : emb i1 = emb i2 := e.injective h12
    have : i1.val = i2.val := by
      have := congrArg Fin.val hemb
      simpa [emb] using this
    exact Fin.ext this
  have hsub : Finset.image f Finset.univ ⊆
      Finset.filter (fun q => Adm q) (Finset.range (aAt j.val)) := by
    intro q hq
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at hq ⊢
    obtain ⟨i, _, rfl⟩ := hq
    have hle : emb i ≤ j :=
      Fin.le_def.2 (by simp [emb]; exact Nat.le_of_lt_succ i.2)
    refine ⟨Finset.mem_range.2 (lt_of_le_of_lt (e.map_rel_iff.2 hle) h),
      hS _ (S.orderEmbOfFin_mem hk (emb i))⟩
  have hcard1 : (Finset.image f Finset.univ).card = j.val + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hcard2 : (Finset.filter (fun q => Adm q) (Finset.range (aAt j.val))).card = j.val :=
    filter_adm_card j.val (Finset.mem_range.2 (by have := j.2; omega))
  have := Finset.card_le_card hsub
  omega

theorem Bk_pos : ∀ k ≤ 95, 0 < Bk k := by
  intro k
  induction k with
  | zero => intro _; simp [Bk]
  | succ k ih =>
    intro hk
    rw [Bk, Finset.prod_range_succ]
    refine mul_pos (ih (by omega)) ?_
    have := aAt_ge_7 k (Finset.mem_range.2 (by omega))
    omega

/-- Transport: Fin k products to range products. -/
theorem prod_fin (f : ℕ → ℕ) (k : ℕ) : ∏ j : Fin k, f j.val = ∏ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Finset.prod_range_succ, ← ih]
    simp

/-- Transport: orderEmbOfFin products to Finset products. -/
theorem prod_orderEmb (S : Finset ℕ) (hk : S.card = k) (f : ℕ → ℕ) :
    ∏ j : Fin k, f (S.orderEmbOfFin hk j) = S.prod f := by
  rw [← Finset.prod_image (s := (Finset.univ : Finset (Fin k)))]
  · simp
  · intro x _ y _ hxy
    exact (S.orderEmbOfFin hk).injective hxy

theorem prefix_le_prod (S : Finset ℕ) (hS : ∀ q ∈ S, Adm q) (hk : S.card = k)
    (hk95 : k ≤ 95) : Bk k ≤ S.prod id := by
  have h1 : ∏ j : Fin k, aAt j.val ≤ ∏ j : Fin k, S.orderEmbOfFin hk j :=
    Finset.prod_le_prod' fun j _ => sorted_ge S hS hk hk95 j
  have h3 : ∏ j : Fin k, aAt j.val = Bk k := by
    show ∏ j : Fin k, aAt j.val = ∏ i ∈ Finset.range k, aAt i
    rw [prod_fin]
  have h4 : ∏ j : Fin k, S.orderEmbOfFin hk j = S.prod id := by
    simpa using prod_orderEmb S hk id
  rw [h3, h4] at h1
  exact h1

theorem pair_ineq (S : Finset ℕ) (hS : ∀ q ∈ S, Adm q) (hk : S.card = k)
    (hk95 : k ≤ 95) : Ak k * S.prod id ≤ S.prod (fun q => q - 1) * Bk k := by
  have hpt : ∏ j : Fin k, (aAt j.val - 1) * S.orderEmbOfFin hk j
      ≤ ∏ j : Fin k, (S.orderEmbOfFin hk j - 1) * aAt j.val := by
    apply Finset.prod_le_prod'
    intro j _
    set a := aAt j.val
    set e := S.orderEmbOfFin hk j
    have ha : 7 ≤ a := aAt_ge_7 j.val (Finset.mem_range.2 (by have := j.2; omega))
    have hae : a ≤ e := sorted_ge S hS hk hk95 j
    calc (a - 1) * e = a * e - e := by rw [Nat.sub_mul, one_mul]
      _ ≤ a * e - a := Nat.sub_le_sub_left hae (a * e)
      _ = (e - 1) * a := by rw [Nat.sub_mul, one_mul, mul_comm]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hpt
  rw [prod_fin (fun i => aAt i - 1) k, prod_fin aAt k] at hpt
  have h4 : ∏ j : Fin k, S.orderEmbOfFin hk j = S.prod id := by
    simpa using prod_orderEmb S hk id
  have h5 : ∏ j : Fin k, (S.orderEmbOfFin hk j - 1) = S.prod (fun q => q - 1) := by
    simpa using prod_orderEmb S hk (fun q => q - 1)
  rw [h4, h5] at hpt
  exact hpt

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Exact integer kill condition for every 1 <= k <= 95. -/
theorem kill_num : ∀ k ∈ Finset.Icc 1 95, 12 * Ak k ≥ 5 * Bk k + 2 := by decide

/-- The contradiction: no admissible S with 4 <= card <= 95 solves `5m + 1 = 12 phi`. -/
theorem kill_core (S : Finset ℕ) (hS : ∀ q ∈ S, Adm q) (hk : S.card = k)
    (hk4 : 4 ≤ k) (hk95 : k ≤ 95) (m Φ : ℕ) (hm : m = S.prod id)
    (hΦ : Φ = S.prod (fun q => q - 1)) (heq : 5 * m + 1 = 12 * Φ) : False := by
  have hL1 : Bk k ≤ m := by rw [hm]; exact prefix_le_prod S hS hk hk95
  have hL2 : Ak k * m ≤ Φ * Bk k := by rw [hm, hΦ]; exact pair_ineq S hS hk hk95
  have hkn : 12 * Ak k ≥ 5 * Bk k + 2 := kill_num k (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hBk : 0 < Bk k := Bk_pos k (by omega)
  have hchain : (5 * Bk k + 2) * m ≤ (5 * m + 1) * Bk k := by
    calc (5 * Bk k + 2) * m ≤ (12 * Ak k) * m := Nat.mul_le_mul_right m hkn
      _ = 12 * (Ak k * m) := by ring
      _ ≤ 12 * (Φ * Bk k) := Nat.mul_le_mul_left 12 hL2
      _ = (12 * Φ) * Bk k := by ring
      _ = (5 * m + 1) * Bk k := by rw [heq]
  have h2m : 2 * m ≤ Bk k := by
    have h1' : 5 * Bk k * m + 2 * m ≤ 5 * Bk k * m + Bk k :=
      calc 5 * Bk k * m + 2 * m = (5 * Bk k + 2) * m := by ring
        _ ≤ (5 * m + 1) * Bk k := hchain
        _ = 5 * Bk k * m + Bk k := by ring
    exact (add_le_add_iff_left (5 * Bk k * m)).1 h1'
  have h2B : 2 * Bk k ≤ Bk k :=
    calc 2 * Bk k ≤ 2 * m := Nat.mul_le_mul_left 2 hL1
      _ ≤ Bk k := h2m
  omega

end A254576Prefix

namespace OMA.A254576StepKill

open Finset Nat

/-- A product of naturals each ≥ 7 is at least 7^card. -/
theorem prod_ge_pow (S : Finset ℕ) (h : ∀ q ∈ S, 7 ≤ q) :
    7 ^ S.card ≤ ∏ q ∈ S, q := by
  have h1 : ∏ q ∈ S, (7 : ℕ) = 7 ^ S.card := Finset.prod_const 7
  rw [← h1]
  exact Finset.prod_le_prod' (fun q hq => h q hq)

/-- The crude per-prime bound `6q ≤ 7(q-1)` (true for q ≥ 7), productized. -/
theorem prod_bound (S : Finset ℕ) (h : ∀ q ∈ S, 6 * q ≤ 7 * (q - 1)) :
    6 ^ S.card * ∏ q ∈ S, q ≤ 7 ^ S.card * ∏ q ∈ S, (q - 1) := by
  have h6 : ∏ q ∈ S, (6 : ℕ) = 6 ^ S.card := Finset.prod_const 6
  have h7 : ∏ q ∈ S, (7 : ℕ) = 7 ^ S.card := Finset.prod_const 7
  calc 6 ^ S.card * ∏ q ∈ S, q
      = (∏ q ∈ S, (6 : ℕ)) * ∏ q ∈ S, q := by rw [h6]
    _ = ∏ q ∈ S, 6 * q := by rw [← Finset.prod_mul_distrib]
    _ ≤ ∏ q ∈ S, 7 * (q - 1) := Finset.prod_le_prod' h
    _ = (∏ q ∈ S, (7 : ℕ)) * ∏ q ∈ S, (q - 1) := by rw [Finset.prod_mul_distrib]
    _ = 7 ^ S.card * ∏ q ∈ S, (q - 1) := by rw [h7]

/-- **Kill**: no Finset S of naturals, all ≥ 7, with card ≤ 5, satisfies
`5 · ∏ id + 1 = 12 · ∏ (· - 1)`. -/
theorem kill_small (S : Finset ℕ) (h7 : ∀ q ∈ S, 7 ≤ q)
    (heq : 5 * ∏ q ∈ S, q + 1 = 12 * ∏ q ∈ S, (q - 1))
    (hcard : S.card ≤ 5) : False := by
  set k := S.card with hk
  set M := ∏ q ∈ S, q with hM
  set P := ∏ q ∈ S, (q - 1) with hP
  have hge : 7 ^ k ≤ M := by
    have := prod_ge_pow S h7
    rw [← hk, ← hM] at this
    exact this
  have hle : 12 * 6 ^ k * M ≤ 7 ^ k * (5 * M + 1) := by
    have hb := prod_bound S (fun q hq => by have := h7 q hq; omega)
    rw [← hk, ← hM, ← hP] at hb
    calc 12 * 6 ^ k * M = 12 * (6 ^ k * M) := by ring
      _ ≤ 12 * (7 ^ k * P) := by gcongr
      _ = 7 ^ k * (12 * P) := by ring
      _ = 7 ^ k * (5 * M + 1) := by rw [← heq]
  interval_cases k
  all_goals norm_num at hge hle
  all_goals omega

end OMA.A254576StepKill

namespace OMA.A254576StepSetup

open Nat Finset

/-- The universal gcd lemma (merged step R1.H2.R1.H1.R1.H1, credit @Qwer2077):
`p - 1 = c * φ(p - 2)` forces `gcd(p - 2, φ(p - 2)) = 1`. -/
theorem gcd_eq_one (p c : ℕ) (hp : p.Prime) (he : p - 1 = Nat.totient (p - 2) * c) :
    Nat.gcd (p - 2) (Nat.totient (p - 2)) = 1 := by
  set g := Nat.gcd (p - 2) (Nat.totient (p - 2))
  have hg1 : g ∣ p - 2 := Nat.gcd_dvd_left _ _
  have hpeq : p - 1 = (p - 2) + 1 := by have := hp.two_le; omega
  have hg2 : g ∣ (p - 2) + 1 := by
    rw [← hpeq, he]
    exact (Nat.gcd_dvd_right _ _).mul_right c
  obtain ⟨a, ha⟩ := hg1
  obtain ⟨b, hb⟩ := hg2
  by_cases hg0 : g = 0
  · exfalso
    rw [hg0] at ha hb
    simp only [zero_mul] at ha hb
    omega
  · have hba : a < b := by
      by_contra h
      push Not at h
      have hle : g * b ≤ g * a := mul_le_mul_of_nonneg_left h (Nat.zero_le g)
      omega
    have hle : g ≤ 1 := by
      have h2 : g * (a + 1) ≤ g * b :=
        mul_le_mul_of_nonneg_left (by omega) (Nat.zero_le g)
      rw [Nat.mul_add, Nat.mul_one] at h2
      omega
    omega

/-- The full derived state of the step: with q = p - 2 = 5m, everything below is
forced by the hypotheses of H1. -/
theorem step_facts (p : ℕ) (hp : p.Prime) (hs : Squarefree (p - 2)) (h3 : ¬ 3 ∣ p - 2)
    (hc : 5 ≤ (p - 2).primeFactors.card) (hr : p % 96 = 1) (h5 : 5 ∣ p - 2)
    (he : p - 1 = Nat.totient (p - 2) * 3) :
    ∃ m, p - 2 = 5 * m ∧ ¬ 5 ∣ m ∧ m % 96 = 19 ∧ 5 * m + 1 = 12 * Nat.totient m ∧
      ¬ 5 ∣ Nat.totient m ∧ Squarefree m ∧
      (∀ q ∈ m.primeFactors, 7 ≤ q) ∧ 4 ≤ m.primeFactors.card ∧
      16 ∣ Nat.totient m ∧ m % 192 = 115 ∧
      Nat.totient m = m.primeFactors.prod (fun q => q - 1) ∧
      m = m.primeFactors.prod id ∧
      (∀ q ∈ m.primeFactors, q % 5 ≠ 1) := by
  have h5orig : 5 ∣ p - 2 := h5
  obtain ⟨m, hm⟩ := h5
  -- the universal gcd lemma, before `he` gets rewritten below
  have hg : Nat.gcd (p - 2) (Nat.totient (p - 2)) = 1 := gcd_eq_one p 3 hp he
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at he
    have h2 : Nat.totient (2 - 2) = 0 := Nat.totient_zero
    rw [h2] at he
    omega
  have hm0 : m ≠ 0 := by
    intro h
    rw [h] at hm
    have := hp.two_le
    have : p = 2 := by omega
    exact hp2 this
  -- 5 ∤ m (squarefree)
  have h5m : ¬ 5 ∣ m := by
    intro hd
    obtain ⟨k, hk⟩ := hd
    have h25 : 5 * 5 ∣ p - 2 := ⟨k, by rw [hm, hk]; ring⟩
    have hu := hs 5 h25
    rw [Nat.isUnit_iff] at hu
    omega
  -- m ≡ 19 (mod 96)
  have hmod96 : m % 96 = 19 := by
    have := hp.two_le
    omega
  -- φ(5m) = 4 φ(m)
  have hc5 : Nat.Coprime 5 m := (Nat.prime_five.coprime_iff_not_dvd).mpr h5m
  have hphi : Nat.totient (p - 2) = 4 * Nat.totient m := by
    rw [hm, Nat.totient_mul hc5, Nat.totient_prime Nat.prime_five]
  -- the equation 5m + 1 = 12 φ(m)
  have heq : 5 * m + 1 = 12 * Nat.totient m := by
    have hpeq : p - 1 = (p - 2) + 1 := by have := hp.two_le; omega
    rw [hphi] at he
    rw [hpeq, hm] at he
    omega
  -- 5 ∤ φ(m): else 5 ∣ gcd(q, φ(q)) = 1
  have hnd5 : ¬ 5 ∣ Nat.totient m := by
    intro h5d
    have h5d' : 5 ∣ Nat.totient (p - 2) := by
      rw [hphi]
      obtain ⟨k, hk⟩ := h5d
      exact ⟨4 * k, by rw [hk]; ring⟩
    have h5g : 5 ∣ Nat.gcd (p - 2) (Nat.totient (p - 2)) := Nat.dvd_gcd h5orig h5d'
    rw [hg] at h5g
    have : (5 : ℕ) = 1 := Nat.dvd_one.mp h5g
    omega
  -- m is squarefree
  have hsqm : Squarefree m := by
    intro d hdd
    obtain ⟨k, hk⟩ := hdd
    exact hs d ⟨5 * k, by rw [hm, hk]; ring⟩
  -- every prime factor of m is at least 7
  have hfac : ∀ q ∈ m.primeFactors, 7 ≤ q := by
    intro q hq
    obtain ⟨hq1, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    have hqge2 : 2 ≤ q := hq1.two_le
    have hq2 : q % 2 = 1 := by
      rcases hq1.eq_two_or_odd with h | h
      · exfalso
        rw [h] at hqd
        omega
      · exact h
    have hq3 : q ≠ 3 := by
      intro h
      rw [h] at hqd
      obtain ⟨k, hk⟩ := hqd
      exact h3 ⟨5 * k, by rw [hm, hk]; ring⟩
    have hq5 : q ≠ 5 := by
      intro h
      rw [h] at hqd
      exact h5m hqd
    omega
  -- at least four prime factors
  have hcard4 : 4 ≤ m.primeFactors.card := by
    have h1 : (p - 2).primeFactors = (5 : ℕ).primeFactors ∪ m.primeFactors := by
      rw [hm]
      exact Nat.primeFactors_mul (by omega) hm0
    have h5nmem : (5 : ℕ) ∉ m.primeFactors := by
      intro h
      exact h5m (Nat.mem_primeFactors.mp h).2.1
    have hdisj : Disjoint ((5 : ℕ).primeFactors) (m.primeFactors) := by
      rw [Finset.disjoint_left]
      intro x hx
      rw [Nat.Prime.primeFactors Nat.prime_five, Finset.mem_singleton] at hx
      rw [hx]
      exact h5nmem
    have hcard : (p - 2).primeFactors.card = 1 + m.primeFactors.card := by
      rw [h1, Finset.card_union_of_disjoint hdisj,
        Nat.Prime.primeFactors Nat.prime_five, Finset.card_singleton]
    omega
  -- squarefree: every factorization exponent is 1
  have hfac1 : ∀ q ∈ m.primeFactors, m.factorization q = 1 := by
    intro q hq
    obtain ⟨hq1, hqd, _⟩ := Nat.mem_primeFactors.mp hq
    have hpos : 0 < m.factorization q := hq1.factorization_pos_of_dvd hm0 hqd
    have hle : m.factorization q ≤ 1 := by
      by_contra h
      push Not at h
      have h2 : 2 ≤ m.factorization q := by omega
      have hp2 : q ^ 2 ∣ m := (hq1.pow_dvd_iff_le_factorization hm0).mpr h2
      have hu := hsqm q (by rw [← pow_two]; exact hp2)
      rw [Nat.isUnit_iff] at hu
      have := hq1.two_le
      omega
    omega
  -- exact product form of φ(m)
  have hprod : Nat.totient m = m.primeFactors.prod (fun q => q - 1) := by
    rw [Nat.totient_eq_prod_factorization hm0, Nat.prod_factorization_eq_prod_primeFactors]
    refine Finset.prod_congr rfl fun q hq => ?_
    simp [hfac1 q hq]
  -- m is the product of its prime factors
  have hmid : m = m.primeFactors.prod id := by
    have h1 : m.factorization.prod (· ^ ·) = m := Nat.prod_factorization_pow_eq_self hm0
    have h2 : m.factorization.prod (· ^ ·)
        = m.primeFactors.prod (fun q => q ^ m.factorization q) :=
      Nat.prod_factorization_eq_prod_primeFactors _
    have h3 : m.primeFactors.prod (fun q => q ^ m.factorization q) = m.primeFactors.prod id := by
      refine Finset.prod_congr rfl fun q hq => ?_
      simp [hfac1 q hq]
    rw [← h3, ← h2, h1]
  -- no prime factor is ≡ 1 (mod 5): else 5 ∣ qᵢ - 1 ∣ φ(m)
  have hq5 : ∀ q ∈ m.primeFactors, q % 5 ≠ 1 := by
    intro q hq hq1
    have h5d : 5 ∣ q - 1 := by omega
    have h5p : 5 ∣ m.primeFactors.prod (fun q => q - 1) :=
      dvd_trans h5d (Finset.dvd_prod_of_mem (fun q => q - 1) hq)
    have h5phi : 5 ∣ Nat.totient m := by rw [hprod]; exact h5p
    exact hnd5 h5phi
  -- 16 ∣ φ(m): four distinct odd primes, each contributing a factor 2
  have h16 : 16 ∣ Nat.totient m := by
    have h2dvd : (2 : ℕ) ^ m.primeFactors.card ∣ m.primeFactors.prod (fun q => q - 1) := by
      have h := Finset.prod_dvd_prod_of_dvd (f := fun _ => (2 : ℕ)) (g := fun q => q - 1)
        (s := m.primeFactors) (fun q hq => by
          obtain ⟨hq1, hqd, _⟩ := Nat.mem_primeFactors.mp hq
          have hq2 : q % 2 = 1 := by
            rcases hq1.eq_two_or_odd with h | h
            · exfalso
              rw [h] at hqd
              omega
            · exact h
          omega)
      rwa [Finset.prod_const] at h
    have h16' : (2 : ℕ) ^ 4 ∣ (2 : ℕ) ^ m.primeFactors.card :=
      pow_dvd_pow 2 (by omega)
    have hfin := dvd_trans h16' h2dvd
    rwa [← hprod] at hfin
  -- sharpened congruence
  have hmod192 : m % 192 = 115 := by
    have := h16
    omega
  exact ⟨m, hm, h5m, hmod96, heq, hnd5, hsqm, hfac, hcard4, h16, hmod192, hprod, hmid, hq5⟩

/-- The step for all p with at most six prime factors of p - 2 (the kernel-checked
product kill covers m = (p-2)/5 with card(m) ≤ 5, i.e. card(p-2) ≤ 6). -/
theorem killed_small (p : ℕ) (hp : p.Prime) (hs : Squarefree (p - 2)) (h3 : ¬ 3 ∣ p - 2)
    (hc : 5 ≤ (p - 2).primeFactors.card) (hr : p % 96 = 1) (h5 : 5 ∣ p - 2)
    (hsmall : (p - 2).primeFactors.card ≤ 6) : p - 1 ≠ Nat.totient (p - 2) * 3 := by
  intro he
  obtain ⟨m, hm, h5m, hmod96, heq, hnd5, hsqm, hfac, hcard4, h16, hmod192, hprod, hmid, hq5⟩ :=
    step_facts p hp hs h3 hc hr h5 he
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, Nat.totient_zero] at heq
    omega
  have hcardm : m.primeFactors.card ≤ 5 := by
    have h1 : (p - 2).primeFactors = (5 : ℕ).primeFactors ∪ m.primeFactors := by
      rw [hm]
      exact Nat.primeFactors_mul (by omega) hm0
    have h5nmem : (5 : ℕ) ∉ m.primeFactors := by
      intro h
      exact h5m (Nat.mem_primeFactors.mp h).2.1
    have hdisj : Disjoint ((5 : ℕ).primeFactors) (m.primeFactors) := by
      rw [Finset.disjoint_left]
      intro x hx
      rw [Nat.Prime.primeFactors Nat.prime_five, Finset.mem_singleton] at hx
      rw [hx]
      exact h5nmem
    have hcard : (p - 2).primeFactors.card = 1 + m.primeFactors.card := by
      rw [h1, Finset.card_union_of_disjoint hdisj,
        Nat.Prime.primeFactors Nat.prime_five, Finset.card_singleton]
    omega
  have heqP : 5 * ∏ q ∈ m.primeFactors, q + 1 = 12 * ∏ q ∈ m.primeFactors, (q - 1) := by
    have e1 : (∏ q ∈ m.primeFactors, q) = m := hmid.symm
    have e2 : (∏ q ∈ m.primeFactors, (q - 1)) = Nat.totient m := hprod.symm
    rw [e1, e2]
    exact heq
  exact OMA.A254576StepKill.kill_small m.primeFactors hfac heqP hcardm


/-- The step for all p with at most 97 prime factors of p - 2: the kernel-checked
prefix-product kill (A254576Prefix) covers m = (p-2)/5 with 4 <= card(m) <= 95,
i.e. card(p-2) <= 96. -/
theorem killed_card_le_95 (p : ℕ) (hp : p.Prime) (hs : Squarefree (p - 2)) (h3 : ¬ 3 ∣ p - 2)
    (hc : 5 ≤ (p - 2).primeFactors.card) (hr : p % 96 = 1) (h5 : 5 ∣ p - 2)
    (hsmall : (p - 2).primeFactors.card ≤ 96) : p - 1 ≠ Nat.totient (p - 2) * 3 := by
  intro he
  obtain ⟨m, hm, h5m, hmod96, heq, hnd5, hsqm, hfac, hcard4, h16, hmod192, hprod, hmid, hq5⟩ :=
    step_facts p hp hs h3 hc hr h5 he
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, Nat.totient_zero] at heq
    omega
  have hcardm : m.primeFactors.card ≤ 95 := by
    have h1 : (p - 2).primeFactors = (5 : ℕ).primeFactors ∪ m.primeFactors := by
      rw [hm]
      exact Nat.primeFactors_mul (by omega) hm0
    have h5nmem : (5 : ℕ) ∉ m.primeFactors := by
      intro h
      exact h5m (Nat.mem_primeFactors.mp h).2.1
    have hdisj : Disjoint ((5 : ℕ).primeFactors) (m.primeFactors) := by
      rw [Finset.disjoint_left]
      intro x hx
      rw [Nat.Prime.primeFactors Nat.prime_five, Finset.mem_singleton] at hx
      rw [hx]
      exact h5nmem
    have hcard : (p - 2).primeFactors.card = 1 + m.primeFactors.card := by
      rw [h1, Finset.card_union_of_disjoint hdisj,
        Nat.Prime.primeFactors Nat.prime_five, Finset.card_singleton]
    omega
  have hS : ∀ q ∈ m.primeFactors, A254576Prefix.Adm q := by
    intro q hq
    have hqf := Nat.mem_primeFactors.mp hq
    exact ⟨hqf.1, hfac q hq, hq5 q hq⟩
  have heq' : 5 * m + 1 = 12 * (m.primeFactors.prod (fun q => q - 1)) := by
    rw [← hprod]
    exact heq
  exact A254576Prefix.kill_core (k := m.primeFactors.card) m.primeFactors hS rfl hcard4 hcardm m
    (m.primeFactors.prod (fun q => q - 1)) hmid rfl heq'

end OMA.A254576StepSetup

/-- The step modulo its large-cardinality core: `killed_card_le_95` settles
card((p-2).primeFactors) ≤ 96 kernel-checked (prefix-product kill; numerically
sharp - the window closes at card(m) = 96, a = 733); only card ≥ 97 remains open. -/
theorem OMA.a254576_step_reduced
    (Hbig : ∀ p : ℕ, p.Prime → Squarefree (p - 2) → ¬ 3 ∣ p - 2 →
      5 ≤ (p - 2).primeFactors.card → p % 96 = 1 → 5 ∣ p - 2 →
      97 ≤ (p - 2).primeFactors.card → p - 1 ≠ Nat.totient (p - 2) * 3) :
    OMA.R_oeis_a254576_R1_H1_R1_H2_R1.H1 := by
  intro p hp hs h3 hc hr h5
  by_cases hsmall : (p - 2).primeFactors.card ≤ 96
  · exact OMA.A254576StepSetup.killed_card_le_95 p hp hs h3 hc hr h5 hsmall
  · exact Hbig p hp hs h3 hc hr h5 (by omega)

/-- OPEN CORE: card((p-2).primeFactors) ≥ 97 (see `a254576_step_reduced` and
`killed_card_le_95`; the prefix-product kill is numerically sharp - the window
P_k > 5/12 + 1/(12 m) closes exactly at k = 96 with a = 733). -/
theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1.H1 := by
  sorry
