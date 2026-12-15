import Mathlib

/-! # t258 rigidity toolkit: omega(x) >= 49 for solutions of x+1 = 3*phi(x).
Hardcoded first-49-primes list, greedy product G (structural recursion so the
kernel can compute it), gap certificates, minimality/order lemmas, master
bound prod_ge_G, exact numeric comparison G 48 > 8/21. -/

namespace OMA.A254576RigidityT258

/-- The first 49 primes >= 7 (7 .. 239). -/
def primeList49 : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239]

@[simp] lemma primeList49_length : primeList49.length = 49 := by rfl

lemma primeList49_pairwise : primeList49.Pairwise (· < ·) := by decide

lemma primeList49_ge7 : ∀ q ∈ primeList49, 7 ≤ q := by decide

/-! ## Order facts (getElem level) -/

lemma pairwise_getElem_lt : ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ (i j : ℕ)
    (hi : i < l.length) (hj : j < l.length), i < j → l[i]'hi < l[j]'hj := by
  intro l
  induction l with
  | nil =>
      intro hp i j hi hj hij
      exact absurd hi (by simp)
  | cons a l ih =>
      intro hp i j hi hj hij
      simp only [List.length_cons] at hi hj
      have hhead : ∀ b ∈ l, a < b := (List.pairwise_cons.mp hp).1
      have hptail : l.Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
      rcases i with _ | i'
      · rcases j with _ | j'
        · omega
        · have hget : (a :: l)[j' + 1] = l[j']'(by omega) :=
            List.getElem_cons_succ a l j' (by simp only [List.length_cons]; omega)
          rw [hget]
          exact hhead (l[j']'(by omega)) (List.getElem_mem (by omega))
      · rcases j with _ | j''
        · omega
        · have h1 : (a :: l)[i' + 1] = l[i']'(by omega) :=
            List.getElem_cons_succ a l i' (by simp only [List.length_cons]; omega)
          have h2 : (a :: l)[j'' + 1] = l[j'']'(by omega) :=
            List.getElem_cons_succ a l j'' (by simp only [List.length_cons]; omega)
          rw [h1, h2]
          exact ih hptail i' j'' (by omega) (by omega) (by omega)

lemma primeList49_lt (i j : ℕ) (hi : i < 49) (hj : j < 49) (hij : i < j) :
    primeList49[i]'(by simp only [primeList49_length]; omega)
      < primeList49[j]'(by simp only [primeList49_length]; omega) :=
  pairwise_getElem_lt primeList49 primeList49_pairwise i j
    (by rw [primeList49_length]; exact hi)
    (by rw [primeList49_length]; exact hj) hij

lemma primeList49_getD_lt (i j : ℕ) (hi : i < 49) (hj : j < 49) (hij : i < j) :
    primeList49.getD i 0 < primeList49.getD j 0 := by
  have hb1 : primeList49.getD i 0
      = primeList49[i]'(by simp only [primeList49_length]; omega) :=
    List.getD_eq_getElem primeList49 0 (by simp only [primeList49_length]; omega)
  have hb2 : primeList49.getD j 0
      = primeList49[j]'(by simp only [primeList49_length]; omega) :=
    List.getD_eq_getElem primeList49 0 (by simp only [primeList49_length]; omega)
  rw [hb1, hb2]
  exact primeList49_lt i j hi hj hij

lemma getD_ge7 (i : ℕ) (hi : i < 49) : 7 ≤ primeList49.getD i 0 := by
  rcases i with _ | i'
  · exact le_rfl
  · have h0 : (7 : ℕ) = primeList49.getD 0 0 := by rfl
    rw [h0]
    exact le_of_lt (primeList49_getD_lt 0 (i' + 1) (by omega) (by omega) (by omega))

/-! ## take recursion -/

lemma take_succ' (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]'hk] := by
  induction l generalizing k with
  | nil => exact absurd hk (by simp)
  | cons a l ih =>
      match k with
      | 0 => simp
      | j + 1 =>
          have hj : j < l.length := by simpa using hk
          have h1 : (a :: l).take (j + 2) = a :: l.take (j + 1) := by simp
          have h2 : (a :: l).take (j + 1) = a :: l.take j := by simp
          have h3 : (a :: l)[j + 1] = l[j]'(by omega) :=
            List.getElem_cons_succ a l j (by simpa using hk)
          rw [h1, h2, h3, ih j hj, ← List.cons_append]

lemma take_succ'_getD (k : ℕ) (hk : k < 49) :
    primeList49.take (k + 1) = primeList49.take k ++ [primeList49.getD k 0] := by
  rw [take_succ' primeList49 k (by rw [primeList49_length]; exact hk),
    ← List.getD_eq_getElem primeList49 0 (by rw [primeList49_length]; exact hk)]

/-! ## The greedy product G (structural recursion: kernel-computable) -/

/-- The Euler factor at a prime q >= 7. -/
def f7 (q : ℕ) : ℚ := 1 - 1 / (q : ℚ)

/-- G k = prod over the first k primes >= 7 of (1 - 1/q), as an exact rational.
Defined by structural recursion so that the kernel can evaluate G at literals. -/
def G : ℕ → ℚ
  | 0 => 1
  | k + 1 => G k * f7 (primeList49.getD k 0)

lemma G_zero : G 0 = 1 := rfl

lemma G_succ (k : ℕ) : G (k + 1) = G k * f7 (primeList49.getD k 0) := rfl

lemma f7_mono (x y : ℕ) (hx : 7 ≤ x) (hxy : x ≤ y) : f7 x ≤ f7 y := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
  have hy' : (0 : ℚ) < y := by exact_mod_cast (by omega : 0 < y)
  have h : 1 / (y : ℚ) ≤ 1 / (x : ℚ) := one_div_le_one_div_of_le hx' (by exact_mod_cast hxy)
  simp only [f7]
  linarith

lemma f7_le_one_total (x : ℕ) : f7 x ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp [f7]
  · have hdiv : 1 / (x : ℚ) ≥ 0 := by
      have : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
      positivity
    simp only [f7]
    linarith

lemma f7_nonneg_total (x : ℕ) : 0 ≤ f7 x := by
  by_cases hx : x = 0
  · subst hx; simp [f7]
  · have h1x : (1 : ℚ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
    have hpos : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
    have hdiv : 1 / (x : ℚ) ≤ 1 := by
      rw [div_le_one hpos]
      exact h1x
    simp only [f7]
    linarith

lemma G_nonneg (k : ℕ) : 0 ≤ G k := by
  induction k with
  | zero => show 0 ≤ (1 : ℚ); norm_num
  | succ k ih =>
      rw [G_succ]
      exact mul_nonneg ih (f7_nonneg_total _)

lemma G_mono_step (k : ℕ) : G (k + 1) ≤ G k := by
  rw [G_succ]
  calc G k * f7 (primeList49.getD k 0)
      ≤ G k * 1 := mul_le_mul_of_nonneg_left (f7_le_one_total _) (G_nonneg k)
    _ = G k := by ring

lemma G_anti_le : ∀ (j : ℕ), j ≤ 49 → ∀ (i : ℕ), i ≤ j → G j ≤ G i := by
  intro j
  induction j with
  | zero =>
      intro hj i hi
      have : i = 0 := by omega
      subst this
      exact le_rfl
  | succ j ih =>
      intro hj i hi
      by_cases hij : i = j + 1
      · subst hij
        exact le_rfl
      · have hij' : i ≤ j := by omega
        calc G (j + 1) ≤ G j := G_mono_step j
          _ ≤ G i := ih (by omega) i hij'

/-! ## Gap certificates: no prime strictly between consecutive list entries. -/

set_option maxRecDepth 200000 in
lemma gap_not_prime (i : ℕ) (hi : i < 48) (q : ℕ)
    (h1 : primeList49.getD i 0 < q)
    (h2 : q < primeList49.getD (i + 1) 0) : ¬ Nat.Prime q := by
  have hc : ∀ x ∈ Finset.Ico (primeList49.getD i 0 + 1)
      (primeList49.getD (i + 1) 0), ¬ Nat.Prime x := by
    interval_cases i <;> decide
  exact hc q (Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt h1, h2⟩)

/-! ## Minimality: every prime q with 7 <= q < list[i] is among the first i. -/

lemma list_minimal : ∀ (i : ℕ), i < 49 → ∀ (q : ℕ), 7 ≤ q → Nat.Prime q →
    q < primeList49.getD i 0 → q ∈ primeList49.take i := by
  intro i
  induction i with
  | zero =>
      intro hi q hq7 hq h
      have h7 : primeList49.getD 0 0 = (7 : ℕ) := by rfl
      rw [h7] at h
      omega
  | succ i ih =>
      intro hi q hq7 hq h
      have hi' : i < 49 := by omega
      have ht : primeList49.take (i + 1)
          = primeList49.take i ++ [primeList49.getD i 0] :=
        take_succ'_getD i (by omega)
      rcases Nat.lt_trichotomy q (primeList49.getD i 0) with hlt | heq | hgt
      · have := ih hi' q hq7 hq hlt
        rw [ht]
        exact List.mem_append.mpr (Or.inl this)
      · rw [ht, List.mem_append, List.mem_singleton]
        exact Or.inr heq
      · rw [ht, List.mem_append, List.mem_singleton]
        exact absurd hq (gap_not_prime i (by omega) q hgt h)

/-! ## Membership in take, and the cardinality of (take k).toFinset. -/

lemma mem_take_iff : ∀ (k : ℕ), k ≤ 49 → ∀ (q : ℕ),
    q ∈ primeList49.take k ↔ ∃ j ∈ Finset.range k, primeList49.getD j 0 = q := by
  intro k
  induction k with
  | zero =>
      intro hk q
      simp
  | succ k ih =>
      intro hk q
      have ht : primeList49.take (k + 1)
          = primeList49.take k ++ [primeList49.getD k 0] :=
        take_succ'_getD k (by omega)
      rw [ht, List.mem_append, List.mem_singleton, ih (by omega) q]
      constructor
      · intro h
        rcases h with h | h
        · obtain ⟨j, hj, hjq⟩ := h
          exact ⟨j, Finset.mem_range.mpr (by
            have : j < k := Finset.mem_range.mp hj
            omega), hjq⟩
        · exact ⟨k, Finset.mem_range.mpr (by omega), h.symm⟩
      · intro h
        obtain ⟨j, hj, hjq⟩ := h
        have hjk : j < k ∨ j = k := by
          have : j < k + 1 := Finset.mem_range.mp hj
          omega
        rcases hjk with h | h
        · exact Or.inl ⟨j, Finset.mem_range.mpr (by omega), hjq⟩
        · exact Or.inr (by rw [h] at hjq; exact hjq.symm)

lemma notMem_take_self (k : ℕ) (hk : k < 49) :
    primeList49.getD k 0 ∉ primeList49.take k := by
  intro h
  rw [mem_take_iff k (by omega)] at h
  obtain ⟨j, hj, hjq⟩ := h
  have hjk : j < k := Finset.mem_range.mp hj
  have hlt : primeList49.getD j 0 < primeList49.getD k 0 :=
    primeList49_getD_lt j k (by omega) (by omega) hjk
  rw [hjq] at hlt
  exact lt_irrefl _ hlt

lemma card_take_toFinset : ∀ (k : ℕ), k ≤ 49 → (primeList49.take k).toFinset.card = k := by
  intro k
  induction k with
  | zero => intro hk; simp
  | succ k ih =>
      intro hk
      have ht : primeList49.take (k + 1)
          = primeList49.take k ++ [primeList49.getD k 0] :=
        take_succ'_getD k (by omega)
      have hext : (primeList49.take k ++ [primeList49.getD k 0]).toFinset
          = insert (primeList49.getD k 0) (primeList49.take k).toFinset := by
        ext y
        simp [List.mem_toFinset]
      rw [ht, hext, Finset.card_insert_of_notMem, ih (by omega)]
      intro h
      exact notMem_take_self k (by omega) (List.mem_toFinset.mp h)

/-! ## The master bound. -/

lemma prod_ge_G : ∀ (k : ℕ), k ≤ 49 → ∀ (S : Finset ℕ),
    (∀ q ∈ S, Nat.Prime q ∧ 7 ≤ q) → S.card = k →
    (G k : ℚ) ≤ ∏ q ∈ S, f7 q := by
  intro k
  induction k with
  | zero =>
      intro hk S hS hcard
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS0
      simp [G_zero]
  | succ k ih =>
      intro hk S hS hcard
      have hk49 : k < 49 := by omega
      have hne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
      set M := S.max' hne with hMdef
      have hM : M ∈ S := Finset.max'_mem S hne
      obtain ⟨hMpr, hM7⟩ := hS M hM
      have hcardE : (S.erase M).card = k := by
        rw [Finset.card_erase_of_mem hM]; omega
      have hSe : ∀ q ∈ S.erase M, Nat.Prime q ∧ 7 ≤ q :=
        fun q hq => hS q (Finset.mem_of_mem_erase hq)
      have ihE : (G k : ℚ) ≤ ∏ q ∈ S.erase M, f7 q :=
        ih (by omega) (S.erase M) hSe hcardE
      -- M >= list[k]
      have hMk : primeList49.getD k 0 ≤ M := by
        by_contra hcon
        push_neg at hcon
        have hleM : ∀ q ∈ S, q ≤ M := fun q hq => Finset.le_max' S q hq
        have hsub : S ⊆ (primeList49.take k).toFinset := by
          intro q hq
          have hq' := hS q hq
          rw [List.mem_toFinset]
          exact list_minimal k (by omega) q hq'.2 hq'.1
            (Nat.lt_of_le_of_lt (hleM q hq) hcon)
        have hle := Finset.card_le_card hsub
        rw [card_take_toFinset k (by omega)] at hle
        omega
      -- the factors
      have hfac : f7 (primeList49.getD k 0) ≤ f7 M :=
        f7_mono _ _ (getD_ge7 k (by omega)) hMk
      calc (G (k + 1) : ℚ)
          = G k * f7 (primeList49.getD k 0) := G_succ k
        _ ≤ G k * f7 M :=
            mul_le_mul_of_nonneg_left hfac (G_nonneg k)
        _ ≤ (∏ q ∈ S.erase M, f7 q) * f7 M :=
            mul_le_mul_of_nonneg_right ihE (f7_nonneg_total M)
        _ = f7 M * ∏ q ∈ S.erase M, f7 q := by ring
        _ = ∏ q ∈ insert M (S.erase M), f7 q := by
            rw [Finset.prod_insert (fun h => (Finset.mem_erase.mp h).1 rfl)]
        _ = ∏ q ∈ S, f7 q := by rw [Finset.insert_erase hM]

/-! ## The key numeric fact: G 48 as an exact reduced fraction, G 48 > 8/21. -/

set_option maxRecDepth 100000 in
lemma G48_val : G 48
    = (90710606662875895239486508176842806164154764725638901268480000000000000 : ℚ)
      / 238086463450250188245834006273489738076956097821295506137951559171078953 := by
  norm_num [G, f7, primeList49]

lemma G48_gt : (8 : ℚ) / 21 < G 48 := by
  rw [G48_val]
  norm_num

end OMA.A254576RigidityT258
