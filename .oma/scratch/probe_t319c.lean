import Mathlib

-- t319 probe C (r2): plumbing skeleton at M5 scale (cert facts axiom-stubbed).
def M5 : List ℕ := [1031, 1033, 1039, 1049, 1051]

example : M5.getD 2 0 = 1039 := by rfl
example : M5.getD 5 0 = 0 := by rfl
theorem M5len : M5.length = 5 := by rfl

-- internal lemma: the take-successor identity (cons-case induction; no mathlib dep)
theorem take_succ_getD (l : List ℕ) : ∀ k < l.length,
    l.take (k+1) = l.take k ++ [l.getD k 0] := by
  intro k
  induction l generalizing k with
  | nil => intro hk; simp at hk
  | cons a as ih =>
    intro hk
    simp only [List.length_cons] at hk
    cases k with
    | zero => rfl
    | succ j =>
      have hj : j < as.length := by omega
      have h1 : (a :: as).take (j+2) = a :: as.take (j+1) := by rfl
      have h2 : (a :: as).take (j+1) = a :: as.take j := by rfl
      have h3 : (a :: as).getD (j+1) 0 = as.getD j 0 := by rfl
      rw [h1, h2, h3, ih j hj]
      rfl

-- internal lemma: the take-split identity (induction on the offset, l generalized)
theorem take_split (l : List ℕ) : ∀ k m,
    l.take (k + m) = l.take k ++ (l.drop k).take m := by
  intro k
  induction k generalizing l with
  | zero => intro m; rw [Nat.zero_add]; rfl
  | succ k ih =>
    intro m
    have heq : k + 1 + m = k + m + 1 := by omega
    rw [heq]
    cases l with
    | nil => cases m <;> rfl
    | cons a as =>
      have h1 : (a :: as).take (k + m + 1) = a :: as.take (k + m) := by rfl
      have h2 : (a :: as).take (k+1) = a :: as.take k := by rfl
      have h3 : (a :: as).drop (k+1) = as.drop k := by rfl
      rw [h1, h2, h3, ih as m]
      rfl

theorem mpref_succ (k : ℕ) (hk : k < 5) :
    (M5.take (k+1)).prod = (M5.take k).prod * M5.getD k 0 := by
  have hlen : k < M5.length := by rw [M5len]; exact hk
  have h := take_succ_getD M5 k hlen
  rw [h, List.prod_append]
  simp

theorem mdpref_succ (k : ℕ) (hk : k < 5) :
    ((M5.take (k+1)).map (fun p => p - 1)).prod
      = ((M5.take k).map (fun p => p - 1)).prod * (M5.getD k 0 - 1) := by
  have hlen : k < M5.length := by rw [M5len]; exact hk
  have h := take_succ_getD M5 k hlen
  rw [h, List.map_append, List.prod_append]
  simp

-- cert facts (axiom-stubs for the skeleton; real ones are decide'd in probe B)
axiom m5_prime : ∀ i ∈ Finset.range 5, Nat.Prime (M5.getD i 0)
axiom m5_gap : ∀ i ∈ Finset.range 4,
    ∀ m ∈ Finset.Ico (M5.getD i 0 + 1) (M5.getD (i+1) 0), ¬ Nat.Prime m
axiom m5_mono : ∀ i ∈ Finset.range 4, M5.getD i 0 < M5.getD (i+1) 0
axiom m5_bounds : ∀ i ∈ Finset.range 5, 1031 ≤ M5.getD i 0

-- set equality: primes in [1031, getD j) = take j (bound-in-statement induction)
theorem m5_primes_below : ∀ j ≤ 4,
    (Finset.Ico 1031 (M5.getD j 0)).filter Nat.Prime = (M5.take j).toFinset := by
  intro j
  induction j with
  | zero =>
    intro _
    have h0 : M5.getD 0 0 = 1031 := by rfl
    rw [h0]
    simp
  | succ j ih =>
    intro hj  -- hj : j + 1 ≤ 4
    have ihj := ih (by omega)
    have hj5 : j < 5 := by omega
    have hjl : j < M5.length := by rw [M5len]; omega
    have htake : M5.take (j+1) = M5.take j ++ [M5.getD j 0] := take_succ_getD M5 j hjl
    have hm : M5.getD j 0 < M5.getD (j+1) 0 :=
      m5_mono j (Finset.mem_range.mpr (by omega))
    have hp : Nat.Prime (M5.getD j 0) := m5_prime j (Finset.mem_range.mpr hj5)
    have hb : 1031 ≤ M5.getD j 0 := m5_bounds j (Finset.mem_range.mpr hj5)
    have ihj' : ∀ m, (1031 ≤ m ∧ m < M5.getD j 0 ∧ Nat.Prime m) ↔ m ∈ M5.take j := by
      intro m
      have e1 : (m ∈ (Finset.Ico 1031 (M5.getD j 0)).filter Nat.Prime)
          ↔ (1031 ≤ m ∧ m < M5.getD j 0 ∧ Nat.Prime m) := by
        simp [Finset.mem_filter, Finset.mem_Ico, and_assoc]
      have e2 : (m ∈ (Finset.Ico 1031 (M5.getD j 0)).filter Nat.Prime)
          ↔ (m ∈ (M5.take j).toFinset) := by rw [ihj]
      have e3 : (m ∈ (M5.take j).toFinset) ↔ (m ∈ M5.take j) := List.mem_toFinset
      exact Iff.trans e1.symm (Iff.trans e2 e3)
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico, List.mem_toFinset, htake,
      List.mem_append, List.mem_singleton, and_assoc]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h4 : m < M5.getD j 0
      · exact Or.inl ((ihj' m).mp ⟨h1, h4, h3⟩)
      · right
        push Not at h4
        have h5 : m = M5.getD j 0 := by
          by_contra hne
          have h6 : M5.getD j 0 + 1 ≤ m := by omega
          exact m5_gap j (Finset.mem_range.mpr (by omega)) m (Finset.mem_Ico.mpr ⟨h6, h2⟩) h3
        exact h5
    · rintro (h | h)
      · have := (ihj' m).mpr h
        exact ⟨this.1, by omega, this.2.2⟩
      · subst h
        exact ⟨hb, by omega, hp⟩

-- max-order-statistics: the (card v)-th prime >= 1031 bounds max' v from below
theorem m5_max_ge_nth (v : Finset ℕ) (hv : ∀ q ∈ v, q.Prime ∧ 1031 ≤ q)
    (hk : v.card ≤ 4) (hn : v.Nonempty) :
    M5.getD (v.card - 1) 0 ≤ v.max' hn := by
  by_contra hlt
  push Not at hlt
  set j := v.card - 1 with hjdef
  have hj4 : j ≤ 4 := by omega
  have hsub : v ⊆ (Finset.Ico 1031 (M5.getD j 0)).filter Nat.Prime := by
    intro q hq
    have hq1 : 1031 ≤ q := (hv q hq).2
    have hq2 : q ≤ v.max' hn := Finset.le_max' v q hq
    have hq3 : q < M5.getD j 0 := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hq1, hq3⟩, (hv q hq).1⟩
  rw [m5_primes_below j hj4] at hsub
  have hcard : ((M5.take j).toFinset).card ≤ j := by
    interval_cases j <;> decide
  have hpos : 0 < v.card := Finset.card_pos.mpr hn
  have := Finset.card_le_card hsub
  omega

-- prefix products + the trueProd induction skeleton
def mpref (k : ℕ) : ℕ := (M5.take k).prod
def mdpref (k : ℕ) : ℕ := ((M5.take k).map (fun p => p - 1)).prod

theorem m5_trueProd_aux : ∀ k ≤ 4,
    ∀ v : Finset ℕ, (∀ q ∈ v, q.Prime ∧ 1031 ≤ q) → v.card = k →
      mdpref k * ∏ q ∈ v, q ≤ mpref k * ∏ q ∈ v, (q - 1) := by
  intro k
  induction k with
  | zero =>
    intro _ v hv hcard
    have hv0 : v = ∅ := Finset.card_eq_zero.mp hcard
    subst hv0
    simp [mdpref, mpref]
  | succ k ih =>
    intro hk v hv hcard  -- hk : k + 1 ≤ 4
    have hk4 : k ≤ 4 := by omega
    have hne : v.Nonempty := Finset.card_pos.mp (by omega : 0 < v.card)
    set q := v.max' hne with hqdef
    have hqmem : q ∈ v := Finset.max'_mem v hne
    obtain ⟨hqp, hq1031⟩ := hv q hqmem
    have hge : M5.getD k 0 ≤ q := by
      have := m5_max_ge_nth v hv (by omega) hne
      rwa [hcard] at this
    set s := v.erase q with hsdef
    have hscard : s.card = k := by
      rw [hsdef, Finset.card_erase_of_mem hqmem, hcard]
      omega
    have hsvp : ∀ r ∈ s, r.Prime ∧ 1031 ≤ r :=
      fun r hr => hv r (Finset.mem_of_mem_erase hr)
    have IH := ih (by omega) s hsvp hscard
    have hprod : ∏ r ∈ v, r = q * ∏ r ∈ s, r := by
      rw [hsdef, ← Finset.mul_prod_erase v (fun r => r) hqmem]
    have hprodd : ∏ r ∈ v, (r - 1) = (q - 1) * ∏ r ∈ s, (r - 1) := by
      rw [hsdef, ← Finset.mul_prod_erase v (fun r => r - 1) hqmem]
    have hstep : (M5.getD k 0 - 1) * q ≤ M5.getD k 0 * (q - 1) := by
      have h1 : (M5.getD k 0 - 1) * q = M5.getD k 0 * q - q := by
        rw [tsub_mul, Nat.one_mul]
      have h3 : M5.getD k 0 * (q - 1) = M5.getD k 0 * q - M5.getD k 0 := by
        rw [mul_tsub, Nat.mul_one]
      have h2 : M5.getD k 0 * q - q ≤ M5.getD k 0 * q - M5.getD k 0 := by omega
      omega
    have hsucc_n : mpref (k+1) = mpref k * M5.getD k 0 := mpref_succ k (by omega)
    have hsucc_d : mdpref (k+1) = mdpref k * (M5.getD k 0 - 1) :=
      mdpref_succ k (by omega)
    calc mdpref (k+1) * ∏ r ∈ v, r
        = mdpref k * (M5.getD k 0 - 1) * (q * ∏ r ∈ s, r) := by
          rw [hsucc_d, hprod]
      _ = (M5.getD k 0 - 1) * q * (mdpref k * ∏ r ∈ s, r) := by ring
      _ ≤ (M5.getD k 0 - 1) * q * (mpref k * ∏ r ∈ s, (r - 1)) :=
          Nat.mul_le_mul_left _ IH
      _ ≤ M5.getD k 0 * (q - 1) * (mpref k * ∏ r ∈ s, (r - 1)) :=
          Nat.mul_le_mul_right _ hstep
      _ = mpref (k+1) * ∏ r ∈ v, (r - 1) := by
          rw [hsucc_n, hprodd]; ring

-- bridge to the fixed bound (tail products, termwise)
theorem mdpref_tail_le (xs : List ℕ) :
    (xs.map (fun p => p - 1)).prod ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons]
    calc (a - 1) * (as.map (fun p => p - 1)).prod
        ≤ a * (as.map (fun p => p - 1)).prod := Nat.mul_le_mul_right _ (by omega)
      _ ≤ a * as.prod := Nat.mul_le_mul_left _ ih

theorem m5_trueProd (v : Finset ℕ) (hv : ∀ q ∈ v, q.Prime ∧ 1031 ≤ q)
    (hk : v.card ≤ 4) :
    mdpref 4 * ∏ q ∈ v, q ≤ mpref 4 * ∏ q ∈ v, (q - 1) := by
  have hmain := m5_trueProd_aux v.card (by omega) v hv rfl
  set k := v.card with hkdef
  have h1 : M5.take 4 = M5.take k ++ (M5.drop k).take (4 - k) := by
    rw [← take_split, Nat.add_sub_of_le (by omega : k ≤ 4)]
  have hd4 : mdpref 4 = mdpref k *
      (((M5.drop k).take (4 - k)).map (fun p => p - 1)).prod := by
    simp only [mdpref]
    rw [h1, List.map_append, List.prod_append]
  have hn4 : mpref 4 = mpref k * ((M5.drop k).take (4 - k)).prod := by
    simp only [mpref]
    rw [h1, List.prod_append]
  have htail : (((M5.drop k).take (4 - k)).map (fun p => p - 1)).prod
      ≤ ((M5.drop k).take (4 - k)).prod :=
    mdpref_tail_le _
  calc mdpref 4 * ∏ q ∈ v, q
      = (((M5.drop k).take (4 - k)).map (fun p => p - 1)).prod
        * (mdpref k * ∏ q ∈ v, q) := by rw [hd4]; ring
    _ ≤ (((M5.drop k).take (4 - k)).map (fun p => p - 1)).prod
        * (mpref k * ∏ q ∈ v, (q - 1)) :=
        Nat.mul_le_mul_left _ hmain
    _ ≤ ((M5.drop k).take (4 - k)).prod * (mpref k * ∏ q ∈ v, (q - 1)) :=
        Nat.mul_le_mul_right _ htail
    _ = mpref 4 * ∏ q ∈ v, (q - 1) := by rw [hn4]; ring

#print axioms m5_trueProd
