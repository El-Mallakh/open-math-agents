import Mathlib

/-
bandC_k2_dfs_core.lean (t11)
Generic soundness core for the Band-C k=2 DFS elimination certificates
(oeis-a215486 H1 kit; the last 48 skeletons of the 676, per turn-10 NOTES).

Architecture:
  * bandCG      minimal prime config [41,43,47,...,89]; "no prime in [G[k]+2, G[k+1])"
                verified per k (bandCG_step); hence solution chains satisfy x_k >= G[k].
  * bandBsearch binary search for the boundary of a downward-closed Bool predicate
                + bandBsearch_spec.
  * bandCRec    the t380_soundcaps.py search: (R) prune, sound caps via T_j
                (bandCapAt, prune-only), node-specific (C)-boundary X0 =
                rem+3+(rem+1)*C*P/k replacing the 10^6 scan cutoff (bandC_okX0_false),
                exact leaf solve (bandC_leafFound); returns (exhausted, nodes).
  * Necessity lemmas (pure Nat cross-multiplication): bandC_r_nec, bandC_c_nec,
    bandC_cap_nec, bandC_leaf_no_sol, plus the shared factor bounds.
  * bandCRec_sound: the kernel-checked spine -- run = true => no skeleton solution.
-/

-- * Minimal prime config: g_{k+1} = smallest prime >= g_k + 2.
def bandCG : List ℕ := [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

def bandCTN : ℕ → ℕ
  | 0 => 1
  | j + 1 => bandCTN j * bandCG.getD j 0

def bandCTD : ℕ → ℕ
  | 0 => 1
  | j + 1 => bandCTD j * (bandCG.getD j 0 - 1)

theorem bandCTN_succ (j : ℕ) : bandCTN (j + 1) = bandCTN j * bandCG.getD j 0 := rfl
theorem bandCTD_succ (j : ℕ) : bandCTD (j + 1) = bandCTD j * (bandCG.getD j 0 - 1) := rfl

theorem bandCG_len : bandCG.length = 12 := rfl

/-- No prime lies in the gap [G[k]+2, G[k+1]) (k <= 10). Empty-interval cases
(k = 0, 4, 7) close by omega; the rest enumerate the interval and `decide`. -/
theorem bandCG_step (k : ℕ) (hk : k + 1 < bandCG.length) :
    ∀ x y, bandCG.getD k 0 ≤ x → Nat.Prime y → x + 2 ≤ y → y < bandCG.getD (k + 1) 0 → False := by
  intro x y hx hy h1 h2
  have hkle : k ≤ 10 := by
    rw [bandCG_len] at hk; omega
  interval_cases k
  · simp [bandCG] at hx h1 h2; omega -- k=0: 41 <= x, x+2 <= y, y < 43
  · -- k=1: 43 <= x, x+2 <= y, y < 47
    have hlow : 45 ≤ y := by simp [bandCG] at hx h1; omega
    have hhi : y < 47 := by simp [bandCG] at h2; exact h2
    interval_cases y <;> revert hy <;> decide
  · -- k=2: 47 <= x, y in [49,53)
    have hlow : 49 ≤ y := by simp [bandCG] at hx h1; omega
    have hhi : y < 53 := by simp [bandCG] at h2; exact h2
    interval_cases y <;> revert hy <;> decide
  · -- k=3: 53 <= x, y in [55,59)
    have hlow : 55 ≤ y := by simp [bandCG] at hx h1; omega
    have hhi : y < 59 := by simp [bandCG] at h2; exact h2
    interval_cases y <;> revert hy <;> decide
  · simp [bandCG] at hx h1 h2; omega -- k=4: 59 <= x, x+2 <= y, y < 61
  · -- k=5: 61 <= x, y in [63,67)
    have hlow : 63 ≤ y := by simp [bandCG] at hx h1; omega
    have hhi : y < 67 := by simp [bandCG] at h2; exact h2
    interval_cases y <;> revert hy <;> decide
  · -- k=6: 67 <= x, y in [69,71)
    have hlow : 69 ≤ y := by simp [bandCG] at hx h1; omega
    have hhi : y < 71 := by simp [bandCG] at h2; exact h2
    interval_cases y <;> revert hy <;> decide
  · simp [bandCG] at hx h1 h2; omega -- k=7: 71 <= x, x+2 <= y, y < 73
  · -- k=8: 73 <= x, y in [75,79)
    have hlow : 75 ≤ y := by simp [bandCG] at hx h1; omega
    have hhi : y < 79 := by simp [bandCG] at h2; exact h2
    interval_cases y <;> revert hy <;> decide
  · -- k=9: 79 <= x, y in [81,83)
    have hlow : 81 ≤ y := by simp [bandCG] at hx h1; omega
    have hhi : y < 83 := by simp [bandCG] at h2; exact h2
    interval_cases y <;> revert hy <;> decide
  · -- k=10: 83 <= x, y in [85,89)
    have hlow : 85 ≤ y := by simp [bandCG] at hx h1; omega
    have hhi : y < 89 := by simp [bandCG] at h2; exact h2
    interval_cases y <;> revert hy <;> decide

theorem bandC_getD_mem (xs : List ℕ) (n : ℕ) (hn : n < xs.length) : xs.getD n 0 ∈ xs := by
  have key : ∀ (l : List ℕ), ∀ m, m < l.length → l.getD m 0 ∈ l := by
    intro l
    induction l with
    | nil => intro m hm; omega
    | cons a as ih =>
      intro m hm
      cases m with
      | zero => simp [List.getD_cons_zero]
      | succ m =>
        have this : as.getD m 0 ∈ as := ih m (by
          have : (a :: as).length = as.length + 1 := by simp
          omega)
        rw [List.getD_cons_succ]
        exact List.mem_cons.mpr (Or.inr this)
  exact key xs n hn

/-- Solution chains (all >= 41, prime, adjacent gaps >= 2) satisfy x_j >= G[j]. -/
theorem bandCG_le_of_chain :
    ∀ (xs : List ℕ), (∀ y ∈ xs, 41 ≤ y) → (∀ y ∈ xs, Nat.Prime y) →
      (∀ a, a + 1 < xs.length → xs.getD a 0 + 2 ≤ xs.getD (a + 1) 0) →
      ∀ j, j < bandCG.length → j < xs.length → bandCG.getD j 0 ≤ xs.getD j 0 := by
  intro xs h41 hpr hg
  intro j
  induction j with
  | zero =>
    intro _ hjx
    have := h41 (xs.getD 0 0) (bandC_getD_mem xs 0 (by omega))
    simpa [bandCG] using this
  | succ j ih =>
    intro hj hjx
    have h1 : bandCG.getD j 0 ≤ xs.getD j 0 := ih (by omega) (by omega)
    have h2 : xs.getD j 0 + 2 ≤ xs.getD (j + 1) 0 := hg j (by omega)
    have h3 : Nat.Prime (xs.getD (j + 1) 0) :=
      hpr _ (bandC_getD_mem xs (j + 1) (by omega))
    by_contra hc
    push Not at hc
    exact bandCG_step j (by omega) _ _ h1 h3 h2 hc

-- * Binary search for the boundary of a downward-closed predicate.
/-- With `pred lo = true`, `pred hi = false`, `pred` downward-closed on [lo,hi] and
`1 <= lo`, `bandBsearch pred lo hi f` (fuel `f` with `hi - lo <= f + 1`) returns a
pred-true point r with lo <= r <= hi and r >= every pred-true point of [lo,hi]. -/
def bandBsearch (pred : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | lo, _, 0 => lo
  | lo, hi, f + 1 =>
    if lo + 1 = hi then lo
    else
      let mid := (lo + hi) / 2
      if pred mid then bandBsearch pred mid hi f
      else bandBsearch pred lo mid f

theorem bandBsearch_spec (pred : ℕ → Bool)
    (hdc : ∀ {x y : ℕ}, 1 ≤ y → y ≤ x → pred x = true → pred y = true)
    {lo hi f : ℕ} (hlt : lo < hi) (hgap : hi - lo ≤ f + 1) (hpt : pred lo = true)
    (hph : pred hi = false) :
    pred (bandBsearch pred lo hi f) = true ∧ lo ≤ bandBsearch pred lo hi f ∧
    bandBsearch pred lo hi f ≤ hi ∧
    ∀ x, lo ≤ x → x ≤ hi → pred x = true → x ≤ bandBsearch pred lo hi f := by
  induction f generalizing lo hi with
  | zero =>
    have hred : bandBsearch pred lo hi 0 = lo := by simp [bandBsearch]
    rw [hred]
    refine ⟨hpt, by omega, by omega, ?_⟩
    intro x hx1 hx2 hpx
    by_cases hxi : x = hi
    · subst hxi
      have hne : pred hi ≠ true := by rw [hph]; exact Bool.false_ne_true
      exact absurd hpx hne
    · omega
  | succ f ih =>
    by_cases h : lo + 1 = hi
    · subst h
      have hred : bandBsearch pred lo hi (f + 1) = lo := by simp [bandBsearch, h]
      rw [hred]
      refine ⟨hpt, by omega, by omega, ?_⟩
      intro x hx1 hx2 hpx
      have : x = lo := by omega
      omega
    · have hmid1 : lo < (lo + hi) / 2 := by omega
      have hmid2 : (lo + hi) / 2 < hi := by omega
      have hmidge1 : 1 ≤ (lo + hi) / 2 := by omega
      by_cases hpm : pred ((lo + hi) / 2) = true
      · have hred : bandBsearch pred lo hi (f + 1) = bandBsearch pred ((lo + hi) / 2) hi f := by
          simp [bandBsearch, h, hpm]
        rw [hred]
        obtain ⟨hr1, hr2, hr3, hr4⟩ :=
          ih (by omega) (by omega : hi - (lo + hi) / 2 ≤ f + 1) hpm hph
        refine ⟨hr1, by omega, by omega, ?_⟩
        intro x hx1 hx2 hpx
        by_cases hx3 : (lo + hi) / 2 ≤ x
        · exact hr4 x (by omega) hx2 hx3
        · push Not at hx3
          omega
      · have hpm' : pred ((lo + hi) / 2) = false := by
          cases hpc : pred ((lo + hi) / 2) <;> simp_all
        have hred : bandBsearch pred lo hi (f + 1) = bandBsearch pred lo ((lo + hi) / 2) f := by
          simp [bandBsearch, h, hpm']
        rw [hred]
        obtain ⟨hr1, hr2, hr3, hr4⟩ :=
          ih (by omega) (by omega : (lo + hi) / 2 - lo ≤ f + 1) hpt hpm'
        refine ⟨hr1, by omega, by omega, ?_⟩
        intro x hx1 hx2 hpx
        by_cases hx3 : (lo + hi) / 2 ≤ x
        · have := hdc (by omega : 1 ≤ (lo + hi) / 2) hx3 hpx
          omega
        · push Not at hx3
          exact hr4 x hx1 (by omega) hpx

-- * Reduced fraction of D2/C and the (C)/cap predicates (mirrors of t380).
def bandC_g (C D : ℕ) : ℕ := Nat.gcd (2 * D) C
def bandC_nG (C D : ℕ) : ℕ := (2 * D) / bandC_g C D
def bandC_dG (C D : ℕ) : ℕ := C / bandC_g C D

theorem bandC_g_dvd_left (C D : ℕ) : bandC_g C D ∣ 2 * D := Nat.gcd_dvd_left _ _
theorem bandC_g_dvd_right (C D : ℕ) : bandC_g C D ∣ C := Nat.gcd_dvd_right _ _

theorem bandC_nG_mul (C D : ℕ) : bandC_nG C D * bandC_g C D = 2 * D :=
  Nat.div_mul_cancel (bandC_g_dvd_left C D)
theorem bandC_dG_mul (C D : ℕ) : bandC_dG C D * bandC_g C D = C :=
  Nat.div_mul_cancel (bandC_g_dvd_right C D)

theorem bandC_dG_pos (C D : ℕ) (hC : 1 ≤ C) : 1 ≤ bandC_dG C D := by
  by_contra hc
  have h0 : bandC_dG C D = 0 := by omega
  have := bandC_dG_mul C D
  rw [h0, Nat.zero_mul] at this
  omega

theorem bandC_hnc (C D : ℕ) : bandC_nG C D * C = 2 * D * bandC_dG C D := by
  calc bandC_nG C D * C
      = bandC_nG C D * (bandC_dG C D * bandC_g C D) := by rw [bandC_dG_mul]
    _ = (bandC_nG C D * bandC_g C D) * bandC_dG C D := by ring
    _ = 2 * D * bandC_dG C D := by rw [bandC_nG_mul]

-- * The (C) predicate: exact mirror of t380's `ok(x)`.
def bandC_ok (C D nG dG rem P Q x : ℕ) : Bool :=
  decide (Q * (x - 1) * (x + 1) ^ rem * nG < P * x * (x + 2) ^ rem * dG)

theorem bandC_ok_iff (C D rem P Q x : ℕ) (hC : 1 ≤ C) :
    bandC_ok C D (bandC_nG C D) (bandC_dG C D) rem P Q x = true ↔
    2 * D * Q * (x - 1) * (x + 1) ^ rem < C * P * x * (x + 2) ^ rem := by
  have hnc : bandC_nG C D * C = 2 * D * bandC_dG C D := bandC_hnc C D
  have hdG0' : 1 ≤ bandC_dG C D := bandC_dG_pos C D hC
  have hdG0 : 0 < bandC_dG C D := by omega
  have hC0 : 0 < C := by omega
  simp only [bandC_ok, decide_eq_true_iff]
  constructor
  · intro h
    have h1 : Q * (x - 1) * (x + 1) ^ rem * bandC_nG C D * C <
        P * x * (x + 2) ^ rem * bandC_dG C D * C := Nat.mul_lt_mul_of_pos_right h hC0
    have h2 : Q * (x - 1) * (x + 1) ^ rem * bandC_nG C D * C =
        bandC_dG C D * (2 * D * Q * (x - 1) * (x + 1) ^ rem) := by
      calc Q * (x - 1) * (x + 1) ^ rem * bandC_nG C D * C
          = Q * (x - 1) * (x + 1) ^ rem * (bandC_nG C D * C) := by ring
        _ = Q * (x - 1) * (x + 1) ^ rem * (2 * D * bandC_dG C D) := by rw [hnc]
        _ = bandC_dG C D * (2 * D * Q * (x - 1) * (x + 1) ^ rem) := by ring
    have h3 : P * x * (x + 2) ^ rem * bandC_dG C D * C =
        bandC_dG C D * (C * P * x * (x + 2) ^ rem) := by ring
    rw [h2, h3] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  · intro h
    have h1 : bandC_dG C D * (2 * D * Q * (x - 1) * (x + 1) ^ rem) <
        bandC_dG C D * (C * P * x * (x + 2) ^ rem) :=
      Nat.mul_lt_mul_of_pos_left h hdG0
    have h2 : bandC_dG C D * (2 * D * Q * (x - 1) * (x + 1) ^ rem) =
        Q * (x - 1) * (x + 1) ^ rem * bandC_nG C D * C := by
      calc bandC_dG C D * (2 * D * Q * (x - 1) * (x + 1) ^ rem)
          = Q * (x - 1) * (x + 1) ^ rem * (bandC_dG C D * (2 * D)) := by ring
        _ = Q * (x - 1) * (x + 1) ^ rem * (bandC_nG C D * C) := by rw [← hnc]; ring
        _ = Q * (x - 1) * (x + 1) ^ rem * bandC_nG C D * C := by ring
    have h3 : bandC_dG C D * (C * P * x * (x + 2) ^ rem) =
        P * x * (x + 2) ^ rem * bandC_dG C D * C := by ring
    rw [h2, h3] at h1
    exact Nat.lt_of_mul_lt_mul_right h1

-- * The cap predicate (T_j-based, level j) and the cap value (mirror of lastX).
def bandCapPred (m i nG dG x : ℕ) : Bool :=
  decide (bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) * nG <
          bandCTN i * x * (x + 2) ^ (m - 1 - i) * dG)

theorem bandCapPred_iff (m i C D x : ℕ) (hC : 1 ≤ C) :
    bandCapPred m i (bandC_nG C D) (bandC_dG C D) x = true ↔
    2 * D * bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) <
      C * bandCTN i * x * (x + 2) ^ (m - 1 - i) := by
  have hnc : bandC_nG C D * C = 2 * D * bandC_dG C D := bandC_hnc C D
  have hdG0' : 1 ≤ bandC_dG C D := bandC_dG_pos C D hC
  have hdG0 : 0 < bandC_dG C D := by omega
  have hC0 : 0 < C := by omega
  simp only [bandCapPred, decide_eq_true_iff]
  constructor
  · intro h
    have h1 : bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) * bandC_nG C D * C <
        bandCTN i * x * (x + 2) ^ (m - 1 - i) * bandC_dG C D * C :=
      Nat.mul_lt_mul_of_pos_right h hC0
    have h2 : bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) * bandC_nG C D * C =
        bandC_dG C D * (2 * D * bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i)) := by
      calc _ = bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) * (bandC_nG C D * C) := by ring
        _ = bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) * (2 * D * bandC_dG C D) := by rw [hnc]
        _ = bandC_dG C D * (2 * D * bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i)) := by ring
    have h3 : bandCTN i * x * (x + 2) ^ (m - 1 - i) * bandC_dG C D * C =
        bandC_dG C D * (C * bandCTN i * x * (x + 2) ^ (m - 1 - i)) := by ring
    rw [h2, h3] at h1
    exact Nat.lt_of_mul_lt_mul_left h1
  · intro h
    have h1 : bandC_dG C D * (2 * D * bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i)) <
        bandC_dG C D * (C * bandCTN i * x * (x + 2) ^ (m - 1 - i)) :=
      Nat.mul_lt_mul_of_pos_left h hdG0
    have h2 : bandC_dG C D * (2 * D * bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i)) =
        bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) * bandC_nG C D * C := by
      calc _ = bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) * (bandC_dG C D * (2 * D)) := by ring
        _ = bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) * (bandC_nG C D * C) := by rw [← hnc]; ring
        _ = bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) * bandC_nG C D * C := by ring
    have h3 : bandC_dG C D * (C * bandCTN i * x * (x + 2) ^ (m - 1 - i)) =
        bandCTN i * x * (x + 2) ^ (m - 1 - i) * bandC_dG C D * C := by ring
    rw [h2, h3] at h1
    exact Nat.lt_of_mul_lt_mul_right h1

def bandCapAt (m C D i : ℕ) : Option ℕ :=
  if bandCapPred m i (bandC_nG C D) (bandC_dG C D) 41 = false then none
  else if bandCapPred m i (bandC_nG C D) (bandC_dG C D) 1000000 = true then some 1000000
  else some (bandBsearch (bandCapPred m i (bandC_nG C D) (bandC_dG C D)) 41 1000000 (1000000 - 41))

-- * Downward-closedness for the shared shape `B*(x-1)*(x+1)^r*nG < A*x*(x+2)^r*dG`.
theorem bandC_shape_down (A B dG nG rem x y : ℕ)
    (hB : 1 ≤ B) (hnd : 1 ≤ nG) (hy : 2 ≤ y) (hxy : y ≤ x)
    (h : B * (x - 1) * (x + 1) ^ rem * nG < A * x * (x + 2) ^ rem * dG) :
    B * (y - 1) * (y + 1) ^ rem * nG < A * y * (y + 2) ^ rem * dG := by
  have hfx : y * (x - 1) ≥ x * (y - 1) := by
    obtain ⟨z, rfl⟩ : ∃ z, x = y + z := Nat.exists_eq_add_of_le hxy
    have hy1 : 1 ≤ y := by omega
    have e1 : y + z - 1 = (y - 1) + z := by omega
    have e2 : y + (y + z) - 1 = y + (y - 1) + z - 1 + 0 := by omega
    calc y * (y + z - 1) = y * ((y - 1) + z) := by rw [e1]
      _ = y * (y - 1) + y * z := by ring
      _ ≥ y * (y - 1) + z * (y - 1) := Nat.add_le_add_left (Nat.mul_le_mul_right (y - 1) (by omega)) _
      _ = (y + z) * (y - 1) := by ring
  have hgx : (y + 2) * (x + 1) ≥ (x + 2) * (y + 1) := by
    obtain ⟨z, rfl⟩ : ∃ z, x = y + z := Nat.exists_eq_add_of_le hxy
    calc (y + 2) * (y + z + 1) = (y + 2) * (y + 1) + (y + 2) * z := by ring
      _ ≥ (y + z + 2) * (y + 1) := by
          have : (y + 2) * z ≥ (y + z + 2) * (y + 1) - (y + 2) * (y + 1) := by
            have e : (y + z + 2) * (y + 1) = (y + 2) * (y + 1) + z * (y + 1) := by ring
            rw [e]; omega
          omega
      _ = (y + z + 2) * (y + 1) := by ring
  have hpow : ((y + 2) * (x + 1)) ^ rem ≥ ((x + 2) * (y + 1)) ^ rem := by
    gcongr
  have hmul : y * (y + 2) ^ rem * (x - 1) * (x + 1) ^ rem ≥
      x * (x + 2) ^ rem * (y - 1) * (y + 1) ^ rem := by
    calc y * (y + 2) ^ rem * (x - 1) * (x + 1) ^ rem
        = (y * (x - 1)) * ((y + 2) * (x + 1)) ^ rem := by
          rw [← mul_pow]; ring
      _ ≥ (x * (y - 1)) * ((x + 2) * (y + 1)) ^ rem := Nat.mul_le_mul hfx hpow
      _ = x * (x + 2) ^ rem * (y - 1) * (y + 1) ^ rem := by
          rw [← mul_pow]; ring
  have hvx0 : 0 < B * (x - 1) * (x + 1) ^ rem * nG := by
    have hx1 : 1 ≤ x - 1 := by omega
    have : 0 < B := by omega
    have : 0 < x - 1 := by omega
    have : 0 < (x + 1) ^ rem := pow_pos (by omega) rem
    positivity
  have hvy0 : 0 < B * (y - 1) * (y + 1) ^ rem * nG := by
    have : 0 < B := by omega
    have : 0 < y - 1 := by omega
    have : 0 < (y + 1) ^ rem := pow_pos (by omega) rem
    positivity
  have h1 : (A * y * (y + 2) ^ rem * dG) * (B * (x - 1) * (x + 1) ^ rem * nG) ≥
      (A * x * (x + 2) ^ rem * dG) * (B * (y - 1) * (y + 1) ^ rem * nG) := by
    have e1 : (A * y * (y + 2) ^ rem * dG) * (B * (x - 1) * (x + 1) ^ rem * nG)
        = A * dG * B * nG * (y * (y + 2) ^ rem * (x - 1) * (x + 1) ^ rem) := by ring
    have e2 : (A * x * (x + 2) ^ rem * dG) * (B * (y - 1) * (y + 1) ^ rem * nG)
        = A * dG * B * nG * (x * (x + 2) ^ rem * (y - 1) * (y + 1) ^ rem) := by ring
    rw [e1, e2]
    exact Nat.mul_le_mul_left _ hmul
  have h2 : (A * x * (x + 2) ^ rem * dG) * (B * (y - 1) * (y + 1) ^ rem * nG) >
      (B * (x - 1) * (x + 1) ^ rem * nG) * (B * (y - 1) * (y + 1) ^ rem * nG) :=
    Nat.mul_lt_mul_of_pos_right h hvy0
  have h3 : (A * y * (y + 2) ^ rem * dG) * (B * (x - 1) * (x + 1) ^ rem * nG) >
      (B * (y - 1) * (y + 1) ^ rem * nG) * (B * (x - 1) * (x + 1) ^ rem * nG) := by
    have e : (B * (y - 1) * (y + 1) ^ rem * nG) * (B * (x - 1) * (x + 1) ^ rem * nG)
        = (B * (x - 1) * (x + 1) ^ rem * nG) * (B * (y - 1) * (y + 1) ^ rem * nG) := by ring
    rw [e]
    omega
  exact Nat.lt_of_mul_lt_mul_right h3

-- * Bernoulli-type bound powering the X0 lemma.
theorem bandC_step_id (x rem : ℕ) (hx : rem + 3 ≤ x) :
    (x - rem - 2) * (x - 1) = x * (x - rem - 3) + (rem + 2) := by
  obtain ⟨z, hz⟩ : ∃ z, x = rem + 3 + z := Nat.exists_eq_add_of_le hx
  subst hz
  have e1 : rem + 3 + z - 1 = rem + 2 + z := by omega
  have e2 : rem + 3 + z - rem - 3 = z := by omega
  have e3 : rem + 3 + z - rem - 2 = z + 1 := by omega
  rw [e3, e1]
  ring

theorem bandC_pow_bound (x : ℕ) : ∀ rem, rem + 3 ≤ x →
    (x - rem - 2) * x ^ (rem + 1) ≤ (x - 1) ^ (rem + 2) := by
  intro rem
  induction rem with
  | zero =>
    intro hx
    have hx2 : 2 ≤ x := by omega
    obtain ⟨z, rfl⟩ : ∃ z, x = 2 + z := Nat.exists_eq_add_of_le hx2
    have e : 2 + z - 2 = z := by omega
    have e2 : 2 + z - 0 - 2 = z := by omega
    rw [e2]
    have e3 : 2 + z - 1 = 1 + z := by omega
    rw [show (2 + z - 1) ^ (0 + 2) = (1 + z) ^ 2 by rw [e3]]
    simp [pow_two]
    ring_nf
    omega
  | succ rem ih =>
    intro hx
    have h1 := ih (by omega : rem + 3 ≤ x)
    have h3 : (x - rem - 3) * x ≤ (x - rem - 2) * (x - 1) := by
      have := bandC_step_id x rem hx
      omega
    have e1 : x - rem - 1 - 2 = x - rem - 3 := by omega
    calc (x - rem - 1 - 2) * x ^ (rem + 1 + 1)
        = (x - rem - 3) * x * x ^ (rem + 1) := by rw [e1]; ring
      _ ≤ (x - rem - 2) * (x - 1) * x ^ (rem + 1) :=
          Nat.mul_le_mul_right (x ^ (rem + 1)) h3
      _ = (x - rem - 2) * x ^ (rem + 1) * (x - 1) := by ring
      _ ≤ (x - 1) ^ (rem + 2) * (x - 1) := Nat.mul_le_mul_right (x - 1) h1
      _ = (x - 1) ^ (rem + 1 + 1) := by
          rw [pow_succ]; ring

-- * X0: node-specific bound making the (C)-predicate false beyond it.
/-- With `k > 0`, `A >= 1` and `X0 = rem+3+(rem+1)*A/k`, the (C)-inequality
`A*X0*(X0+2)^rem > (A+k)*(X0-1)*(X0+1)^rem` FAILS (so `bandBsearch` on `[lo, X0]`
is well-formed and every ok-true point is < X0). -/
theorem bandC_okX0_false (A k rem X0 : ℕ) (hA : 1 ≤ A) (hk : 0 < k)
    (hX0 : X0 = rem + 3 + (rem + 1) * A / k) :
    ¬ (A * X0 * (X0 + 2) ^ rem > (A + k) * (X0 - 1) * (X0 + 1) ^ rem) := by
  intro h
  have hX3 : rem + 3 ≤ X0 := by rw [hX0]; omega
  have hb := bandC_pow_bound X0 rem hX3
  -- final monotonicity: A*(X0-1) ≤ (A+k)*(X0-rem-2)
  have hq : X0 - rem - 2 = 1 + (rem + 1) * A / k := by rw [hX0]; omega
  have hX01 : X0 - 1 = rem + 2 + (rem + 1) * A / k := by rw [hX0]; omega
  have hfin : A * (X0 - 1) ≤ (A + k) * (X0 - rem - 2) := by
    rw [hq, hX01]
    have hd := Nat.div_add_mod ((rem + 1) * A) k
    have hm := Nat.mod_lt ((rem + 1) * A) hk
    have h1 : k * (1 + (rem + 1) * A / k) ≥ (rem + 1) * A + 1 := by omega
    have eL : A * (rem + 2 + (rem + 1) * A / k) =
        A * rem + 2 * A + A * ((rem + 1) * A / k) := by ring
    have eR : (A + k) * (1 + (rem + 1) * A / k) =
        A + A * ((rem + 1) * A / k) + k + k * ((rem + 1) * A / k) := by ring
    rw [eL, eR]
    have e3 : k * (1 + (rem + 1) * A / k) = k + k * ((rem + 1) * A / k) := by ring
    have e4 : (rem + 1) * A = A * rem + A := by ring
    omega
  -- main inequality, cross-multiplied through the pow bound
  have hmain : A * X0 * (X0 + 2) ^ rem ≤ (A + k) * (X0 - 1) * (X0 + 1) ^ rem := by
    have hstep1 : (X0 + 2) * (X0 - 1) ≤ X0 * (X0 + 1) := by
      obtain ⟨w', hw'⟩ : ∃ w', X0 = 3 + w' := ⟨X0 - 3, by omega⟩
      subst hw'
      ring_nf
      omega
    have hpow1 : ((X0 + 2) * (X0 - 1)) ^ rem ≤ (X0 * (X0 + 1)) ^ rem := by
      gcongr
    have hs1 : X0 * (X0 + 2) ^ rem * (X0 - 1) ^ rem ≤ X0 ^ (rem + 1) * (X0 + 1) ^ rem := by
      calc X0 * (X0 + 2) ^ rem * (X0 - 1) ^ rem
          = X0 * ((X0 + 2) * (X0 - 1)) ^ rem := by rw [mul_pow]; ring
        _ ≤ X0 * (X0 * (X0 + 1)) ^ rem := Nat.mul_le_mul_left X0 hpow1
        _ = X0 ^ (rem + 1) * (X0 + 1) ^ rem := by rw [mul_pow]; ring
    have hM : 0 < (X0 - 1) ^ (rem + 1) * (X0 - rem - 2) := by
      have h1 : 1 ≤ X0 - 1 := by omega
      have h2 : 1 ≤ X0 - rem - 2 := by omega
      positivity
    apply Nat.le_of_mul_le_mul_right _ hM
    calc A * X0 * (X0 + 2) ^ rem * ((X0 - 1) ^ (rem + 1) * (X0 - rem - 2))
        = A * (X0 - rem - 2) * (X0 - 1) * (X0 * (X0 + 2) ^ rem * (X0 - 1) ^ rem) := by ring
      _ ≤ A * (X0 - rem - 2) * (X0 - 1) * (X0 ^ (rem + 1) * (X0 + 1) ^ rem) :=
          Nat.mul_le_mul_left _ hs1
      _ = A * ((X0 - rem - 2) * X0 ^ (rem + 1)) * (X0 + 1) ^ rem * (X0 - 1) := by ring
      _ ≤ A * (X0 - 1) ^ (rem + 2) * (X0 + 1) ^ rem * (X0 - 1) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul_right ((X0 + 1) ^ rem * (X0 - 1)) hb
      _ = A * (X0 - 1) ^ (rem + 3) * (X0 + 1) ^ rem := by
          rw [show rem + 3 = (rem + 2) + 1 from by omega, pow_succ]; ring
      _ = (X0 - 1) ^ (rem + 2) * (X0 + 1) ^ rem * (A * (X0 - 1)) := by
          rw [show rem + 3 = (rem + 2) + 1 from by omega, pow_succ]; ring
      _ ≤ (X0 - 1) ^ (rem + 2) * (X0 + 1) ^ rem * ((A + k) * (X0 - rem - 2)) :=
          Nat.mul_le_mul_left _ hfin
      _ = (A + k) * (X0 - 1) * (X0 + 1) ^ rem * ((X0 - 1) ^ (rem + 1) * (X0 - rem - 2)) := by
          rw [show rem + 2 = (rem + 1) + 1 from by omega, pow_succ]; ring
  exact absurd hmain (by omega)

-- * Leaf check (exact mirror of t380's rem==1 branch) and its no-solution content.
def bandC_leafFound (C D P Q x : ℕ) : Bool :=
  let P2 := P * x
  let Q2 := Q * (x - 1)
  let E := 2 * D * Q2
  let Dn := E - C * P2
  let w := (E - 1) / Dn
  decide (0 < Dn ∧ (E - 1) % Dn = 0 ∧ C * P2 * w = E * (w - 1) + 1 ∧ x < w)

/-- `leafFound x = true` means a leaf solution at x exists; hence if the search
reports exhaustion, no leaf solution exists. -/
theorem bandC_leaf_no_sol (C D P Q x : ℕ) (hC : 1 ≤ C) (hD : 1 ≤ D) (hQ : 1 ≤ Q) (hx : 41 ≤ x) :
    ∀ w, bandC_leafFound C D P Q x = false →
      C * (P * x) * w = 2 * D * (Q * (x - 1)) * (w - 1) + 1 → x < w → False := by
  intro w hne heq hwx
  have hP2 : 1 ≤ P * x := by nlinarith
  have hE : 2 ≤ 2 * D * (Q * (x - 1)) := by nlinarith
  have hw1 : 1 ≤ w := by omega
  set P2 := P * x with hP2d
  set Q2 := Q * (x - 1) with hQ2d
  set E := 2 * D * Q2 with hEd
  set Dn := E - C * P2 with hDnd
  set wc := (E - 1) / Dn with hWcd
  simp only [bandC_leafFound] at hne
  rw [decide_eq_false_iff_not] at hne
  -- Dn > 0 is forced by any leaf equation
  have hDn : 0 < Dn := by
    by_contra hc
    have hle : E ≤ C * P2 := by
      have : Dn = 0 := by omega
      omega
    have h1 : E * w = E * (w - 1) + E := by
      cases w with
      | zero => omega
      | succ w => simp [Nat.succ_eq_add_one]; ring
    have h2 : C * P2 * w ≥ E * w := Nat.mul_le_mul_right w hle
    have h3 : E * w > E * (w - 1) + 1 := by omega
    omega
  -- w * Dn = E - 1
  have hmul : w * Dn = E - 1 := by
    have e1 : E * (w - 1) = E * w - E := by
      cases w with
      | zero => omega
      | succ w => simp [Nat.succ_eq_add_one]; ring
    rw [e1] at heq
    have e3 : Dn * w = E * w - C * P2 * w := by
      rw [hDnd, Nat.sub_mul]
    have hle : C * P2 ≤ E := by omega
    omega
  -- all leafFound components hold for wc = w, contradicting hne
  have hc2 : (E - 1) % Dn = 0 := by
    have : Dn ∣ E - 1 := ⟨w, by omega⟩
    exact Nat.dvd_iff_mod_eq_zero _ |>.mp this
  have hc3 : C * P2 * wc = E * (wc - 1) + 1 := by
    have hwc : wc = w := by
      rw [hWcd]
      exact (Nat.div_eq_of_eq_mul_right hDn (by omega : E - 1 = w * Dn)).symm
    rw [hwc]
    have : C * P2 * w = 2 * D * Q2 * (w - 1) + 1 := heq
    simpa [hEd, hQ2d, hP2d] using this
  have hc4 : x < wc := by
    have hwc : wc = w := by
      rw [hWcd]
      exact (Nat.div_eq_of_eq_mul_right hDn (by omega : E - 1 = w * Dn)).symm
    rw [hwc]; exact hwx
  exact hne ⟨hDn, hc2, hc3, hc4⟩

-- * (R) leaf-necessity prune.
theorem bandC_prod_map_le (xs : List ℕ) (h : ∀ y ∈ xs, 1 ≤ y) :
    (xs.map (· - 1)).prod ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.prod_cons]
    have hy1 : 1 ≤ y := h y (List.mem_cons_self y ys)
    have hys : ∀ z ∈ ys, 1 ≤ z := fun z hz => h z (List.mem_cons.mpr (Or.inr hz))
    calc (y - 1) * (ys.map (· - 1)).prod
        ≤ (y - 1) * ys.prod := Nat.mul_le_mul_left (y - 1) (ih hys)
      _ ≤ y * ys.prod := Nat.mul_le_mul_right ys.prod (by omega)

theorem bandC_r_nec (C D P Q : ℕ) (hC : 1 ≤ C) (hD : 1 ≤ D) (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    ∀ {xs : List ℕ} {w : ℕ},
      1 ≤ xs.length →
      (∀ y ∈ xs, 41 ≤ y) →
      (∀ y ∈ xs, y < w) →
      C * P * xs.prod * w = 2 * D * Q * (xs.map (· - 1)).prod * (w - 1) + 1 →
      0 < 2 * D * Q - C * P ∧ 2 * D * Q < xs.head! * (2 * D * Q - C * P) := by
  intro xs w hlen h41 hwx heq
  obtain ⟨x, rest, rfl⟩ : ∃ x rest, xs = x :: rest := by
    cases xs with
    | nil => omega
    | cons x rest => exact ⟨x, rest, rfl⟩
  have hx41 : 41 ≤ x := h41 x (List.mem_cons_self x rest)
  have hw : x < w := hwx x (List.mem_cons_self x rest)
  simp only [List.prod_cons, List.map_cons, List.prod_cons] at heq
  -- leaf-prefix inequality: D2*Q*(x-1)*rest'.prod > C*P*x*rest.prod
  have hleaf : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod >
      C * P * x * rest.prod := by
    have hQ2 : 1 ≤ Q * (x - 1) := by nlinarith
    have hE : 2 ≤ 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod := by
      have : 1 ≤ (rest.map (· - 1)).prod := by
        have : ∀ y ∈ rest.map (· - 1), 1 ≤ y := by
          intro y hy
          rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          have := h41 z (List.mem_cons.mpr (Or.inr hz))
          omega
        exact List.one_le_prod_of_one_le this
      nlinarith
    have hw1 : 1 ≤ w := by omega
    have e1 : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * w =
        2 * D * Q * (rest.map (· - 1)).prod * (x - 1) * w := by ring
    have h1 : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * w >
        2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1) + 1 := by
      have : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * w =
          2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1) +
            2 * D * Q * (x - 1) * (rest.map (· - 1)).prod := by
        cases w with
        | zero => omega
        | succ w => simp [Nat.succ_eq_add_one]; ring
      omega
    have h2 : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1) + 1 =
        C * P * x * rest.prod * w := by
      linarith [heq]
    have h3 : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * w > C * P * x * rest.prod * w := by
      omega
    have h4 : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod > C * P * x * rest.prod := by
      -- cancel w: a*w > b*w -> a > b (rest.prod regrouping via ring)
      have e5 : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * w =
          (2 * D * Q * (x - 1) * (rest.map (· - 1)).prod) * w := by ring
      have e6 : C * P * x * rest.prod * w = (C * P * x * rest.prod) * w := by ring
      rw [e5, e6] at h3
      exact Nat.lt_of_mul_lt_mul_right h3
    have e7 : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod =
        (2 * D * Q * (x - 1)) * (rest.map (· - 1)).prod := by ring
    have e8 : C * P * x * rest.prod = (C * P * x) * rest.prod := by ring
    rw [e7, e8] at h4
    -- rest'.prod ≤ rest.prod, but we need the OTHER direction for cancellation...
    -- actually: D2*Q*(x-1)*rest'.prod > C*P*x*rest.prod and rest.prod ≥ rest'.prod
    -- gives D2*Q*(x-1)*rest'.prod > C*P*x*rest'.prod only via rest.prod ≥ rest'.prod
    have hpm := bandC_prod_map_le rest (fun y hy => by
      have := h41 y (List.mem_cons.mpr (Or.inr hy)); omega)
    have e9 : C * P * x * rest.prod ≥ C * P * x * (rest.map (· - 1)).prod :=
      Nat.mul_le_mul_left (C * P * x) hpm
    omega
  -- cancel (x-1) > 0: D2*Q*(x-1) > C*P*x
  have h5 : 2 * D * Q * (x - 1) > C * P * x := by
    have hx1 : 0 < x - 1 := by omega
    have e1 : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod =
        (2 * D * Q * (x - 1)) * (rest.map (· - 1)).prod := by ring
    have e2 : C * P * x * rest.prod ≥ (C * P * x) * (rest.map (· - 1)).prod := by
      have hpm := bandC_prod_map_le rest (fun y hy => by
        have := h41 y (List.mem_cons.mpr (Or.inr hy)); omega)
      have e3 : C * P * x * rest.prod = (C * P * x) * rest.prod := by ring
      have e4 : (rest.map (· - 1)).prod ≤ rest.prod := hpm
      calc C * P * x * rest.prod = (C * P * x) * rest.prod := by ring
        _ ≥ (C * P * x) * (rest.map (· - 1)).prod :=
            Nat.mul_le_mul_left (C * P * x) hpm
        _ = (C * P * x) * (rest.map (· - 1)).prod := by ring
    have e5 : (2 * D * Q * (x - 1)) * (rest.map (· - 1)).prod >
        (C * P * x) * (rest.map (· - 1)).prod := by omega
    have e6 : (2 * D * Q * (x - 1)) * (rest.map (· - 1)).prod =
        (2 * D * Q * (x - 1)) * (rest.map (· - 1)).prod := rfl
    -- a*c > b*c with c = rest'.prod; cancellation needs the same right factor:
    have e7 : (C * P * x) * (rest.map (· - 1)).prod ≤ C * P * x * rest.prod := by
      have hpm := bandC_prod_map_le rest (fun y hy => by
        have := h41 y (List.mem_cons.mpr (Or.inr hy)); omega)
      calc (C * P * x) * (rest.map (· - 1)).prod ≤ (C * P * x) * rest.prod :=
            Nat.mul_le_mul_left (C * P * x) hpm
        _ = C * P * x * rest.prod := by ring
    -- from hleaf: D2*Q*(x-1)*rest'.prod > C*P*x*rest.prod ≥ C*P*x*rest'.prod
    have e8 : (2 * D * Q * (x - 1)) * (rest.map (· - 1)).prod >
        (C * P * x) * (rest.map (· - 1)).prod := by omega
    have e9' : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod =
        (2 * D * Q * (x - 1)) * (rest.map (· - 1)).prod := by ring
    rw [e9'] at e8
    -- hmm: e8 has rest'.prod on both sides only after regrouping the left;
    -- left side is D2*Q*(x-1)*rest'.prod = (D2*Q*(x-1))*rest'.prod ✓ same
    exact Nat.lt_of_mul_lt_mul_right e8
  have h6 : 2 * D * Q > C * P := by
    have hx1 : 0 < x - 1 := by omega
    have e1 : C * P * x ≥ C * P * (x - 1) + C * P := by
      have : C * P * x = C * P * (x - 1) + C * P := by
        have : x = (x - 1) + 1 := by omega
        rw [this]; ring
      omega
    have e2 : 2 * D * Q * (x - 1) > C * P * (x - 1) := by omega
    have e3 : 2 * D * Q * (x - 1) = (2 * D * Q) * (x - 1) := by ring
    have e4 : C * P * (x - 1) = (C * P) * (x - 1) := by ring
    rw [e3, e4] at e2
    exact Nat.lt_of_mul_lt_mul_right e2
  refine ⟨by omega, ?_⟩
  -- x * (D2*Q - C*P) > D2*Q
  have e1 : x * (2 * D * Q - C * P) = x * (2 * D * Q) - x * (C * P) := by
    rw [Nat.mul_sub]
  have e2 : 2 * D * Q * (x - 1) = 2 * D * Q * x - 2 * D * Q := by
    rw [Nat.mul_sub]
    have : 2 * D * Q * 1 = 2 * D * Q := by ring
    omega
  have e3 : 2 * D * Q * x = x * (2 * D * Q) := by ring
  have e4 : C * P * x = x * (C * P) := by ring
  omega

-- * Factor and product bounds shared by (C)- and cap-necessity.
theorem bandC_factor (x y : ℕ) (h : x + 2 ≤ y) : (y - 1) * (x + 2) ≥ y * (x + 1) := by
  obtain ⟨z, rfl⟩ : ∃ z, y = x + 2 + z := Nat.exists_eq_add_of_le h
  have e : x + 2 + z - 1 = x + 1 + z := by omega
  rw [e]
  ring_nf
  omega

theorem bandC_prod_bound (x : ℕ) : ∀ (rest : List ℕ),
    (∀ y ∈ rest, x + 2 ≤ y) →
    (rest.map (· - 1)).prod * (x + 2) ^ rest.length ≥ rest.prod * (x + 1) ^ rest.length := by
  intro rest
  induction rest with
  | nil => simp
  | cons y ys ih =>
    intro hy
    have hyx : x + 2 ≤ y := hy y (List.mem_cons_self y ys)
    have hys : ∀ z ∈ ys, x + 2 ≤ z := fun z hz => hy z (List.mem_cons.mpr (Or.inr hz))
    have h1 := ih hys
    have hf : (y - 1) * (x + 2) ≥ y * (x + 1) := bandC_factor x y hyx
    calc (y - 1) * (ys.map (· - 1)).prod * (x + 2) ^ (ys.length + 1)
        = ((y - 1) * (x + 2)) * ((ys.map (· - 1)).prod * (x + 2) ^ ys.length) := by
          rw [pow_succ]; ring
      _ ≥ (y * (x + 1)) * (ys.prod * (x + 1) ^ ys.length) := Nat.mul_le_mul hf h1
      _ = y * ys.prod * (x + 1) ^ (ys.length + 1) := by rw [pow_succ]; ring

theorem bandC_gap_walk (xs : List ℕ)
    (hg : ∀ a, a + 1 < xs.length → xs.getD a 0 + 2 ≤ xs.getD (a + 1) 0) :
    ∀ j, j < xs.length → xs.getD 0 0 + 2 * j ≤ xs.getD j 0 := by
  intro j
  induction j with
  | zero => intro _; omega
  | succ j ih =>
    intro hj
    have h1 := hg j (by omega)
    have h2 := ih (by omega)
    omega

theorem bandC_mem_getD : ∀ (l : List ℕ) (y : ℕ), y ∈ l →
    ∃ n, n < l.length ∧ l.getD n 0 = y := by
  intro l
  induction l with
  | nil => intro y hy; simp at hy
  | cons a as ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨n, hn1, hn2⟩ := ih y hy'
      exact ⟨n + 1, by simp [hn1], by simp [List.getD_cons_succ, hn2]⟩

-- * (C)-necessity: the solution's head passes the node's ok-predicate.
theorem bandC_c_nec (C D : ℕ) (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ∀ {fuel P Q : ℕ} {xs : List ℕ} {w : ℕ},
      xs.length = fuel → 1 ≤ fuel → 1 ≤ P → 1 ≤ Q →
      (∀ y ∈ xs, 41 ≤ y) → (∀ y ∈ xs, Nat.Prime y) →
      (∀ a, a + 1 < xs.length → xs.getD a 0 + 2 ≤ xs.getD (a + 1) 0) →
      Nat.Prime w → (∀ y ∈ xs, y < w) →
      C * P * xs.prod * w = 2 * D * Q * (xs.map (· - 1)).prod * (w - 1) + 1 →
      2 * D * Q * (xs.head! - 1) * (xs.head! + 1) ^ fuel <
        C * P * xs.head! * (xs.head! + 2) ^ fuel := by
  intro fuel P Q xs w hlen hf hP hQ h41 hpr hg hpw hwx heq
  obtain ⟨x, rest, rfl⟩ : ∃ x rest, xs = x :: rest := by
    cases xs with
    | nil => omega
    | cons x rest => exact ⟨x, rest, rfl⟩
  have hx41 : 41 ≤ x := h41 x (List.mem_cons_self x rest)
  have hpx : Nat.Prime x := hpr x (List.mem_cons_self x rest)
  have hwx' : x < w := hwx x (List.mem_cons_self x rest)
  have hw2 : x + 2 ≤ w := by
    by_contra hc
    push Not at hc
    have hweq : w = x + 1 := by omega
    have hxodd : x % 2 = 1 := (Nat.Prime.eq_two_or_odd hpx).resolve_left (by omega)
    have hwodd : w % 2 = 1 :=
      (Nat.Prime.eq_two_or_odd hpw).resolve_left (by omega)
    rw [hweq] at hwodd
    omega
  have hrest : ∀ y ∈ rest, x + 2 ≤ y := by
    intro y hy
    obtain ⟨n, hn1, hn2⟩ := bandC_mem_getD rest y hy
    have e1 : xs.getD (n + 1) 0 = rest.getD n 0 := by
      rw [List.getD_cons_succ]
    have e2 : xs.getD 0 0 + 2 * (n + 1) ≤ xs.getD (n + 1) 0 :=
      bandC_gap_walk xs hg (n + 1) (by
        have : xs.length = rest.length + 1 := by simp
        omega)
    have e3 : xs.getD 0 0 = x := by simp
    omega
  simp only [List.prod_cons, List.map_cons, List.prod_cons] at heq
  have hAB : C * P * x * rest.prod * w >
      2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1) := by omega
  have hpb := bandC_prod_bound x rest hrest
  have hleaf : (w - 1) * (x + 2) ≥ w * (x + 1) := bandC_factor x w hw2
  have hfuel : fuel = rest.length + 1 := by simp [hlen]
  have hbig : (2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1)) * (x + 2) ^ fuel ≥
      (2 * D * Q * (x - 1) * rest.prod * w) * (x + 1) ^ fuel := by
    rw [hfuel, pow_succ, pow_succ]
    have e1 : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1) *
        ((x + 2) ^ rest.length * (x + 2)) =
        (2 * D * Q * (x - 1)) * ((rest.map (· - 1)).prod * (x + 2) ^ rest.length) *
          ((w - 1) * (x + 2)) := by ring
    have e2 : 2 * D * Q * (x - 1) * rest.prod * w *
        ((x + 1) ^ rest.length * (x + 1)) =
        (2 * D * Q * (x - 1)) * (rest.prod * (x + 1) ^ rest.length) * (w * (x + 1)) := by ring
    rw [e1, e2]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left (2 * D * Q * (x - 1)) hpb) hleaf
  have h1 : (C * P * x * rest.prod * w) * (x + 2) ^ fuel >
      (2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1)) * (x + 2) ^ fuel :=
    Nat.mul_lt_mul_of_pos_right hAB (by positivity)
  have h2 : (C * P * x * rest.prod * w) * (x + 2) ^ fuel >
      (2 * D * Q * (x - 1) * rest.prod * w) * (x + 1) ^ fuel := by omega
  have e1 : (C * P * x * rest.prod * w) * (x + 2) ^ fuel =
      (C * P * x * (x + 2) ^ fuel) * (rest.prod * w) := by ring
  have e2 : (2 * D * Q * (x - 1) * rest.prod * w) * (x + 1) ^ fuel =
      (2 * D * Q * (x - 1) * (x + 1) ^ fuel) * (rest.prod * w) := by ring
  rw [e1, e2] at h2
  have h3 : C * P * x * (x + 2) ^ fuel > 2 * D * Q * (x - 1) * (x + 1) ^ fuel :=
    Nat.lt_of_mul_lt_mul_right h2
  simpa using h3

-- * cap-necessity: the solution's level-i prime passes the T_i cap predicate.
theorem bandCG_getD_ge_41 (j : ℕ) (hj : j < bandCG.length) : 41 ≤ bandCG.getD j 0 := by
  have : j ≤ 11 := by
    rw [bandCG_len] at hj; omega
  interval_cases j <;> simp [bandCG]

theorem bandCTD_pos (j : ℕ) (hj : j ≤ bandCG.length) : 1 ≤ bandCTD j := by
  induction j with
  | zero => simp [bandCTD]
  | succ j ih =>
    have hj' : j < bandCG.length := by omega
    have h41 : 41 ≤ bandCG.getD j 0 := bandCG_getD_ge_41 j hj'
    simp [bandCTD_succ]
    have : 1 ≤ bandCG.getD j 0 - 1 := by omega
    nlinarith [ih]

theorem bandCTN_pos (j : ℕ) (hj : j ≤ bandCG.length) : 1 ≤ bandCTN j := by
  induction j with
  | zero => simp [bandCTN]
  | succ j ih =>
    have hj' : j < bandCG.length := by omega
    have h41 : 41 ≤ bandCG.getD j 0 := bandCG_getD_ge_41 j hj'
    simp [bandCTN_succ]
    nlinarith [ih]

theorem bandC_cap_nec (m C D i : ℕ) (hC : 1 ≤ C) (hD : 1 ≤ D) (hi : i ≤ bandCG.length) :
    ∀ {P Q x : ℕ} {rest : List ℕ} {w : ℕ},
      1 ≤ P → 1 ≤ Q →
      P * bandCTD i ≤ Q * bandCTN i →
      m - 1 - i = rest.length + 1 →
      (∀ y ∈ rest, x + 2 ≤ y) →
      x + 2 ≤ w →
      C * P * x * rest.prod * w =
        2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1) + 1 →
      2 * D * bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) <
        C * bandCTN i * x * (x + 2) ^ (m - 1 - i) := by
  intro P Q x rest w hP hQ hinv hkm hrest hwx heq
  have hAB : C * P * x * rest.prod * w >
      2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1) := by omega
  -- step 1: multiply by bandCTD i * (x+2)^(m-1-i), apply the product bound
  have hpb := bandC_prod_bound x rest hrest
  have hleaf : (w - 1) * (x + 2) ≥ w * (x + 1) := bandC_factor x w hwx
  have hctd : 1 ≤ bandCTD i := bandCTD_pos i (by omega)
  -- generalize over the exponent: prove for k = rest.length + 1
  have key : ∀ k : ℕ, k = rest.length + 1 →
      C * P * x * (x + 2) ^ k > 2 * D * Q * (x - 1) * (x + 1) ^ k := by
    intro k hk
    have hbig : (2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1)) *
        (bandCTD i * (x + 2) ^ k) ≥
        (bandCTD i) * (2 * D * Q * (x - 1) * rest.prod * w * (x + 1) ^ k) := by
      rw [hk, pow_succ]
      have e1 : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1) *
          (bandCTD i * ((x + 2) ^ rest.length * (x + 2))) =
          bandCTD i * (2 * D * Q * (x - 1)) *
            ((rest.map (· - 1)).prod * (x + 2) ^ rest.length) * ((w - 1) * (x + 2)) := by ring
      have e2 : bandCTD i * (2 * D * Q * (x - 1) * rest.prod * w *
          ((x + 1) ^ rest.length * (x + 1))) =
          bandCTD i * (2 * D * Q * (x - 1)) * (rest.prod * (x + 1) ^ rest.length) *
            (w * (x + 1)) := by ring
      rw [e1, e2]
      have hF : bandCTD i * (2 * D * Q * (x - 1)) * (rest.prod * (x + 1) ^ rest.length) ≤
          bandCTD i * (2 * D * Q * (x - 1)) * ((rest.map (· - 1)).prod * (x + 2) ^ rest.length) :=
        Nat.mul_le_mul_left (bandCTD i * (2 * D * Q * (x - 1))) hpb
      exact Nat.mul_le_mul hF hleaf
    have h1 : (C * P * x * rest.prod * w) * (bandCTD i * (x + 2) ^ k) >
        (2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1)) *
          (bandCTD i * (x + 2) ^ k) :=
      Nat.mul_lt_mul_of_pos_right hAB (by positivity)
    have h2 : (C * P * x * rest.prod * w) * (bandCTD i * (x + 2) ^ k) >
        bandCTD i * (2 * D * Q * (x - 1) * rest.prod * w * (x + 1) ^ k) := by omega
    have e3 : (C * P * x * rest.prod * w) * (bandCTD i * (x + 2) ^ k) =
        (C * P * x * (x + 2) ^ k) * (rest.prod * w * bandCTD i) := by ring
    have e4 : bandCTD i * (2 * D * Q * (x - 1) * rest.prod * w * (x + 1) ^ k) =
        (2 * D * Q * (x - 1) * (x + 1) ^ k) * (rest.prod * w * bandCTD i) := by ring
    rw [e3, e4] at h2
    exact Nat.lt_of_mul_lt_mul_right h2
  have h2 := key (m - 1 - i) hkm
  -- final: C*tn*x*(x+2)^k > D2*td*(x-1)*(x+1)^k via hinv and cancellation of Q
  have h8 : (C * bandCTN i * x * (x + 2) ^ (m - 1 - i)) * Q >
      (2 * D * bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i)) * Q := by
    have h2td : (C * P * x * (x + 2) ^ (m - 1 - i)) * bandCTD i >
        (2 * D * Q * (x - 1) * (x + 1) ^ (m - 1 - i)) * bandCTD i :=
      Nat.mul_lt_mul_of_pos_right h2 (by omega)
    calc (C * bandCTN i * x * (x + 2) ^ (m - 1 - i)) * Q
        = (C * x * (x + 2) ^ (m - 1 - i)) * (bandCTN i * Q) := by ring
      _ = (C * x * (x + 2) ^ (m - 1 - i)) * (Q * bandCTN i) := by ring
      _ ≥ (C * x * (x + 2) ^ (m - 1 - i)) * (P * bandCTD i) :=
          Nat.mul_le_mul_left (C * x * (x + 2) ^ (m - 1 - i)) hinv
      _ = (C * P * x * (x + 2) ^ (m - 1 - i)) * bandCTD i := by ring
      _ > (2 * D * Q * (x - 1) * (x + 1) ^ (m - 1 - i)) * bandCTD i := h2td
      _ = (2 * D * bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i)) * Q := by ring
  exact Nat.lt_of_mul_lt_mul_right h8

-- * `List.all` reflection.
theorem bandC_all_true {α : Type} : ∀ (l : List α) (f : α → Bool), l.all f = true →
    ∀ x ∈ l, f x = true := by
  intro l
  induction l with
  | nil => intro f _ x hx; cases hx
  | cons a as ih =>
    intro f h x hx
    have h1 : (a :: as).all f = (f a && as.all f) := by
      simp [List.all]
    rw [h1] at h
    have h2 : f a = true ∧ as.all f = true := by
      simpa using h
    rcases hx with rfl | hx
    · exact h2.1
    · exact ih f h2.2 x hx

-- * Node-level solution predicate (with the two search invariants).
def BandCNodeSol (m C D : ℕ) (fuel i prev P Q : ℕ) : Prop :=
  ∃ (xs : List ℕ) (w : ℕ),
    xs.length = fuel ∧
    (∀ y ∈ xs, 41 ≤ y) ∧
    (∀ y ∈ xs, Nat.Prime y) ∧
    (∀ a, a + 1 < xs.length → xs.getD a 0 + 2 ≤ xs.getD (a + 1) 0) ∧
    prev + 2 ≤ xs.head! ∧
    Nat.Prime w ∧
    (∀ y ∈ xs, y < w) ∧
    C * P * xs.prod * w = 2 * D * Q * (xs.map (· - 1)).prod * (w - 1) + 1 ∧
    P * bandCTD i ≤ Q * bandCTN i ∧
    bandCG.getD i 0 ≤ xs.head!

-- * The search (t380 mirror). `run.1 = true` = exhausted with no solution found.
def bandC_leafNoSol (C D P Q x : ℕ) : Bool := !bandC_leafFound C D P Q x

def bandCRec (m C D : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ
  | 0, _, _, _, _ => (true, 1)
  | f + 1, i, prev, P, Q =>
    let D2 := 2 * D
    let k := D2 * Q - C * P
    if k == 0 then (true, 1)
    else
      let lo := max 41 (max (prev + 2) (D2 * Q / k + 1))
      match bandCapAt m C D i with
      | none => (true, 1)
      | some cap =>
        let okp := bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q
        let X0 := f + 1 + 3 + (f + 2) * C * P / k
        if okp lo = false then (true, 1)
        else
          let bnd := bandBsearch okp lo X0 (X0 - lo)
          let hiScan := if cap < 1000000 then min bnd cap else bnd
          if lo > hiScan then (true, 1)
          else
            let xs := (List.range' lo (hiScan - lo + 1)).filter Nat.Prime
            let results := xs.map (fun x =>
              if f == 0 then (bandC_leafNoSol C D P Q x, 0)
              else bandCRec m C D f (i + 1) x (P * x) (Q * (x - 1)))
            (results.all Prod.fst, 1 + results.foldr (fun r acc => r.2 + acc) 0)

def bandC_rootRun (m C D : ℕ) : Bool × ℕ := bandCRec m C D (m - 1) 0 39 1 1

def BandCSol (m C D : ℕ) : Prop := BandCNodeSol m C D (m - 1) 0 39 1 1

-- * The kernel spine. PROOF NEXT TURN (r1): the structure is --
/-- If the search reports exhaustion at a node, no node-level solution exists.
`hG` keeps every G-index in range (`i + fuel <= 12` covers m <= 13). -/
theorem bandCRec_sound (m C D : ℕ) :
    ∀ (fuel i prev P Q : ℕ), 1 ≤ fuel → i + fuel ≤ bandCG.length →
      (bandCRec m C D fuel i prev P Q).1 = true →
      ¬ BandCNodeSol m C D fuel i prev P Q := by
  intro fuel
  induction fuel with
  | zero => intro i prev P Q hf _ _ _; omega
  | succ f ih =>
    intro i prev P Q hf hG hrun hsol
    obtain ⟨xs, w, hlen, h41, hpr, hg, hprev, hpw, hwx, heq, hinv, hgi⟩ := hsol
    -- UNFOLD + BRANCH ANALYSIS (r1 target):
    --   simp only [bandCRec] at hrun; split the k==0 / cap / okp-lo / lo>hiScan
    --   ifs and the bandCapAt match; each prune branch is contradicted by
    --   bandC_r_nec (k=0), bandC_cap_nec + bandC_shape_down + bandCapPred_iff
    --   (cap none), bandC_c_nec + bandC_ok_iff + bandC_shape_down (okp lo),
    --   bandC_okX0_false (head < X0), bandBsearch_spec (head <= bnd),
    --   bandC_all_true + List.mem_filter/mem_range' (head scanned);
    --   the recursive branch rebuilds the child BandCNodeSol (rest, hinv via
    --   hgi + bandCTD/N_succ, hgi via bandCG_step) and applies ih.
    sorry

theorem bandC_elim (m C D : ℕ) (hG : m - 1 ≤ bandCG.length) (hC : 1 ≤ C) (hD : 1 ≤ D)
    (hrun : (bandC_rootRun m C D).1 = true) : ¬ BandCSol m C D :=
  bandCRec_sound m C D (m - 1) 0 39 1 1 (by omega) hG hrun
