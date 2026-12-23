import Mathlib

/-
bandC_k2_dfs_cert.lean (t14, GENERATED from bandC_k2_soundcaps.json by
.oma/scratch/bandC_k2_dfs_certgen_t14.py - do not edit by hand).

Machine certificate for the LAST 48 Band-C k=2, m>=3 skeletons of the
oeis-a215486 H1 kit: 35 dfs + 13 sound_dead (676 = 623 death-pair + 5 cap-dead
+ 48 here; see bandC_k2_death_cert.lean for the first 628).

Each elimination is  bandC_elim m C D _ _ _ _ (by native_decide) :
not-BandCSol m C D, i.e. the kernel-checked DFS soundness core
(bandC_k2_dfs_core.lean, ZERO sorry, RC=0 at t13) applied to a compiled
evaluation of bandC_rootRun = (m-1, 0, 39, 1, 1). Trust model: native_decide
(compiled eval), standard for the ~559K-node trees; the PRUNING logic itself
is kernel-checked, only the search trace rides on compiled eval.

Node-count cross-check vs the Python replay (t380_soundcaps.py):
  * 28 cap-effective dfs skeletons: EXACT equality  nodes = JSON nodes;
  * 7 ceiling (cap=10^6) dfs skeletons:  JSON nodes <= Lean nodes
    (Lean may explore extra scan nodes at the ceiling; completeness only);
  * 13 sound_dead skeletons: no DFS in the Python replay (dead_level cap
    predicate is unsatisfiable), so no node-count example - the Lean DFS
    re-derives the kill directly (small trees).
-/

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
    | nil => intro m hm; simp at hm
    | cons a as ih =>
      intro m hm
      cases m with
      | zero => simp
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
    have hne : pred hi ≠ true := by rw [hph]; exact Bool.false_ne_true
    by_cases hxi : x = hi
    · rw [hxi] at hpx
      exact absurd hpx hne
    · omega
  | succ f ih =>
    by_cases h : lo + 1 = hi
    · have hred : bandBsearch pred lo hi (f + 1) = lo := by
        rw [show hi = lo + 1 from by omega]
        simp [bandBsearch]
      rw [hred]
      refine ⟨hpt, by omega, by omega, ?_⟩
      intro x hx1 hx2 hpx
      by_cases hxi : x ≤ lo
      · exact hxi
      · push Not at hxi
        have hxi' : x = lo + 1 := by omega
        rw [hxi'] at hpx
        rw [h] at hpx
        rw [hph] at hpx
        exact False.elim (Bool.false_ne_true hpx)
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
        · exact hr4 x hx3 hx2 hpx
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
        · have hcontr : pred ((lo + hi) / 2) = true :=
              hdc (by omega : 1 ≤ (lo + hi) / 2) hx3 hpx
          rw [hcontr] at hpm'
          exact False.elim (Bool.false_ne_true hpm'.symm)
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
        _ = Q * (x - 1) * (x + 1) ^ rem * (bandC_nG C D * C) := by
          rw [mul_comm (bandC_dG C D) (2 * D), ← hnc]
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
        _ = bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) * (bandC_nG C D * C) := by
          rw [mul_comm (bandC_dG C D) (2 * D), ← hnc]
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
    have e1 : y * (y + z - 1) = y * (y - 1) + y * z := by
      have e1' : y + z - 1 = (y - 1) + z := by omega
      rw [e1']; ring
    have e2 : (y + z) * (y - 1) = y * (y - 1) + z * (y - 1) := by ring
    have h2 : z * (y - 1) ≤ y * z := by
      rw [Nat.mul_comm z (y - 1)]
      exact Nat.mul_le_mul_right z (by omega : y - 1 ≤ y)
    rw [e1, e2]
    exact Nat.add_le_add_left h2 _
  have hgx : (y + 2) * (x + 1) ≥ (x + 2) * (y + 1) := by
    obtain ⟨z, rfl⟩ : ∃ z, x = y + z := Nat.exists_eq_add_of_le hxy
    have e1 : (y + z + 2) * (y + 1) = (y + 2) * (y + 1) + z * (y + 1) := by ring
    have e2 : (y + 2) * (y + z + 1) = (y + 2) * (y + 1) + z * (y + 2) := by ring
    have h2 : z * (y + 1) ≤ z * (y + 2) :=
      Nat.mul_le_mul (Nat.le_refl z) (by omega : y + 1 ≤ y + 2)
    rw [e1, e2]
    exact Nat.add_le_add_left h2 _
  have hpow : ((y + 2) * (x + 1)) ^ rem ≥ ((x + 2) * (y + 1)) ^ rem := by
    gcongr
  have hmul : y * (y + 2) ^ rem * (x - 1) * (x + 1) ^ rem ≥
      x * (x + 2) ^ rem * (y - 1) * (y + 1) ^ rem := by
    calc y * (y + 2) ^ rem * (x - 1) * (x + 1) ^ rem
        = (y * (x - 1)) * ((y + 2) * (x + 1)) ^ rem := by
          rw [mul_pow]; ring
      _ ≥ (x * (y - 1)) * ((x + 2) * (y + 1)) ^ rem := Nat.mul_le_mul hfx hpow
      _ = x * (x + 2) ^ rem * (y - 1) * (y + 1) ^ rem := by
          rw [mul_pow]; ring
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
  rw [e2, e3, e1]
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
      have hid := bandC_step_id x rem (by omega)
      rw [Nat.mul_comm x (x - rem - 3)] at hid
      omega
    have e1 : x - rem - 1 - 2 = x - rem - 3 := by omega
    calc (x - rem - 1 - 2) * x ^ (rem + 1 + 1)
        = (x - rem - 3) * x * x ^ (rem + 1) := by rw [e1]; ring
      _ ≤ (x - rem - 2) * (x - 1) * x ^ (rem + 1) :=
          Nat.mul_le_mul_right (x ^ (rem + 1)) h3
      _ = (x - rem - 2) * x ^ (rem + 1) * (x - 1) := by ring
      _ ≤ (x - 1) ^ (rem + 2) * (x - 1) := Nat.mul_le_mul_right (x - 1) h1
      _ = (x - 1) ^ (rem + 1 + 2) := by
          rw [show rem + 1 + 2 = (rem + 2) + 1 from by omega, pow_succ (x - 1) (rem + 2)]

-- * Bernoulli reciprocal bound powering the X0 lemma.
theorem bandC_bern_recip (X : ℕ) : ∀ rem, rem + 3 ≤ X →
    (X + 2) ^ rem * (X + 1 - rem) ≤ (X + 1) ^ (rem + 1) := by
  intro rem
  induction rem with
  | zero => intro _; simp
  | succ r ih =>
    intro hx
    have hXr : r + 3 ≤ X := by omega
    have h1 := ih hXr
    have hstep : (X + 2) * (X - r) ≤ (X + 1) * (X + 1 - r) := by
      obtain ⟨z, hz⟩ : ∃ z, X = r + 3 + z := Nat.exists_eq_add_of_le hXr
      subst hz
      have e1 : r + 3 + z - r = z + 3 := by omega
      have e2 : r + 3 + z + 1 - r = z + 4 := by omega
      rw [e1, e2]
      have e3 : (r + 3 + z + 2) * (z + 3) + (r + 1) = (r + 3 + z + 1) * (z + 4) := by ring
      omega
    calc (X + 2) ^ (r + 1) * (X + 1 - (r + 1))
        = (X + 2) ^ r * ((X + 2) * (X - r)) := by
          have e : X + 1 - (r + 1) = X - r := by omega
          rw [e, pow_succ]
          ring
      _ ≤ (X + 2) ^ r * ((X + 1) * (X + 1 - r)) := Nat.mul_le_mul_left _ hstep
      _ = (X + 1) * ((X + 2) ^ r * (X + 1 - r)) := by ring
      _ ≤ (X + 1) * (X + 1) ^ (r + 1) := Nat.mul_le_mul_left _ h1
      _ = (X + 1) ^ (r + 1 + 1) := by rw [pow_succ (X + 1) (r + 1)]; ring

-- * X0: node-specific bound making the (C)-predicate false beyond it.
/-- With `k > 0`, `A >= 1` and `X0 = rem+3+(rem+1)*A/k`, the (C)-inequality
`A*X0*(X0+2)^rem > (A+k)*(X0-1)*(X0+1)^rem` FAILS (so `bandBsearch` on `[lo, X0]`
is well-formed and every ok-true point is < X0). -/
theorem bandC_okX0_false (A k rem X0 : ℕ) (hA : 1 ≤ A) (hk : 0 < k)
    (hX0 : X0 = rem + 3 + (rem + 1) * A / k) :
    ¬ (A * X0 * (X0 + 2) ^ rem > (A + k) * (X0 - 1) * (X0 + 1) ^ rem) := by
  intro h
  have hX3 : rem + 3 ≤ X0 := by rw [hX0]; exact Nat.le_add_right _ _
  have hbern : (X0 + 2) ^ rem * (X0 + 1 - rem) ≤ (X0 + 1) ^ (rem + 1) :=
    bandC_bern_recip X0 rem hX3
  -- key algebra: A*X0*(X0+1) <= (A+k)*(X0-1)*(X0+1-rem)
  have hB1 : A * X0 * (X0 + 1) ≤ (A + k) * (X0 - 1) * (X0 + 1 - rem) := by
    set t := (rem + 1) * A / k with ht
    set r := (rem + 1) * A % k with hr
    have hd : (rem + 1) * A = k * t + r := by
      rw [ht, hr, Nat.div_add_mod]
    have hm : r < k := by rw [hr]; exact Nat.mod_lt _ hk
    have hfloor : A * (rem + 1) + 1 ≤ k * (t + 1) := by
      have eA : (rem + 1) * A = A + rem * A := by ring
      have eA2 : A * (rem + 1) = A + rem * A := by ring
      have eK : k * (t + 1) = k * t + k := by ring
      omega
    set M := (rem + 1) * t + rem ^ 2 + 3 * rem + 4 with hM
    set Q := t ^ 2 + (rem + 6) * t + 4 * rem + 8 with hQ
    have hG : A * M ≤ k * Q := by
      have eD : k * (rem + 1) * Q + M = k * (t + 1) * M +
          (t * (k * (3 * rem + 1) + rem + 1) + k * (3 * rem ^ 2 + 9 * rem + 4) +
            (rem ^ 2 + 3 * rem + 4)) := by
        simp only [hQ, hM]; ring
      have hst2 : A * (rem + 1) * M + M ≤ k * (t + 1) * M := by
        have hmm := Nat.mul_le_mul_right M hfloor
        have e : (A * (rem + 1) + 1) * M = A * (rem + 1) * M + M := by ring
        rwa [e] at hmm
      have h4 : k * (rem + 1) * Q ≥ A * (rem + 1) * M := by omega
      have eR1 : k * (rem + 1) * Q = (rem + 1) * (k * Q) := by ring
      have eR2 : A * (rem + 1) * M = (rem + 1) * (A * M) := by ring
      rw [eR1, eR2] at h4
      exact Nat.le_of_mul_le_mul_left h4 (by omega)
    have eX1 : X0 - 1 = rem + 2 + t := by rw [hX0]; omega
    have eX2 : X0 + 1 - rem = t + 4 := by rw [hX0]; omega
    have eX3 : X0 + 1 = rem + 4 + t := by rw [hX0]; omega
    have eF : A * (rem + 3 + t) * (rem + 4 + t) + k * Q =
        (A + k) * (rem + 2 + t) * (t + 4) + A * M := by
      simp only [hQ, hM]; ring
    have hfin2 : A * (rem + 3 + t) * (rem + 4 + t) + A * M ≤
        (A + k) * (rem + 2 + t) * (t + 4) + A * M := by omega
    have hgoal : A * (rem + 3 + t) * (rem + 4 + t) ≤
        (A + k) * (rem + 2 + t) * (t + 4) := Nat.le_of_add_le_add_right hfin2
    rw [eX2, eX3, eX1, hX0]
    exact hgoal
  have hpos : 0 < X0 + 1 - rem := by omega
  have h1 : A * X0 * (X0 + 2) ^ rem * (X0 + 1 - rem) ≤ A * X0 * (X0 + 1) ^ (rem + 1) := by
    have e : A * X0 * (X0 + 2) ^ rem * (X0 + 1 - rem)
        = A * X0 * ((X0 + 2) ^ rem * (X0 + 1 - rem)) := by ring
    rw [e]
    exact Nat.mul_le_mul_left _ hbern
  have h2 : A * X0 * (X0 + 1) ^ (rem + 1) ≤
      (A + k) * (X0 - 1) * (X0 + 1 - rem) * (X0 + 1) ^ rem := by
    have ep : (X0 + 1) ^ (rem + 1) = (X0 + 1) * (X0 + 1) ^ rem := pow_succ' _ _
    rw [ep]
    have e2 : A * X0 * ((X0 + 1) * (X0 + 1) ^ rem)
        = (A * X0 * (X0 + 1)) * (X0 + 1) ^ rem := by ring
    have e3 : (A + k) * (X0 - 1) * (X0 + 1 - rem) * (X0 + 1) ^ rem
        = ((A + k) * (X0 - 1) * (X0 + 1 - rem)) * (X0 + 1) ^ rem := by ring
    rw [e2, e3]
    exact Nat.mul_le_mul_right _ hB1
  have e4 : (A + k) * (X0 - 1) * (X0 + 1 - rem) * (X0 + 1) ^ rem
      = (A + k) * (X0 - 1) * (X0 + 1) ^ rem * (X0 + 1 - rem) := by ring
  have hstep : A * X0 * (X0 + 2) ^ rem * (X0 + 1 - rem) ≤
      (A + k) * (X0 - 1) * (X0 + 1) ^ rem * (X0 + 1 - rem) :=
    le_trans h1 (le_trans h2 (le_of_eq e4))
  have hlt := Nat.mul_lt_mul_of_pos_right h hpos
  omega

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
  have hE : 2 ≤ 2 * D * (Q * (x - 1)) := by
    have h1 : 1 ≤ x - 1 := by omega
    have h2 : 1 ≤ D * Q := by nlinarith
    have h3 : 1 ≤ D * Q * (x - 1) := by nlinarith
    have h4 : 2 ≤ 2 * (D * Q * (x - 1)) := by nlinarith
    have e : 2 * D * (Q * (x - 1)) = 2 * (D * Q * (x - 1)) := by ring
    rw [e]; exact h4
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
      | succ w =>
        simp [Nat.succ_eq_add_one]
        have e : E * (w + 1) = E * w + E := by ring
        omega
    rw [e1] at heq
    have e3 : Dn * w = E * w - C * P2 * w := by
      rw [hDnd, Nat.sub_mul]
    have hle : C * P2 ≤ E := by omega
    have hwE : E ≤ E * w := by
      have := Nat.mul_le_mul_left E hw1
      simpa using this
    have ecm : w * Dn = Dn * w := Nat.mul_comm w Dn
    omega
  -- all leafFound components hold for wc = w, contradicting hne
  have hc2 : (E - 1) % Dn = 0 := by
    have ecm : Dn * w = w * Dn := Nat.mul_comm Dn w
    have : Dn ∣ E - 1 := ⟨w, by omega⟩
    exact Nat.dvd_iff_mod_eq_zero.mp this
  have hc3 : C * P2 * wc = E * (wc - 1) + 1 := by
    have hwc : wc = w := by
      rw [hWcd]
      rw [Nat.div_eq_of_eq_mul_right hDn
        (by have ecm := Nat.mul_comm Dn w; omega : E - 1 = Dn * w)]
    rw [hwc]
    have : C * P2 * w = 2 * D * Q2 * (w - 1) + 1 := heq
    simpa [hEd, hQ2d, hP2d] using this
  have hc4 : x < wc := by
    have hwc : wc = w := by
      rw [hWcd]
      rw [Nat.div_eq_of_eq_mul_right hDn
        (by have ecm := Nat.mul_comm Dn w; omega : E - 1 = Dn * w)]
    rw [hwc]; exact hwx
  exact hne ⟨hDn, hc2, hc3, hc4⟩

-- * (R) leaf-necessity prune.
theorem bandC_prod_map_le (xs : List ℕ) (h : ∀ y ∈ xs, 1 ≤ y) :
    (xs.map (· - 1)).prod ≤ xs.prod := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, List.prod_cons]
    have hy1 : 1 ≤ y := h y (List.mem_cons.mpr (Or.inl rfl))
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
    | nil => simp at hlen
    | cons x rest => exact ⟨x, rest, rfl⟩
  have hx41 : 41 ≤ x := h41 x (List.mem_cons.mpr (Or.inl rfl))
  have hw : x < w := hwx x (List.mem_cons.mpr (Or.inl rfl))
  simp only [List.prod_cons, List.map_cons, List.prod_cons] at heq
  have eg1 : C * P * (x * rest.prod) * w = C * P * x * rest.prod * w := by ring
  have eg2 : 2 * D * Q * ((x - 1) * (rest.map (· - 1)).prod) * (w - 1) =
      2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1) := by ring
  rw [eg1, eg2] at heq
  -- leaf-prefix inequality: D2*Q*(x-1)*rest'.prod > C*P*x*rest.prod
  have hleaf : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod >
      C * P * x * rest.prod := by
    have hx1 : 1 ≤ x - 1 := by omega
    have hQ2 : 1 ≤ Q * (x - 1) := by nlinarith
    have hE : 2 ≤ 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod := by
      have : 1 ≤ (rest.map (· - 1)).prod := by
        have : ∀ y ∈ rest.map (· - 1), 1 ≤ y := by
          intro y hy
          rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
          have := h41 z (List.mem_cons.mpr (Or.inr hz))
          omega
        exact List.one_le_prod_of_one_le this
      have h1 : 1 ≤ D * Q * (x - 1) := by nlinarith
      have h2 : 1 ≤ D * Q * (x - 1) * (rest.map (· - 1)).prod := by nlinarith
      have e : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod =
          2 * (D * Q * (x - 1) * (rest.map (· - 1)).prod) := by ring
      rw [e]; nlinarith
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
        C * P * x * rest.prod * w := heq.symm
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
      have hx1 : 1 ≤ x := by omega
      have h1 : C * P * (x - 1) + C * P = C * P * ((x - 1) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have h2 : (x - 1) + 1 = x := Nat.sub_add_cancel hx1
      rw [h2] at h1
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
  rw [e3] at e2
  rw [e4] at h5
  have hgoal : 2 * D * Q < x * (2 * D * Q - C * P) := by omega
  simpa using hgoal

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
    have hyx : x + 2 ≤ y := hy y (List.mem_cons.mpr (Or.inl rfl))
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
      exact ⟨n + 1, by simp only [List.length_cons]; omega,
        by rw [List.getD_cons_succ, hn2]⟩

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
    | nil => simp at hlen; omega
    | cons x rest => exact ⟨x, rest, rfl⟩
  have hx41 : 41 ≤ x := h41 x (List.mem_cons.mpr (Or.inl rfl))
  have hpx : Nat.Prime x := hpr x (List.mem_cons.mpr (Or.inl rfl))
  have hwx' : x < w := hwx x (List.mem_cons.mpr (Or.inl rfl))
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
    have e1 : (x :: rest).getD (n + 1) 0 = rest.getD n 0 := by
      rw [List.getD_cons_succ]
    have e2 : (x :: rest).getD 0 0 + 2 * (n + 1) ≤ (x :: rest).getD (n + 1) 0 :=
      bandC_gap_walk (x :: rest) hg (n + 1) (by
        have hl : (x :: rest).length = rest.length + 1 := by simp
        omega)
    have e3 : (x :: rest).getD 0 0 = x := by simp
    omega
  simp only [List.prod_cons, List.map_cons, List.prod_cons] at heq
  have eg1 : C * P * (x * rest.prod) * w = C * P * x * rest.prod * w := by ring
  have eg2 : 2 * D * Q * ((x - 1) * (rest.map (· - 1)).prod) * (w - 1) =
      2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1) := by ring
  rw [eg1, eg2] at heq
  have hAB : C * P * x * rest.prod * w >
      2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1) := by omega
  have hpb := bandC_prod_bound x rest hrest
  have hleaf : (w - 1) * (x + 2) ≥ w * (x + 1) := bandC_factor x w hw2
  have hfuel : fuel = rest.length + 1 := by rw [← hlen]; simp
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
    have ih' := ih (by omega)
    have h41 : 41 ≤ bandCG.getD j 0 := bandCG_getD_ge_41 j hj'
    rw [bandCTD_succ]
    have : 1 ≤ bandCG.getD j 0 - 1 := by omega
    nlinarith [ih']

theorem bandCTN_pos (j : ℕ) (hj : j ≤ bandCG.length) : 1 ≤ bandCTN j := by
  induction j with
  | zero => simp [bandCTN]
  | succ j ih =>
    have hj' : j < bandCG.length := by omega
    have ih' := ih (by omega)
    have h41 : 41 ≤ bandCG.getD j 0 := bandCG_getD_ge_41 j hj'
    rw [bandCTN_succ]
    nlinarith [ih']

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
      rw [hk, pow_succ, pow_succ]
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
    rcases List.mem_cons.mp hx with rfl | hx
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

-- * Helpers for the kernel spine.
/-- The gcd-reduced numerator stays positive when `D >= 1`. -/
theorem bandC_nG_pos (C D : ℕ) (hD : 1 ≤ D) : 1 ≤ bandC_nG C D := by
  have hdvd : bandC_g C D ∣ 2 * D := bandC_g_dvd_left C D
  have hg0 : 0 < bandC_g C D := Nat.pos_of_ne_zero fun h => by
    rw [h] at hdvd
    simp at hdvd
    omega
  have hle : bandC_g C D ≤ 2 * D := Nat.le_of_dvd (by omega) hdvd
  have h1 : 1 * bandC_g C D ≤ 2 * D := by simpa using hle
  exact (Nat.le_div_iff_mul_le hg0).mpr h1

/-- A nonempty chain of primes >= 41 has product >= 41. -/
theorem bandC_prod_ge_41 (xs : List ℕ) (hne : xs ≠ []) (h : ∀ y ∈ xs, 41 ≤ y) :
    41 ≤ xs.prod := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons y ys =>
    have hy1 : 1 ≤ ys.prod :=
      List.one_le_prod_of_one_le (fun z hz => by
        have := h z (List.mem_cons.mpr (Or.inr hz))
        omega)
    have hy : 41 ≤ y := h y (List.mem_cons.mpr (Or.inl rfl))
    simp only [List.prod_cons]
    calc 41 = 41 * 1 := by ring
      _ ≤ y * ys.prod := Nat.mul_le_mul hy hy1

/-- Two primes >= 41 with x < w satisfy x + 2 <= w (parity: w = x+1 impossible). -/
theorem bandC_next_ge (x w : ℕ) (hx41 : 41 ≤ x) (hpx : Nat.Prime x) (hpw : Nat.Prime w)
    (hwx : x < w) : x + 2 ≤ w := by
  by_contra hc
  push Not at hc
  have hweq : w = x + 1 := by omega
  have hxodd : x % 2 = 1 := (Nat.Prime.eq_two_or_odd hpx).resolve_left (by omega)
  have hwodd : w % 2 = 1 := (Nat.Prime.eq_two_or_odd hpw).resolve_left (by omega)
  rw [hweq] at hwodd
  omega

-- * The kernel spine. Proven (t13): the invariant `m - 1 = fuel + i` links the
-- search exponent to the cap level; every prune branch of `bandCRec` is
-- contradicted by the corresponding necessity lemma (r_nec / cap_nec / c_nec),
-- and the recursive branch rebuilds the child solution and applies ih.
set_option maxHeartbeats 4000000
/-- If the search reports exhaustion at a node, no node-level solution exists.
`hmf` links the node exponent to the cap level (`fuel + i = m - 1`);
`hG` keeps every G-index in range. -/
theorem bandCRec_sound (m C D : ℕ) :
    ∀ (fuel i prev P Q : ℕ), m - 1 = fuel + i → 1 ≤ fuel → i + fuel ≤ bandCG.length →
      (bandCRec m C D fuel i prev P Q).1 = true →
      ¬ BandCNodeSol m C D fuel i prev P Q := by
  intro fuel
  induction fuel with
  | zero => intro i prev P Q _ hf _ _ _; omega
  | succ f ih =>
    intro i prev P Q hmf hf hG hrun hsol
    obtain ⟨xs, w, hlen, h41, hpr, hg, hprev, hpw, hwx, heq, hinv, hgi⟩ := hsol
    obtain ⟨x, rest, rfl⟩ : ∃ x rest, xs = x :: rest := by
      cases xs with
      | nil => exfalso; simp at hlen
      | cons => exact ⟨_, _, rfl⟩
    have hrest_len : rest.length = f := by
      simp only [List.length_cons] at hlen
      omega
    have hhead : (x :: rest).head! = x := by simp
    rw [hhead] at hprev hgi
    have hx41 : 41 ≤ x := h41 x (List.mem_cons.mpr (Or.inl rfl))
    have hpx : Nat.Prime x := hpr x (List.mem_cons.mpr (Or.inl rfl))
    have hwx0 : x < w := hwx x (List.mem_cons.mpr (Or.inl rfl))
    have hw42 : 42 ≤ w := by omega
    have hprod41 : 41 ≤ (x :: rest).prod := bandC_prod_ge_41 (x :: rest) (by simp) h41
    -- positivity of C, D, P, Q from the node equation itself
    have hC1 : 1 ≤ C := by
      by_contra hc
      have hC0 : C = 0 := by omega
      have hz : C * P * (x :: rest).prod * w = 0 := by rw [hC0]; ring
      omega
    have hP1 : 1 ≤ P := by
      by_contra hc
      have hP0 : P = 0 := by omega
      have hz : C * P * (x :: rest).prod * w = 0 := by rw [hP0]; ring
      omega
    have hL41 : 41 ≤ C * P * (x :: rest).prod * w := by
      have hCP : 1 * 1 ≤ C * P := Nat.mul_le_mul hC1 hP1
      have h1 : 1 * 1 * (x :: rest).prod * 42 ≤ C * P * (x :: rest).prod * w :=
        Nat.mul_le_mul (Nat.mul_le_mul hCP (Nat.le_refl _)) hw42
      have h42 : 42 ≤ 1 * 1 * (x :: rest).prod * 42 := by
        calc 42 ≤ 41 * 42 := by norm_num
          _ ≤ (x :: rest).prod * 42 := Nat.mul_le_mul_right 42 hprod41
          _ = 1 * 1 * (x :: rest).prod * 42 := by ring
      omega
    have hD1 : 1 ≤ D := by
      by_contra hc
      have hD0 : D = 0 := by omega
      have hr : 2 * D * Q * ((x :: rest).map (· - 1)).prod * (w - 1) + 1 = 1 := by
        rw [hD0]; simp
      omega
    have hQ1 : 1 ≤ Q := by
      by_contra hc
      have hQ0 : Q = 0 := by omega
      have hr : 2 * D * Q * ((x :: rest).map (· - 1)).prod * (w - 1) + 1 = 1 := by
        rw [hQ0]; simp
      omega
    -- (R)-necessity: k > 0 and D2*Q < x*k
    obtain ⟨hk0, hbig0⟩ := bandC_r_nec C D P Q hC1 hD1 hP1 hQ1
      (by simp only [List.length_cons]; omega : 1 ≤ (x :: rest).length)
      h41 hwx heq
    set k := 2 * D * Q - C * P with hk
    have hk0k : 0 < k := by rw [hk]; exact hk0
    have hbig' : 2 * D * Q < x * k := by
      rw [hhead] at hbig0
      exact hbig0
    set lo := max 41 (max (prev + 2) (2 * D * Q / k + 1)) with hlo
    have hdiv : 2 * D * Q / k < x := by
      by_contra hc
      push Not at hc
      have hmul : x * k ≤ (2 * D * Q / k) * k := Nat.mul_le_mul_right k hc
      have hdm : 2 * D * Q % k + k * (2 * D * Q / k) = 2 * D * Q := Nat.mod_add_div _ _
      have ecm : k * (2 * D * Q / k) = (2 * D * Q / k) * k := Nat.mul_comm _ _
      omega
    have hlox : lo ≤ x := by
      rw [hlo, max_le_iff]
      exact ⟨hx41, by rw [max_le_iff]; exact ⟨hprev, by omega⟩⟩
    have hlo2 : 2 ≤ lo := by
      have h41lo : 41 ≤ lo := by rw [hlo]; exact Nat.le_max_left _ _
      omega
    -- cap-necessity (level-i), via the invariant hkm
    have hkm : m - 1 - i = rest.length + 1 := by
      have h1 : m - 1 = (f + 1) + i := hmf
      omega
    have hrestgap : ∀ y ∈ rest, x + 2 ≤ y := by
      intro y hy
      obtain ⟨n, hn1, hn2⟩ := bandC_mem_getD rest y hy
      have e1 : (x :: rest).getD (n + 1) 0 = rest.getD n 0 := List.getD_cons_succ
      have e2 : (x :: rest).getD 0 0 + 2 * (n + 1) ≤ (x :: rest).getD (n + 1) 0 :=
        bandC_gap_walk (x :: rest) hg (n + 1) (by simp only [List.length_cons]; omega)
      have e3 : (x :: rest).getD 0 0 = x := by simp
      omega
    have hw2 : x + 2 ≤ w := bandC_next_ge x w hx41 hpx hpw hwx0
    have heqcap : C * P * x * rest.prod * w =
        2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1) + 1 := by
      have e1 : C * P * x * rest.prod * w = C * P * (x * rest.prod) * w := by ring
      have e2 : 2 * D * Q * (x - 1) * (rest.map (· - 1)).prod * (w - 1) + 1 =
          2 * D * Q * ((x - 1) * (rest.map (· - 1)).prod) * (w - 1) + 1 := by ring
      rw [e1, e2]
      have h1 : (x :: rest).prod = x * rest.prod := by simp
      have h2 : ((x :: rest).map (· - 1)).prod = (x - 1) * (rest.map (· - 1)).prod := by simp
      rw [h1, h2] at heq
      exact heq
    have hnd1 : 1 ≤ bandC_nG C D := bandC_nG_pos C D hD1
    have hcn : 2 * D * bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) <
        C * bandCTN i * x * (x + 2) ^ (m - 1 - i) :=
      bandC_cap_nec m C D i hC1 hD1 (by omega) hP1 hQ1 hinv hkm hrestgap hw2 heqcap
    have hcapx : bandCapPred m i (bandC_nG C D) (bandC_dG C D) x = true :=
      (bandCapPred_iff m i C D x hC1).mpr hcn
    -- (C)-necessity: the head passes the node ok-predicate
    have hcne : 2 * D * Q * ((x :: rest).head! - 1) * ((x :: rest).head! + 1) ^ (f + 1) <
        C * P * (x :: rest).head! * ((x :: rest).head! + 2) ^ (f + 1) :=
      bandC_c_nec C D hC1 hD1 hlen (by omega) hP1 hQ1 h41 hpr hg hpw hwx heq
    rw [hhead] at hcne
    -- * Branch analysis over the search's decisions.
    by_cases hcd : (k == 0) = true
    · -- k = 0: contradicts r-necessity
      have hkz : k = 0 := by cases h : k <;> simp_all
      omega
    · -- k != 0
      have hcdB : (k == 0) = false := by cases h : (k == 0) <;> simp_all
      rcases hex : bandCapAt m C D i with _ | cap
      · -- cap = none: the level-41 cap predicate is false, but the solution
        -- head passes it and the predicate is downward closed.
        have hc41false : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 41 = false := by
          cases h41c : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 41
          · rfl
          · exfalso
            have hne : bandCapAt m C D i ≠ none := by
              by_cases h1c : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 1000000 = true
              · simp [bandCapAt, h41c, h1c]
              · simp [bandCapAt, h41c, h1c]
            exact absurd hex hne
        have hraw : bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) * bandC_nG C D <
            bandCTN i * x * (x + 2) ^ (m - 1 - i) * bandC_dG C D := by
          simp only [bandCapPred, decide_eq_true_iff] at hcapx
          exact hcapx
        have hdown41 : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 41 = true := by
          simp only [bandCapPred, decide_eq_true_iff]
          exact bandC_shape_down (bandCTN i) (bandCTD i) (bandC_dG C D) (bandC_nG C D)
            (m - 1 - i) x 41 (bandCTD_pos i (by omega)) hnd1 (by norm_num) hx41 hraw
        simp only [hc41false] at hdown41
        exact Bool.false_ne_true hdown41
      · -- some cap
        set okp := bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q with hkpd
        set X0 := f + 1 + 3 + (f + 2) * C * P / k with hX0d
        set bnd := bandBsearch okp lo X0 (X0 - lo) with hbnd
        -- the head passes okp
        have hokx : okp x = true := by
          have hb : bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q x = true :=
            (bandC_ok_iff C D (f + 1) P Q x hC1).mpr hcne
          exact hb
        -- X0 facts: okp X0 = false and X0 >= 2
        have hA : 1 ≤ C * P := by
          have h1 := Nat.mul_le_mul hC1 hP1
          omega
        have hX0def : X0 = (f + 1) + 3 + ((f + 1) + 1) * (C * P) / k := by
          rw [hX0d]
          have e1 : (f + 2) * C * P / k = (f + 2) * (C * P) / k := by
            rw [show (f + 2) * C * P = (f + 2) * (C * P) from by ring]
          have e2 : (f + 1) + 1 = f + 2 := by omega
          rw [e1, e2]
        have hsum : C * P + k = 2 * D * Q := by
          rw [hk]
          omega
        have hX0f : ¬ (C * P * X0 * (X0 + 2) ^ (f + 1) >
            2 * D * Q * (X0 - 1) * (X0 + 1) ^ (f + 1)) := by
          have h1 := bandC_okX0_false (C * P) k (f + 1) X0 hA hk0k hX0def
          rwa [hsum] at h1
        have hX02 : 2 ≤ X0 := by
          have h1 : f + 1 + 3 ≤ f + 1 + 3 + (f + 2) * C * P / k := Nat.le_add_right _ _
          rw [hX0d]
          omega
        -- raw -> reduced conversion for shape_down outputs (ok-shape)
        have hraw2red : ∀ {z : ℕ}, Q * (z - 1) * (z + 1) ^ (f + 1) * bandC_nG C D <
            P * z * (z + 2) ^ (f + 1) * bandC_dG C D →
            2 * D * Q * (z - 1) * (z + 1) ^ (f + 1) < C * P * z * (z + 2) ^ (f + 1) := by
          intro z hraw
          have hb : bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q z = true := by
            simp only [bandC_ok, decide_eq_true_iff]
            exact hraw
          exact (bandC_ok_iff C D (f + 1) P Q z hC1).mp hb
        -- downward closedness of okp
        have hdc_ok : ∀ {z1 z2 : ℕ}, 1 ≤ z2 → z2 ≤ z1 → okp z1 = true → okp z2 = true := by
          intro z1 z2 hz21 hz2z1 hok
          rcases Nat.eq_or_lt_of_le hz21 with rfl | h1
          · have hb : bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q 1 = true := by
              simp only [bandC_ok, decide_eq_true_iff]
              have h0 : Q * (1 - 1) * (1 + 1) ^ (f + 1) * bandC_nG C D = 0 := by simp
              have hpos : 0 < P * 1 * (1 + 2) ^ (f + 1) * bandC_dG C D := by
                have hp : 0 < P := by omega
                have hd : 0 < bandC_dG C D := by
                  have := bandC_dG_pos C D hC1
                  omega
                have hp2 : 0 < (1 + 2) ^ (f + 1) := pow_pos (by omega) (f + 1)
                positivity
              omega
            exact hb
          · have hz2' : 2 ≤ z2 := by omega
            have hraw : Q * (z1 - 1) * (z1 + 1) ^ (f + 1) * bandC_nG C D <
                P * z1 * (z1 + 2) ^ (f + 1) * bandC_dG C D := by
              have h2 : bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q z1 = true := hok
              simp only [bandC_ok, decide_eq_true_iff] at h2
              exact h2
            have hdown := bandC_shape_down P Q (bandC_dG C D) (bandC_nG C D) (f + 1) z1 z2
              hQ1 hnd1 hz2' hz2z1 hraw
            have hb : bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q z2 = true := by
              simp only [bandC_ok, decide_eq_true_iff]
              exact hdown
            exact hb
        by_cases hok : okp lo = false
        · -- prune: the head passes okp and lo <= x, so okp lo = true
          have hoklo_t : okp lo = true := hdc_ok (by omega) hlox hokx
          rw [hok] at hoklo_t
          exact Bool.false_ne_true hoklo_t
        · -- okp lo = true
          have hokB : okp lo = true := by
            cases hle : okp lo
            · exfalso
              exact hok hle
            · rfl
          -- lo < X0 (else okp X0 true contradicts okX0_false)
          have hlt : lo < X0 := by
            by_contra hc
            push Not at hc
            have hrawlo : Q * (lo - 1) * (lo + 1) ^ (f + 1) * bandC_nG C D <
                P * lo * (lo + 2) ^ (f + 1) * bandC_dG C D := by
              have h2 : bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q lo = true := hokB
              simp only [bandC_ok, decide_eq_true_iff] at h2
              exact h2
            have hdownX0 : Q * (X0 - 1) * (X0 + 1) ^ (f + 1) * bandC_nG C D <
                P * X0 * (X0 + 2) ^ (f + 1) * bandC_dG C D :=
              bandC_shape_down P Q (bandC_dG C D) (bandC_nG C D) (f + 1) lo X0
                hQ1 hnd1 hX02 hc hrawlo
            exact hX0f (hraw2red hdownX0)
          have hokX0false : okp X0 = false := by
            cases h : okp X0
            · rfl
            · exfalso
              have hred : 2 * D * Q * (X0 - 1) * (X0 + 1) ^ (f + 1) <
                  C * P * X0 * (X0 + 2) ^ (f + 1) :=
                (bandC_ok_iff C D (f + 1) P Q X0 hC1).mp h
              exact hX0f hred
          obtain ⟨_, hlo_bnd, _, hmax⟩ :=
            bandBsearch_spec okp hdc_ok hlt (by omega : X0 - lo ≤ (X0 - lo) + 1) hokB hokX0false
          have hlo_bnd' : lo ≤ bnd := hlo_bnd
          -- x <= X0 and x <= bnd
          have hxbnd : x ≤ bnd := by
            have h1 : x ≤ X0 := by
              by_contra hc
              push Not at hc
              have hrawx : Q * (x - 1) * (x + 1) ^ (f + 1) * bandC_nG C D <
                  P * x * (x + 2) ^ (f + 1) * bandC_dG C D := by
                have h2 : bandC_ok C D (bandC_nG C D) (bandC_dG C D) (f + 1) P Q x = true := hokx
                simp only [bandC_ok, decide_eq_true_iff] at h2
                exact h2
              have hdownX0 : Q * (X0 - 1) * (X0 + 1) ^ (f + 1) * bandC_nG C D <
                  P * X0 * (X0 + 2) ^ (f + 1) * bandC_dG C D :=
                bandC_shape_down P Q (bandC_dG C D) (bandC_nG C D) (f + 1) x X0
                  hQ1 hnd1 hX02 hc.le hrawx
              exact hX0f (hraw2red hdownX0)
            exact hmax x hlox h1 hokx
          -- the shared tail: any scan bound >= lo with all-true results is impossible
          have hfinal : ∀ (hi' : ℕ), lo ≤ hi' → x ≤ hi' →
              (((List.range' lo (hi' - lo + 1)).filter Nat.Prime).map
                (fun x => if f == 0 then (bandC_leafNoSol C D P Q x, 0)
                 else bandCRec m C D f (i + 1) x (P * x) (Q * (x - 1)))).all Prod.fst = true →
              False := by
            intro hi' hlohi hxi' hall
            have hmem : x ∈ (List.range' lo (hi' - lo + 1)).filter Nat.Prime :=
              List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨x - lo, by omega, by omega⟩,
                decide_eq_true_iff.mpr hpx⟩
            have hres := bandC_all_true _ Prod.fst hall _
              (List.mem_map.mpr ⟨x, hmem, rfl⟩)
            by_cases hf0 : (f == 0) = true
            · -- leaf level: exact leaf solve contradiction
              have hf0val : f = 0 := by
                cases f with
                | zero => rfl
                | succ n => exfalso; simp at hf0
              have hres' : bandC_leafNoSol C D P Q x = true := by
                have h1 : (if (f == 0) = true then (bandC_leafNoSol C D P Q x, 0)
                    else bandCRec m C D f (i + 1) x (P * x) (Q * (x - 1)))
                    = (bandC_leafNoSol C D P Q x, 0) := if_pos hf0
                rw [h1] at hres
                exact hres
              have hleaf : bandC_leafFound C D P Q x = false := by
                cases hle : bandC_leafFound C D P Q x
                · rfl
                · exfalso
                  rw [bandC_leafNoSol, hle] at hres'
                  exact Bool.false_ne_true hres'
              have hrnil : rest = [] := by
                cases rest with
                | nil => rfl
                | cons y ys =>
                  simp only [List.length_cons] at hrest_len
                  omega
              subst hrnil
              have heq' : C * (P * x) * w = 2 * D * (Q * (x - 1)) * (w - 1) + 1 := by
                have h1 : (x :: []).prod = x * 1 := by simp
                have h2 : ((x :: []).map (· - 1)).prod = (x - 1) * 1 := by simp
                rw [h1, h2] at heq
                have e1 : C * (P * x) * w = C * P * (x * 1) * w := by ring
                have e2 : 2 * D * (Q * (x - 1)) * (w - 1) + 1 =
                    2 * D * Q * ((x - 1) * 1) * (w - 1) + 1 := by ring
                rw [e1, e2]
                exact heq
              exact bandC_leaf_no_sol C D P Q x hC1 hD1 hQ1 hx41 w hleaf heq' hwx0
            · -- recursive level: rebuild the child solution, apply ih
              have h1f : 1 ≤ f := by
                have hne0 : f ≠ 0 := by
                  intro hcon
                  have hbt : (f == 0) = true := by subst hcon; rfl
                  exact hf0 hbt
                omega
              have hres'' : (bandCRec m C D f (i + 1) x (P * x) (Q * (x - 1))).1 = true := by
                have h1 : (if (f == 0) = true then (bandC_leafNoSol C D P Q x, 0)
                    else bandCRec m C D f (i + 1) x (P * x) (Q * (x - 1)))
                    = bandCRec m C D f (i + 1) x (P * x) (Q * (x - 1)) := if_neg hf0
                rw [h1] at hres
                exact hres
              have hrest_ne : rest ≠ [] := by
                intro hcon
                rw [hcon] at hrest_len
                simp at hrest_len
                omega
              obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hrest_ne
              have hlen' : (y :: ys).length = f := hrest_len
              have hgap' : ∀ a, a + 1 < (y :: ys).length →
                  (y :: ys).getD a 0 + 2 ≤ (y :: ys).getD (a + 1) 0 := by
                intro a ha
                have h1 := hg (a + 1) (by simp only [List.length_cons] at ha ⊢; omega)
                rwa [List.getD_cons_succ, List.getD_cons_succ] at h1
              have hxy : x + 2 ≤ y := by
                have h1 := hg 0 (by simp only [List.length_cons]; omega)
                have e1 : (x :: y :: ys).getD 0 0 = x := by simp
                have e2 : (x :: y :: ys).getD 1 0 = y := by simp
                rw [e1, e2] at h1
                exact h1
              have hprev' : x + 2 ≤ (y :: ys).head! := by
                have e3 : (y :: ys).head! = y := by simp
                rwa [e3]
              have hgi' : bandCG.getD (i + 1) 0 ≤ (y :: ys).head! := by
                have e3 : (y :: ys).head! = y := by simp
                rw [e3]
                by_contra hc
                push Not at hc
                exact bandCG_step i (by omega) x y hgi (hpr y (by simp)) hxy hc
              have hgx : (bandCG.getD i 0 - 1) * x ≤ (x - 1) * bandCG.getD i 0 := by
                obtain ⟨z, rfl⟩ : ∃ z, x = bandCG.getD i 0 + z :=
                  Nat.exists_eq_add_of_le hgi
                have eL : (bandCG.getD i 0 - 1) * (bandCG.getD i 0 + z)
                    = (bandCG.getD i 0 + z) * bandCG.getD i 0 - (bandCG.getD i 0 + z) := by
                  rw [Nat.sub_mul, Nat.one_mul]
                  ring
                have eR : (bandCG.getD i 0 + z - 1) * bandCG.getD i 0
                    = (bandCG.getD i 0 + z) * bandCG.getD i 0 - bandCG.getD i 0 := by
                  rw [Nat.sub_mul, Nat.one_mul]
                rw [eL, eR]
                omega
              have hinv' : (P * x) * bandCTD (i + 1) ≤ (Q * (x - 1)) * bandCTN (i + 1) := by
                rw [bandCTD_succ, bandCTN_succ]
                calc (P * x) * (bandCTD i * (bandCG.getD i 0 - 1))
                    = (P * bandCTD i) * (bandCG.getD i 0 - 1) * x := by ring
                  _ ≤ (Q * bandCTN i) * (bandCG.getD i 0 - 1) * x :=
                      Nat.mul_le_mul_right x (Nat.mul_le_mul hinv (Nat.le_refl _))
                  _ = (Q * bandCTN i) * ((bandCG.getD i 0 - 1) * x) := by ring
                  _ ≤ (Q * bandCTN i) * ((x - 1) * bandCG.getD i 0) :=
                      Nat.mul_le_mul_left (Q * bandCTN i) hgx
                  _ = (Q * (x - 1)) * (bandCTN i * bandCG.getD i 0) := by ring
              have heq' : C * (P * x) * (y :: ys).prod * w =
                  2 * D * (Q * (x - 1)) * ((y :: ys).map (· - 1)).prod * (w - 1) + 1 := by
                have h1 : (x :: y :: ys).prod = x * (y :: ys).prod := by simp
                have h2 : ((x :: y :: ys).map (· - 1)).prod =
                    (x - 1) * ((y :: ys).map (· - 1)).prod := by simp
                rw [h1, h2] at heq
                have e1 : C * (P * x) * (y :: ys).prod * w =
                    C * P * (x * (y :: ys).prod) * w := by ring
                have e2 : 2 * D * (Q * (x - 1)) * ((y :: ys).map (· - 1)).prod * (w - 1) + 1 =
                    2 * D * Q * ((x - 1) * ((y :: ys).map (· - 1)).prod) * (w - 1) + 1 := by ring
                rw [e1, e2]
                exact heq
              have hwx' : ∀ z ∈ (y :: ys), z < w :=
                fun z hz => hwx z (List.mem_cons.mpr (Or.inr hz))
              have h41' : ∀ z ∈ (y :: ys), 41 ≤ z :=
                fun z hz => h41 z (List.mem_cons.mpr (Or.inr hz))
              have hpr' : ∀ z ∈ (y :: ys), Nat.Prime z :=
                fun z hz => hpr z (List.mem_cons.mpr (Or.inr hz))
              have hchild : BandCNodeSol m C D f (i + 1) x (P * x) (Q * (x - 1)) :=
                ⟨y :: ys, w, hlen', h41', hpr', hgap', hprev', hpw, hwx', heq', hinv', hgi'⟩
              exact ih (i + 1) x (P * x) (Q * (x - 1)) (by omega) h1f (by omega) hres'' hchild
          by_cases hclt : cap < 1000000
          · -- x ≤ cap via the cap-side bsearch spec; both hhi branches consume it.
            have hxcap : x ≤ cap := by
                have hc41true : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 41 = true := by
                  cases h41v : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 41
                  · exfalso
                    have hnone : bandCapAt m C D i = none := by
                      simp [bandCapAt, h41v]
                    rw [hnone] at hex
                    cases hex
                  · rfl
                have hc1M : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 1000000 = false := by
                  cases h1v : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 1000000
                  · rfl
                  · exfalso
                    have hcap1M : bandCapAt m C D i = some 1000000 := by
                      simp [bandCapAt, hc41true, h1v]
                    rw [hcap1M] at hex
                    have hceq : cap = 1000000 := Option.some.inj hex.symm
                    omega
                have hcapEq : cap = bandBsearch (bandCapPred m i (bandC_nG C D) (bandC_dG C D))
                    41 1000000 (1000000 - 41) := by
                  have hcapbs : bandCapAt m C D i =
                      some (bandBsearch (bandCapPred m i (bandC_nG C D) (bandC_dG C D))
                        41 1000000 (1000000 - 41)) := by
                    simp [bandCapAt, hc41true, hc1M]
                  rw [hcapbs] at hex
                  exact (Option.some.inj hex).symm
                have hdc_cap : ∀ {z1 z2 : ℕ}, 1 ≤ z2 → z2 ≤ z1 →
                    bandCapPred m i (bandC_nG C D) (bandC_dG C D) z1 = true →
                    bandCapPred m i (bandC_nG C D) (bandC_dG C D) z2 = true := by
                  intro z1 z2 hz21 hz2z1 hok
                  rcases Nat.eq_or_lt_of_le hz21 with rfl | h1
                  · simp only [bandCapPred, decide_eq_true_iff]
                    have h0 : bandCTD i * (1 - 1) * (1 + 1) ^ (m - 1 - i) * bandC_nG C D = 0 := by
                      simp
                    have hctn : 1 ≤ bandCTN i := bandCTN_pos i (by omega)
                    have hd : 0 < bandC_dG C D := by
                      have := bandC_dG_pos C D hC1
                      omega
                    have hpos : 0 < bandCTN i * 1 * (1 + 2) ^ (m - 1 - i) * bandC_dG C D := by
                      have h2' : 0 < (1 + 2) ^ (m - 1 - i) := pow_pos (by omega) (m - 1 - i)
                      positivity
                    omega
                  · have hraw : bandCTD i * (z1 - 1) * (z1 + 1) ^ (m - 1 - i) * bandC_nG C D <
                      bandCTN i * z1 * (z1 + 2) ^ (m - 1 - i) * bandC_dG C D := by
                      simp only [bandCapPred, decide_eq_true_iff] at hok
                      exact hok
                    have hraw' : bandCTD i * (z2 - 1) * (z2 + 1) ^ (m - 1 - i) * bandC_nG C D <
                        bandCTN i * z2 * (z2 + 2) ^ (m - 1 - i) * bandC_dG C D :=
                      bandC_shape_down (bandCTN i) (bandCTD i) (bandC_dG C D) (bandC_nG C D)
                        (m - 1 - i) z1 z2 (bandCTD_pos i (by omega)) hnd1 (by omega) hz2z1 hraw
                    simp only [bandCapPred, decide_eq_true_iff]
                    exact hraw'
                have hx1M : x ≤ 1000000 := by
                  by_contra hc
                  push Not at hc
                  have hdown : bandCapPred m i (bandC_nG C D) (bandC_dG C D) 1000000 = true := by
                    simp only [bandCapPred, decide_eq_true_iff]
                    have hraw : bandCTD i * (x - 1) * (x + 1) ^ (m - 1 - i) * bandC_nG C D <
                        bandCTN i * x * (x + 2) ^ (m - 1 - i) * bandC_dG C D := by
                      simp only [bandCapPred, decide_eq_true_iff] at hcapx
                      exact hcapx
                    exact bandC_shape_down (bandCTN i) (bandCTD i) (bandC_dG C D) (bandC_nG C D)
                      (m - 1 - i) x 1000000 (bandCTD_pos i (by omega)) hnd1
                      (by norm_num) hc.le hraw
                  simp only [hc1M] at hdown
                  exact Bool.false_ne_true hdown
                obtain ⟨_, _, _, hmax⟩ :=
                  bandBsearch_spec (bandCapPred m i (bandC_nG C D) (bandC_dG C D))
                    hdc_cap (by norm_num : 41 < 1000000)
                    (by omega : 1000000 - 41 ≤ (1000000 - 41) + 1) hc41true hc1M
                have h1 : x ≤ bandBsearch (bandCapPred m i (bandC_nG C D) (bandC_dG C D))
                    41 1000000 (1000000 - 41) := hmax x hx41 hx1M hcapx
                rw [← hcapEq] at h1
                exact h1
            have hxmin : x ≤ min bnd cap := le_min hxbnd hxcap
            by_cases hhi : lo > min bnd cap
            · -- prune fires only if the head is outside [lo, min bnd cap]:
              -- x <= bnd and x <= cap contradict lo > min bnd cap
              omega
            · -- final branch with hiScan = min bnd cap
              have hstep : bandCRec m C D (f + 1) i prev P Q =
                  (let xs := (List.range' lo (min bnd cap - lo + 1)).filter Nat.Prime
                   let results := xs.map (fun x =>
                     if f == 0 then (bandC_leafNoSol C D P Q x, 0)
                     else bandCRec m C D f (i + 1) x (P * x) (Q * (x - 1)))
                   (results.all Prod.fst, 1 + results.foldr (fun r acc => r.2 + acc) 0)) := by
                simp [bandCRec, ← hk, ← hlo, ← hX0d, ← hkpd, ← hbnd, hex, hcdB, hokB, hclt, hhi]
              rw [hstep] at hrun
              have hrun' : (((List.range' lo (min bnd cap - lo + 1)).filter Nat.Prime).map
                  (fun x => if f == 0 then (bandC_leafNoSol C D P Q x, 0)
                   else bandCRec m C D f (i + 1) x (P * x) (Q * (x - 1)))).all Prod.fst = true :=
                hrun
              exact hfinal (min bnd cap) (by omega) (le_min hxbnd hxcap) hrun'
          · -- cap >= 1000000: hiScan = bnd
            by_cases hhi : lo > bnd
            · omega
            · have hstep : bandCRec m C D (f + 1) i prev P Q =
                (let xs := (List.range' lo (bnd - lo + 1)).filter Nat.Prime
                 let results := xs.map (fun x =>
                   if f == 0 then (bandC_leafNoSol C D P Q x, 0)
                   else bandCRec m C D f (i + 1) x (P * x) (Q * (x - 1)))
                 (results.all Prod.fst, 1 + results.foldr (fun r acc => r.2 + acc) 0)) := by
                simp [bandCRec, ← hk, ← hlo, ← hX0d, ← hkpd, ← hbnd, hex, hcdB, hokB, hclt, hhi]
              rw [hstep] at hrun
              have hrun' : (((List.range' lo (bnd - lo + 1)).filter Nat.Prime).map
                  (fun x => if f == 0 then (bandC_leafNoSol C D P Q x, 0)
                   else bandCRec m C D f (i + 1) x (P * x) (Q * (x - 1)))).all Prod.fst = true :=
                hrun
              exact hfinal bnd hlo_bnd' hxbnd hrun'

theorem bandC_elim (m C D : ℕ) (hm : 2 ≤ m) (hG : m - 1 ≤ bandCG.length) (hC : 1 ≤ C)
    (hD : 1 ≤ D) (hrun : (bandC_rootRun m C D).1 = true) : ¬ BandCSol m C D :=
  bandCRec_sound m C D (m - 1) 0 39 1 1 (by omega) (by omega) (by omega) hrun


-- ============================================================================
-- GENERATED CERTIFICATE SECTION (t14)
-- ============================================================================

-- ---------- PART 1: 28 cap-effective dfs skeletons (EXACT node counts) ----------
-- [dfs cap-effective] omega=10, T=[5, 7, 13, 17, 19, 23], m=4, C=3380195, D=1824768, JSON nodes=10, caps=[51, 56, 69]
example : ¬ BandCSol 4 3380195 1824768 :=
  bandC_elim 4 3380195 1824768 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 4 3380195 1824768).2 = 10 := by native_decide

-- [dfs cap-effective] omega=10, T=[5, 7, 13, 17, 19, 37], m=4, C=5437705, D=2985984, JSON nodes=2, caps=[41, 42, 43]
example : ¬ BandCSol 4 5437705 2985984 :=
  bandC_elim 4 5437705 2985984 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 4 5437705 2985984).2 = 2 := by native_decide

-- [dfs cap-effective] omega=10, T=[5, 7, 13, 17, 19, 23, 37], m=3, C=125067215, D=65691648, JSON nodes=6, caps=[60, 80]
example : ¬ BandCSol 3 125067215 65691648 :=
  bandC_elim 3 125067215 65691648 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 3 125067215 65691648).2 = 6 := by native_decide

-- [dfs cap-effective] omega=11, T=[5, 7, 13, 17, 19], m=6, C=146965, D=82944, JSON nodes=10, caps=[48, 50, 53, 57, 61]
example : ¬ BandCSol 6 146965 82944 :=
  bandC_elim 6 146965 82944 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 6 146965 82944).2 = 10 := by native_decide

-- [dfs cap-effective] omega=11, T=[5, 7, 13, 17, 23], m=6, C=177905, D=101376, JSON nodes=5, caps=[44, 46, 47, 48, 47]
example : ¬ BandCSol 6 177905 101376 :=
  bandC_elim 6 177905 101376 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 6 177905 101376).2 = 5 := by native_decide

-- [dfs cap-effective] omega=11, T=[5, 7, 13, 17, 19, 23], m=5, C=3380195, D=1824768, JSON nodes=127, caps=[64, 75, 104, 287]
example : ¬ BandCSol 5 3380195 1824768 :=
  bandC_elim 5 3380195 1824768 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 5 3380195 1824768).2 = 127 := by native_decide

-- [dfs cap-effective] omega=11, T=[5, 7, 13, 17, 19, 37], m=5, C=5437705, D=2985984, JSON nodes=20, caps=[52, 56, 65, 82]
example : ¬ BandCSol 5 5437705 2985984 :=
  bandC_elim 5 5437705 2985984 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 5 5437705 2985984).2 = 20 := by native_decide

-- [dfs cap-effective] omega=11, T=[5, 7, 13, 17, 23, 37], m=5, C=6582485, D=3649536, JSON nodes=9, caps=[47, 49, 53, 59]
example : ¬ BandCSol 5 6582485 3649536 :=
  bandC_elim 5 6582485 3649536 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 5 6582485 3649536).2 = 9 := by native_decide

-- [dfs cap-effective] omega=11, T=[5, 7, 13, 19, 23, 37], m=5, C=7356895, D=4105728, JSON nodes=5, caps=[44, 45, 47, 49]
example : ¬ BandCSol 5 7356895 4105728 :=
  bandC_elim 5 7356895 4105728 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 5 7356895 4105728).2 = 5 := by native_decide

-- [dfs cap-effective] omega=11, T=[5, 7, 13, 17, 19, 23, 37], m=4, C=125067215, D=65691648, JSON nodes=88, caps=[80, 121, 1914]
example : ¬ BandCSol 4 125067215 65691648 :=
  bandC_elim 4 125067215 65691648 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 4 125067215 65691648).2 = 88 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 13, 17, 19], m=7, C=146965, D=82944, JSON nodes=120, caps=[56, 61, 67, 76, 91, 130]
example : ¬ BandCSol 7 146965 82944 :=
  bandC_elim 7 146965 82944 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 7 146965 82944).2 = 120 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 13, 17, 23], m=7, C=177905, D=101376, JSON nodes=29, caps=[52, 55, 59, 64, 70, 79]
example : ¬ BandCSol 7 177905 101376 :=
  bandC_elim 7 177905 101376 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 7 177905 101376).2 = 29 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 13, 17, 37], m=7, C=286195, D=165888, JSON nodes=7, caps=[46, 47, 49, 50, 50, 47]
example : ¬ BandCSol 7 286195 165888 :=
  bandC_elim 7 286195 165888 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 7 286195 165888).2 = 7 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 13, 19, 23], m=7, C=198835, D=114048, JSON nodes=14, caps=[49, 52, 55, 58, 61, 63]
example : ¬ BandCSol 7 198835 114048 :=
  bandC_elim 7 198835 114048 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 7 198835 114048).2 = 14 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 13, 17, 19, 37], m=6, C=5437705, D=2985984, JSON nodes=300, caps=[62, 71, 86, 124, 404]
example : ¬ BandCSol 6 5437705 2985984 :=
  bandC_elim 6 5437705 2985984 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 6 5437705 2985984).2 = 300 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 13, 17, 23, 37], m=6, C=6582485, D=3649536, JSON nodes=90, caps=[56, 62, 71, 88, 136]
example : ¬ BandCSol 6 6582485 3649536 :=
  bandC_elim 6 6582485 3649536 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 6 6582485 3649536).2 = 90 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 13, 19, 23, 37], m=6, C=7356895, D=4105728, JSON nodes=37, caps=[53, 57, 63, 73, 94]
example : ¬ BandCSol 6 7356895 4105728 :=
  bandC_elim 6 7356895 4105728 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 6 7356895 4105728).2 = 37 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 17, 19, 23, 37], m=6, C=9620555, D=5474304, JSON nodes=5, caps=[45, 46, 48, 49, 48]
example : ¬ BandCSol 6 9620555 5474304 :=
  bandC_elim 6 9620555 5474304 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 6 9620555 5474304).2 = 5 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 17], m=9, C=7735, D=4608, JSON nodes=11, caps=[50, 51, 53, 55, 56, 56, 56, 52]
example : ¬ BandCSol 9 7735 4608 :=
  bandC_elim 9 7735 4608 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 9 7735 4608).2 = 11 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 19], m=9, C=8645, D=5184, JSON nodes=8, caps=[48, 49, 51, 52, 52, 51, 49, 44]
example : ¬ BandCSol 9 8645 5184 :=
  bandC_elim 9 8645 5184 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 9 8645 5184).2 = 8 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 17, 23], m=8, C=177905, D=101376, JSON nodes=449, caps=[59, 64, 71, 80, 94, 119, 239]
example : ¬ BandCSol 8 177905 101376 :=
  bandC_elim 8 177905 101376 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 8 177905 101376).2 = 449 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 17, 37], m=8, C=286195, D=165888, JSON nodes=28, caps=[52, 55, 59, 62, 66, 70, 78]
example : ¬ BandCSol 8 286195 165888 :=
  bandC_elim 8 286195 165888 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 8 286195 165888).2 = 28 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 19, 23], m=8, C=198835, D=114048, JSON nodes=154, caps=[57, 60, 66, 72, 81, 94, 133]
example : ¬ BandCSol 8 198835 114048 :=
  bandC_elim 8 198835 114048 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 8 198835 114048).2 = 154 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 19, 37], m=8, C=319865, D=186624, JSON nodes=14, caps=[50, 52, 55, 58, 60, 61, 62]
example : ¬ BandCSol 8 319865 186624 :=
  bandC_elim 8 319865 186624 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 8 319865 186624).2 = 14 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 23, 37], m=8, C=387205, D=228096, JSON nodes=8, caps=[47, 49, 50, 51, 52, 50, 47]
example : ¬ BandCSol 8 387205 228096 :=
  bandC_elim 8 387205 228096 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 8 387205 228096).2 = 8 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 17, 19, 23], m=8, C=260015, D=152064, JSON nodes=11, caps=[49, 51, 54, 56, 57, 58, 57]
example : ¬ BandCSol 8 260015 152064 :=
  bandC_elim 8 260015 152064 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 8 260015 152064).2 = 11 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 19, 23, 37], m=7, C=7356895, D=4105728, JSON nodes=606, caps=[62, 69, 79, 98, 141, 496]
example : ¬ BandCSol 7 7356895 4105728 :=
  bandC_elim 7 7356895 4105728 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 7 7356895 4105728).2 = 606 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 17, 19, 23, 37], m=7, C=9620555, D=5474304, JSON nodes=36, caps=[52, 56, 60, 66, 73, 84]
example : ¬ BandCSol 7 9620555 5474304 :=
  bandC_elim 7 9620555 5474304 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 7 9620555 5474304).2 = 36 := by native_decide

-- ---------- PART 2: 13 sound_dead skeletons (cap-predicate kills, no DFS) ----------
-- [sound_dead] omega=11, T=[5, 7, 13, 19, 23], m=6, C=198835, D=114048, dead_level=4
example : ¬ BandCSol 6 198835 114048 :=
  bandC_elim 6 198835 114048 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=12, T=[5, 7, 13, 17], m=8, C=7735, D=4608, dead_level=6
example : ¬ BandCSol 8 7735 4608 :=
  bandC_elim 8 7735 4608 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=12, T=[5, 7, 13, 19], m=8, C=8645, D=5184, dead_level=5
example : ¬ BandCSol 8 8645 5184 :=
  bandC_elim 8 8645 5184 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=12, T=[5, 7, 13, 19, 37], m=7, C=319865, D=186624, dead_level=5
example : ¬ BandCSol 7 319865 186624 :=
  bandC_elim 7 319865 186624 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=12, T=[5, 7, 13, 23, 37], m=7, C=387205, D=228096, dead_level=4
example : ¬ BandCSol 7 387205 228096 :=
  bandC_elim 7 387205 228096 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=12, T=[5, 7, 17, 19, 23], m=7, C=260015, D=152064, dead_level=5
example : ¬ BandCSol 7 260015 152064 :=
  bandC_elim 7 260015 152064 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=13, T=[5, 7, 13], m=10, C=455, D=288, dead_level=3
example : ¬ BandCSol 10 455 288 :=
  bandC_elim 10 455 288 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=13, T=[5, 7, 13, 23], m=9, C=10465, D=6336, dead_level=7
example : ¬ BandCSol 9 10465 6336 :=
  bandC_elim 9 10465 6336 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=13, T=[5, 7, 13, 37], m=9, C=16835, D=10368, dead_level=4
example : ¬ BandCSol 9 16835 10368 :=
  bandC_elim 9 16835 10368 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=13, T=[5, 7, 17, 19], m=9, C=11305, D=6912, dead_level=5
example : ¬ BandCSol 9 11305 6912 :=
  bandC_elim 9 11305 6912 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=13, T=[5, 7, 17, 23], m=9, C=13685, D=8448, dead_level=4
example : ¬ BandCSol 9 13685 8448 :=
  bandC_elim 9 13685 8448 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=13, T=[5, 7, 17, 19, 37], m=8, C=418285, D=248832, dead_level=6
example : ¬ BandCSol 8 418285 248832 :=
  bandC_elim 8 418285 248832 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=13, T=[5, 7, 17, 23, 37], m=8, C=506345, D=304128, dead_level=5
example : ¬ BandCSol 8 506345 304128 :=
  bandC_elim 8 506345 304128 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- ---------- PART 3: 7 ceiling (cap=10^6) dfs skeletons (node counts >=, completeness) ----------
-- [dfs ceiling] omega=12, T=[5, 7, 13, 17, 19, 23], m=6, C=3380195, D=1824768, JSON nodes=2444, caps=[77, 95, 139, 431, 1000000]
example : ¬ BandCSol 6 3380195 1824768 :=
  bandC_elim 6 3380195 1824768 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : 2444 ≤ (bandC_rootRun 6 3380195 1824768).2 := by native_decide

-- [dfs ceiling] omega=12, T=[5, 7, 13, 17, 19, 23, 37], m=5, C=125067215, D=65691648, JSON nodes=2447, caps=[100, 161, 2871, 1000000]
example : ¬ BandCSol 5 125067215 65691648 :=
  bandC_elim 5 125067215 65691648 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : 2447 ≤ (bandC_rootRun 5 125067215 65691648).2 := by native_decide

-- [dfs ceiling] omega=13, T=[5, 7, 13, 17, 19], m=8, C=146965, D=82944, JSON nodes=2089, caps=[64, 71, 81, 96, 122, 195, 1000000]
example : ¬ BandCSol 8 146965 82944 :=
  bandC_elim 8 146965 82944 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : 2089 ≤ (bandC_rootRun 8 146965 82944).2 := by native_decide

-- [dfs ceiling] omega=13, T=[5, 7, 13, 17, 19, 23], m=7, C=3380195, D=1824768, JSON nodes=136133, caps=[90, 114, 174, 575, 1000000, 1000000]
example : ¬ BandCSol 7 3380195 1824768 :=
  bandC_elim 7 3380195 1824768 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : 136133 ≤ (bandC_rootRun 7 3380195 1824768).2 := by native_decide

-- [dfs ceiling] omega=13, T=[5, 7, 13, 17, 19, 37], m=7, C=5437705, D=2985984, JSON nodes=6124, caps=[73, 85, 108, 165, 606, 1000000]
example : ¬ BandCSol 7 5437705 2985984 :=
  bandC_elim 7 5437705 2985984 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : 6124 ≤ (bandC_rootRun 7 5437705 2985984).2 := by native_decide

-- [dfs ceiling] omega=13, T=[5, 7, 13, 17, 23, 37], m=7, C=6582485, D=3649536, JSON nodes=1524, caps=[66, 75, 89, 118, 205, 1000000]
example : ¬ BandCSol 7 6582485 3649536 :=
  bandC_elim 7 6582485 3649536 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : 1524 ≤ (bandC_rootRun 7 6582485 3649536).2 := by native_decide

-- [dfs ceiling] omega=13, T=[5, 7, 13, 17, 19, 23, 37], m=6, C=125067215, D=65691648, JSON nodes=406107, caps=[120, 202, 3828, 1000000, 1000000]
example : ¬ BandCSol 6 125067215 65691648 :=
  bandC_elim 6 125067215 65691648 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : 406107 ≤ (bandC_rootRun 6 125067215 65691648).2 := by native_decide

-- END OF CERTIFICATE: 48 eliminations (35 dfs + 13 sound_dead), 28 exact + 7 bound node-count cross-checks.
