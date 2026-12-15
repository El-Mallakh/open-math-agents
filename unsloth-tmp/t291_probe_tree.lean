import Mathlib

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-!
# t291 probe - the PINNED-TREE filter chain in the H2 context (wall vector (i))
#
# A solution n of n + 1 = 3*phi(n) (squarefree, factors >= 7, omega >= 98) pins its
# TOP factor r = n.primeFactors.max' with cofactor m = n / r. t290 kernel-verified the
# pinned identities ((r-1)*3*phi(m) = r*m+1; D := 3*phi(m)-m with D | m+1 and
# D | 3*phi(m)+1). This probe:
# (a) instantiates the pinning in the H2 context - r prime (max'-membership),
#     r not dividing m (squarefreeness: r | m would give r*r | n), n = r*m -
#     so the pinned equation holds AT THE TOP FACTOR (pinned_top_pinning);
# (b) kernelizes the MOD-4 FILTER as a tree-level tool: the #{q = 3 mod 4} count
#     SPLITS over primeFactors(r*m) = {r} \/ primeFactors(m) (pinned_mod4_split), so
#     mod4_parity (t83 bank: ODD for any solution with omega >= 2) forces the
#     COFACTOR's count parity - r = 3 mod 4 => m's count EVEN, r = 1 mod 4 => ODD
#     (pinned_tree_parity): the first tree step of the t84 plan ("count 3-mod-4
#     factors must stay ODD through every tree step");
# (c) re-derives the t82 node invariant D ODD at the top (m >= 3 via m != 1 and
#     m odd, phi(m) even, 3*phi(m) > m from the equation) - pinned_top_D_odd.
#
# Python pre-check this turn (t291_tree_search.py): (1) the mod-4 split verified on
# 3000 random (r, m) pairs, 0 failures; (2) the pinned-tree node search m <= 3e7
# (coprime to 30, squarefree, D >= 1, the divisibility pair, r prime, r > max factor):
# EXACTLY ONE node - (m=1, r=2, n=2), the known solution - the tree is single-
# branching given the cofactor (r is DETERMINED by m), and zero H2-constrained
# nodes at small scale (matches the t290 bare-equation search verdict).
#
# Copies below are kernel-verified pieces: two_pow_dvd_prod / phi_eq_prod_pred /
# factor_ge_7 / mod4_parity from t279_sync/probe_mod4.lean (RC=0, t83); pinned_totient /
# pinned_eq_form / pinned_three_phi_gt / pinned_D_odd from t290_probe_pinned.lean (RC=0).
-/

open Nat

-- ============ copies (t279/t83 probe_mod4.lean, RC=0) ============

lemma two_pow_dvd_prod (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, 2 ∣ f x) :
    2 ^ s.card ∣ ∏ x ∈ s, f x := by
  classical
  revert h
  refine Finset.induction_on s ?base ?step
  · intro _; simp
  · intro a s ha ih h
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ]
    have h2 : 2 ∣ f a := h a (Finset.mem_insert_self a s)
    have hrest : 2 ^ s.card ∣ ∏ x ∈ s, f x :=
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    obtain ⟨j, hj⟩ := h2
    obtain ⟨k, hk⟩ := hrest
    use j * k
    rw [hj, hk]
    ring

lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

lemma factor_ge_7 (n : ℕ) (h95 : n % 96 = 95) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (q : ℕ) (hq : q ∈ n.primeFactors) : 7 ≤ q := by
  have hpp := Nat.prime_of_mem_primeFactors hq
  have hpd := Nat.dvd_of_mem_primeFactors hq
  have hodd : n % 2 = 1 := by omega
  have hq2 : q % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2' | h2'
    · exfalso
      have hdvd : 2 ∣ n := by rw [← h2']; exact hpd
      rw [Nat.dvd_iff_mod_eq_zero] at hdvd
      omega
    · exact h2'
  have hq3 : q ≠ 3 := by
    intro h
    rw [h] at hpd
    exact h3 hpd
  have hq5 : q ≠ 5 := by
    intro h
    rw [h] at hpd
    exact h5 hpd
  have := hpp.two_le
  omega

lemma mod4_parity (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (h95 : n % 96 = 95)
    (hcard : 2 ≤ n.primeFactors.card) (heq : n + 1 = 3 * n.totient) :
    (n.primeFactors.filter (fun q => q % 4 = 3)).card % 2 = 1 := by
  have hodd : n % 2 = 1 := by omega
  have h2 : ∀ p ∈ n.primeFactors, 2 ∣ p - 1 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hodd' : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h2' | h2'
      · exfalso
        have hdvd : 2 ∣ n := by rw [← h2']; exact hpd
        rw [Nat.dvd_iff_mod_eq_zero] at hdvd
        omega
      · exact h2'
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h3 : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (p - 1) :=
    two_pow_dvd_prod n.primeFactors (fun p => p - 1) h2
  have h4 : 2 ^ 2 ∣ ∏ p ∈ n.primeFactors, (p - 1) :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) h3
  rw [← phi_eq_prod_pred n hn0 hsq] at h4
  have h5 : 4 ∣ n + 1 := by
    rw [heq, Nat.mul_comm]
    exact h4.mul_right 3
  have h6 : n % 4 = 3 := by
    have h7 : (n + 1) % 4 = 0 := Nat.dvd_iff_mod_eq_zero.mp h5
    omega
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have hodd4 : ∀ q ∈ n.primeFactors, q % 4 = 1 ∨ q % 4 = 3 := by
    intro q hq
    have hpp := Nat.prime_of_mem_primeFactors hq
    have hpd := Nat.dvd_of_mem_primeFactors hq
    have : q % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h2' | h2'
      · exfalso
        have hdvd : 2 ∣ n := by rw [← h2']; exact hpd
        rw [Nat.dvd_iff_mod_eq_zero] at hdvd
        omega
      · exact h2'
    omega
  set A := n.primeFactors.filter (fun q => q % 4 = 1)
  set B := n.primeFactors.filter (fun q => q % 4 = 3)
  have hunion : A ∪ B = n.primeFactors := by
    ext q
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_coe]
    constructor
    · rintro (⟨hq, -⟩ | ⟨hq, -⟩) <;> exact hq
    · intro hq
      rcases hodd4 q hq with h1 | h3'
      · exact Or.inl ⟨hq, h1⟩
      · exact Or.inr ⟨hq, h3'⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 : q % 4 = 1 := (Finset.mem_filter.mp hq1).2
    have h3 : q % 4 = 3 := (Finset.mem_filter.mp hq2).2
    omega
  have hA : ∏ q ∈ A, q ≡ 1 [MOD 4] := by
    apply Nat.ModEq.prod_one
    intro q hq
    have h1 : q % 4 = 1 := (Finset.mem_filter.mp hq).2
    show q % 4 = 1 % 4
    omega
  have hB : ∏ q ∈ B, q ≡ 3 ^ B.card [MOD 4] := by
    have h1 : ∏ q ∈ B, q ≡ ∏ q ∈ B, (3 : ℕ) [MOD 4] := by
      apply Nat.ModEq.prod
      intro q hq
      have h3 : q % 4 = 3 := (Finset.mem_filter.mp hq).2
      show q % 4 = 3 % 4
      omega
    rwa [Finset.prod_const] at h1
  have hstep : n ≡ 3 ^ B.card [MOD 4] := by
    rw [← hprod, ← hunion, Finset.prod_union hdisj]
    simpa using Nat.ModEq.mul hA hB
  have hfin : 3 ^ B.card % 4 = 3 := by
    have hmod : n % 4 = (3 ^ B.card) % 4 := hstep
    omega
  by_contra h
  have h2' : B.card % 2 = 0 := by omega
  obtain ⟨t, ht⟩ : ∃ t, B.card = 2 * t := ⟨B.card / 2, by omega⟩
  have h91 : (9 : ℕ) ≡ 1 [MOD 4] := by decide
  have hpow : 3 ^ B.card % 4 = 1 := by
    rw [ht, pow_mul, show (3 : ℕ) ^ 2 = 9 by rfl]
    have h9t : 9 ^ t ≡ 1 [MOD 4] := by
      have := Nat.ModEq.pow t h91
      rwa [one_pow] at this
    have hmod : 9 ^ t % 4 = 1 % 4 := h9t
    omega
  omega

-- ============ copies (t290_probe_pinned.lean, RC=0) ============

lemma pinned_totient (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m) :
    (r * m).totient = (r - 1) * m.totient := by
  have hcop : Coprime r m := (Nat.Prime.coprime_iff_not_dvd hr).mpr hrn
  rw [Nat.totient_mul hcop, Nat.totient_prime hr]

lemma pinned_eq_form (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) :
    (r - 1) * (3 * m.totient) = r * m + 1 := by
  have ht := pinned_totient r m hr hrn
  rw [ht] at heq
  have h : 3 * ((r - 1) * m.totient) = (r - 1) * (3 * m.totient) := by ring
  rw [h] at heq
  exact heq.symm

lemma pinned_three_phi_gt (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : m < 3 * m.totient := by
  have h1 := pinned_eq_form r m hr hrn heq
  have hr1 : 0 < r - 1 := by have := hr.two_le; omega
  have hle : (r - 1) * m ≤ r * m := Nat.mul_le_mul_right m (by omega)
  have hgt : r * m < (r - 1) * (3 * m.totient) := by omega
  have h2 : (r - 1) * m < (r - 1) * (3 * m.totient) := by omega
  exact Nat.lt_of_mul_lt_mul_left h2

lemma pinned_D_odd (m : ℕ) (hle : m ≤ 3 * m.totient) (hphi : 2 ∣ m.totient)
    (hmodd : m % 2 = 1) : (3 * m.totient - m) % 2 = 1 := by
  obtain ⟨k, hk⟩ := hphi
  omega

-- ============ NEW t291: the top pinning in the H2 context ============

lemma pinned_top_nonempty (n : ℕ) (hcard : 98 ≤ n.primeFactors.card) :
    n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)

lemma pinned_top_mem (n : ℕ) (hcard : 98 ≤ n.primeFactors.card) :
    n.primeFactors.max' (pinned_top_nonempty n hcard) ∈ n.primeFactors :=
  Finset.max'_mem _ _

lemma pinned_top_prime (n : ℕ) (hcard : 98 ≤ n.primeFactors.card) :
    (n.primeFactors.max' (pinned_top_nonempty n hcard)).Prime :=
  Nat.prime_of_mem_primeFactors (pinned_top_mem n hcard)

lemma pinned_top_dvd (n : ℕ) (hcard : 98 ≤ n.primeFactors.card) :
    n.primeFactors.max' (pinned_top_nonempty n hcard) ∣ n :=
  Nat.dvd_of_mem_primeFactors (pinned_top_mem n hcard)

lemma pinned_top_not_dvd (n : ℕ) (hsq : Squarefree n) (hcard : 98 ≤ n.primeFactors.card) :
    ¬ n.primeFactors.max' (pinned_top_nonempty n hcard)
      ∣ n / n.primeFactors.max' (pinned_top_nonempty n hcard) := by
  intro hrdvd
  obtain ⟨k, hk⟩ := hrdvd
  have h2 : n.primeFactors.max' (pinned_top_nonempty n hcard)
      * (n / n.primeFactors.max' (pinned_top_nonempty n hcard)) = n :=
    Nat.mul_div_cancel' (pinned_top_dvd n hcard)
  rw [hk] at h2
  have h3 : n.primeFactors.max' (pinned_top_nonempty n hcard)
      * n.primeFactors.max' (pinned_top_nonempty n hcard) ∣ n :=
    ⟨k, h2.symm.trans (Nat.mul_assoc _ _ _).symm⟩
  have hsq' := hsq
  rw [Squarefree] at hsq'
  have h4 := hsq' _ h3
  rw [Nat.isUnit_iff] at h4
  have h5 := (pinned_top_prime n hcard).two_le
  omega

lemma pinned_top_pinning (n : ℕ) (_hn0 : n ≠ 0) (hsq : Squarefree n)
    (hcard : 98 ≤ n.primeFactors.card) (heq : n + 1 = 3 * n.totient) :
    (n.primeFactors.max' (pinned_top_nonempty n hcard) - 1)
      * (3 * (n / n.primeFactors.max' (pinned_top_nonempty n hcard)).totient)
    = n.primeFactors.max' (pinned_top_nonempty n hcard)
      * (n / n.primeFactors.max' (pinned_top_nonempty n hcard)) + 1 := by
  have hr := pinned_top_prime n hcard
  have hrn := pinned_top_not_dvd n hsq hcard
  have hrm : n.primeFactors.max' (pinned_top_nonempty n hcard)
      * (n / n.primeFactors.max' (pinned_top_nonempty n hcard)) = n :=
    Nat.mul_div_cancel' (pinned_top_dvd n hcard)
  have key : n.primeFactors.max' (pinned_top_nonempty n hcard)
      * (n / n.primeFactors.max' (pinned_top_nonempty n hcard)) + 1
      = 3 * (n.primeFactors.max' (pinned_top_nonempty n hcard)
      * (n / n.primeFactors.max' (pinned_top_nonempty n hcard))).totient := by
    have h3 : (n.primeFactors.max' (pinned_top_nonempty n hcard)
        * (n / n.primeFactors.max' (pinned_top_nonempty n hcard))).totient = n.totient := by
      rw [hrm]
    rw [h3, hrm]
    exact heq
  exact pinned_eq_form _ _ hr hrn key

-- ============ NEW: the mod-4 filter (the tree parity step) ============

lemma pinned_mod4_split (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m) (hm0 : m ≠ 0) :
    ((r * m).primeFactors.filter (fun q => q % 4 = 3)).card
    = (m.primeFactors.filter (fun q => q % 4 = 3)).card
      + (if r % 4 = 3 then 1 else 0) := by
  have hr0 : r ≠ 0 := Nat.Prime.ne_zero hr
  have hpf : (r * m).primeFactors = ({r} : Finset ℕ) ∪ m.primeFactors := by
    rw [Nat.primeFactors_mul hr0 hm0, hr.primeFactors]
  have hdisj : Disjoint (({r} : Finset ℕ).filter (fun q => q % 4 = 3))
      (m.primeFactors.filter (fun q => q % 4 = 3)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hx1 : x = r := Finset.mem_singleton.mp (Finset.mem_filter.mp hx).1
    have hx2 : x ∈ m.primeFactors := (Finset.mem_filter.mp hx').1
    subst hx1
    exact hrn (Nat.dvd_of_mem_primeFactors hx2)
  rw [hpf, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
    Finset.filter_singleton]
  by_cases hr3 : r % 4 = 3
  · rw [if_pos hr3, Finset.card_singleton, if_pos hr3]
    omega
  · rw [if_neg hr3, Finset.card_empty, if_neg hr3]
    omega

lemma pinned_tree_parity (n r m : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (h95 : n % 96 = 95)
    (hcard : 98 ≤ n.primeFactors.card) (heq : n + 1 = 3 * n.totient)
    (hr_def : r = n.primeFactors.max' (pinned_top_nonempty n hcard))
    (hm_def : m = n / r) :
    (m.primeFactors.filter (fun q => q % 4 = 3)).card % 2
    = (if r % 4 = 3 then 0 else 1) := by
  have hr : r.Prime := by rw [hr_def]; exact pinned_top_prime n hcard
  have hrn : ¬ r ∣ m := by rw [hm_def, hr_def]; exact pinned_top_not_dvd n hsq hcard
  have hrm : r * m = n := by
    rw [hm_def, hr_def, Nat.mul_div_cancel' (pinned_top_dvd n hcard)]
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hrm
    exact hn0 hrm.symm
  have hpar := mod4_parity n hn0 hsq h95 (by omega) heq
  have hsplit := pinned_mod4_split r m hr hrn hm0
  have hpf : (r * m).primeFactors = n.primeFactors := by rw [hrm]
  rw [hpf] at hsplit
  by_cases hr3 : r % 4 = 3
  · rw [if_pos hr3] at hsplit
    rw [if_pos hr3]
    omega
  · rw [if_neg hr3] at hsplit
    rw [if_neg hr3]
    omega

-- ============ NEW: D odd at the top (the t82 banked node invariant) ============

lemma pinned_top_m_ne_one (n : ℕ) (_hn0 : n ≠ 0) (hcard : 98 ≤ n.primeFactors.card) :
    n / n.primeFactors.max' (pinned_top_nonempty n hcard) ≠ 1 := by
  intro h
  have hrm : n.primeFactors.max' (pinned_top_nonempty n hcard)
      * (n / n.primeFactors.max' (pinned_top_nonempty n hcard)) = n :=
    Nat.mul_div_cancel' (pinned_top_dvd n hcard)
  rw [h, Nat.mul_one] at hrm
  have hne : n.primeFactors.max' (pinned_top_nonempty n hcard) = n := hrm
  have h2 : (n.primeFactors.max' (pinned_top_nonempty n hcard)).primeFactors
      = {n.primeFactors.max' (pinned_top_nonempty n hcard)} :=
    (pinned_top_prime n hcard).primeFactors
  rw [hne] at h2
  have hpf : n.primeFactors = {n.primeFactors.max' (pinned_top_nonempty n hcard)} := by
    rw [hne]
    exact h2
  have hcard' : n.primeFactors.card = 1 := by
    rw [hpf]
    exact Finset.card_singleton _
  omega

lemma pinned_top_m_odd (n : ℕ) (_hn0 : n ≠ 0) (h95 : n % 96 = 95)
    (hcard : 98 ≤ n.primeFactors.card) :
    (n / n.primeFactors.max' (pinned_top_nonempty n hcard)) % 2 = 1 := by
  have hn2 : n % 2 = 1 := by omega
  have hr2 : (n.primeFactors.max' (pinned_top_nonempty n hcard)) % 2 = 1 := by
    rcases (pinned_top_prime n hcard).eq_two_or_odd with h2 | h2
    · exfalso
      have hdvd : 2 ∣ n := by
        rw [← h2]
        exact pinned_top_dvd n hcard
      rw [Nat.dvd_iff_mod_eq_zero] at hdvd
      omega
    · exact h2
  have hrm : (n.primeFactors.max' (pinned_top_nonempty n hcard))
      * (n / n.primeFactors.max' (pinned_top_nonempty n hcard)) = n :=
    Nat.mul_div_cancel' (pinned_top_dvd n hcard)
  have h1 : ((n.primeFactors.max' (pinned_top_nonempty n hcard))
      * (n / n.primeFactors.max' (pinned_top_nonempty n hcard))) % 2 = 1 := by
    rw [hrm]; exact hn2
  rw [Nat.mul_mod, hr2, Nat.one_mul, Nat.mod_mod] at h1
  exact h1

lemma pinned_top_D_odd (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (h95 : n % 96 = 95)
    (hcard : 98 ≤ n.primeFactors.card) (heq : n + 1 = 3 * n.totient) :
    (3 * (n / n.primeFactors.max' (pinned_top_nonempty n hcard)).totient
      - n / n.primeFactors.max' (pinned_top_nonempty n hcard)) % 2 = 1 := by
  set r := n.primeFactors.max' (pinned_top_nonempty n hcard) with hr_def
  set m := n / r with hm_def
  have hr : r.Prime := pinned_top_prime n hcard
  have hrn : ¬ r ∣ m := pinned_top_not_dvd n hsq hcard
  have hrm : r * m = n := by
    rw [hm_def, hr_def, Nat.mul_div_cancel' (pinned_top_dvd n hcard)]
  have hm3 : 3 ≤ m := by
    have hm0 : m ≠ 0 := by
      intro h
      rw [h, Nat.mul_zero] at hrm
      exact hn0 hrm.symm
    have hm1 : m ≠ 1 := pinned_top_m_ne_one n hn0 hcard
    have hmodd : m % 2 = 1 := pinned_top_m_odd n hn0 h95 hcard
    have hm2 : 2 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · exact absurd h0 hm0
      · omega
    have hmne2 : m ≠ 2 := by
      intro h
      rw [h] at hmodd
      omega
    omega
  have hphi : 2 ∣ m.totient :=
    Nat.dvd_iff_mod_eq_zero.mpr (Nat.even_iff.mp (Nat.totient_even (by omega)))
  have heq' : r * m + 1 = 3 * (r * m).totient := by
    have h3' : (r * m).totient = n.totient := by rw [hrm]
    rw [h3', hrm]
    exact heq
  have hle : m ≤ 3 * m.totient := by
    have hgt := pinned_three_phi_gt r m hr hrn heq'
    omega
  have hmodd : m % 2 = 1 := pinned_top_m_odd n hn0 h95 hcard
  exact pinned_D_odd m hle hphi hmodd
