import Mathlib

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

/-!
# t293 probe - the DESCENT-KILL ASSEMBLY: the wall reduces to the D >= 3 branch

The H2 wall (step P9.R2.H2 of the open PR #296670): no n with n != 0, Squarefree n,
n = 95 mod 96, 3,5 not | n, and |L| >= 845 (L = prime factors > 541) satisfies
n + 1 = 3*phi(n). t290-t292 kernel-verified the pinned identities and the D=1
descent (D1 := 3*phi(m1)-m1 = 1 => m1+1 = 3*phi(m1): the cofactor is ITSELF a
solution). This probe assembles the kill:

(1) sqfree_dvd        Squarefree descends to divisors (m | n, squarefree n).
(2) card_ge_of_L      |L(n)| >= 845 gives 98 <= omega(n) (card_filter_le).
(3) top_gt_541        the top prime factor r = max' primeFactors is > 541
                      (|L| >= 845 forces a prime > 541, and r is >= every factor).
(4) cofactor_mod96    the two-adic + mod-3 rigidity: m odd squarefree, w(m) >= 5,
                      m+1 = 3*phi(m) => m = 95 mod 96. Route (the t277 g2 pattern):
                      every odd q | m gives 2 | q-1 => 2^w | phi(m) => 2^5 | m+1
                      => m = 31 mod 32; 3 | m+1 => m = 2 mod 3; CRT (mod_mod_of_dvd
                      flattening + omega) => m = 95 mod 96.
(5) wall_step         the wall-level contradiction step: for ANY pinned factorization
                      n = r*m (r prime, r not | m, r > 541) of a wall-level solution,
                      the top defect D = 3*phi(m)-m is odd and >= 1 (t290/t291), so
                      D = 1 or D >= 3:
                        D = 1  => m is a solution (t292 descent) with m % 96 = 95 (4),
                          squarefree (1), coprime to 15, m < n, |L(m)| = |L(n)| - 1 (3),
                          omega(m) >= 844 (t292 card) - then either |L(m)| >= 845 and
                          the strong-induction hypothesis (the wall at m) contradicts,
                          or |L(m)| = 844 and h1_kill (t289, = #296670 H1) contradicts;
                        D >= 3 => the open-core hypothesis hD3 contradicts.
(6) wall_of_H1_and_D3 H1 -> (D >= 3 branch) -> the wall, by strong induction on n
                      (Nat.strong_induction_on; m < n since n = r*m, r >= 2).
(7) leaf_of_H1_and_D3 the LEAF ITSELF (|L| >= 113 form): by_cases |L| <= 844 (h1_kill)
                      or |L| >= 845 (the wall). The 113 bound is never needed
                      (#296670 header: redundant). So the leased problem reduces to:
                      h1_kill (DONE, t289) + the D >= 3 branch (the open core).

Python pre-check (t293_kill_check.py, exact integers, dependency-free): CRT +
nested-mod flattening over all residues < 2e5 (2083 premise cases, 0 failures);
two-adic 2^5 | phi(m) and 2^w | phi(m) on 1000 odd squarefree samples, 0 failures;
L-split + cofactor-card re-check on 282 nodes, 0 failures.

Copies below are kernel-verified pieces (t290_probe_pinned / t291_probe_tree /
t292_probe_defect, all RC=0): pinned_totient / pinned_eq_form / pinned_three_phi_gt
/ pinned_descent_solution / pinned_L_split / pinned_cofactor_card / two_pow_dvd_prod
/ phi_eq_prod_pred / pinned_top_* / pinned_D_odd.
-/

open Nat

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

-- ============ copy (t292_probe_defect.lean, RC=0) ============

lemma pinned_descent_solution (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hD : 3 * m.totient - m = 1) :
    m + 1 = 3 * m.totient := by
  have hlt := pinned_three_phi_gt r m hr hrn heq
  have hle : m ≤ 3 * m.totient := Nat.le_of_lt hlt
  have h1 : (3 * m.totient - m) + m = 3 * m.totient := Nat.sub_add_cancel hle
  rw [hD] at h1
  omega

-- ============ copies (t292_probe_defect.lean, RC=0) ============

lemma pinned_L_split (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m) (hm0 : m ≠ 0) :
    ((r * m).primeFactors.filter (fun q => 541 < q)).card
    = (m.primeFactors.filter (fun q => 541 < q)).card + (if 541 < r then 1 else 0) := by
  have hr0 : r ≠ 0 := Nat.Prime.ne_zero hr
  have hpf : (r * m).primeFactors = ({r} : Finset ℕ) ∪ m.primeFactors := by
    rw [Nat.primeFactors_mul hr0 hm0, hr.primeFactors]
  have hdisj : Disjoint (({r} : Finset ℕ).filter (fun q => 541 < q))
      (m.primeFactors.filter (fun q => 541 < q)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hx1 : x = r := Finset.mem_singleton.mp (Finset.mem_filter.mp hx).1
    have hx2 : x ∈ m.primeFactors := (Finset.mem_filter.mp hx').1
    subst hx1
    exact hrn (Nat.dvd_of_mem_primeFactors hx2)
  rw [hpf, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
    Finset.filter_singleton]
  by_cases hr541 : 541 < r
  · rw [if_pos hr541, Finset.card_singleton, if_pos hr541]
    omega
  · rw [if_neg hr541, Finset.card_empty, if_neg hr541]
    omega

lemma pinned_cofactor_card (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m) (hm0 : m ≠ 0) :
    m.primeFactors.card = (r * m).primeFactors.card - 1 := by
  have hr0 : r ≠ 0 := Nat.Prime.ne_zero hr
  have hpf : (r * m).primeFactors = ({r} : Finset ℕ) ∪ m.primeFactors := by
    rw [Nat.primeFactors_mul hr0 hm0, hr.primeFactors]
  have hdisj : Disjoint ({r} : Finset ℕ) m.primeFactors := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hx1 : x = r := Finset.mem_singleton.mp hx
    subst hx1
    exact hrn (Nat.dvd_of_mem_primeFactors hx')
  rw [hpf, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
  omega

-- ============ copies (t291_probe_tree.lean, RC=0) ============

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

lemma pinned_D_odd (m : ℕ) (hle : m ≤ 3 * m.totient) (hphi : 2 ∣ m.totient)
    (hmodd : m % 2 = 1) : (3 * m.totient - m) % 2 = 1 := by
  obtain ⟨k, hk⟩ := hphi
  omega

-- ============ NEW t293: the descent-kill assembly ============

/-- Squarefree descends to divisors. -/
lemma sqfree_dvd {n m : ℕ} (hsq : Squarefree n) (hdvd : m ∣ n) : Squarefree m := by
  intro x hx2
  have hsq' := hsq
  rw [Squarefree] at hsq'
  exact hsq' x (dvd_trans hx2 hdvd)

/-- |L(n)| >= 845 forces omega(n) >= 98 (the filter is a subset). -/
lemma card_ge_of_L (n : ℕ) (hL : 845 ≤ (n.primeFactors.filter (fun q => 541 < q)).card) :
    98 ≤ n.primeFactors.card := by
  have hle := Finset.card_filter_le n.primeFactors (fun q => 541 < q)
  omega

/-- At wall level the top prime factor is > 541 (|L| >= 845 forces one). -/
lemma top_gt_541 (n : ℕ) (hL : 845 ≤ (n.primeFactors.filter (fun q => 541 < q)).card) :
    541 < n.primeFactors.max' (pinned_top_nonempty n (card_ge_of_L n hL)) := by
  have hne : (n.primeFactors.filter (fun q => 541 < q)).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨q, hq⟩ := hne
  have hq1 : q ∈ n.primeFactors := (Finset.mem_filter.mp hq).1
  have hq2 : 541 < q := (Finset.mem_filter.mp hq).2
  have hle : q ≤ n.primeFactors.max' (pinned_top_nonempty n (card_ge_of_L n hL)) :=
    Finset.le_max' _ _ hq1
  omega

/-- The two-adic + mod-3 rigidity (the t277 g2 pattern): an odd squarefree cofactor
    of a wall-level solution is 95 mod 96. -/
lemma cofactor_mod96 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m) (hodd : m % 2 = 1)
    (hbig : 5 ≤ m.primeFactors.card) (heq : m + 1 = 3 * m.totient) :
    m % 96 = 95 := by
  -- every odd prime q | m gives 2 | q-1, so 2^w | phi(m)
  have h2 : ∀ q ∈ m.primeFactors, 2 ∣ q - 1 := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    rcases hqp.eq_two_or_odd with h2q | h2q
    · exfalso
      have hdm : 2 ∣ m := by
        rw [← h2q]
        exact Nat.dvd_of_mem_primeFactors hq
      rw [Nat.dvd_iff_mod_eq_zero] at hdm
      omega
    · exact Nat.dvd_of_mod_eq_zero (by omega)
  have h3 : 2 ^ m.primeFactors.card ∣ ∏ q ∈ m.primeFactors, (q - 1) :=
    two_pow_dvd_prod m.primeFactors (fun q => q - 1) h2
  have h4 : 2 ^ 5 ∣ ∏ q ∈ m.primeFactors, (q - 1) :=
    Nat.dvd_trans (pow_dvd_pow 2 hbig) h3
  rw [← phi_eq_prod_pred m hm0 hsq] at h4
  obtain ⟨k, hk⟩ := h4
  have hthis : m + 1 = 2 ^ 5 * (3 * k) := by
    calc m + 1 = 3 * m.totient := heq
      _ = 3 * (2 ^ 5 * k) := by rw [hk]
      _ = 2 ^ 5 * (3 * k) := by ring
  have h5 : 2 ^ 5 ∣ m + 1 := ⟨3 * k, hthis⟩
  have h6 : (m + 1) % 2 ^ 5 = 0 := Nat.mod_eq_zero_of_dvd h5
  have hpow : (2 : ℕ) ^ 5 = 32 := by norm_num
  rw [hpow] at h6
  have h7 : m % 32 = 31 := by omega
  -- 3 | m + 1 (the equation itself)
  have h8 : 3 ∣ m + 1 := ⟨m.totient, heq⟩
  have h9 : (m + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h8
  have h10 : m % 3 = 2 := by omega
  -- CRT: m = 31 mod 32 and m = 2 mod 3 give m = 95 mod 96
  have e2 : m % 96 % 32 = m % 32 := Nat.mod_mod_of_dvd m (by decide)
  have e3 : m % 96 % 3 = m % 3 := Nat.mod_mod_of_dvd m (by decide)
  omega

-- ============ NEW: the wall step ============

/-- The wall-level contradiction step: for ANY pinned factorization n = r*m of a
    wall-level solution with r > 541, the top defect D = 3*phi(m)-m is odd and >= 1
    (t290/t291), so D = 1 or D >= 3. D = 1: m is a solution (t292 descent) with
    m % 96 = 95, squarefree, coprime to 15, m < n, |L(m)| = |L(n)| - 1, omega(m) >= 844
    - either the strong-induction hypothesis (the wall at m, |L(m)| >= 845) or h1_kill
    (|L(m)| = 844) contradicts. D >= 3: the open-core hypothesis hD3 contradicts. -/
lemma wall_step (r m n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (h95 : n % 96 = 95)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (hL : 845 ≤ (n.primeFactors.filter (fun q => 541 < q)).card)
    (heq : n + 1 = 3 * n.totient)
    (hr : r.Prime) (hrm : r * m = n) (hrn : ¬ r ∣ m) (hr541 : 541 < r)
    (h1 : ∀ k : ℕ, k ≠ 0 → Squarefree k → k % 96 = 95 → ¬ 3 ∣ k → ¬ 5 ∣ k →
      98 ≤ k.primeFactors.card →
      (k.primeFactors.filter (fun q => 541 < q)).card ≤ 844 →
      k + 1 ≠ 3 * k.totient)
    (hD3 : ∀ a b c : ℕ, a.Prime → ¬ a ∣ b → a * b = c →
      c ≠ 0 → Squarefree c → c % 96 = 95 → ¬ 3 ∣ c → ¬ 5 ∣ c →
      845 ≤ (c.primeFactors.filter (fun q => 541 < q)).card →
      c + 1 = 3 * c.totient →
      3 ≤ 3 * b.totient - b → False)
    (ih : ∀ k < n, k ≠ 0 → Squarefree k → k % 96 = 95 → ¬ 3 ∣ k → ¬ 5 ∣ k →
      845 ≤ (k.primeFactors.filter (fun q => 541 < q)).card →
      k + 1 ≠ 3 * k.totient) :
    False := by
  have hcard : 98 ≤ n.primeFactors.card := card_ge_of_L n hL
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, Nat.mul_zero] at hrm
    exact hn0 hrm.symm
  have hmdvd : m ∣ n := ⟨r, by rw [Nat.mul_comm]; exact hrm.symm⟩
  have hmsq : Squarefree m := sqfree_dvd hsq hmdvd
  have hmodd : m % 2 = 1 := by
    have hn2 : n % 2 = 1 := by omega
    rcases hr.eq_two_or_odd with h2 | h2
    · exfalso
      have hdvd : 2 ∣ n := by
        rw [← h2]
        exact ⟨m, hrm.symm⟩
      rw [Nat.dvd_iff_mod_eq_zero] at hdvd
      omega
    · have hmm2 : (r * m) % 2 = 1 := by rw [hrm]; exact hn2
      rw [Nat.mul_mod, h2, Nat.one_mul, Nat.mod_mod] at hmm2
      exact hmm2
  have hm1 : m ≠ 1 := by
    intro h
    rw [h, Nat.mul_one] at hrm
    have hpf : n.primeFactors = {r} := by
      rw [← hrm]
      exact hr.primeFactors
    have hcard' : n.primeFactors.card = 1 := by
      rw [hpf]
      exact Finset.card_singleton _
    have hle := Finset.card_filter_le n.primeFactors (fun q => 541 < q)
    omega
  have h3m : 3 ≤ m := by omega
  have hphi : 2 ∣ m.totient :=
    Nat.dvd_iff_mod_eq_zero.mpr (Nat.even_iff.mp (Nat.totient_even (by omega)))
  have heq' : r * m + 1 = 3 * (r * m).totient := by
    have h3' : (r * m).totient = n.totient := by rw [hrm]
    rw [h3', hrm]
    exact heq
  have hle : m ≤ 3 * m.totient := by
    have hgt := pinned_three_phi_gt r m hr hrn heq'
    omega
  have hDodd : (3 * m.totient - m) % 2 = 1 := pinned_D_odd m hle hphi hmodd
  have hDpos : 1 ≤ 3 * m.totient - m := by
    have hgt := pinned_three_phi_gt r m hr hrn heq'
    omega
  by_cases hD1 : 3 * m.totient - m = 1
  · -- D = 1: the cofactor is itself a solution - descend
    have hsol : m + 1 = 3 * m.totient := pinned_descent_solution r m hr hrn heq' hD1
    have hcc : m.primeFactors.card = n.primeFactors.card - 1 := by
      have h := pinned_cofactor_card r m hr hrn hm0
      rw [hrm] at h
      exact h
    have hleL : (n.primeFactors.filter (fun q => 541 < q)).card ≤ n.primeFactors.card :=
      Finset.card_filter_le n.primeFactors (fun q => 541 < q)
    have hbig5 : 5 ≤ m.primeFactors.card := by omega
    have hcardm : 98 ≤ m.primeFactors.card := by omega
    have hm95 : m % 96 = 95 := cofactor_mod96 m hm0 hmsq hmodd hbig5 hsol
    have hm3 : ¬ 3 ∣ m := fun h => h3 (dvd_trans h hmdvd)
    have hm5 : ¬ 5 ∣ m := fun h => h5 (dvd_trans h hmdvd)
    have hmn : m < n := by
      have h2 : 2 ≤ r := hr.two_le
      have hpos : 1 ≤ m := Nat.pos_of_ne_zero hm0
      have hmul : 2 * m ≤ r * m := Nat.mul_le_mul_right m h2
      omega
    have hLm : (m.primeFactors.filter (fun q => 541 < q)).card
        = (n.primeFactors.filter (fun q => 541 < q)).card - 1 := by
      have hsplit := pinned_L_split r m hr hrn hm0
      rw [if_pos hr541] at hsplit
      rw [hrm] at hsplit
      omega
    by_cases hLm845 : 845 ≤ (m.primeFactors.filter (fun q => 541 < q)).card
    · exact ih m hmn hm0 hmsq hm95 hm3 hm5 hLm845 hsol
    · have hle844 : (m.primeFactors.filter (fun q => 541 < q)).card ≤ 844 := by omega
      exact h1 m hm0 hmsq hm95 hm3 hm5 hcardm hle844 hsol
  · -- D >= 3: the open-core hypothesis kills it
    have hDge3 : 3 ≤ 3 * m.totient - m := by omega
    exact hD3 r m n hr hrn hrm hn0 hsq h95 h3 h5 hL heq hDge3

-- ============ NEW: the reduction theorems ============

/-- THE REDUCTION: the wall (|L| >= 845 branch, #296670 H2) follows from h1_kill
    (= #296670 H1, proved t289) and the D >= 3 branch (the open core). Strong
    induction on n (Nat.strong_induction_on): the D=1 branch drops to the cofactor
    m < n (wall at m by the IH, or h1_kill at |L(m)| = 844); the D >= 3 branch is hD3. -/
theorem wall_of_H1_and_D3
    (h1 : ∀ n : ℕ, n ≠ 0 → Squarefree n → n % 96 = 95 → ¬ 3 ∣ n → ¬ 5 ∣ n →
      98 ≤ n.primeFactors.card →
      (n.primeFactors.filter (fun q => 541 < q)).card ≤ 844 →
      n + 1 ≠ 3 * n.totient)
    (hD3 : ∀ (r m n : ℕ), r.Prime → ¬ r ∣ m → r * m = n →
      n ≠ 0 → Squarefree n → n % 96 = 95 → ¬ 3 ∣ n → ¬ 5 ∣ n →
      845 ≤ (n.primeFactors.filter (fun q => 541 < q)).card →
      n + 1 = 3 * n.totient →
      3 ≤ 3 * m.totient - m → False) :
    ∀ n : ℕ, n ≠ 0 → Squarefree n → n % 96 = 95 → ¬ 3 ∣ n → ¬ 5 ∣ n →
      845 ≤ (n.primeFactors.filter (fun q => 541 < q)).card →
      n + 1 ≠ 3 * n.totient := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn0 hsq h95 h3 h5 hL heq
    exact wall_step (n.primeFactors.max' (pinned_top_nonempty n (card_ge_of_L n hL)))
      (n / n.primeFactors.max' (pinned_top_nonempty n (card_ge_of_L n hL))) n
      hn0 hsq h95 h3 h5 hL heq
      (pinned_top_prime n (card_ge_of_L n hL))
      (Nat.mul_div_cancel' (pinned_top_dvd n (card_ge_of_L n hL)))
      (pinned_top_not_dvd n hsq (card_ge_of_L n hL))
      (top_gt_541 n hL)
      h1 hD3 ih

/-- THE LEAF ITSELF (the leased problem, |L| >= 113 form): by_cases |L| <= 844
    (h1_kill) or |L| >= 845 (the wall). The 113 bound is never needed (#296670
    header: redundant). So the leased problem reduces to h1_kill (DONE) + the
    D >= 3 branch (the open core). -/
theorem leaf_of_H1_and_D3
    (h1 : ∀ n : ℕ, n ≠ 0 → Squarefree n → n % 96 = 95 → ¬ 3 ∣ n → ¬ 5 ∣ n →
      98 ≤ n.primeFactors.card →
      (n.primeFactors.filter (fun q => 541 < q)).card ≤ 844 →
      n + 1 ≠ 3 * n.totient)
    (hD3 : ∀ (r m n : ℕ), r.Prime → ¬ r ∣ m → r * m = n →
      n ≠ 0 → Squarefree n → n % 96 = 95 → ¬ 3 ∣ n → ¬ 5 ∣ n →
      845 ≤ (n.primeFactors.filter (fun q => 541 < q)).card →
      n + 1 = 3 * n.totient →
      3 ≤ 3 * m.totient - m → False) :
    ∀ n : ℕ, n ≠ 0 → Squarefree n → n % 96 = 95 → ¬ 3 ∣ n → ¬ 5 ∣ n →
      98 ≤ n.primeFactors.card →
      113 ≤ (n.primeFactors.filter (fun q => 541 < q)).card →
      n + 1 ≠ 3 * n.totient := by
  intro n hn0 hsq h95 h3 h5 hge98 _ heq
  by_cases hc : (n.primeFactors.filter (fun q => 541 < q)).card ≤ 844
  · exact h1 n hn0 hsq h95 h3 h5 hge98 hc heq
  · have hL845 : 845 ≤ (n.primeFactors.filter (fun q => 541 < q)).card := by omega
    exact wall_of_H1_and_D3 h1 hD3 n hn0 hsq h95 h3 h5 hL845 heq
