-- ============================================================================
-- # t315 SECTION - COVERAGE PACKAGE (L'-route): A subset-of W + the product
-- bound INSTANTIATED from the LEAF's own hypotheses. MILESTONE: the t309
-- "single literature-side hypothesis" (the product bound over the large-prime
-- set) is DISCHARGED on the L'-route - wall_mass_upper_Lp is mass_upper
-- instantiated with A := wallA n, L := wallLp n from: odd n (n % 96 = 95),
-- not-3|n, not-5|n, squarefree, 13 in S, hmut, and the 244-count (the
-- n >= 10^6 route). The census (t307 ValidPrime = prime ^ 541 < q ^
-- q % 13 != 1) runs on L' = S cap (541,inf), NOT on largeP - so the
-- [542,1023] middle-window condition is NOT needed on this route
-- (largeP-based census_of_leaf_prod still needs it; quantified: 6 of the 72
-- primes in [542,1023] are hmut-killed - 547 (t314) + the five [557,1023]
-- primes 599 = 46*13+1, 677 = 52*13+1, 859 = 66*13+1, 911 = 70*13+1,
-- 937 = 72*13+1, all 1 mod 13 (t315_precheck.json); 66 remain).
-- Probe: probe_t315.lean r1 RC=0 ZERO WARNINGS first compile (21 s total
-- incl. the 535-case interval_cases; omega handles m/5 by literal).
-- Names pinned against Mathlib v4.33.1: Finset.prod_le_prod',
-- Finset.prod_le_prod_of_subset_of_one_le', Finset.prod_const,
-- Nat.pow_le_pow_right, Nat.dvd_of_mem_primeFactors,
-- Nat.prime_of_mem_primeFactors, Squarefree.squarefree_of_dvd (hdvd first),
-- Nat.prod_primeFactors_of_squarefree, Nat.totient_mul_prod_primeFactors,
-- mul_right_cancel₀, Nat.cast_sub, Nat.cast_prod.
-- ============================================================================

def wallA (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun q => 7 ≤ q ∧ q ≤ 541)
def wallLp (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun q => 541 < q)

-- generic hmut mod-13 kill: generalizes wall_r_ne_547 to ANY q = 1 mod 13
-- (the five mid-window primes below + E13 are all instances).
lemma wall_not_mem_of_mod13 (n q : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (hq13 : q % 13 = 1) : q ∉ n.primeFactors := by
  intro hqF
  exact hmut 13 h13 q hqF hq13

-- W membership: the finite characterization check (W = primes [7,541] minus
-- E13 - EXACT in t315_precheck.json; W_spec in the t304 slice is the other
-- direction). 535 interval_cases, per-case: decide for W members, absurd
-- hq13 for the 1-mod-13 residues, absurd hqP (norm_num) for composites.
lemma wall_mem_W (q : ℕ) (hq7 : 7 ≤ q) (hq541 : q ≤ 541)
    (hqP : q.Prime) (hq13 : q % 13 ≠ 1) : q ∈ W := by
  interval_cases q
  all_goals first
    | decide
    | exact absurd hq13 (by decide)
    | exact absurd hqP (by norm_num)

-- coverage (b): A subset-of W (from hmut + the filter predicate alone).
lemma wall_cov_A_subset_W (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1) :
    wallA n ⊆ W := by
  intro q hq
  simp only [wallA, Finset.mem_filter] at hq
  obtain ⟨hqF, hq7, hq541⟩ := hq
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hqF
  have hq13 : q % 13 ≠ 1 := fun h => wall_not_mem_of_mod13 n q h13 hmut h hqF
  exact wall_mem_W q hq7 hq541 hqP hq13

-- coverage (a): the split S = A u L' needs 2,3,5 not | n (leaf: n % 96 = 95
-- gives odd; h3; h5). Prime factors of n are then >= 7 (eq_two_or_odd +
-- omega with the three exclusions).
lemma wall_cov_split (n : ℕ) (hodd : n % 2 = 1) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    n.primeFactors = wallA n ∪ wallLp n := by
  simp only [wallA, wallLp]
  apply Finset.ext
  intro q
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · intro hqF
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hqF
    have hqd : q ∣ n := Nat.dvd_of_mem_primeFactors hqF
    have hq2 : q ≠ 2 := by
      intro h
      subst h
      have := Nat.mod_eq_zero_of_dvd hqd
      omega
    have hq3 : q ≠ 3 := by
      intro h
      subst h
      exact h3 hqd
    have hq5 : q ≠ 5 := by
      intro h
      subst h
      exact h5 hqd
    have hro : q % 2 = 1 := by
      rcases hqP.eq_two_or_odd with h2' | ho
      · omega
      · exact ho
    have hq7 : 7 ≤ q := by
      have h2q : 2 ≤ q := hqP.two_le
      omega
    by_cases h541 : q ≤ 541
    · exact Or.inl ⟨hqF, hq7, h541⟩
    · exact Or.inr ⟨hqF, by omega⟩
  · intro h
    rcases h with ⟨h, -, -⟩ | ⟨h, -⟩
    · exact h
    · exact h

lemma wall_cov_disjoint (n : ℕ) : Disjoint (wallA n) (wallLp n) := by
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  simp only [wallA, wallLp, Finset.mem_filter] at hq1 hq2
  omega

-- squarefree Euler product (mass_upper's hn): n = prod_{A u L'} q.
lemma wall_cov_prod (n : ℕ) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    n = ∏ q ∈ wallA n ∪ wallLp n, q := by
  rw [← wall_cov_split n hodd h3 h5]
  exact (Nat.prod_primeFactors_of_squarefree hsq).symm

-- totient Euler product over reals (mass_upper's hphi): via
-- Nat.totient_mul_prod_primeFactors + squarefree cancellation, then the
-- split rewrite (h3/h5 enter there; n ≠ 0 comes from hodd alone).
lemma wall_cov_phi (n : ℕ) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    (n.totient : ℝ) = ∏ q ∈ wallA n ∪ wallLp n, ((q : ℝ) - 1) := by
  have hn0 : n ≠ 0 := by omega
  have h1 := Nat.totient_mul_prod_primeFactors n
  have h2 := Nat.prod_primeFactors_of_squarefree hsq
  rw [h2] at h1
  have hphi : n.totient = ∏ p ∈ n.primeFactors, (p - 1) :=
    mul_right_cancel₀ hn0 (h1.trans (Nat.mul_comm n _))
  have hcast : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    calc (n.totient : ℝ)
        = ((∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by exact_mod_cast hphi
      _ = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
          rw [Nat.cast_prod]
          apply Finset.prod_congr rfl
          intro p hp
          have hp1 : 1 ≤ p := by
            have := (Nat.prime_of_mem_primeFactors hp).two_le
            omega
          rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [wall_cov_split n hodd h3 h5] at hcast
  exact hcast

-- n >= 10^6 from the 244-count (the t304 header claim, kernelized):
-- n = prod_S >= prod_largeP >= 1024^244 >= 1024^2 > 10^6.
lemma wall_n_ge_million_of_244 (n : ℕ) (hsq : Squarefree n)
    (hbig : 244 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card) :
    1000000 ≤ n := by
  have hsub : n.primeFactors.filter (fun q => 1024 ≤ q) ⊆ n.primeFactors :=
    Finset.filter_subset _ _
  have hpoint : ∀ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q),
      (1024 : ℕ) ≤ q := fun q hq => (Finset.mem_filter.mp hq).2
  have hpl : ∏ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), (1024 : ℕ)
      ≤ ∏ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), q :=
    Finset.prod_le_prod' hpoint
  have hpc : ∏ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), (1024 : ℕ)
      = (1024 : ℕ) ^ (n.primeFactors.filter (fun q => 1024 ≤ q)).card :=
    Finset.prod_const (1024 : ℕ)
  have h1 : (1024 : ℕ) ^ (n.primeFactors.filter (fun q => 1024 ≤ q)).card
      ≤ ∏ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), q := by
    rwa [hpc] at hpl
  have h2 : ∏ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), q
      ≤ ∏ q ∈ n.primeFactors, q :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun q hqF _ => by
        have := (Nat.prime_of_mem_primeFactors hqF).two_le
        omega)
  have h3 : ∏ q ∈ n.primeFactors, q = n :=
    Nat.prod_primeFactors_of_squarefree hsq
  have h4 : (1024 : ℕ) ^ 244
      ≤ (1024 : ℕ) ^ (n.primeFactors.filter (fun q => 1024 ≤ q)).card :=
    Nat.pow_le_pow_right (by norm_num) hbig
  have h5 : (1000000 : ℕ) ≤ 1024 ^ 2 := by norm_num
  have h6 : (1024 : ℕ) ^ 2 ≤ 1024 ^ 244 :=
    Nat.pow_le_pow_right (by norm_num) (by norm_num)
  omega

-- THE MILESTONE: the product bound over L' = S cap (541,inf), instantiated
-- from the leaf's own hypotheses. For the leaf's H1: heq is the assumed
-- equation cast (exact_mod_cast from n + 1 = 3 * n.totient), hodd from
-- n % 96 = 95 (omega), hbig is the leaf's 244-count hypothesis.
theorem wall_mass_upper_Lp (n : ℕ) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (heq : (n : ℝ) + 1 = 3 * (n.totient : ℝ))
    (hbig : 244 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card) :
    ∏ q ∈ wallLp n, factor q ≤ (Pun : ℝ) / (Pud : ℝ) :=
  mass_upper (wallA n) (wallLp n) (wall_cov_disjoint n)
    (wall_cov_A_subset_W n h13 hmut) n
    (wall_cov_prod n hsq hodd h3 h5)
    (wall_cov_phi n hsq hodd h3 h5) heq
    (wall_n_ge_million_of_244 n hsq hbig)

-- equation-only mod-5 rigidity (L5-type, wall lane): if 5 | r*m with r ≠ 5
-- and 25 not | m, then (r-1)*phi(m/5) = 3 mod 5. Census filter for 5|n
-- candidates; with squarefree n (m | n squarefree => 25 not | m via
-- Squarefree.squarefree_of_dvd) this is the wall-lane L5.
lemma wall_five_rigidity (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hr5 : r ≠ 5)
    (h5 : 5 ∣ r * m) (h25 : ¬ 25 ∣ m) :
    ((r - 1) * (m / 5).totient) % 5 = 3 := by
  have h5r : ¬ 5 ∣ r := by
    intro h
    have := (Nat.dvd_prime hr).mp h
    omega
  have h5m : 5 ∣ m := (Nat.prime_five.dvd_mul.mp h5).resolve_left h5r
  obtain ⟨m5, hm5⟩ := h5m
  have h5m5 : ¬ 5 ∣ m5 := by
    intro h
    obtain ⟨k, hk⟩ := h
    exact h25 ⟨k, by rw [hm5, hk]; ring⟩
  have hcop : Nat.Coprime 5 m5 :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5m5
  have h5t : Nat.totient 5 = 4 := by
    rw [Nat.totient_prime Nat.prime_five]
  have hphi5 : m.totient = 4 * m5.totient := by
    rw [hm5, Nat.totient_mul hcop, h5t]
  have hm5d : m / 5 = m5 := by omega
  rw [hm5d]
  have ht := pinned_totient r m hr hrn
  rw [ht, hphi5] at heq
  have h : 5 * (r * m5) + 1 = 12 * ((r - 1) * m5.totient) := by
    rw [hm5] at heq
    linear_combination heq
  omega

-- t315 axiom profile evidence (expect subsets of [propext, Classical.choice,
-- Quot.sound]; no sorryAx)
#print axioms wall_mass_upper_Lp
#print axioms wall_five_rigidity
#print axioms wall_mem_W
#print axioms wall_cov_A_subset_W
