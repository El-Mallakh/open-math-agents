-- ============================================================================
-- # t314 SECTION - r=547 hmut exclusion + branch-window n >= 10^6 facts
-- (mass_upper numerator condition AUTOMATIC in both D branches) + coverage
-- corollaries (2 not | m odd; 3 not | r*m). Probe: probe_t314.lean r3 RC=0
-- zero warnings (r1 classes banked: decide-recursion x14 -> norm_num path;
-- Nat.prime_eq_two_or_odd -> hr.eq_two_or_odd dot notation; push_neg
-- deprecated -> omega-derived bound; unused hr557 binder in prod_not_dvd_3
-- -> dropped, omega kills 3 = r via heq mod 3 alone - stronger lemma).
-- Exact arithmetic pre-verified (t314_product_bound.json): Pu = Bs/P0 EXACT;
-- (n+1)/(3n) <= Bs <=> n >= 10^6 EXACT (equality at 10^6); MAIN n_min =
-- 557*2779 = 1,547,903 (margin 547,903, monotone in r); TWIN n_min =
-- 111,546,437*111,546,435 = 12,442,607,384,302,095; 13/36 > Bs EXACT (the
-- m-world (13/12)-route can never reach Pu - the t312 "structural gap
-- 0.001841" was an m-world normalization artifact; the n-world mass_upper
-- route of t304 bypasses it); r=547 prime with 547 % 13 = 1 and the ONLY
-- prime in (541,557); all of [542,556]\{547} composite; 71 primes in
-- [557,1023], 72 in [542,1023] (difference = {547}).
-- ============================================================================

-- r=547 is excluded by hmut: 547 = 42*13+1 is 1 mod 13, and hmut forbids
-- b % a = 1 between prime factors when a = 13 (h13). Kernelizes the t310
-- branch-window note "r >= 557 since 547 = 42*13+1 excluded by L1".
lemma wall_r_ne_547 (n r : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors, b % a ≠ 1)
    (hrF : r ∈ n.primeFactors) : r ≠ 547 := by
  intro h
  subst h
  exact hmut 13 h13 547 hrF (by decide)

-- The 541 -> 557 bridge: 547 is the ONLY prime in (541, 557); every other
-- integer in [542,556] is composite (norm_num per case; the decide variant
-- hits maximum recursion depth - probe r1 evidence, 14 errors).
lemma wall_r547_bridge (r : ℕ) (hr : r.Prime) (h541 : 541 < r) (hne : r ≠ 547) :
    557 ≤ r := by
  by_contra h
  have hle : r ≤ 556 := by omega
  interval_cases r
  all_goals first
    | exact hne rfl
    | exact absurd hr (by norm_num)

-- Assembly: full kernel form of the t310 branch-range justification - the
-- t312/t313 "honest residual" cap 2734/8187 at r=547 is never needed.
lemma wall_r_ge_557 (n r : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors, b % a ≠ 1)
    (hrF : r ∈ n.primeFactors) (hr : r.Prime) (h541 : 541 < r) : 557 ≤ r :=
  wall_r547_bridge r hr h541 (wall_r_ne_547 n r h13 hmut hrF)

-- MAIN branch (D >= 5) concrete m bound: feeds off kernel wall_D_ge_5_m_lower
-- (m + 1 >= 5*(r-1)); at r >= 557 this gives m >= 5*556-1 = 2779.
lemma wall_main_m_ge_2779 (r m : ℕ) (hr557 : 557 ≤ r) (hlow : m + 1 ≥ 5 * (r - 1)) :
    2779 ≤ m := by
  omega

-- mass_upper (t304 kernel) numerator condition n >= 10^6, MAIN branch:
-- n = r*m >= 557*2779 = 1,547,903 (exact margin 547,903; n(r) monotone -
-- t314_product_bound.json). With the A-subset-W coverage condition this
-- yields P(L) <= Pu for the leaf's large-prime set.
lemma wall_main_n_ge_million (r m : ℕ) (hr557 : 557 ≤ r) (hm : 2779 ≤ m) :
    1000000 ≤ r * m :=
  le_trans (by norm_num : 1000000 ≤ 557 * 2779) (Nat.mul_le_mul hr557 hm)

-- TWIN branch (D = 1, r = m+2 by wall_D_eq_1_forces, m >= 111,546,435 by
-- the t313 exact-Fractions twin bound): n = m*(m+2) >= 111,546,435 *
-- 111,546,437 - numerator condition automatic with enormous margin.
lemma wall_twin_n_ge_million (m : ℕ) (hm : 111546435 ≤ m) :
    1000000 ≤ (m + 2) * m := by
  have h1 : 111546437 ≤ m + 2 := by omega
  exact le_trans (by norm_num : 1000000 ≤ 111546437 * 111546435) (Nat.mul_le_mul h1 hm)

-- Coverage fact (a1) for A-subset-W: m is odd in the MAIN branch (r >= 557
-- is odd, r-1 even, D*(r-1) = m+1 even via pinned_D_id_2). Gives 2 ∤ n = r*m.
lemma wall_main_m_odd (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) (hr557 : 557 ≤ r) : m % 2 = 1 := by
  have i2 := pinned_D_id_2 r m hr hrn heq
  have hro : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h2' | hodd
    · omega
    · exact hodd
  have hd2 : 2 ∣ r - 1 := by omega
  have h2prod : 2 ∣ (3 * m.totient - m) * (r - 1) := hd2.mul_left _
  rw [i2] at h2prod
  omega

-- Coverage fact (a2): 3 ∤ r*m with NO side condition (probe r3: the hr557
-- binder was unused - omega kills 3 = r through heq mod 3 alone: r = 3 gives
-- 3m+1 = 3*phi => 1 = 0 mod 3). With (a1): 2,3 ∤ n - the W-side of the
-- coverage condition (W starts at 7; the E13-exclusion IS hmut; the 5-divisibility
-- and the [542,1023] prime-factor profiles remain the open coverage attack).
lemma wall_main_prod_not_dvd_3 (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
    (heq : r * m + 1 = 3 * (r * m).totient) : ¬ 3 ∣ r * m := by
  intro h
  have h3m : ¬ 3 ∣ m := wall_m_not_dvd_3 r m hr hrn heq
  have h3r : ¬ 3 ∣ r := by
    intro h3r
    have := (Nat.dvd_prime hr).mp h3r
    omega
  rcases (Nat.prime_three.dvd_mul).mp h with h3r' | h3m'
  · exact h3r h3r'
  · exact h3m h3m'
