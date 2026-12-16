import Mathlib

-- probe_t315.lean - PATTERN PROBES for the t315 coverage package (probe-first
-- discipline). Wlist/W EXTRACTED programmatically from H2core_window_t304.lean.
-- Names pinned against Mathlib v4.33.1 source: Finset.prod_le_prod',
-- Finset.prod_le_prod_of_subset_of_one_le', Finset.prod_const,
-- Nat.pow_le_pow_right (usage form: hp.one_lt.le + h), Nat.dvd_of_mem_primeFactors
-- (PrimeFin.lean:65), Nat.prime_of_mem_primeFactors, Squarefree.squarefree_of_dvd
-- (hdvd-first, Basic.lean:84), Nat.prod_primeFactors_of_squarefree
-- (Squarefree.lean:365), Nat.totient_mul_prod_primeFactors (Totient.lean:296).

def Wlist : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 83, 89, 97, 101, 103, 107, 109, 113, 127, 137, 139, 149, 151, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 523, 541]
def W : Finset ℕ := Wlist.toFinset

-- P-a: omega atom congruence (5u + 1 = 12v over atoms => v % 5 = 3)
example (u v : ℕ) (h : 5 * u + 1 = 12 * v) : v % 5 = 3 := by omega

-- P-b: wall_five_rigidity full spine (kit lemma axiom-stubbed per banked lesson)
axiom pinned_totient' (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m) :
    (r * m).totient = (r - 1) * m.totient

lemma probe_five_rigidity (r m : ℕ) (hr : r.Prime) (hrn : ¬ r ∣ m)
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
  have ht := pinned_totient' r m hr hrn
  rw [ht, hphi5] at heq
  have h : 5 * (r * m5) + 1 = 12 * ((r - 1) * m5.totient) := by
    rw [hm5] at heq
    linear_combination heq
  omega

-- P-c: W membership by interval_cases (535 cases; the real timing test)
lemma probe_mem_W (q : ℕ) (hq7 : 7 ≤ q) (hq541 : q ≤ 541)
    (hqP : q.Prime) (hq13 : q % 13 ≠ 1) : q ∈ W := by
  interval_cases q
  all_goals first
    | decide
    | exact absurd hq13 (by decide)
    | exact absurd hqP (by norm_num)

-- P-d1: the split S(n) = A u L' (2,3,5 not | n)
lemma probe_cov_split (n : ℕ) (hodd : n % 2 = 1) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    n.primeFactors = (n.primeFactors.filter (fun q => 7 ≤ q ∧ q ≤ 541)) ∪
      (n.primeFactors.filter (fun q => 541 < q)) := by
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

-- P-d2: squarefree Euler product n = prod_S q
lemma probe_cov_prod (n : ℕ) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    n = ∏ q ∈ (n.primeFactors.filter (fun q => 7 ≤ q ∧ q ≤ 541)) ∪
        (n.primeFactors.filter (fun q => 541 < q)), q := by
  have hsplit := probe_cov_split n hodd h3 h5
  rw [← hsplit]
  exact (Nat.prod_primeFactors_of_squarefree hsq).symm

-- P-d3: totient Euler product over reals
lemma probe_cov_phi (n : ℕ) (hsq : Squarefree n) (hodd : n % 2 = 1) :
    (n.totient : ℝ) = ∏ q ∈ n.primeFactors, ((q : ℝ) - 1) := by
  have hn0 : n ≠ 0 := by omega
  have h1 := Nat.totient_mul_prod_primeFactors n
  have h2 := Nat.prod_primeFactors_of_squarefree hsq
  rw [h2] at h1
  have hphi : n.totient = ∏ p ∈ n.primeFactors, (p - 1) :=
    mul_right_cancel₀ hn0 (h1.trans (Nat.mul_comm n _))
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

-- P-e: generic hmut mod-13 kill + the five mid-window literals
lemma probe_not_mem_mod13 (n q : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (hq13 : q % 13 = 1) : q ∉ n.primeFactors := by
  intro hqF
  exact hmut 13 h13 q hqF hq13

example : (599 : ℕ) % 13 = 1 := by decide
example : (677 : ℕ) % 13 = 1 := by decide
example : (859 : ℕ) % 13 = 1 := by decide
example : (911 : ℕ) % 13 = 1 := by decide
example : (937 : ℕ) % 13 = 1 := by decide

-- P-f: n >= 10^6 from the 244-count (t304 header claim kernelized)
lemma probe_n_ge_million (n : ℕ) (hsq : Squarefree n)
    (hbig : 244 ≤ (n.primeFactors.filter (fun q => 1024 ≤ q)).card) :
    1000000 ≤ n := by
  have hsub : n.primeFactors.filter (fun q => 1024 ≤ q) ⊆ n.primeFactors := Finset.filter_subset _ _
  have hpoint : ∀ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), (1024 : ℕ) ≤ q := fun q hq => (Finset.mem_filter.mp hq).2
  have hpl : ∏ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), (1024 : ℕ) ≤ ∏ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), q :=
    Finset.prod_le_prod' hpoint
  have hpc : ∏ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), (1024 : ℕ) = (1024 : ℕ) ^ (n.primeFactors.filter (fun q => 1024 ≤ q)).card :=
    Finset.prod_const (1024 : ℕ)
  have h1 : (1024 : ℕ) ^ (n.primeFactors.filter (fun q => 1024 ≤ q)).card ≤ ∏ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), q := by
    rwa [hpc] at hpl
  have h2 : ∏ q ∈ n.primeFactors.filter (fun q => 1024 ≤ q), q ≤ ∏ q ∈ n.primeFactors, q :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun q hqF _ => by
        have := (Nat.prime_of_mem_primeFactors hqF).two_le
        omega)
  have h3 : ∏ q ∈ n.primeFactors, q = n := Nat.prod_primeFactors_of_squarefree hsq
  have h4 : (1024 : ℕ) ^ 244 ≤ (1024 : ℕ) ^ (n.primeFactors.filter (fun q => 1024 ≤ q)).card :=
    Nat.pow_le_pow_right (by norm_num) hbig
  have h5 : (1000000 : ℕ) ≤ 1024 ^ 2 := by norm_num
  have h6 : (1024 : ℕ) ^ 2 ≤ 1024 ^ 244 :=
    Nat.pow_le_pow_right (by norm_num) (by norm_num)
  omega

-- P-g: Disjoint A L' by residue contradiction
lemma probe_disjoint (n : ℕ) :
    Disjoint (n.primeFactors.filter (fun q => 7 ≤ q ∧ q ≤ 541))
      (n.primeFactors.filter (fun q => 541 < q)) := by
  rw [Finset.disjoint_left]
  intro q hq1 hq2
  simp only [Finset.mem_filter] at hq1 hq2
  omega

-- P-h: squarefree divisor + equation cast
example (n m : ℕ) (hsq : Squarefree n) (hmd : m ∣ n) : Squarefree m :=
  Squarefree.squarefree_of_dvd hmd hsq

example (n : ℕ) (h : n + 1 = 3 * n.totient) :
    (n : ℝ) + 1 = 3 * (n.totient : ℝ) := by
  exact_mod_cast h
