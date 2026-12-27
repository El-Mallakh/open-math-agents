/-- H1r: CASE A kill, fully packaged, PLUS the 2-adic pin. Strictly
    strengthens H1q (#377459): the extra hypothesis m % 2^98 = (2^100-1)/5
    costs the child NOTHING - the wire proves it in situ from the equation
    via the v2 ladder. Suggested kill unchanged: the product bound over
    admissible primes, now additionally inside a fixed 98-bit residue class. -/
def H1r : Prop :=
  ∀ m : ℕ, 12 * m.totient = 5 * m + 1 → Squarefree m → m % 2 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 96 ≤ m.primeFactors.card → m % 96 = 19 →
    (∀ q ∈ m.primeFactors, q % 5 ≠ 1) →
    (∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p ≠ q → ¬ p ∣ q - 1) →
    (∀ q ∈ m.primeFactors, q % 3 = 2) →
    (∀ q ∈ m.primeFactors, q % 15 = 2 ∨ q % 15 = 8 ∨ q % 15 = 14) →
    (∀ q ∈ m.primeFactors, q ≠ 2) →
    m % 2 ^ 98 = (2 ^ 100 - 1) / 5 →
    m % 9 = 1 ∨ m % 9 = 4 → False

/-- H2r: CASE B kill, fully packaged, PLUS the 2-adic pin (same zero-cost
    strengthening as H1r). -/
def H2r : Prop :=
  ∀ m : ℕ, 12 * m.totient = 5 * m + 1 → Squarefree m → m % 2 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 96 ≤ m.primeFactors.card → m % 96 = 19 →
    (∀ q ∈ m.primeFactors, q % 5 ≠ 1) →
    (∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p ≠ q → ¬ p ∣ q - 1) →
    (∃ q ∈ m.primeFactors,
      q % 3 = 1 ∧ (q % 15 = 4 ∨ q % 15 = 7 ∨ q % 15 = 13)) →
    m % 2 ^ 98 = (2 ^ 100 - 1) / 5 →
    m % 9 = 7 → False

theorem main : H1r → H2r → OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1.H2 :=
  fun h1 h2 p hp hsq h3 hcard h96 h5 h97 heq => by
    set m := (p - 2) / 5 with hmdef
    obtain ⟨hodd, hsqm, h3m, h5n, hbig, heqm⟩ :=
      bridge_m_world_r6 p m hp hsq h3 h96 h5 h97 heq hmdef
    have hp2 : 2 ≤ p := hp.one_lt
    have hp5m2 : p = 5 * m + 2 := by
      have h5m : p - 2 = 5 * m := by
        rw [hmdef]
        exact (Nat.mul_div_cancel' h5).symm
      omega
    have hg1 : m % 96 = 19 := g1_residue_r6 p m h96 hp5m2
    have hm0 : m ≠ 0 := by
      intro hz
      rw [hz] at heqm
      omega
    -- the two shaping gates, supplied by the kernel-proven copies above:
    have g8 : ∀ q ∈ m.primeFactors, q % 5 ≠ 1 := by
      intro q hq hq1
      exact l5_no_factor_one_mod5_r6 m hm0 hsqm heqm q hq hq1
    have g9 : ∀ p' ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p' ≠ q → ¬ p' ∣ q - 1 := by
      intro p' hp' q hq hne hdvd
      exact l1_pair_kill_m_r6 m hm0 hsqm heqm p' q hp' hq hne hdvd
    -- 2-adic pin (NEW in R6), derived in situ from the v2 ladder above:
    have hpins : m % 2 ^ 98 = (2 ^ 100 - 1) / 5 :=
      pin_mod_2pow98_r6 m (two_pow_98_dvd_r6 m hm0 hsqm hodd heqm hbig)
    -- case split (ISOLATED steps - T3A; fat-context omega in wires hits
    -- heartbeat timeouts, t79 lesson):
    have hm3 : m % 3 = 1 := mod3_eq_r6 m heqm
    have h9 : m % 9 = 1 ∨ m % 9 = 4 ∨ m % 9 = 7 := mod9_split_r6 m hm3
    rcases h9 with h | h | h
    · have gres : ∀ q ∈ m.primeFactors, q % 3 = 2 :=
        caseA_factor_mod3_r6 m hm0 hsqm heqm (Or.inl h) h3m
      have g15 : ∀ q ∈ m.primeFactors, q % 15 = 2 ∨ q % 15 = 8 ∨ q % 15 = 14 :=
        caseA_support_mod15_r6 m hm0 hsqm heqm (Or.inl h) h3m h5n
      have gne2 : ∀ q ∈ m.primeFactors, q ≠ 2 :=
        fun q hq => caseA_factor_ne_two_r6 m hodd q hq
      exact h1 m heqm hsqm hodd h3m h5n hbig hg1 g8 g9 gres g15 gne2 hpins (Or.inl h)
    · have gres : ∀ q ∈ m.primeFactors, q % 3 = 2 :=
        caseA_factor_mod3_r6 m hm0 hsqm heqm (Or.inr h) h3m
      have g15 : ∀ q ∈ m.primeFactors, q % 15 = 2 ∨ q % 15 = 8 ∨ q % 15 = 14 :=
        caseA_support_mod15_r6 m hm0 hsqm heqm (Or.inr h) h3m h5n
      have gne2 : ∀ q ∈ m.primeFactors, q ≠ 2 :=
        fun q hq => caseA_factor_ne_two_r6 m hodd q hq
      exact h1 m heqm hsqm hodd h3m h5n hbig hg1 g8 g9 gres g15 gne2 hpins (Or.inr h)
    · have gex : ∃ q ∈ m.primeFactors,
          q % 3 = 1 ∧ (q % 15 = 4 ∨ q % 15 = 7 ∨ q % 15 = 13) :=
        caseB_witness_mod15_r6 m hm0 hsqm heqm h h5n
      exact h2 m heqm hsqm hodd h3m h5n hbig hg1 g8 g9 gex hpins h

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R6
