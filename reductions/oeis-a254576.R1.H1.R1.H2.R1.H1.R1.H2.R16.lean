import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Reduction #16 of step oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2: the
# case-B 3-adic layer - the parity law, the mod-60 witness pin, and
# the product-bound impossibility memo

Credit: @El-Mallakh.

R16 (t93) - THE CASE-B 3-ADIC LAYER, three zero-cost sharpenings of
the B child (m % 9 = 7) plus one banked impossibility:
(1) PARITY LAW (parity_B_r16, new Finset machinery): m squarefree,
    m = 1 mod 3 (from m % 96 = 19), no factor 3 -> the number of
    prime factors q = 2 mod 3 is EVEN. Proof: split the squarefree
    Euler product over the filter/complement of (q % 3 = 2)
    (prod_split_r16), each half is constant mod 3 (ModEq.prod +
    prod_const), combine to m = 2^k mod 3, and the card_even_r16
    odd-engine (two_pow_mod3_even_r16) forces k even.
(2) WITNESS PINS: the B 3-adic witness (q = 1 mod 3, q % 15 in
    {4,7,13}) is pinned to q mod 60 in {7,13,19,37,43,49}
    (witness_mod60_B_r16, strictly stronger than the q % 15 pin -
    it REPLACES it in H2r16); in the t = 2 mod 4 branch (all
    factors 3 mod 4) it sharpens to {7,19,43}
    (witness_mod60_B_t42_r16), delivered as the new conditional
    premise of H2r16.
(3) H2r16 gains TWO premises: the parity law and the t42/card97
    sharpening; H1r16 is UNCHANGED (case A' has no new 3-adic
    content - its factors are all 2 mod 3 already).
(4) THE PRODUCT-BOUND IMPOSSIBILITY (banked, t92 promise closed):
    the t92 queue proposed "R16 = the product-bound kill over the
    refined set". Python pre-checks t93 (#10-12) show it is
    IMPOSSIBLE: phi/m = prod (1 - 1/q) = 5/12 + 1/(12m) > 5/12,
    but the refined A' support has positive Dirichlet density
    (3 of 16 units mod 60), so prod (1 - 1/q) is UNBOUNDED above
    over 96-subsets (large primes -> 1); even the SMALLEST-prime
    configuration gives 0.7915 >> 5/12 = 0.4167 (sum 1/q = 0.23
    vs the 0.8755 needed). A product-bound kill requires a support
    with divergent sum of reciprocals - never the case for any
    residue-class support. Do NOT re-attempt.
PYTHON PRE-CHECKS (t93): 12/12 PASS (witness sets, parity law on 400
random B-structured factor sets, v3 bookkeeping for the R17
conditional layer, product-bound numbers). KERNEL PROBE:
r16_3adic_probe_t93.lean, r1 SIX error classes (omega dies on the
NEGATED q % 5 != 1 hypothesis - use positive disjunctions; ext+simp
leaves the propositional skeleton - tauto; Nat.ModEq.prod needs an
ascribed typed have; `rw [<- hsplit] at h` rewrites inside
m.primeFactors - go goal-directed / forward; *1 mismatch; use
Nat.dvd_prime), r2 two remainders (mem_of_mem_filter misresolution
- use (mem_filter.mp hp).1; same rw disease on the goal), r3 CLEAN.

R15 (t92) HISTORY - THE REFINED SUPPORT LAYER, three zero-cost sharpenings:
(1) GLOBAL SUPPORT (case A): mod-15 support + oddness pin EVERY prime
    factor to q mod 60 in {17, 23, 29, 47, 53, 59} (support_mod60_r16);
(2) WITNESS SHARPENING: both R14 "some q = 1 mod 4" witnesses become
    exact residues - q mod 60 in {17, 29, 53} in case A' (witness_mod60_r16)
    and q mod 20 in {9, 13, 17} in case B via the 5-free-phi support
    q % 5 in {2, 3, 4} (witness_mod20_r16, support_mod5_r16);
(3) THE 2-ADIC PHI PIN (headliner): the wall decomposition gives
    12 * phi(m) = 5m + 1 = 2^98 * (5t + 4) EXACTLY (5 * pin = 2^100 - 1),
    so v2(phi) = 96 + v2(5t + 4); t = 2 mod 4 makes v2(5t+4) = 1, and
    3 | 5t + 4 holds in BOTH cases (t = 7 mod 9 in A', t = 1 mod 9 in B:
    5*7+4 = 39, 5*1+4 = 9), forcing phi(m) = 2^97 * odd, i.e.
    phi(m) % 2^98 = 2^97 - the 2-adic valuation of phi is EXACTLY 97
    in that branch (phi_v2_pin_r16). Read against the structure claims
    this is the tightest 2-adic statement in the chain: in the
    card = 96 sub-branch, sum of v2(q-1) = 97 with 96 factors means
    exactly ONE factor q = 5 mod 8 (v2 = 2) and 95 factors = 3 mod 4 -
    combined with the refined support, that special prime satisfies
    q mod 120 in {29, 53, 77} (pre-check t92 #12). R16 runs the
    product-bound kill over exactly this refined set.

PYTHON PRE-CHECKS (t92): 17/17 PASS (phi-pin identity 12 phi = 2^98(5t+4)
verified on 300 random t = 7 mod 9, t = 2 mod 4 witnesses; support sets;
mod-120 special-prime set; CRT sanity). KERNEL PROBE: r16_refine_probe_
t92.lean (5 patterns, probe-validated before assembly).

R14 HISTORY (t91): R2-R13 built the congruence ladder
(2-adic R6-R9, 3-adic R10-R11, 5-adic R12, phi-mod-3 kill R13). R14
(t91) delivers the KILL that was available since R8 but never taken:
the t-odd branch is INCONSISTENT. hg1 pins m % 96 = 19, hence
m = 3 mod 4; but odd_t_structure claims t odd -> card = 96 (EVEN) and
all prime factors 3 mod 4, and a product of an even number of
3-mod-4 primes is 3^(2k) = 9^k = 1 mod 4 (mod4_of_all3_even_r16).
1 = 3 mod 4 is false: t_odd_dead_r16. Both children gain
`m / 2^98 % 2 = 0` as a free premise and lose the odd-t structure
implication. In case A' (m % 9 = 4), R13's card-even pin collapses the
remaining structure claims further: t%4=2 -> (card = 96 AND some
q = 1 mod 4) (the card = 97 disjunct is odd); t%4=0 -> some q = 1 mod 4
(both all-3-mod-4 disjuncts die: 98 even -> m = 1 mod 4; card-even +
all-3-mod-4 -> m = 1 mod 4). Case B keeps its card=97 disjunct
(3^97 = 3 mod 4 is CONSISTENT with m = 3 mod 4 - no over-pin) but
loses the card=98 disjunct by the same kill. The fused t-pins become
exact: t = 16 mod 18 (case A'), t = 10 mod 18 (case B).

THE KILL (pure arithmetic, all inputs kernel-proven in this file):
  case A forces every prime factor q of m to satisfy q % 3 = 2
  (caseA_factor_mod3_r16). Since m is squarefree,
      phi(m) = ∏ (q - 1)   over m.primeFactors,
  and each factor q - 1 ≡ 1 (mod 3), so phi(m) ≡ 1 (mod 3)
  (phi_mod3_struct_r16, via Nat.ModEq.prod_one). But the equation
      12 * phi(m) = 5 * m + 1
  read mod 9 at m ≡ 1 (mod 9) gives 3 * phi ≡ 6 (mod 9), i.e.
  phi(m) ≡ 2 (mod 3) (phi_mod3_eq_A1_r16). 1 ≡ 2 (mod 3) is
  false: caseA1_dead_r16. The m % 9 = 4 branch is CONSISTENT (the
  equation gives phi ≡ 1 (mod 3) there, matching the structure -
  phi_mod3_eq_A2_r16), so the kill is exact, not an artifact.

SECOND NEW PIN (free, unconditional in case A): the number of prime
factors is EVEN. m = ∏ q ≡ 2^card (mod 3) and m % 3 = 1 force
card ≡ 0 (mod 2) (card_even_r16, via Nat.prod_primeFactors_of_
squarefree + Nat.ModEq.prod + Finset.prod_const + a pow-parity
argument). This kills the card = 97 disjunct of the t%4=2 branch and
every odd-card disjunct the child ever sees.

THIRD (case B): m % 9 = 7 forces phi(m) ≡ 0 (mod 3) from the
equation (phi_mod3_eq_B_r16) - consistent with the case-B witness
q ≡ 1 (mod 3) (which makes 3 | q - 1 | phi), handed to H2r16 as
an implication premise.

PYTHON PRE-CHECKS (t90, 0 failures): mod-9 consistency table for
phi % 3 (m%9=1 -> [2], m%9=4 -> [1], m%9=7 -> [0], all other m%9
impossible); structure product ≡ 1 mod 3 on 2000 random samples;
2^k % 3 parity; CRT sanity (phi%3=1 & phi%5=3 → phi%15=13).

TACTIC PATTERNS: eq pins reuse the R10-R12 congrArg/rw-order/omega
lesson; the two NEW patterns (Nat.ModEq.prod_one for the structure
pin; pow-parity via Nat.ModEq.pow with 4 ≡ 1 [MOD 3]) are
probe-validated in r16_phi3_probe_t90.lean before use.

PYTHON PRE-CHECKS (t91, 15/15 PASS): 3^k mod 4 table (96/98/100 even ->
1, 97/99 odd -> 3); 19 % 4 = 3; consistency of every surviving structure
(card=96 with an odd number of 1-mod-4 factors gives m = 3 mod 4; case-B
card=97 all-3-mod-4 consistent); fused pins t%9=7+even -> 16 mod 18,
t%9=1+even -> 10 mod 18; 9 = 1 mod 4 basis. KERNEL PROBE: t91
r16_mod4_probe_t91.lean - r1 one type error (ModEq.pow gives 9^k = 1^k,
not = 1; fix: rwa [one_pow]), r2 CLEAN.

HONEST STATUS: three refinement layers banked; case A' now carries the
exact 2-adic pin phi % 2^98 = 2^97 in the t = 2 mod 4 branch plus the
mod-60 support set, and case B carries the mod-5 factor support plus
the same pin - every 1-mod-4 witness in the chain is now an exact
residue claim. The full kill still lives in the product-bound argument
over the refined set (q mod 120 in {29, 53, 77} for the special prime);
R16 targets exactly that. The t90 chain fix (g8/g9 gate blocks restored
in R8-R12) is inherited here.
-/




namespace OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R16

-- ===================== kernel-proven copies from the previous step (credits above each) =====================


-- ===================== kernel-proven copies from R4 (credits above each) =====================

-- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (phi_eq_prod_pred, @El-Mallakh, kernel-proven; squarefree Euler-product pattern, t315 lesson 4).

/-- Bridge: for squarefree q != 0, phi(q) = prod over prime factors of (p - 1). -/
lemma phi_eq_prod_pred_r16 (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

-- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (mworld_giuga_mod, @El-Mallakh, kernel-proven).


/-- m-world Giuga rigidity, residue form: under 12*phi(m) = 5*m+1 (m squarefree,
    m != 0), every prime factor p of m satisfies
        12 * prod_{r in primeFactors.erase p} (r - 1) ≡ -1 (mod p),
    i.e. the product is ≡ p-1 mod p. (Equivalently 12*phi(m/p) ≡ -1 mod p,
    since phi(m/p) = prod over the erase; census gate l2_fails in
    y2struct_t146.py checks exactly this.) Per the draft lesson the congruence
    is AUTOMATIC given the equation; the rigidity it feeds is l1_pair_kill_m. -/
lemma mworld_giuga_mod_r16 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (p : ℕ) (hp : p ∈ m.primeFactors) :
    (12 * ∏ p' ∈ m.primeFactors.erase p, (p' - 1)) % p = p - 1 := by
  have hprod : ∏ p' ∈ m.primeFactors, (p' - 1)
      = (p - 1) * ∏ p' ∈ m.primeFactors.erase p, (p' - 1) :=
    (Finset.mul_prod_erase m.primeFactors (fun p' => p' - 1) hp).symm
  have hphi : m.totient = (p - 1) * ∏ p' ∈ m.primeFactors.erase p, (p' - 1) := by
    rw [phi_eq_prod_pred_r16 m hm0 hsq, hprod]
  rw [hphi] at heq
  set P := ∏ p' ∈ m.primeFactors.erase p, (p' - 1) with hPdef
  have hle2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hdist : 12 * ((p - 1) * P) = 12 * p * P - 12 * P := by
    calc 12 * ((p - 1) * P) = (12 * (p - 1)) * P := by ring
      _ = (12 * p - 12) * P := by rw [show 12 * (p - 1) = 12 * p - 12 by omega]
      _ = 12 * p * P - 12 * P := by rw [Nat.sub_mul]
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have h5m : p ∣ 5 * m := by
    obtain ⟨k, hk⟩ := hpm
    use 5 * k
    rw [hk]
    ring
  have e2 : 12 * p * P = 5 * m + 1 + 12 * P := by omega
  have h6 : p ∣ 5 * m + 1 + 12 * P := by
    rw [← e2]
    exact ⟨12 * P, by ring⟩
  have h7 : p ∣ 1 + 12 * P := by
    obtain ⟨a, ha⟩ := h6
    obtain ⟨b, hb⟩ := h5m
    use a - b
    have e : p * a = p * b + (1 + 12 * P) := by omega
    have hle : p * b ≤ p * a := by omega
    have hab : b ≤ a :=
      Nat.le_of_mul_le_mul_left hle (Nat.Prime.pos (Nat.prime_of_mem_primeFactors hp))
    have e2 : p * (a - b) + p * b = p * a := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hab]
    omega
  obtain ⟨t, ht⟩ := h7
  have ht1 : 1 ≤ t := by
    by_contra hcon
    have ht0 : t = 0 := by omega
    rw [ht0] at ht
    omega
  have hdist2 : p * (t - 1) = p * t - p := by
    have e : (t - 1) * p = t * p - 1 * p := Nat.sub_mul t 1 p
    rw [Nat.one_mul] at e
    have e3 : p * (t - 1) = (t - 1) * p := Nat.mul_comm p (t - 1)
    have e4 : p * t = t * p := Nat.mul_comm p t
    rw [e3, e, e4]
  have hkey : 12 * P = p * (t - 1) + (p - 1) := by
    have e3 : p * (t - 1) + p = p * t := by
      have e5 : t - 1 + 1 = t := by omega
      calc p * (t - 1) + p = p * (t - 1) + p * 1 := by rw [Nat.mul_one]
        _ = p * (t - 1 + 1) := by rw [← Nat.mul_add]
        _ = p * t := by rw [e5]
    omega
  have hz : (p * (t - 1)) % p = 0 := Nat.mod_eq_zero_of_dvd ⟨t - 1, by ring⟩
  have hmod : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  rw [hkey]
  calc (p * (t - 1) + (p - 1)) % p
      = ((p * (t - 1)) % p + (p - 1) % p) % p := by rw [Nat.add_mod]
    _ = (0 + (p - 1) % p) % p := by rw [hz]
    _ = (p - 1) % p := by rw [Nat.zero_add, Nat.mod_mod]
    _ = p - 1 := hmod

-- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (l1_pair_kill_m, @El-Mallakh, kernel-proven t148; also OMA.A254576Cap98.pairwise_no_dvd_pred).

/-- L1 (pair-divisibility kill, m-world): distinct q,q' ∣ m with q ∣ q'-1
    contradict (*). Mechanism identical to the merged n-world
    `pairwise_no_dvd_pred`, constants adapted to 12*phi(m) = 5*m+1:
    q ∣ q'-1 ∣ prod-erase => q ∣ 12*prod-erase, but the Giuga residue form
    forces 12*prod-erase ≡ q-1 ≢ 0 (mod q) since q ≥ 2. Corollary (census
    gate): NO prime factor of m divides phi(m); supports must be
    pair-divisibility-free. -/
theorem l1_pair_kill_m_r16 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (p q : ℕ)
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hne : p ≠ q)
    (hdvd : p ∣ q - 1) : False := by
  have hq' : q ∈ m.primeFactors.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩
  have h1 : (q - 1) ∣ ∏ p' ∈ m.primeFactors.erase p, (p' - 1) :=
    Finset.dvd_prod_of_mem (fun p' => p' - 1) hq'
  have h2 : p ∣ ∏ p' ∈ m.primeFactors.erase p, (p' - 1) := Nat.dvd_trans hdvd h1
  have h3 : p ∣ 12 * ∏ p' ∈ m.primeFactors.erase p, (p' - 1) := by
    obtain ⟨k, hk⟩ := h2
    use 12 * k
    rw [hk]
    ring
  have h4 := mworld_giuga_mod_r16 m hm0 hsq heq p hp
  rw [Nat.dvd_iff_mod_eq_zero] at h3
  have h5 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

-- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (l5_mod5_m, @El-Mallakh, kernel-proven).


/-- L5 (mod-5 profile): under (*), phi(m) ≡ 3 (mod 5)  (12 ≡ 2, 2*3 = 6 ≡ 1). -/
theorem l5_mod5_m_r16 (m : ℕ) (heq : 12 * m.totient = 5 * m + 1) : m.totient % 5 = 3 := by
  have h2 : (12 * (m.totient % 5)) % 5 = 1 := by
    have e1 : 12 * m.totient = 5 * (12 * (m.totient / 5)) + 12 * (m.totient % 5) := by
      have e2 : m.totient = 5 * (m.totient / 5) + m.totient % 5 := by omega
      omega
    have h1 : (12 * m.totient) % 5 = 1 := by
      rw [heq]
      omega
    rw [e1] at h1
    have hz : (5 * (12 * (m.totient / 5))) % 5 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨12 * (m.totient / 5), by ring⟩
    rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h1
    exact h1
  have key (r : ℕ) (hr : r < 5) (h : (12 * r) % 5 = 1) : r = 3 := by omega
  exact key (m.totient % 5) (Nat.mod_lt _ (by decide)) h2

-- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (l5_no_factor_one_mod5, @El-Mallakh, kernel-proven).

/-- L5 corollary: no prime factor of m is 1 mod 5 under (*) - this DERIVES the
    module docstring's admissibility constraint "not 1 mod 5" from the equation. -/
theorem l5_no_factor_one_mod5_r16 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (q : ℕ) (hq : q ∈ m.primeFactors)
    (hq1 : q % 5 = 1) : False := by
  have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
  have h1 : (q - 1) ∣ ∏ p' ∈ m.primeFactors, (p' - 1) :=
    Finset.dvd_prod_of_mem (fun p' => p' - 1) hq
  have h5 : 5 ∣ q - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have h6 : 5 ∣ ∏ p' ∈ m.primeFactors, (p' - 1) := Nat.dvd_trans h5 h1
  rw [← phi_eq_prod_pred_r16 m hm0 hsq] at h6
  have h7 := l5_mod5_m_r16 m heq
  rw [Nat.dvd_iff_mod_eq_zero] at h6
  omega

-- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (bridge_m_world, @El-Mallakh, kernel-proven t148).

/-- m-world bridge, copied verbatim from the leaf file (kernel-proven t148).
    -- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (bridge_m_world, @El-Mallakh). -/
lemma bridge_m_world_r16 (p m : ℕ) (hp : p.Prime) (hsq : Squarefree (p - 2))
    (h3 : ¬ 3 ∣ p - 2) (h96 : p % 96 = 1) (h5 : 5 ∣ p - 2)
    (h97 : 97 ≤ (p - 2).primeFactors.card)
    (heq : p - 1 = Nat.totient (p - 2) * 3)
    (hm : m = (p - 2) / 5) :
    m % 2 = 1 ∧ Squarefree m ∧ ¬ 3 ∣ m ∧ ¬ 5 ∣ m ∧ 96 ≤ m.primeFactors.card ∧
    12 * m.totient = 5 * m + 1 := by
  have h1p : 1 < p := hp.one_lt
  have hpd := Nat.mod_add_div p 96
  have hp97 : 97 ≤ p := by omega
  have h5m : p - 2 = 5 * m := by
    rw [hm]
    exact (Nat.mul_div_cancel' h5).symm
  have hsq5m : Squarefree (5 * m) := by rw [← h5m]; exact hsq
  have hcop5 : Nat.Coprime 5 m := Nat.coprime_of_squarefree_mul hsq5m
  have hsqm : Squarefree m := (Nat.squarefree_mul_iff.mp hsq5m).2.2
  have h3n : ¬ 3 ∣ m := by
    intro hd
    have e : 3 ∣ 5 * m := by
      have e1 : 3 ∣ m * 5 := Nat.dvd_trans hd (Nat.dvd_mul_right m 5)
      rw [Nat.mul_comm] at e1
      exact e1
    rw [← h5m] at e
    exact h3 e
  have h5n : ¬ 5 ∣ m := by
    intro hd
    have hg : 5 ∣ Nat.gcd 5 m := Nat.dvd_gcd (Nat.dvd_refl 5) hd
    rw [Nat.coprime_iff_gcd_eq_one] at hcop5
    rw [hcop5] at hg
    exact (by decide : ¬ 5 ∣ 1) hg
  have hm1 : m % 2 = 1 := by
    have hodd : (p - 2) % 2 = 1 := by omega
    have e : (5 * m) % 2 = 1 := by rw [← h5m]; exact hodd
    rw [Nat.mul_mod, show (5 : ℕ) % 2 = 1 by decide, Nat.one_mul, Nat.mod_mod] at e
    exact e
  have hcard : 96 ≤ m.primeFactors.card := by
    have hsub : (p - 2).primeFactors ⊆ m.primeFactors ∪ ({5} : Finset ℕ) := by
      intro q hq
      have hq2 : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hqd : q ∣ p - 2 := Nat.dvd_of_mem_primeFactors hq
      rw [h5m] at hqd
      have hor := hq2.dvd_mul.mp hqd
      rcases hor with h5q | hmq
      · have hor2 := (by decide : Nat.Prime 5).eq_one_or_self_of_dvd q h5q
        rcases hor2 with h1 | h5
        · exfalso
          rw [h1] at hq2
          exact Nat.not_prime_one hq2
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr h5))
      · have hm0' : m ≠ 0 := by rw [hm]; omega
        exact Finset.mem_union.mpr (Or.inl (Nat.mem_primeFactors.mpr ⟨hq2, hmq, hm0'⟩))
    have hle : (p - 2).primeFactors.card ≤ m.primeFactors.card + 1 := by
      calc (p - 2).primeFactors.card
          ≤ (m.primeFactors ∪ ({5} : Finset ℕ)).card := Finset.card_le_card hsub
        _ ≤ m.primeFactors.card + ({5} : Finset ℕ).card := Finset.card_union_le _ _
        _ = m.primeFactors.card + 1 := by rw [Finset.card_singleton]
    omega
  have hphi : Nat.totient (p - 2) = 4 * m.totient := by
    rw [h5m, Nat.totient_mul hcop5, Nat.totient_prime (by decide : Nat.Prime 5)]
  have hgoal : 12 * m.totient = 5 * m + 1 := by
    have e1 : p - 1 = 12 * m.totient := by
      rw [heq, hphi]
      ring
    have e2 : 5 * m + 1 = p - 1 := by
      rw [← h5m]
      omega
    omega
  exact ⟨hm1, hsqm, h3n, h5n, hcard, hgoal⟩

-- Source: proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean (g1_residue_m, @El-Mallakh, kernel-proven t148).

/-- G1 residue gate, same proof as the leaf file's g1_residue_m (kernel-proven
    t148): p % 96 = 1 and p = 5*m + 2 force m = 19 mod 96. -/
lemma g1_residue_r16 (p m : ℕ) (h96 : p % 96 = 1) (heq5 : p = 5 * m + 2) :
    m % 96 = 19 := by
  have h1 : (5 * m + 2) % 96 = 1 := by
    rw [← heq5]
    exact h96
  have key (r : ℕ) (hr : r < 96) (h : (5 * r + 2) % 96 = 1) : r = 19 := by omega
  have e1 : 5 * m + 2 = 96 * (5 * (m / 96)) + (5 * (m % 96) + 2) := by
    have e2 : m = 96 * (m / 96) + m % 96 := by omega
    omega
  rw [e1] at h1
  have hz : (96 * (5 * (m / 96))) % 96 = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨5 * (m / 96), by ring⟩
  rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h1
  exact key (m % 96) (Nat.mod_lt _ (by decide)) h1

-- Source: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R2.lean (mod3_eq_r2, @El-Mallakh, PR #377000, kernel-proven t79; l6_m_mod_12 pattern).

/-- The mod-3 residue key, ISOLATED (T3A): m % 3 = 1 is forced by the equation
    (l6_m_mod_12 pattern, modulus 3). Standalone on purpose: omega inside the
    wire's fat ambient context (Prime structure, Squarefree, totient atoms)
    hits isDefEq/whnf heartbeat timeouts - t220/t222 lesson, applies to wires.
    -/
lemma mod3_eq_r16 (m : ℕ) (heq : 12 * m.totient = 5 * m + 1) : m % 3 = 1 := by
  have h2 : (5 * (m % 3) + 1) % 3 = 0 := by
    have e1 : 5 * m + 1 = 3 * (5 * (m / 3)) + (5 * (m % 3) + 1) := by
      have e2 : m = 3 * (m / 3) + m % 3 := by omega
      omega
    have h1 : (5 * m + 1) % 3 = 0 := by
      rw [← heq]
      omega
    rw [e1] at h1
    have hz : (3 * (5 * (m / 3))) % 3 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨5 * (m / 3), by ring⟩
    rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h1
    exact h1
  have key (r : ℕ) (hr : r < 3) (h : (5 * r + 1) % 3 = 0) : r = 1 := by omega
  exact key (m % 3) (Nat.mod_lt _ (by decide)) h2

-- Source: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R2.lean (mod9_split_r2, @El-Mallakh, PR #377000, kernel-proven t79).

/-- Case split, ISOLATED (T3A): m % 3 = 1 forces m % 9 ∈ {1, 4, 7}. -/
lemma mod9_split_r16 (m : ℕ) (h : m % 3 = 1) :
    m % 9 = 1 ∨ m % 9 = 4 ∨ m % 9 = 7 := by omega

-- Source: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R4.lean (mod3_witness_key_r4, @El-Mallakh, PR #377385, kernel-proven t81; T3A isolated-key pattern; _r4 -> _r5).

/-- The mod-3 witness key, ISOLATED (T3A): 2 ≤ q, (q-1) % 3 = 0 and
    q % 3 ≠ 0 force q % 3 = 1. Standalone on purpose - omega inside the fat
    ambient context (equation atoms, totient div terms) hits the
    preprocessing failure seen at compile time; same lesson as t79/t220. -/
lemma mod3_witness_key_r16 (q : ℕ) (hq2 : 2 ≤ q) (hz : (q - 1) % 3 = 0)
    (hne0 : q % 3 ≠ 0) : q % 3 = 1 := by omega

-- Source: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R4.lean (caseA_factor_mod3_r4, @El-Mallakh, PR #377385, kernel-proven t81; chain _r4 -> _r5 -> _r16).

/-- Case A structure (NEW, R4): under the equation, m % 9 in {1, 4} forces
    v_3(5*m+1) = 1 while v_3(12) = 1, so 3 ∤ phi(m); since phi(m) =
    prod (p-1) over prime factors and no factor is 3 (3 ∤ m), EVERY prime
    factor of m is 2 mod 3. Combined with the no-factor-1-mod-5 gate this
    pins the support into {2, 8, 14} mod 15 (CRT). -/
lemma caseA_factor_mod3_r16 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (hm9 : m % 9 = 1 ∨ m % 9 = 4)
    (h3n : ¬ 3 ∣ m) :
    ∀ p ∈ m.primeFactors, p % 3 = 2 := by
  -- step 1: 3 ∤ phi(m), else 9 ∣ 12*phi(m) = 5*m+1 but 5*m+1 ≡ 6 or 3 (mod 9)
  have hnp3 : ¬ 3 ∣ m.totient := by
    intro h3p
    obtain ⟨k, hk⟩ := h3p
    have h9 : 9 ∣ 5 * m + 1 := by
      refine ⟨4 * k, ?_⟩
      rw [← heq, hk]
      omega
    have h0 : (5 * m + 1) % 9 = 0 := Nat.dvd_iff_mod_eq_zero.mp h9
    rcases hm9 with h | h
    · have e1 : 5 * m + 1 = 9 * (5 * (m / 9)) + (5 * (m % 9) + 1) := by
        have e2 : m = 9 * (m / 9) + m % 9 := by omega
        omega
      rw [e1, h] at h0
      omega
    · have e1 : 5 * m + 1 = 9 * (5 * (m / 9)) + (5 * (m % 9) + 1) := by
        have e2 : m = 9 * (m / 9) + m % 9 := by omega
        omega
      rw [e1, h] at h0
      omega
  -- step 2: a factor p ≡ 1 (mod 3) would give 3 ∣ phi(m); p ≡ 0 is p = 3 ∣ m
  intro p hp
  have hp2 : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
  have hne3 : p ≠ 3 := by
    intro hce
    have h3m : 3 ∣ m := by rw [← hce]; exact hpm
    exact h3n h3m
  have h1 : (p - 1) ∣ ∏ p' ∈ m.primeFactors, (p' - 1) :=
    Finset.dvd_prod_of_mem (fun p' => p' - 1) hp
  have hphi : m.totient = ∏ p' ∈ m.primeFactors, (p' - 1) :=
    phi_eq_prod_pred_r16 m hm0 hsq
  by_cases hc : p % 3 = 0
  · have h3q : 3 ∣ p := Nat.dvd_iff_mod_eq_zero.mpr hc
    rcases hp2.eq_one_or_self_of_dvd 3 h3q with h | h
    · omega
    · exact absurd h.symm hne3
  · by_cases hc1 : p % 3 = 1
    · have h3d : 3 ∣ p - 1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have h3p : 3 ∣ ∏ p' ∈ m.primeFactors, (p' - 1) := Nat.dvd_trans h3d h1
      rw [← hphi] at h3p
      exact absurd h3p hnp3
    · omega

-- Source: reductions/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.R4.lean (caseB_exists_factor_one_mod3_r4, @El-Mallakh, PR #377385, kernel-proven t81; chain _r4 -> _r5 -> _r16).

/-- Case B structure (NEW, R4, mirror of caseA_factor_mod3_r16): m % 9 = 7 gives
    9 ∣ 5*m+1 = 12*phi(m), so 3 ∣ phi(m) = prod (p-1), so SOME prime factor of
    m is 1 mod 3 (a factor equal to 3 is excluded: 3 ∤ m follows from
    m % 9 = 7). -/
lemma caseB_exists_factor_one_mod3_r16 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (hm9 : m % 9 = 7) :
    ∃ q ∈ m.primeFactors, q % 3 = 1 := by
  have h9 : 9 ∣ 5 * m + 1 := by
    refine ⟨5 * (m / 9) + 4, ?_⟩
    have e2 : m = 9 * (m / 9) + m % 9 := by omega
    omega
  rw [← heq] at h9
  obtain ⟨t, ht⟩ := h9
  have h3p : 3 ∣ m.totient := by
    have e4 : 4 * m.totient = 3 * t := by omega
    have h34 : 3 ∣ 4 * m.totient := ⟨t, e4⟩
    exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 3 4) h34
  have hphi : m.totient = ∏ p' ∈ m.primeFactors, (p' - 1) :=
    phi_eq_prod_pred_r16 m hm0 hsq
  rw [hphi] at h3p
  obtain ⟨q, hq, hqdvd⟩ :=
    ((Nat.prime_iff.mp (by decide : Nat.Prime 3)).dvd_finsetProd_iff _).mp h3p
  have hq2 : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hne3 : q ≠ 3 := by
    intro hce
    have hq1 : q - 1 = 2 := by omega
    have h32 : 3 ∣ 2 := by rw [← hq1]; exact hqdvd
    have hle : 3 ≤ 2 := Nat.le_of_dvd (by decide) h32
    omega
  have hne0 : q % 3 ≠ 0 := by
    intro hc
    have h3q : 3 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr hc
    rcases hq2.eq_one_or_self_of_dvd 3 h3q with h | h
    · omega
    · exact absurd h.symm hne3
  have hz : (q - 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hqdvd
  exact ⟨q, hq, mod3_witness_key_r16 q hq2.two_le hz hne0⟩

-- ===================== NEW in R5: mod-15 CRT pinning =====================

/-- NEW in R5: 5 ¬m forces every prime factor q of m to satisfy q % 5 != 0
    (q = 5 is the only prime divisible by 5, and 5 ¬m). This is the
    missing hypothesis behind R4's mod-15 claim. -/
lemma factor_mod5_ne_zero_r16 (m : ℕ) (h5n : ¬ 5 ∣ m) (q : ℕ)
    (hq : q ∈ m.primeFactors) (hcz : q % 5 = 0) : False := by
  have hq2 : q.Prime := Nat.prime_of_mem_primeFactors hq
  have h5q : 5 ∣ q := Nat.dvd_iff_mod_eq_zero.mpr hcz
  rcases hq2.eq_one_or_self_of_dvd 5 h5q with h | h
  · omega
  · have hq5 : q ∣ m := Nat.dvd_of_mem_primeFactors hq
    rw [← h] at hq5
    exact h5n hq5

/-- The Case A mod-15 key, ISOLATED (T3A): a < 15 with a % 3 = 2 and
    a % 5 not in {0, 1} forces a in {2, 8, 14}. Standalone on purpose -
    omega inside the fat ambient context hits the preprocessing failure seen
    at t79/t220/t81. -/
lemma mod15_key_A_r16 (a : ℕ) (ha : a < 15) (h3 : a % 3 = 2)
    (h50 : a % 5 ≠ 0) (h51 : a % 5 ≠ 1) : a = 2 ∨ a = 8 ∨ a = 14 := by omega

/-- The Case B mod-15 key, ISOLATED (T3A): a < 15 with a % 3 = 1 and
    a % 5 not in {0, 1} forces a in {4, 7, 13}. -/
lemma mod15_key_B_r16 (a : ℕ) (ha : a < 15) (h3 : a % 3 = 1)
    (h50 : a % 5 ≠ 0) (h51 : a % 5 ≠ 1) : a = 4 ∨ a = 7 ∨ a = 13 := by omega

/-- Case A mod-15 pin (NEW, R5 headline): under the equation, m % 9 in {1, 4}
    and 3,5 ¬m force EVERY prime factor p of m into p % 15 in {2, 8, 14}.
    CRT of caseA_factor_mod3_r16 (p % 3 = 2), the no-factor-1-mod-5 gate, and
    factor_mod5_ne_zero_r16 (p % 5 != 0). -/
lemma caseA_support_mod15_r16 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (hm9 : m % 9 = 1 ∨ m % 9 = 4)
    (h3n : ¬ 3 ∣ m) (h5n : ¬ 5 ∣ m) :
    ∀ p ∈ m.primeFactors, p % 15 = 2 ∨ p % 15 = 8 ∨ p % 15 = 14 := by
  intro p hp
  have h3 : p % 3 = 2 := caseA_factor_mod3_r16 m hm0 hsq heq hm9 h3n p hp
  have h50 : p % 5 ≠ 0 := fun hc => factor_mod5_ne_zero_r16 m h5n p hp hc
  have h51 : p % 5 ≠ 1 := l5_no_factor_one_mod5_r16 m hm0 hsq heq p hp
  have e3 : p % 15 % 3 = p % 3 := Nat.mod_mod_of_dvd p (show 3 ∣ 15 by decide)
  have e5 : p % 15 % 5 = p % 5 := Nat.mod_mod_of_dvd p (show 5 ∣ 15 by decide)
  have k3 : p % 15 % 3 = 2 := by rw [e3]; exact h3
  have k50 : p % 15 % 5 ≠ 0 := by
    intro hc
    rw [e5] at hc
    exact h50 hc
  have k51 : p % 15 % 5 ≠ 1 := by
    intro hc
    rw [e5] at hc
    exact h51 hc
  exact mod15_key_A_r16 (p % 15) (Nat.mod_lt p (by decide)) k3 k50 k51

/-- Case A hygiene (NEW, R5): m odd excludes the trivial factor p = 2, so the
    Case A support is odd primes with p % 15 in {2, 8, 14} - exactly the
    admissible set for the product-bound kill strategy. -/
lemma caseA_factor_ne_two_r16 (m : ℕ) (hm2 : m % 2 = 1) (p : ℕ)
    (hp : p ∈ m.primeFactors) (hce : p = 2) : False := by
  subst hce
  have h2m : 2 ∣ m := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.dvd_iff_mod_eq_zero] at h2m
  omega

/-- Case B mod-15 witness pin (NEW, R5): the Case B witness q (some factor
    1 mod 3, caseB_exists_factor_one_mod3_r16) satisfies q % 15 in {4, 7, 13}
    under 5 ¬m. -/
lemma caseB_witness_mod15_r16 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (hm9 : m % 9 = 7) (h5n : ¬ 5 ∣ m) :
    ∃ q ∈ m.primeFactors,
      q % 3 = 1 ∧ (q % 15 = 4 ∨ q % 15 = 7 ∨ q % 15 = 13) := by
  obtain ⟨q, hq, hq3⟩ := caseB_exists_factor_one_mod3_r16 m hm0 hsq heq hm9
  refine ⟨q, hq, hq3, ?_⟩
  have h50 : q % 5 ≠ 0 := fun hc => factor_mod5_ne_zero_r16 m h5n q hq hc
  have h51 : q % 5 ≠ 1 := l5_no_factor_one_mod5_r16 m hm0 hsq heq q hq
  have e3 : q % 15 % 3 = q % 3 := Nat.mod_mod_of_dvd q (show 3 ∣ 15 by decide)
  have e5 : q % 15 % 5 = q % 5 := Nat.mod_mod_of_dvd q (show 5 ∣ 15 by decide)
  have k3 : q % 15 % 3 = 1 := by rw [e3]; exact hq3
  have k50 : q % 15 % 5 ≠ 0 := by
    intro hc
    rw [e5] at hc
    exact h50 hc
  have k51 : q % 15 % 5 ≠ 1 := by
    intro hc
    rw [e5] at hc
    exact h51 hc
  exact mod15_key_B_r16 (q % 15) (Nat.mod_lt q (by decide)) k3 k50 k51

-- ===================== NEW in R6 (copied, chain _r6 -> _r16): the 2-adic v2-ladder =====================

/-- q in m.primeFactors and m odd force q != 2. -/
lemma ne_two_of_mem_primeFactors_r16 (m : ℕ) (hm2 : m % 2 = 1)
    (q : ℕ) (hq : q ∈ m.primeFactors) : q ≠ 2 := by
  intro hq2
  have hdvd : 2 ∣ m := by
    rw [hq2] at hq
    exact (Nat.mem_primeFactors.mp hq).2.1
  obtain ⟨k, hk⟩ := hdvd
  omega

/-- Every prime factor q of an odd m has q - 1 even. -/
lemma two_dvd_pred_r16 (m : ℕ) (hm2 : m % 2 = 1) (q : ℕ)
    (hq : q ∈ m.primeFactors) : 2 ∣ q - 1 := by
  have hq2 : q ≠ 2 := ne_two_of_mem_primeFactors_r16 m hm2 q hq
  have hprime : q.Prime := (Nat.mem_primeFactors.mp hq).1
  have hq1 : q % 2 = 1 := by
    rcases hprime.eq_two_or_odd with h | h
    · exact absurd h hq2
    · exact h
  have hmod : (q - 1) % 2 = 0 := by omega
  exact Nat.dvd_of_mod_eq_zero hmod

/-- THE LADDER (base): m odd, squarefree, nonzero: 2^omega(m) | phi(m).
    Each factor q - 1 of the Euler product is even, so pull out a 2 per
    prime via prod_mul_distrib / prod_const. -/
lemma two_pow_card_dvd_totient_r16 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (hm2 : m % 2 = 1) : 2 ^ m.primeFactors.card ∣ m.totient := by
  rw [phi_eq_prod_pred_r16 m hm0 hsq]
  have h2 : ∀ q ∈ m.primeFactors, 2 ∣ q - 1 :=
    fun q hq => two_dvd_pred_r16 m hm2 q hq
  have hsplit : ∏ q ∈ m.primeFactors, (q - 1)
      = (∏ q ∈ m.primeFactors, (2 : ℕ))
        * ∏ q ∈ m.primeFactors, (q - 1) / 2 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    exact (Nat.mul_div_cancel' (h2 q hq)).symm
  rw [hsplit, Finset.prod_const]
  exact Nat.dvd_mul_right _ _

/-- THE LADDER: omega(m) >= 96, m odd squarefree nonzero, 12*phi(m) = 5*m+1
    force 2^98 | 5*m+1. (v2(12*phi) = 2 + v2(phi) >= 2 + omega >= 98.) -/
theorem two_pow_98_dvd_r16 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (hm2 : m % 2 = 1) (heq : 12 * m.totient = 5 * m + 1)
    (hcard : 96 ≤ m.primeFactors.card) : 2 ^ 98 ∣ 5 * m + 1 := by
  have h96 : 2 ^ 96 ∣ m.totient :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 hcard)
      (two_pow_card_dvd_totient_r16 m hm0 hsq hm2)
  have h4 : (2 : ℕ) ^ 2 ∣ 12 := by norm_num
  have hpow : (2 : ℕ) ^ 98 = 2 ^ 2 * 2 ^ 96 := by norm_num
  rw [hpow]
  have hd : 2 ^ 2 * 2 ^ 96 ∣ 12 * m.totient := Nat.mul_dvd_mul h4 h96
  rw [heq] at hd
  exact hd

/-- THE PIN: 2^98 | 5*m+1 pins m % 2^98 = (2^100 - 1) / 5 exactly.
    5*m+1 = j*2^98 with 1 <= j <= 4 (bound), and 5 | j*2^98 - 1 forces
    j = 4 (mod-5 residues 3,2,1,0 for j = 1,2,3,4), giving
    5*m+1 = 2^100 and m % 2^98 = (2^100-1)/5 (unique, < 2^98). -/
theorem pin_mod_2pow98_r16 (m : ℕ) (h : 2 ^ 98 ∣ 5 * m + 1) :
    m % 2 ^ 98 = (2 ^ 100 - 1) / 5 := by
  have hpos : (0 : ℕ) < 2 ^ 98 := by norm_num
  have h0 : 5 * m + 1 ≡ 0 [MOD 2 ^ 98] := Nat.modEq_zero_iff_dvd.mpr h
  have hstep : 5 * (m % 2 ^ 98) + 1 ≡ 5 * m + 1 [MOD 2 ^ 98] :=
    ((Nat.mod_modEq m (2 ^ 98)).mul_left 5).add_right 1
  have h5 : 5 * (m % 2 ^ 98) + 1 ≡ 0 [MOD 2 ^ 98] := hstep.trans h0
  have hdvd : 2 ^ 98 ∣ 5 * (m % 2 ^ 98) + 1 := Nat.modEq_zero_iff_dvd.mp h5
  obtain ⟨j, hj⟩ := hdvd
  have hlt : m % 2 ^ 98 < 2 ^ 98 := Nat.mod_lt _ hpos
  have hj1 : 1 ≤ j := by
    by_contra hc
    push_neg at hc
    have hj0 : j = 0 := by omega
    subst hj0
    norm_num at hj
    omega
  have hj4 : j ≤ 4 := by
    by_contra hc
    push_neg at hc
    have hge : 5 * 2 ^ 98 ≤ j * 2 ^ 98 := Nat.mul_le_mul_right (2 ^ 98) hc
    rw [← hj] at hge
    omega
  interval_cases j
  · exfalso
    have h1 : (5 * (m % 2 ^ 98) + 1) % 5 = 1 := by omega
    rw [hj] at h1
    norm_num at h1
  · exfalso
    have h1 : (5 * (m % 2 ^ 98) + 1) % 5 = 1 := by omega
    rw [hj] at h1
    norm_num at h1
  · exfalso
    have h1 : (5 * (m % 2 ^ 98) + 1) % 5 = 1 := by omega
    rw [hj] at h1
    norm_num at h1
  · have h4 : 2 ^ 98 * 4 = 2 ^ 100 := by norm_num
    rw [h4] at hj
    have h5' : 2 ^ 100 - 1 = 5 * (m % 2 ^ 98) := by omega
    rw [h5']
    exact (Nat.div_eq_of_eq_mul_left (by norm_num : (0 : ℕ) < 5) rfl).symm

-- ===================== NEW in R6 (copied, chain _r6 -> _r16): coherence certificates =====================

/-- The mod-32 shadow of the pin is EXACTLY the existing gate's shadow:
    (2^100-1)/5 % 32 = 19 = 19 % 32. The 2-adic ladder and the m % 96 = 19
    gate (from p % 96 = 1, p = 5*m+2) are mutually coherent. -/
lemma pin_compat_mod32_r16 : (2 ^ 100 - 1) / 5 % 32 = 19 := by norm_num

/-- The pin constant satisfies the divisibility it encodes:
    2^98 | 5 * ((2^100 - 1)/5) + 1 (in fact 5*((2^100-1)/5)+1 = 2^100
    = 4 * 2^98, so the 2-adic valuation is exactly 100 >= 98). -/
lemma pin_dvd_compat_r16 : 2 ^ 98 ∣ 5 * ((2 ^ 100 - 1) / 5) + 1 := by
  have e : 5 * ((2 ^ 100 - 1) / 5) + 1 = 2 ^ 100 := by norm_num
  rw [e]
  exact Nat.pow_dvd_pow 2 (by norm_num)

-- ===================== NEW in R7: the 2^98-residue parameterization =====================

/-- The pin constant identity used throughout R7: 5*r0 + 1 = 2^100. -/
lemma r0_ident_r16 : 5 * ((2 ^ 100 - 1) / 5) + 1 = 2 ^ 100 := by norm_num

/-- R7 (1): t := m / 2^98 is nonzero. If m = r0 the wall would read
    12*phi(r0) = 2^100, but 3 | 12*phi while 2^100 % 3 = 1. -/
theorem t_ne_zero_r16 (m : ℕ) (heq : 12 * m.totient = 5 * m + 1)
    (hpins : m % 2 ^ 98 = (2 ^ 100 - 1) / 5) : 1 ≤ m / 2 ^ 98 := by
  by_contra hc
  push_neg at hc
  have ht0 : m / 2 ^ 98 = 0 := by omega
  have hlt : m < 2 ^ 98 := by
    rcases Nat.lt_or_ge m (2 ^ 98) with h | h
    · exact h
    · exfalso
      have h1 : 0 < m / 2 ^ 98 := Nat.div_pos h (by norm_num)
      omega
  have hmr : m = (2 ^ 100 - 1) / 5 := by
    rw [← hpins, Nat.mod_eq_of_lt hlt]
  rw [hmr] at heq
  rw [r0_ident_r16] at heq
  -- heq : 12 * ((2^100-1)/5).totient = 2^100, so 3 | 2^100. Contradiction.
  have h3 : 3 ∣ 2 ^ 100 := ⟨4 * ((2 ^ 100 - 1) / 5).totient, by omega⟩
  have h3' : 2 ^ 100 % 3 = 1 := by norm_num
  rw [Nat.dvd_iff_mod_eq_zero] at h3
  omega

/-- The wall rewritten in the parameter t = m / 2^98:
    12 * phi(m) = 2^98 * (5*t + 4). Pure algebra from the pin decomposition
    m = 2^98 * t + r0 and 5*r0 + 1 = 2^100 = 2^98 * 4. -/
theorem wall_in_t_r16 (m : ℕ) (heq : 12 * m.totient = 5 * m + 1)
    (hpins : m % 2 ^ 98 = (2 ^ 100 - 1) / 5) :
    12 * m.totient = 2 ^ 98 * (5 * (m / 2 ^ 98) + 4) := by
  have ecomm : 2 ^ 98 * (m / 2 ^ 98) = (m / 2 ^ 98) * 2 ^ 98 := Nat.mul_comm _ _
  have e := Nat.div_add_mod m (2 ^ 98)
  have hdecomp : m = 2 ^ 98 * (m / 2 ^ 98) + (2 ^ 100 - 1) / 5 := by omega
  rw [heq]
  calc 5 * m + 1
      = 5 * (2 ^ 98 * (m / 2 ^ 98) + (2 ^ 100 - 1) / 5) + 1 := by rw [hdecomp]
    _ = 2 ^ 98 * (5 * (m / 2 ^ 98)) + (5 * ((2 ^ 100 - 1) / 5) + 1) := by ring
    _ = 2 ^ 98 * (5 * (m / 2 ^ 98)) + 2 ^ 100 := by rw [r0_ident_r16]
    _ = 2 ^ 98 * (5 * (m / 2 ^ 98)) + 2 ^ 98 * 4 := by
        rw [show (2 : ℕ) ^ 100 = 2 ^ 98 * 4 by norm_num]
    _ = 2 ^ 98 * (5 * (m / 2 ^ 98) + 4) := by ring

/-- R7 (2): t = 1 mod 3. The wall in t reads 12*phi = 2^98 * (5*t+4), so
    3 | 2^98 * (5*t+4); 3 prime and 3 not-dvd 2^98 force 3 | 5*t + 4. -/
theorem t_mod3_r16 (m : ℕ) (heq : 12 * m.totient = 5 * m + 1)
    (hpins : m % 2 ^ 98 = (2 ^ 100 - 1) / 5) : m / 2 ^ 98 % 3 = 1 := by
  have heq2 := wall_in_t_r16 m heq hpins
  have h3 : 3 ∣ 2 ^ 98 * (5 * (m / 2 ^ 98) + 4) :=
    ⟨4 * m.totient, by omega⟩
  rcases (by decide : Nat.Prime 3).dvd_mul.mp h3 with h3a | h3b
  · have hnd : ¬ 3 ∣ 2 ^ 98 := by
      rw [Nat.dvd_iff_mod_eq_zero]
      norm_num
    exact absurd h3a hnd
  · obtain ⟨k, hk⟩ := h3b
    omega

/-- THE R7 HEADLINE. Odd-t collapse: with t = m / 2^98 odd, the wall in t
    (12*phi = 2^98 * (5*t+4), right side odd * 2^98) meets the R6 ladder
    (phi = 2^omega * w, w = prod (q-1)/2) and forces
        omega(m) = 96 exactly, and every prime factor q = 3 mod 4.
    2-adic bookkeeping in pure Nat:
    - omega >= 97 would give 2^99 | 2^98 * odd, i.e. 2 | odd: impossible;
    - omega = 96 then gives 3 * w = 5*t + 4 odd, so w odd, so each
      (q-1)/2 odd, i.e. q - 1 = 2*(odd), i.e. q = 3 mod 4. -/
theorem odd_t_structure_r16 (m : ℕ) (hsq : Squarefree m) (hm2 : m % 2 = 1)
    (heq : 12 * m.totient = 5 * m + 1) (hcard : 96 ≤ m.primeFactors.card)
    (hpins : m % 2 ^ 98 = (2 ^ 100 - 1) / 5) (htodd : m / 2 ^ 98 % 2 = 1) :
    m.primeFactors.card = 96 ∧ ∀ q ∈ m.primeFactors, q % 4 = 3 := by
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz] at hpins
    norm_num at hpins
  have heq2 := wall_in_t_r16 m heq hpins
  have huodd : (5 * (m / 2 ^ 98) + 4) % 2 = 1 := by omega
  have hphi : m.totient = ∏ q ∈ m.primeFactors, (q - 1) :=
    phi_eq_prod_pred_r16 m hm0 hsq
  have h2 : ∀ q ∈ m.primeFactors, 2 ∣ q - 1 :=
    fun q hq => two_dvd_pred_r16 m hm2 q hq
  have hsplit : ∏ q ∈ m.primeFactors, (q - 1)
      = 2 ^ m.primeFactors.card * ∏ q ∈ m.primeFactors, (q - 1) / 2 := by
    have h1 : ∏ q ∈ m.primeFactors, (q - 1)
        = (∏ q ∈ m.primeFactors, (2 : ℕ))
          * ∏ q ∈ m.primeFactors, (q - 1) / 2 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro q hq
      exact (Nat.mul_div_cancel' (h2 q hq)).symm
    rw [h1, Finset.prod_const]
  rw [hphi, hsplit] at heq2
  -- step 1: omega(m) = 96 exactly
  have hcle : m.primeFactors.card = 96 := by
    by_contra hne
    have hgt : 97 ≤ m.primeFactors.card := by
      rcases Nat.lt_or_gt.of_ne hne with h | h
      · omega
      · omega
    have h99 : 2 ^ 99 ∣ 2 ^ (m.primeFactors.card + 2) := Nat.pow_dvd_pow 2 (by omega)
    have e2c : (2 : ℕ) ^ (m.primeFactors.card + 2) = 2 ^ m.primeFactors.card * 4 := by
      rw [pow_add]; ring
    have h99' : 2 ^ 99 ∣ 12 * (2 ^ m.primeFactors.card * ∏ q ∈ m.primeFactors, (q - 1) / 2) :=
      Nat.dvd_trans h99 ⟨3 * ∏ q ∈ m.primeFactors, (q - 1) / 2, by
        rw [e2c]; ring⟩
    rw [heq2] at h99'
    have e99 : (2 : ℕ) ^ 99 = 2 ^ 98 * 2 := by norm_num
    rw [e99] at h99'
    have h2d : 2 ∣ 5 * (m / 2 ^ 98) + 4 :=
      (Nat.mul_dvd_mul_iff_left (by norm_num : (2 : ℕ) ^ 98 ≠ 0)).mp h99'
    have hz : (5 * (m / 2 ^ 98) + 4) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2d
    omega
  -- step 2: w odd, hence every (q-1)/2 odd, hence q = 3 mod 4
  have hwodd : (∏ q ∈ m.primeFactors, (q - 1) / 2) % 2 = 1 := by
    rw [hcle] at heq2
    -- heq2 : 12 * (2^96 * w) = 2^98 * (5*t+4)
    have e4 : 12 * (2 ^ 96 * ∏ q ∈ m.primeFactors, (q - 1) / 2)
        = 2 ^ 98 * (3 * ∏ q ∈ m.primeFactors, (q - 1) / 2) := by ring
    rw [e4] at heq2
    have e5 : 3 * ∏ q ∈ m.primeFactors, (q - 1) / 2
        = 5 * (m / 2 ^ 98) + 4 :=
      Nat.mul_left_cancel (by norm_num : 0 < 2 ^ 98) heq2
    omega
  refine ⟨hcle, ?_⟩
  intro q hq
  have hoddq : ((q - 1) / 2) % 2 = 1 := by
    by_contra hc
    push_neg at hc
    have h2w : 2 ∣ ∏ r ∈ m.primeFactors, (r - 1) / 2 :=
      Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega))
        (Finset.dvd_prod_of_mem (fun r => (r - 1) / 2) hq)
    have hz : (∏ r ∈ m.primeFactors, (r - 1) / 2) % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp h2w
    omega
  have hdiv : q - 1 = 2 * ((q - 1) / 2) := (Nat.mul_div_cancel' (h2 q hq)).symm
  omega

-- ===================== NEW in R7: mod-60 CRT packaging =====================

/-- Isolated omega key (T3A pattern): a < 60, a % 4 = 3 and a % 15 in
    {2, 8, 14} force a in {23, 47, 59}. -/
lemma mod60_key_A_r16 (a : ℕ) (ha : a < 60) (h4 : a % 4 = 3)
    (h15 : a % 15 = 2 ∨ a % 15 = 8 ∨ a % 15 = 14) :
    a = 23 ∨ a = 47 ∨ a = 59 := by omega

/-- Isolated omega key: a < 60, a % 4 = 3 and a % 15 in {4, 7, 13} force
    a in {7, 19, 43}. -/
lemma mod60_key_B_r16 (a : ℕ) (ha : a < 60) (h4 : a % 4 = 3)
    (h15 : a % 15 = 4 ∨ a % 15 = 7 ∨ a % 15 = 13) :
    a = 7 ∨ a = 19 ∨ a = 43 := by omega

/-- Case A mod-60 pin (NEW, R7): in the odd-t branch every prime factor
    of m satisfies q % 60 in {23, 47, 59} - CRT of the R5 mod-15 support
    gate with the R7 q = 3 mod 4 collapse. -/
lemma caseA_factor_mod60_r16 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (hm9 : m % 9 = 1 ∨ m % 9 = 4)
    (h3n : ¬ 3 ∣ m) (h5n : ¬ 5 ∣ m) (hm2 : m % 2 = 1)
    (hbig : 96 ≤ m.primeFactors.card)
    (hpins : m % 2 ^ 98 = (2 ^ 100 - 1) / 5) (htodd : m / 2 ^ 98 % 2 = 1)
    (q : ℕ) (hq : q ∈ m.primeFactors) :
    q % 60 = 23 ∨ q % 60 = 47 ∨ q % 60 = 59 := by
  obtain ⟨hcle, hallq4⟩ := odd_t_structure_r16 m hsq hm2 heq hbig hpins htodd
  have hq4 : q % 4 = 3 := hallq4 q hq
  have hq3 : q % 3 = 2 := caseA_factor_mod3_r16 m hm0 hsq heq hm9 h3n q hq
  have hq15 : q % 15 = 2 ∨ q % 15 = 8 ∨ q % 15 = 14 :=
    caseA_support_mod15_r16 m hm0 hsq heq hm9 h3n h5n q hq
  have e4 : q % 60 % 4 = q % 4 := Nat.mod_mod_of_dvd q (show 4 ∣ 60 by decide)
  have e15 : q % 60 % 15 = q % 15 := Nat.mod_mod_of_dvd q (show 15 ∣ 60 by decide)
  exact mod60_key_A_r16 (q % 60) (Nat.mod_lt q (by decide))
    (by rw [e4]; exact hq4) (by rw [e15]; exact hq15)

/-- Case B witness mod-60 pin (NEW, R7): the odd-t Case B witness satisfies
    q % 60 in {7, 19, 43}. -/
lemma caseB_witness_mod60_r16 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (hm9 : m % 9 = 7) (h5n : ¬ 5 ∣ m)
    (hm2 : m % 2 = 1) (hbig : 96 ≤ m.primeFactors.card)
    (hpins : m % 2 ^ 98 = (2 ^ 100 - 1) / 5) (htodd : m / 2 ^ 98 % 2 = 1) :
    ∃ q ∈ m.primeFactors,
      q % 3 = 1 ∧ (q % 60 = 7 ∨ q % 60 = 19 ∨ q % 60 = 43) := by
  obtain ⟨hcle, hallq4⟩ := odd_t_structure_r16 m hsq hm2 heq hbig hpins htodd
  obtain ⟨q, hq, hq3, hq15⟩ := caseB_witness_mod15_r16 m hm0 hsq heq hm9 h5n
  refine ⟨q, hq, hq3, ?_⟩
  have hq4 : q % 4 = 3 := hallq4 q hq
  have e4 : q % 60 % 4 = q % 4 := Nat.mod_mod_of_dvd q (show 4 ∣ 60 by decide)
  have e15 : q % 60 % 15 = q % 15 := Nat.mod_mod_of_dvd q (show 15 ∣ 60 by decide)
  exact mod60_key_B_r16 (q % 60) (Nat.mod_lt q (by decide))
    (by rw [e4]; exact hq4) (by rw [e15]; exact hq15)

-- ===================== NEW in R8 =====================

/-- Free CRT fact for the child: t = 1 mod 3 and t = 2 mod 4 force
    t = 10 mod 12. (Isolated standalone step - T3A.) -/
lemma t_mod12_r16 (t : ℕ) (h3 : t % 3 = 1) (h4 : t % 4 = 2) : t % 12 = 10 := by
  omega

/-- Seed fact for the remaining open branch t = 0 mod 4 (R9 target):
    4 | 5*t + 4, hence 2^100 | 12 * phi(m) via the wall-in-t rewrite and
    the 2-adic ladder deepens past 99. -/
lemma four_dvd_five_t_r16 (t : ℕ) (h4 : t % 4 = 0) : 4 ∣ 5 * t + 4 := by
  omega

/-- Isolated omega key (T3A pattern): a < 60, a % 4 = 1 and a % 15 in
    {2, 8, 14} force a % 60 in {17, 29, 53} - the exceptional-factor
    residues of the even-t1 omega=96 sub-branch under the Case A gates. -/
lemma exc_key_A_r16 (a : ℕ) (ha : a < 60) (h4 : a % 4 = 1)
    (h15 : a % 15 = 2 ∨ a % 15 = 8 ∨ a % 15 = 14) :
    a % 60 = 17 ∨ a % 60 = 29 ∨ a % 60 = 53 := by
  omega

/-- Isolated omega key (T3A pattern): a < 60, a % 4 = 1 and a % 15 in
    {4, 7, 13} force a % 60 in {13, 37, 49} - the same, for the Case B
    witness gates. -/
lemma exc_key_B_r16 (a : ℕ) (ha : a < 60) (h4 : a % 4 = 1)
    (h15 : a % 15 = 4 ∨ a % 15 = 7 ∨ a % 15 = 13) :
    a % 60 = 13 ∨ a % 60 = 37 ∨ a % 60 = 49 := by
  omega

/-- THE R8 HEADLINE. Even-t1 collapse: with t = m / 2^98 = 2 mod 4, the
    wall in t (12*phi = 2^98 * (5*t+4) = 2^99 * u, u odd) meets the R6
    ladder (phi = 2^omega * w, w = prod (q-1)/2) and forces the dichotomy
        omega = 97  and every prime factor q = 3 mod 4,   OR
        omega = 96  and SOME prime factor q = 1 mod 4.
    2-adic bookkeeping in pure Nat:
    - t = 2 mod 4 makes 5*t+4 = 2*u with u odd, so the wall reads
      12 * 2^omega * w = 2^99 * u with u odd;
    - omega >= 98 would give 2^100 | 2^99 * u, i.e. 2 | u: impossible,
      so omega <= 97; with the standing 96 <= omega, omega in {96, 97};
    - omega = 97: cancel to 3 * w = u odd, so w odd, all q = 3 mod 4;
    - omega = 96: cancel to 3 * w = 2*u, so w even, so some (q-1)/2 is
      even (prime 2 divides a product), i.e. some q = 1 mod 4. -/
theorem even_t1_structure_r16 (m : ℕ) (hsq : Squarefree m) (hm2 : m % 2 = 1)
    (heq : 12 * m.totient = 5 * m + 1) (hcard : 96 ≤ m.primeFactors.card)
    (hpins : m % 2 ^ 98 = (2 ^ 100 - 1) / 5) (ht4 : m / 2 ^ 98 % 4 = 2) :
    (m.primeFactors.card = 97 ∧ ∀ q ∈ m.primeFactors, q % 4 = 3) ∨
    (m.primeFactors.card = 96 ∧ ∃ q ∈ m.primeFactors, q % 4 = 1) := by
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz] at hpins
    norm_num at hpins
  have heq2 := wall_in_t_r16 m heq hpins
  -- t = 2 mod 4:  5*t + 4 = 2*u with u odd
  have hmod4 : (5 * (m / 2 ^ 98) + 4) % 4 = 2 := by omega
  have h2vd : 2 ∣ 5 * (m / 2 ^ 98) + 4 := by omega
  obtain ⟨u, hu⟩ := h2vd
  have huodd : u % 2 = 1 := by omega
  -- wall becomes 12 * phi(m) = 2^99 * u, u odd
  have heq3 : 12 * m.totient = 2 ^ 99 * u := by
    rw [heq2, hu]
    ring
  -- Euler product and the per-factor 2-extraction
  have hphi : m.totient = ∏ q ∈ m.primeFactors, (q - 1) :=
    phi_eq_prod_pred_r16 m hm0 hsq
  have h2 : ∀ q ∈ m.primeFactors, 2 ∣ q - 1 :=
    fun q hq => two_dvd_pred_r16 m hm2 q hq
  have hsplit : ∏ q ∈ m.primeFactors, (q - 1)
      = 2 ^ m.primeFactors.card * ∏ q ∈ m.primeFactors, (q - 1) / 2 := by
    have h1 : ∏ q ∈ m.primeFactors, (q - 1)
        = (∏ q ∈ m.primeFactors, (2 : ℕ))
          * ∏ q ∈ m.primeFactors, (q - 1) / 2 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro q hq
      exact (Nat.mul_div_cancel' (h2 q hq)).symm
    rw [h1, Finset.prod_const]
  rw [hphi, hsplit] at heq3
  -- step 1: omega <= 97 (omega >= 98 would force 2 | u)
  have hle : m.primeFactors.card ≤ 97 := by
    by_contra hcon
    have h98 : 98 ≤ m.primeFactors.card := by omega
    have h100 : 2 ^ 100 ∣ 2 ^ (m.primeFactors.card + 2) := Nat.pow_dvd_pow 2 (by omega)
    have e2c : (2 : ℕ) ^ (m.primeFactors.card + 2) = 2 ^ m.primeFactors.card * 4 := by
      rw [pow_add]; ring
    have h100' : 2 ^ 100 ∣ 12 * (2 ^ m.primeFactors.card * ∏ q ∈ m.primeFactors, (q - 1) / 2) :=
      Nat.dvd_trans h100 ⟨3 * ∏ q ∈ m.primeFactors, (q - 1) / 2, by
        rw [e2c]; ring⟩
    rw [heq3] at h100'
    have e100 : (2 : ℕ) ^ 100 = 2 ^ 99 * 2 := by norm_num
    rw [e100] at h100'
    have h2u : 2 ∣ u :=
      (Nat.mul_dvd_mul_iff_left (by norm_num : (2 : ℕ) ^ 99 ≠ 0)).mp h100'
    have hzu : u % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2u
    omega
  have hcases : m.primeFactors.card = 96 ∨ m.primeFactors.card = 97 := by omega
  rcases hcases with hc | hc
  · -- omega = 96: 3 * w = 2 * u, so w even: an exceptional q = 1 mod 4 exists
    rw [hc] at heq3
    have e1 : 12 * (2 ^ 96 * ∏ q ∈ m.primeFactors, (q - 1) / 2)
        = 2 ^ 98 * (3 * ∏ q ∈ m.primeFactors, (q - 1) / 2) := by ring
    rw [e1] at heq3
    have e2 : 2 ^ 99 * u = 2 ^ 98 * (2 * u) := by ring
    rw [e2] at heq3
    have hc3 : 3 * ∏ q ∈ m.primeFactors, (q - 1) / 2 = 2 * u :=
      Nat.mul_left_cancel (by norm_num : 0 < 2 ^ 98) heq3
    have hwodd : (∏ q ∈ m.primeFactors, (q - 1) / 2) % 2 = 0 := by omega
    have h2w : 2 ∣ ∏ q ∈ m.primeFactors, (q - 1) / 2 :=
      Nat.dvd_of_mod_eq_zero hwodd
    rw [(Nat.prime_iff.mp Nat.prime_two).dvd_finsetProd_iff] at h2w
    obtain ⟨q, hq, hq2⟩ := h2w
    have hq2le : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
    have hdiv : q - 1 = 2 * ((q - 1) / 2) :=
      (Nat.mul_div_cancel' (h2 q hq)).symm
    have hq4 : q % 4 = 1 := by omega
    exact Or.inr ⟨hc, q, hq, hq4⟩
  · -- omega = 97: 3 * w = u odd, so w odd: every q = 3 mod 4
    rw [hc] at heq3
    have e1 : 12 * (2 ^ 97 * ∏ q ∈ m.primeFactors, (q - 1) / 2)
        = 2 ^ 99 * (3 * ∏ q ∈ m.primeFactors, (q - 1) / 2) := by ring
    rw [e1] at heq3
    have hc3 : 3 * ∏ q ∈ m.primeFactors, (q - 1) / 2 = u :=
      Nat.mul_left_cancel (by norm_num : 0 < 2 ^ 99) heq3
    have hwodd : (∏ q ∈ m.primeFactors, (q - 1) / 2) % 2 = 1 := by omega
    refine Or.inl ⟨hc, ?_⟩
    intro q hq
    have hoddq : ((q - 1) / 2) % 2 = 1 := by
      by_contra hc'
      push_neg at hc'
      have h2w : 2 ∣ ∏ r ∈ m.primeFactors, (r - 1) / 2 :=
        Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega))
          (Finset.dvd_prod_of_mem (fun r => (r - 1) / 2) hq)
      have hz : (∏ r ∈ m.primeFactors, (r - 1) / 2) % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp h2w
      omega
    have hdiv : q - 1 = 2 * ((q - 1) / 2) := (Nat.mul_div_cancel' (h2 q hq)).symm
    omega

-- ===================== NEW in R9 =====================

/-- Free CRT fact for the child: t = 1 mod 3 and t = 0 mod 4 force
    t = 4 mod 12 (with t_mod12_r16 for t = 2 mod 4, every residue of t
    mod 4 is now CRT-pinned mod 12). -/
lemma t_mod12_zero_r16 (t : ℕ) (h3 : t % 3 = 1) (h4 : t % 4 = 0) : t % 12 = 4 := by
  omega

/-- Free fact for the child: in the t = 0 mod 4 branch, s = t / 4 is
    1 mod 3 (t = 4*s and t = 1 mod 3, as 4 = 1 mod 3). -/
lemma s_mod3_r16 (t : ℕ) (h3 : t % 3 = 1) (h4 : t % 4 = 0) : (t / 4) % 3 = 1 := by
  omega

/-- Free fact: in the s odd sub-branch (t = 4 mod 8), 6 divides 5*s + 1
    (2 | 5*s+1 by parity, 3 | 5*s+1 from s = 1 mod 3). -/
lemma six_dvd_five_s_r16 (s : ℕ) (hs3 : s % 3 = 1) (hs2 : s % 2 = 1) : 6 ∣ 5 * s + 1 := by
  omega

/-- Isolated key (T3A pattern): a < 60, a = 3 mod 4 and a % 15 in
    {2, 8, 14} force a % 60 in {23, 47, 59} - the all-3-mod-4
    sub-branch residues of R9's zero-t1 package under the Case A
    gates (the mirror of exc_key_A_r16, which pins the 1-mod-4
    exceptional witness). -/
lemma all3mod4_key_A_r16 (a : ℕ) (_ha : a < 60) (h4 : a % 4 = 3)
    (h15 : a % 15 = 2 ∨ a % 15 = 8 ∨ a % 15 = 14) :
    a % 60 = 23 ∨ a % 60 = 47 ∨ a % 60 = 59 := by
  omega

/-- Isolated key (T3A pattern): same for the Case B gates: a = 3 mod 4
    with a % 15 in {4, 7, 13} forces a % 60 in {7, 19, 43}. -/
lemma all3mod4_key_B_r16 (a : ℕ) (_ha : a < 60) (h4 : a % 4 = 3)
    (h15 : a % 15 = 4 ∨ a % 15 = 7 ∨ a % 15 = 13) :
    a % 60 = 7 ∨ a % 60 = 19 ∨ a % 60 = 43 := by
  omega

/-- THE R9 HEADLINE. Zero-t1 collapse: with t = m / 2^98 = 0 mod 4
    (t = 4*s), the wall in t deepens to
        12 * phi(m) = 2^100 * (5*s + 1),
    and the R6 ladder (phi = 2^omega * w, w = prod (q-1)/2) forces the
    trichotomy
        (omega = 98  and s even and every q = 3 mod 4)  OR
        (99 <= omega and s odd  and every q = 3 mod 4)  OR
        (SOME prime factor q = 1 mod 4).
    2-adic bookkeeping in pure Nat (no v2 function needed):
    - s even makes 5*s+1 odd: omega >= 99 would force 2 | 5*s+1, so
      omega <= 98; omega <= 97 would cancel 2^(omega+2) and give
      3*w = 2^(98-omega) * (5*s+1) with 98-omega >= 1, forcing
      w even - so omega = 98 exactly, and 3*w = 5*s+1 with w odd
      (every q = 3 mod 4);
    - s odd makes 2 | 5*s+1, say 5*s+1 = 2*v1: if w were odd and
      omega <= 98, cancelling 2^(omega+2) would give 3*w =
      2^(99-omega) * v1 with 99-omega >= 1, forcing w even - absurd;
      so w odd => omega >= 99 (and all q = 3 mod 4), while w even
      always yields an exceptional q = 1 mod 4 (prime 2 divides a
      product). -/
theorem zero_t_structure_r16 (m : ℕ) (hsq : Squarefree m) (hm2 : m % 2 = 1)
    (heq : 12 * m.totient = 5 * m + 1) (hcard : 96 ≤ m.primeFactors.card)
    (hpins : m % 2 ^ 98 = (2 ^ 100 - 1) / 5) (ht4 : m / 2 ^ 98 % 4 = 0) :
    (m.primeFactors.card = 98 ∧ (m / 2 ^ 98) / 4 % 2 = 0 ∧
      ∀ q ∈ m.primeFactors, q % 4 = 3) ∨
    (99 ≤ m.primeFactors.card ∧ (m / 2 ^ 98) / 4 % 2 = 1 ∧
      ∀ q ∈ m.primeFactors, q % 4 = 3) ∨
    (∃ q ∈ m.primeFactors, q % 4 = 1) := by
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz] at hpins
    norm_num at hpins
  have heq2 := wall_in_t_r16 m heq hpins
  set s := m / 2 ^ 98 / 4 with hsdef
  have hts : m / 2 ^ 98 = 4 * s := by omega
  have hv : 5 * (m / 2 ^ 98) + 4 = 4 * (5 * s + 1) := by omega
  have heq3 : 12 * m.totient = 2 ^ 100 * (5 * s + 1) := by
    rw [heq2, hv]
    ring
  -- Euler product and the per-factor 2-extraction (as in R8)
  have hphi : m.totient = ∏ q ∈ m.primeFactors, (q - 1) :=
    phi_eq_prod_pred_r16 m hm0 hsq
  have h2 : ∀ q ∈ m.primeFactors, 2 ∣ q - 1 :=
    fun q hq => two_dvd_pred_r16 m hm2 q hq
  have hsplit : ∏ q ∈ m.primeFactors, (q - 1)
      = 2 ^ m.primeFactors.card * ∏ q ∈ m.primeFactors, (q - 1) / 2 := by
    have h1 : ∏ q ∈ m.primeFactors, (q - 1)
        = (∏ q ∈ m.primeFactors, (2 : ℕ))
          * ∏ q ∈ m.primeFactors, (q - 1) / 2 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro q hq
      exact (Nat.mul_div_cancel' (h2 q hq)).symm
    rw [h1, Finset.prod_const]
  rw [hphi, hsplit] at heq3
  -- outer split: parity of w
  have hpar : (∏ q ∈ m.primeFactors, (q - 1) / 2) % 2 = 0 ∨
      (∏ q ∈ m.primeFactors, (q - 1) / 2) % 2 = 1 := by omega
  rcases hpar with hw | hw
  · -- w even: an exceptional q = 1 mod 4 exists (R8 pattern)
    have h2w : 2 ∣ ∏ q ∈ m.primeFactors, (q - 1) / 2 :=
      Nat.dvd_of_mod_eq_zero hw
    rw [(Nat.prime_iff.mp Nat.prime_two).dvd_finsetProd_iff] at h2w
    obtain ⟨q, hq, hq2⟩ := h2w
    have hq2le : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
    have hdiv : q - 1 = 2 * ((q - 1) / 2) :=
      (Nat.mul_div_cancel' (h2 q hq)).symm
    have hq4 : q % 4 = 1 := by omega
    exact Or.inr (Or.inr ⟨q, hq, hq4⟩)
  · -- w odd
    have hallq4 : ∀ q ∈ m.primeFactors, q % 4 = 3 := by
      intro q hq
      have hoddq : ((q - 1) / 2) % 2 = 1 := by
        by_contra hc'
        push_neg at hc'
        have h2w : 2 ∣ ∏ r ∈ m.primeFactors, (r - 1) / 2 :=
          Nat.dvd_trans (Nat.dvd_of_mod_eq_zero (by omega))
            (Finset.dvd_prod_of_mem (fun r => (r - 1) / 2) hq)
        have hz : (∏ r ∈ m.primeFactors, (r - 1) / 2) % 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp h2w
        omega
      have hdiv : q - 1 = 2 * ((q - 1) / 2) := (Nat.mul_div_cancel' (h2 q hq)).symm
      omega
    -- s parity split
    have hsp : s % 2 = 0 ∨ s % 2 = 1 := by omega
    rcases hsp with hse | hso
    · -- s even: 5*s+1 odd, so omega = 98 exactly
      have hle : m.primeFactors.card ≤ 98 := by
        by_contra hcon
        have h99 : 99 ≤ m.primeFactors.card := by omega
        have h101 : 2 ^ 101 ∣ 2 ^ (m.primeFactors.card + 2) := Nat.pow_dvd_pow 2 (by omega)
        have e2c : (2 : ℕ) ^ (m.primeFactors.card + 2) = 2 ^ m.primeFactors.card * 4 := by
          rw [pow_add]; ring
        have h101' : 2 ^ 101 ∣ 12 * (2 ^ m.primeFactors.card * ∏ q ∈ m.primeFactors, (q - 1) / 2) :=
          Nat.dvd_trans h101 ⟨3 * ∏ q ∈ m.primeFactors, (q - 1) / 2, by
            rw [e2c]; ring⟩
        rw [heq3] at h101'
        have e101 : (2 : ℕ) ^ 101 = 2 ^ 100 * 2 := by norm_num
        rw [e101] at h101'
        have h2v : 2 ∣ 5 * s + 1 :=
          (Nat.mul_dvd_mul_iff_left (by norm_num : (2 : ℕ) ^ 100 ≠ 0)).mp h101'
        have hzv : (5 * s + 1) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2v
        have hvodd : (5 * s + 1) % 2 = 1 := by omega
        omega
      have hge : 98 ≤ m.primeFactors.card := by
        by_contra hcon
        have h97 : m.primeFactors.card ≤ 97 := by omega
        have h1 : 12 * (2 ^ m.primeFactors.card * ∏ q ∈ m.primeFactors, (q - 1) / 2)
            = 2 ^ (m.primeFactors.card + 2) * (3 * ∏ q ∈ m.primeFactors, (q - 1) / 2) := by
          rw [pow_add]; ring
        rw [h1] at heq3
        have h2 : (2 : ℕ) ^ (m.primeFactors.card + 2) * 2 ^ (98 - m.primeFactors.card)
            = 2 ^ 100 := by
          rw [← pow_add]
          congr 1
          omega
        rw [← h2, mul_assoc] at heq3
        have hc3 : 3 * ∏ q ∈ m.primeFactors, (q - 1) / 2
            = 2 ^ (98 - m.primeFactors.card) * (5 * s + 1) :=
          Nat.mul_left_cancel (by norm_num : 0 < 2 ^ (m.primeFactors.card + 2)) heq3
        have h2d : 2 ∣ 2 ^ (98 - m.primeFactors.card) * (5 * s + 1) :=
          ⟨2 ^ (97 - m.primeFactors.card) * (5 * s + 1), by
            have e : 98 - m.primeFactors.card = (97 - m.primeFactors.card) + 1 := by omega
            rw [e, pow_succ]; ring⟩
        have h23 : 2 ∣ 3 * ∏ q ∈ m.primeFactors, (q - 1) / 2 := by
          rw [hc3]
          exact h2d
        have h2w : 2 ∣ ∏ q ∈ m.primeFactors, (q - 1) / 2 := by
          rcases ((Nat.prime_iff.mp Nat.prime_two).dvd_mul.mp h23) with h23' | h23''
          · rcases h23' with ⟨k, hk⟩
            omega
          · exact h23''
        have hz : (∏ q ∈ m.primeFactors, (q - 1) / 2) % 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp h2w
        omega
      have h98 : m.primeFactors.card = 98 := by omega
      exact Or.inl ⟨h98, hse, hallq4⟩
    · -- s odd: 2 | 5*s+1, so w odd forces omega >= 99
      have h2v : 2 ∣ 5 * s + 1 := by omega
      obtain ⟨v1, hv1⟩ := h2v
      have hge : 99 ≤ m.primeFactors.card := by
        by_contra hcon
        have h98 : m.primeFactors.card ≤ 98 := by omega
        have e0 : 2 ^ 100 * (5 * s + 1) = 2 ^ 101 * v1 := by
          rw [hv1]
          ring
        rw [e0] at heq3
        have h1 : 12 * (2 ^ m.primeFactors.card * ∏ q ∈ m.primeFactors, (q - 1) / 2)
            = 2 ^ (m.primeFactors.card + 2) * (3 * ∏ q ∈ m.primeFactors, (q - 1) / 2) := by
          rw [pow_add]; ring
        rw [h1] at heq3
        have h2 : (2 : ℕ) ^ (m.primeFactors.card + 2) * 2 ^ (99 - m.primeFactors.card)
            = 2 ^ 101 := by
          rw [← pow_add]
          congr 1
          omega
        rw [← h2, mul_assoc] at heq3
        have hc3 : 3 * ∏ q ∈ m.primeFactors, (q - 1) / 2
            = 2 ^ (99 - m.primeFactors.card) * v1 :=
          Nat.mul_left_cancel (by norm_num : 0 < 2 ^ (m.primeFactors.card + 2)) heq3
        have h2d : 2 ∣ 2 ^ (99 - m.primeFactors.card) * v1 :=
          ⟨2 ^ (98 - m.primeFactors.card) * v1, by
            have e : 99 - m.primeFactors.card = (98 - m.primeFactors.card) + 1 := by omega
            rw [e, pow_succ]; ring⟩
        have h23 : 2 ∣ 3 * ∏ q ∈ m.primeFactors, (q - 1) / 2 := by
          rw [hc3]
          exact h2d
        have h2w : 2 ∣ ∏ q ∈ m.primeFactors, (q - 1) / 2 := by
          rcases ((Nat.prime_iff.mp Nat.prime_two).dvd_mul.mp h23) with h23' | h23''
          · rcases h23' with ⟨k, hk⟩
            omega
          · exact h23''
        have hz : (∏ q ∈ m.primeFactors, (q - 1) / 2) % 2 = 0 :=
          Nat.dvd_iff_mod_eq_zero.mp h2w
        omega
      exact Or.inr (Or.inl ⟨hge, hso, hallq4⟩)

-- ===================== R16 (t92): the refined support layer =====================
-- Three zero-cost sharpenings, all probe-validated in
-- r16_refine_probe_t92.lean: the mod-60 global support (case A), the
-- exact-residue witness sharpening (A': mod 60 in {17,29,53}; B: mod 20
-- in {9,13,17}), and the 2-adic phi pin phi % 2^98 = 2^97 in the
-- t = 2 mod 4 branch (from 12 phi = 2^98 (5t+4) EXACTLY, v2(5t+4) = 1,
-- 3 | 5t+4 in both cases).

/-- Every prime factor of an odd m is odd (m % 2 = 1 kills q = 2). -/
lemma factor_odd_r16 (m : ℕ) (hm2 : m % 2 = 1) (q : ℕ)
    (hq : q ∈ m.primeFactors) : q % 2 = 1 := by
  rcases (Finset.mem_primeFactors.mp hq) with ⟨hp, hdvd, _⟩
  rcases hp.eq_two_or_odd with h | h
  · exfalso
    have h2 : 2 ∣ m := by rw [← h]; exact hdvd
    omega
  · exact h

/-- Case-A global support at mod 60: the mod-15 gate + oddness leave
    exactly six residue classes. -/
lemma support_mod60_r16 (q : ℕ) (hodd : q % 2 = 1)
    (h15 : q % 15 = 2 ∨ q % 15 = 8 ∨ q % 15 = 14) :
    q % 60 = 17 ∨ q % 60 = 23 ∨ q % 60 = 29 ∨ q % 60 = 47 ∨
    q % 60 = 53 ∨ q % 60 = 59 := by omega

/-- Case-A' witness sharpening: 1 mod 4 within the support is exactly
    {17, 29, 53} mod 60. -/
lemma witness_mod60_r16 (q : ℕ) (hodd : q % 2 = 1) (h4 : q % 4 = 1)
    (h15 : q % 15 = 2 ∨ q % 15 = 8 ∨ q % 15 = 14) :
    q % 60 = 17 ∨ q % 60 = 29 ∨ q % 60 = 53 := by omega

/-- Case-B witness sharpening: 1 mod 4 + 5-free leaves {9, 13, 17} mod 20. -/
lemma witness_mod20_r16 (q : ℕ) (hodd : q % 2 = 1) (h4 : q % 4 = 1)
    (h5 : q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4) :
    q % 20 = 9 ∨ q % 20 = 13 ∨ q % 20 = 17 := by omega

/-- THE 2-ADIC PHI PIN (t92 headliner): under the equation and the wall
    decomposition, t = 2 mod 4 and 3 | 5t + 4 force phi(m) = 2^97 * odd,
    i.e. phi(m) % 2^98 = 2^97 - v2(phi) is EXACTLY 97 in that branch.
    Chain: 12 phi = 2^98 (5t+4); 5t+4 = 2s with s odd (t = 2 mod 4);
    3 phi = 2^97 s; s = 3u (3 | s from 3 | 5t+4); phi = 2^97 u; u odd
    finishes. Pattern: omega on the ground-literal decomposition +
    explicit odd/3-divisibility witnesses. -/
lemma phi_v2_pin_r16 (m t : ℕ) (heqm : 12 * m.totient = 5 * m + 1)
    (hdec : m = 2 ^ 98 * t + (2 ^ 100 - 1) / 5) (ht4 : t % 4 = 2)
    (h3s : (5 * t + 4) % 3 = 0) : m.totient % 2 ^ 98 = 2 ^ 97 := by
  have hkey : 12 * m.totient = 2 ^ 98 * (5 * t + 4) := by
    rw [hdec] at heqm
    omega
  have hso : (5 * t + 4) / 2 % 2 = 1 := by omega
  have hs3 : (5 * t + 4) / 2 % 3 = 0 := by omega
  obtain ⟨u, hu⟩ : ∃ u, (5 * t + 4) / 2 = 3 * u :=
    ⟨(5 * t + 4) / 2 / 3, by omega⟩
  have hu_odd : u % 2 = 1 := by omega
  have h3phi : 3 * m.totient = 2 ^ 97 * ((5 * t + 4) / 2) := by omega
  have hphi : m.totient = 2 ^ 97 * u := by omega
  omega

/-- 5-free-phi support at mod 5: phi % 5 = 3 forbids q = 5 mod 5 = 1
    (5 | q - 1 | phi via the squarefree Euler product) and q = 5 (5 | m).
    Case-B content - case A already has the stronger mod-15 gate. -/
lemma support_mod5_r16 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (hm2 : m % 2 = 1) (hphi5 : m.totient % 5 = 3) (h5m : ¬ 5 ∣ m)
    (q : ℕ) (hq : q ∈ m.primeFactors) :
    q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 := by
  have hphi : m.totient = ∏ p ∈ m.primeFactors, (p - 1) :=
    phi_eq_prod_pred_r16 m hm0 hsq
  have hne0 : q % 5 ≠ 0 := by
    intro h
    have h5 : 5 ∣ q := Nat.dvd_of_mod_eq_zero h
    rcases (Finset.mem_primeFactors.mp hq) with ⟨_, hdvd, _⟩
    exact h5m (dvd_trans h5 hdvd)
  have hne1 : q % 5 ≠ 1 := by
    intro h
    have h5 : 5 ∣ q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have h5' : 5 ∣ ∏ p ∈ m.primeFactors, (p - 1) :=
      Finset.dvd_prod_of_mem (fun p => p - 1) hq
    have h5phi : 5 ∣ m.totient := by rw [hphi]; exact h5'
    omega
  have hlt : q % 5 < 5 := Nat.mod_lt q (by norm_num)
  omega

/-- H1r16: CASE A' child (m % 9 = 4 → False), fully packaged. R16 (t92)
    refines the package at zero cost for the child: (1) BOTH 1-mod-4
    witnesses sharpen to `q % 60 ∈ {17, 29, 53}` (mod-15 support +
    oddness, witness_mod60_r16); (2) the global factor support lands on
    the exact 6-residue set `q % 60 ∈ {17, 23, 29, 47, 53, 59}`;
    (3) NEW 2-adic pin: `t % 4 = 2 → phi(m) % 2^98 = 2^97` - from
    12 phi(m) = 5m + 1 = 2^98 (5t + 4) exactly, so v2(phi) = 97 +
    v2(5t+4) = 97 in that branch (phi_v2_pin_r16). Every new premise is
    derived in situ by the wire; the child pays nothing. -/
-- ===================== R14 content: the mod-9 affine bijection =====================

/-- R14 key literal: 2 ^ 98 mod 9 = 4. PROBE LESSON: prove with norm_num,
    NOT decide - decide times out on 2^98/2^100-scale literals (t87). -/
theorem pin9_mod_r16 : 2 ^ 98 % 9 = 4 := by norm_num

/-- R14 key literal: the 2^98-pin (2 ^ 100 - 1) / 5 is 3 mod 9. -/
theorem pinP_mod9_r16 : (2 ^ 100 - 1) / 5 % 9 = 3 := by norm_num

/-- R14 compatibility A: m = 2^98 * t + pin and m = 1 mod 9 force t = 4 mod 9.
    Pattern: congrArg mod-9 puts the big mod-expression on the LEFT so the
    add_mod/mul_mod rewrites land there, then omega (t87 probe r4). -/
theorem mod9_compat_A_r16 (m t : ℕ)
    (hdecomp : m = 2 ^ 98 * t + (2 ^ 100 - 1) / 5) (h : m % 9 = 1) :
    t % 9 = 4 := by
  have hc : (2 ^ 98 * t + (2 ^ 100 - 1) / 5) % 9 = m % 9 :=
    (congrArg (fun k => k % 9) hdecomp).symm
  rw [Nat.add_mod, Nat.mul_mod, pin9_mod_r16, pinP_mod9_r16, h] at hc
  omega

/-- R14 compatibility A': m = 4 mod 9 forces t = 7 mod 9. -/
theorem mod9_compat_A2_r16 (m t : ℕ)
    (hdecomp : m = 2 ^ 98 * t + (2 ^ 100 - 1) / 5) (h : m % 9 = 4) :
    t % 9 = 7 := by
  have hc : (2 ^ 98 * t + (2 ^ 100 - 1) / 5) % 9 = m % 9 :=
    (congrArg (fun k => k % 9) hdecomp).symm
  rw [Nat.add_mod, Nat.mul_mod, pin9_mod_r16, pinP_mod9_r16, h] at hc
  omega

/-- R14 compatibility B: m = 7 mod 9 forces t = 1 mod 9 - the new free
    pin for the case-B child (H2r16). -/
theorem mod9_compat_B_r16 (m t : ℕ)
    (hdecomp : m = 2 ^ 98 * t + (2 ^ 100 - 1) / 5) (h : m % 9 = 7) :
    t % 9 = 1 := by
  have hc : (2 ^ 98 * t + (2 ^ 100 - 1) / 5) % 9 = m % 9 :=
    (congrArg (fun k => k % 9) hdecomp).symm
  rw [Nat.add_mod, Nat.mul_mod, pin9_mod_r16, pinP_mod9_r16, h] at hc
  omega

-- ===================== R14 content: CRT-fused t-pins =====================

/-- R14: the point of this layer. R10 pinned t mod 9 per case; the R8/R9
    packages pinned t mod 12 per t%4-branch. CRT-fusing the two gives the
    EXACT residue of t mod 36 (mod 18 in the odd branch) for every case -
    strictly finer, and it costs the child nothing: each pin is omega on
    the two congruence facts already in the package. Equivalently, the
    wall factor 5*t + 4 is pinned mod 180 (mod 90 in the odd branch):
      case A  (t = 4 mod 9): 5t+4 = 69 (mod 90) / 114 (mod 180) / 24 (mod 180)
      case A' (t = 7 mod 9): 5t+4 = 39 (mod 90) / 174 (mod 180) / 84 (mod 180)
      case B  (t = 1 mod 9): 5t+4 = 9 (mod 90) / 54 (mod 180) / 144 (mod 180)
    Consistency with the existing t%12 pins (10 / 4) is checked by the
    generation pre-script (t88): every fused residue reduces correctly. -/
lemma crtfuse_A_odd_r16 (t : ℕ) (h9 : t % 9 = 4) (h2 : t % 2 = 1) :
    t % 18 = 13 := by omega

lemma crtfuse_A_m42_r16 (t : ℕ) (h9 : t % 9 = 4) (h4 : t % 4 = 2) :
    t % 36 = 22 := by omega

lemma crtfuse_A_m40_r16 (t : ℕ) (h9 : t % 9 = 4) (h4 : t % 4 = 0) :
    t % 36 = 4 := by omega

lemma crtfuse_A2_odd_r16 (t : ℕ) (h9 : t % 9 = 7) (h2 : t % 2 = 1) :
    t % 18 = 7 := by omega

lemma crtfuse_A2_m42_r16 (t : ℕ) (h9 : t % 9 = 7) (h4 : t % 4 = 2) :
    t % 36 = 34 := by omega

lemma crtfuse_A2_m40_r16 (t : ℕ) (h9 : t % 9 = 7) (h4 : t % 4 = 0) :
    t % 36 = 16 := by omega

lemma crtfuse_B_odd_r16 (t : ℕ) (h9 : t % 9 = 1) (h2 : t % 2 = 1) :
    t % 18 = 1 := by omega

lemma crtfuse_B_m42_r16 (t : ℕ) (h9 : t % 9 = 1) (h4 : t % 4 = 2) :
    t % 36 = 10 := by omega

lemma crtfuse_B_m40_r16 (t : ℕ) (h9 : t % 9 = 1) (h4 : t % 4 = 0) :
    t % 36 = 28 := by omega

-- ===================== R14 (t89): the 5-adic layer =====================
-- Source of the arithmetic: ord_125(2) = 100 (exact integer
-- pre-checks, t89): 2^100 = 1 mod 125, hence 125 | 2^100 - 1 and
-- pin = (2^100 - 1) / 5 = 0 mod 25. All four lemmas below are new
-- content of R14; everything they consume is kernel-proven above.

/-- The wall pin vanishes mod 25: (2^100 - 1) / 5 = 0 mod 25, because
    2^100 = 1 mod 125 (ord_125(2) = 100). -/
lemma pin_mod25_r16 : (2 ^ 100 - 1) / 5 % 25 = 0 := by norm_num

/-- 2 ^ 98 mod 25 = 19 (ord_25(2) = 20; 98 = 4 * 20 + 18 and
    2 ^ 18 = 19 mod 25). -/
lemma two_pow_98_mod25_r16 : 2 ^ 98 % 25 = 19 := by norm_num

/-- m mod 5 read directly off the decomposition: m = 4 * t mod 5. -/
lemma m_mod5_r16 (m t : ℕ)
    (hdecomp : m = 2 ^ 98 * t + (2 ^ 100 - 1) / 5) :
    m % 5 = (4 * (t % 5)) % 5 := by
  have h1 : m % 5 = (2 ^ 98 * t + (2 ^ 100 - 1) / 5) % 5 := by
    rw [hdecomp]
  rw [Nat.add_mod, Nat.mul_mod] at h1
  norm_num at h1
  omega

/-- The 5-adic pin: 5 free of m forces 5 free of t = m / 2^98. -/
lemma t_not_dvd5_r16 (m t : ℕ)
    (hdecomp : m = 2 ^ 98 * t + (2 ^ 100 - 1) / 5) (h5 : ¬ 5 ∣ m) :
    ¬ 5 ∣ t := by
  have h1 : m % 5 = (2 ^ 98 * t + (2 ^ 100 - 1) / 5) % 5 := by
    rw [hdecomp]
  rw [Nat.add_mod, Nat.mul_mod] at h1
  norm_num at h1
  omega

/-- The equation mod 5: 12 * phi(m) = 5m + 1 forces phi(m) = 3 mod 5
    (2 * 3 = 1 in Z/5, unique solution). -/
lemma totient_mod5_r16 (m : ℕ) (heqm : 12 * m.totient = 5 * m + 1) :
    m.totient % 5 = 3 := by
  have h1 : (12 * m.totient) % 5 = (5 * m + 1) % 5 := by
    rw [heqm]
  rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod] at h1
  norm_num at h1
  omega

-- ===================== R14 (t90): the phi-mod-3 layer =====================
-- Source of the arithmetic (t90 Python pre-checks, 0 failures): the
-- mod-9 consistency table for 12*phi = 5*m+1 (m % 9 = 1 / 4 / 7 forces
-- phi % 3 = 2 / 1 / 0, all other m % 9 impossible); the case-A
-- structure (all prime factors 2 mod 3) forces phi = 1 mod 3 as a
-- product of (q - 1) factors each 1 mod 3. The m % 9 = 1 row is
-- INCONSISTENT: the first partial kill of the chain.

/-- R14 structural pin: in case A, phi(m) = 1 mod 3 - every factor
    q - 1 of the squarefree totient product is 1 mod 3. Pattern:
    Nat.ModEq.prod_one (probe-validated t90). -/
lemma phi_mod3_struct_r16 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (hst : ∀ p ∈ m.primeFactors, p % 3 = 2) : m.totient % 3 = 1 := by
  have hphi : m.totient = ∏ p ∈ m.primeFactors, (p - 1) :=
    phi_eq_prod_pred_r16 m hm0 hsq
  rw [hphi]
  have hme : (∏ p ∈ m.primeFactors, (p - 1)) ≡ 1 [MOD 3] :=
    Nat.ModEq.prod_one (fun p hp => by
      have h := hst p hp
      show (p - 1) % 3 = 1 % 3
      omega)
  exact hme

/-- R14 equation pin A1: m % 9 = 1 forces phi(m) = 2 mod 3.
    Pattern: the R10-R12 congrArg/rw-order/omega lesson verbatim. -/
lemma phi_mod3_eq_A1_r16 (m : ℕ) (heqm : 12 * m.totient = 5 * m + 1)
    (hm9 : m % 9 = 1) : m.totient % 3 = 2 := by
  omega  -- t90 r2 fix: the mul_mod/add_mod rw-chain NORMALIZES AWAY the
         -- literal `m % 9` pattern (goal shows (5*m) % 9), so `rw [..., hm9]`
         -- fails - probe error class. omega takes heqm + hm9 directly with
         -- m.totient as an opaque atom (12t = 45k+6 -> t = 2 mod 3).

/-- R14 equation pin A': m % 9 = 4 forces phi(m) = 1 mod 3 - CONSISTENT
    with the structure pin, so the A1 kill is exact, not an artifact. -/
lemma phi_mod3_eq_A2_r16 (m : ℕ) (heqm : 12 * m.totient = 5 * m + 1)
    (hm9 : m % 9 = 4) : m.totient % 3 = 1 := by
  omega  -- t90 r2 fix (see A1)

/-- R14 equation pin B: m % 9 = 7 forces phi(m) = 0 mod 3 - consistent
    with the case-B witness q = 1 mod 3 (3 | q - 1 | phi). -/
lemma phi_mod3_eq_B_r16 (m : ℕ) (heqm : 12 * m.totient = 5 * m + 1)
    (hm9 : m % 9 = 7) : m.totient % 3 = 0 := by
  omega  -- t90 r2 fix (see A1)

/-- THE KILL of R14: under the case-A structure, m % 9 = 1 is impossible.
    Structure says phi = 1 mod 3; the equation says phi = 2 mod 3. -/
lemma caseA1_dead_r16 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heqm : 12 * m.totient = 5 * m + 1) (hm9 : m % 9 = 1)
    (hst : ∀ p ∈ m.primeFactors, p % 3 = 2) : False := by
  have h1 := phi_mod3_struct_r16 m hm0 hsq hst
  have h2 := phi_mod3_eq_A1_r16 m heqm hm9
  omega

/-- R14 parity pin (free, unconditional in case A): the number of prime
    factors is EVEN. m = prod q = 2^card mod 3 and m % 3 = 1.
    Pattern: Nat.prod_primeFactors_of_squarefree + Nat.ModEq.prod +
    Finset.prod_const, then pow-parity via Nat.ModEq.pow with
    4 = 1 [MOD 3] (probe-validated t90). -/
lemma card_even_r16 (m : ℕ) (hsq : Squarefree m)
    (hst : ∀ p ∈ m.primeFactors, p % 3 = 2) (hm3 : m % 3 = 1) :
    m.primeFactors.card % 2 = 0 := by
  have hpm : ∏ p ∈ m.primeFactors, p = m :=
    Nat.prod_primeFactors_of_squarefree hsq
  have hme : (∏ p ∈ m.primeFactors, p) ≡ (∏ _x ∈ m.primeFactors, (2:ℕ)) [MOD 3] :=
    Nat.ModEq.prod (fun p hp => by
      have h := hst p hp
      show p % 3 = 2 % 3
      omega)
  rw [Finset.prod_const, hpm] at hme
  have h2 : m % 3 = (2 ^ m.primeFactors.card) % 3 := hme
  rw [hm3] at h2
  by_contra hodd
  have hodd' : m.primeFactors.card % 2 = 1 := by omega
  obtain ⟨k, hk⟩ : ∃ k, m.primeFactors.card = 2 * k + 1 :=
    ⟨m.primeFactors.card / 2, by omega⟩
  have hpow : (2:ℕ) ^ (2 * k + 1) % 3 = 2 := by
    have h4 : (4:ℕ) ≡ 1 [MOD 3] := by decide
    have h4k : (4:ℕ) ^ k ≡ 1 [MOD 3] := by simpa using h4.pow k
    have h2k : (4:ℕ) ^ k * 2 ≡ 1 * 2 [MOD 3] := h4k.mul_right 2
    have e : (2:ℕ) ^ (2 * k + 1) = 4 ^ k * 2 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [e]
    exact h2k
  rw [hk] at h2
  omega

-- ===================== R14 (t91): the mod-4 product-parity layer =====================

/-- R14: m % 96 = 19 pins m = 3 mod 4 (19 = 16 + 3). -/
lemma m4_eq_3_r16 (m : ℕ) (hg1 : m % 96 = 19) : m % 4 = 3 := by omega

/-- R14 KILL ENGINE: if every prime factor is 3 mod 4 and the card is
    EVEN, then m = 1 mod 4 (3^(2k) = 9^k = 1 mod 4). Combined with
    m4_eq_3_r16 this kills every even-card all-3-mod-4 structure claim.
    Pattern: the card_even_r13 template (Nat.prod_primeFactors_of_
    squarefree + Nat.ModEq.prod + Finset.prod_const); t91 lesson:
    ModEq.pow yields `9^k ≡ 1^k`, normalize with one_pow before
    reading residues. Probe-validated: r16_mod4_probe_t91.lean r2. -/
lemma mod4_of_all3_even_r16 (m : ℕ) (hsq : Squarefree m)
    (hcard : m.primeFactors.card % 2 = 0)
    (hall : ∀ q ∈ m.primeFactors, q % 4 = 3) : m % 4 = 1 := by
  have hpm : ∏ p ∈ m.primeFactors, p = m :=
    Nat.prod_primeFactors_of_squarefree hsq
  have hme : (∏ p ∈ m.primeFactors, p) ≡
      (∏ _x ∈ m.primeFactors, (3:ℕ)) [MOD 4] :=
    Nat.ModEq.prod (fun q hq => by
      have h := hall q hq
      show q % 4 = 3 % 4
      omega)
  rw [Finset.prod_const, hpm] at hme
  have h2 : m % 4 = (3 ^ m.primeFactors.card) % 4 := hme
  obtain ⟨k, hk⟩ : ∃ k, m.primeFactors.card = 2 * k :=
    ⟨m.primeFactors.card / 2, by omega⟩
  have hpow : (3:ℕ) ^ (2 * k) % 4 = 1 := by
    have e : (3:ℕ) ^ (2 * k) = 9 ^ k := by
      rw [Nat.pow_mul]
    rw [e]
    have h9 : (9:ℕ) ≡ 1 [MOD 4] := by native_decide
    have h' : (9:ℕ) ^ k ≡ 1 [MOD 4] := by
      have hh := h9.pow k
      rwa [one_pow] at hh
    have : (9:ℕ) ^ k % 4 = 1 % 4 := h'
    omega
  rw [hk] at h2
  omega

/-- R14: the t-odd branch is DEAD - hg1 (m % 96 = 19) forces m = 3 mod 4,
    while the odd-t structure claim (card = 96, all factors 3 mod 4)
    forces m = 1 mod 4. Kills the branch in BOTH children, every case. -/
lemma t_odd_dead_r16 (m t : ℕ) (hg1 : m % 96 = 19) (hsq : Squarefree m)
    (hstr : t % 2 = 1 →
      m.primeFactors.card = 96 ∧ ∀ q ∈ m.primeFactors, q % 4 = 3) :
    t % 2 = 1 → False := by
  intro ht
  obtain ⟨hc, hall⟩ := hstr ht
  have hm41 : m % 4 = 1 := mod4_of_all3_even_r16 m hsq (by omega) hall
  have hm43 : m % 4 = 3 := m4_eq_3_r16 m hg1
  omega

/-- R14 fused pins: t = 7 mod 9 + even → t = 16 mod 18 (case A');
    t = 1 mod 9 + even → t = 10 mod 18 (case B). -/
lemma fuse_A2_even_r16 (t : ℕ) (h9 : t % 9 = 7) (he : t % 2 = 0) :
    t % 18 = 16 := by omega

lemma fuse_B_even_r16 (t : ℕ) (h9 : t % 9 = 1) (he : t % 2 = 0) :
    t % 18 = 10 := by omega

-- ===================== R16 (t93): the case-B 3-adic layer =====================

/-- R16: product split over the filter/complement of (q % 3 = 2)
    (probe P3, t93 r2: ext+simp leaves the propositional skeleton -
    finish with tauto). -/
lemma prod_split_r16 (s : Finset ℕ) :
    (∏ p ∈ s.filter (fun q => q % 3 = 2), p) *
      (∏ p ∈ s.filter (fun q => ¬ q % 3 = 2), p) = ∏ p ∈ s, p := by
  have hun : s.filter (fun q => q % 3 = 2) ∪
      s.filter (fun q => ¬ q % 3 = 2) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hdis : Disjoint (s.filter (fun q => q % 3 = 2))
      (s.filter (fun q => ¬ q % 3 = 2)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_filter.mp hx').2 (Finset.mem_filter.mp hx).2
  rw [← Finset.prod_union hdis, hun]

/-- R16: 2^k % 3 = 1 -> k even (the card_even_r16 odd-case engine,
    probe P5). -/
lemma two_pow_mod3_even_r16 (k : ℕ) (h : 2 ^ k % 3 = 1) : k % 2 = 0 := by
  by_contra hodd
  have hodd' : k % 2 = 1 := by omega
  obtain ⟨j, hj⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  have hpow : (2:ℕ) ^ (2 * j + 1) % 3 = 2 := by
    have h4 : (4:ℕ) ≡ 1 [MOD 3] := by decide
    have h4j : (4:ℕ) ^ j ≡ 1 [MOD 3] := by simpa using h4.pow j
    have h2j : (4:ℕ) ^ j * 2 ≡ 1 * 2 [MOD 3] := h4j.mul_right 2
    have e : (2:ℕ) ^ (2 * j + 1) = 4 ^ j * 2 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [e]
    exact h2j
  rw [hj] at h
  omega

/-- R16: a prime factor of m is never 3 when 3 does not divide m. -/
lemma factor_ne_three_r16 (m : ℕ) (h3m : ¬ 3 ∣ m) (q : ℕ)
    (hq : q ∈ m.primeFactors) : q ≠ 3 := by
  intro hz
  have hd : 3 ∣ m := by
    rw [← hz]
    exact Nat.dvd_of_mem_primeFactors hq
  exact h3m hd

/-- R16: B 3-adic witness pinned mod 60 (probe P1; t93 r1 lesson:
    omega needs POSITIVE disjunctive inputs - the negated q % 5 != 1
    hypothesis kills it). -/
lemma witness_mod60_B_r16 (q : ℕ) (hodd : q % 2 = 1)
    (h15 : q % 15 = 4 ∨ q % 15 = 7 ∨ q % 15 = 13) :
    q % 60 = 7 ∨ q % 60 = 13 ∨ q % 60 = 19 ∨ q % 60 = 37 ∨
    q % 60 = 43 ∨ q % 60 = 49 := by omega

/-- R16: t = 2 mod 4 branch (all factors 3 mod 4): the 3-adic witness
    sharpens to {7, 19, 43} (probe P2). -/
lemma witness_mod60_B_t42_r16 (q : ℕ) (hodd : q % 2 = 1)
    (h15 : q % 15 = 4 ∨ q % 15 = 7 ∨ q % 15 = 13) (h4 : q % 4 = 3) :
    q % 60 = 7 ∨ q % 60 = 19 ∨ q % 60 = 43 := by omega

/-- R16 THE PARITY LAW (probe P4, the turn's new machinery): m
    squarefree with m = 1 mod 3 and no factor equal to 3 -> the
    number of prime factors q = 2 mod 3 is EVEN. Split the Euler
    product over the filter/complement, each half is constant mod 3,
    combine to m = 2^k mod 3, and the odd engine forces k even.
    t93 r2/r3 lessons: ascribed typed have BEFORE Nat.ModEq.prod;
    NEVER `rw [<- hsplit] at h` (rewrites inside m.primeFactors) -
    go goal-directed or forward; (Finset.mem_filter.mp hp).1 for
    the membership (mem_of_mem_filter misresolves). -/
lemma parity_B_r16 (m : ℕ) (hsq : Squarefree m) (hmg : m % 3 = 1)
    (hne3 : ∀ q ∈ m.primeFactors, q ≠ 3) :
    (m.primeFactors.filter (fun q => q % 3 = 2)).card % 2 = 0 := by
  have hpm : ∏ p ∈ m.primeFactors, p = m :=
    Nat.prod_primeFactors_of_squarefree hsq
  have hsplit : (∏ p ∈ m.primeFactors.filter (fun q => q % 3 = 2), p) *
      (∏ p ∈ m.primeFactors.filter (fun q => ¬ q % 3 = 2), p) = m := by
    rw [prod_split_r16]; exact hpm
  have hme2 : (∏ p ∈ m.primeFactors.filter (fun q => q % 3 = 2), p) ≡
      (∏ _x ∈ m.primeFactors.filter (fun q => q % 3 = 2), (2:ℕ)) [MOD 3] :=
    Nat.ModEq.prod (fun p hp => by
      have h2 := (Finset.mem_filter.mp hp).2
      show p % 3 = 2 % 3
      omega)
  rw [Finset.prod_const] at hme2
  have hme1 : (∏ p ∈ m.primeFactors.filter (fun q => ¬ q % 3 = 2), p) ≡
      (∏ _x ∈ m.primeFactors.filter (fun q => ¬ q % 3 = 2), (1:ℕ)) [MOD 3] :=
    Nat.ModEq.prod (fun p hp => by
      have hq := (Finset.mem_filter.mp hp).2
      have hm := (Finset.mem_filter.mp hp).1
      have hne := hne3 p hm
      have hpr := Nat.prime_of_mem_primeFactors hm
      have hq3 : p % 3 ≠ 0 := by
        intro h0
        have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        rcases (Nat.dvd_prime hpr).mp hd with h1 | h1
        · omega
        · omega
      show p % 3 = 1 % 3
      omega)
  rw [Finset.prod_const, one_pow] at hme1
  have e1 : (2:ℕ) ^ (m.primeFactors.filter (fun q => q % 3 = 2)).card * 1 =
      (2:ℕ) ^ (m.primeFactors.filter (fun q => q % 3 = 2)).card := Nat.mul_one _
  have hcomb : m ≡ (2:ℕ) ^ (m.primeFactors.filter (fun q => q % 3 = 2)).card
      [MOD 3] := by
    have h := hme2.mul hme1
    rw [e1] at h
    rw [hsplit] at h
    exact h
  have h2 : m % 3 = (2 ^ (m.primeFactors.filter (fun q => q % 3 = 2)).card) % 3 :=
    hcomb
  rw [hmg] at h2
  exact two_pow_mod3_even_r16 _ h2.symm

def H1r16 : Prop :=
  ∀ m : ℕ, 12 * m.totient = 5 * m + 1 → Squarefree m → m % 2 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 96 ≤ m.primeFactors.card → m % 96 = 19 →
    (∀ q ∈ m.primeFactors, q % 5 ≠ 1) →
    (∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p ≠ q → ¬ p ∣ q - 1) →
    (∀ q ∈ m.primeFactors, q % 3 = 2) →
    (∀ q ∈ m.primeFactors, q % 15 = 2 ∨ q % 15 = 8 ∨ q % 15 = 14) →
    (∀ q ∈ m.primeFactors, q ≠ 2) →
    m % 2 ^ 98 = (2 ^ 100 - 1) / 5 →
    1 ≤ m / 2 ^ 98 →
    m / 2 ^ 98 % 3 = 1 →
    m / 2 ^ 98 % 2 = 0 →
    (m / 2 ^ 98 % 4 = 2 →
      m.primeFactors.card = 96 ∧ ∃ q ∈ m.primeFactors,
        q % 60 = 17 ∨ q % 60 = 29 ∨ q % 60 = 53) →
    (m / 2 ^ 98 % 4 = 2 → m / 2 ^ 98 % 12 = 10) →
    (m / 2 ^ 98 % 4 = 2 → m.totient % 2 ^ 98 = 2 ^ 97) →
    (m / 2 ^ 98 % 4 = 0 → ∃ q ∈ m.primeFactors,
        q % 60 = 17 ∨ q % 60 = 29 ∨ q % 60 = 53) →
    (m / 2 ^ 98 % 4 = 0 → m / 2 ^ 98 % 12 = 4) →
    (∀ q ∈ m.primeFactors, q % 60 = 17 ∨ q % 60 = 23 ∨ q % 60 = 29 ∨
      q % 60 = 47 ∨ q % 60 = 53 ∨ q % 60 = 59) →
    (m % 9 = 4 → m / 2 ^ 98 % 9 = 7) →
    m / 2 ^ 98 % 18 = 16 →
    ¬ 5 ∣ m / 2 ^ 98 →
    m.totient % 5 = 3 →
    m.totient % 3 = 1 →
    m.primeFactors.card % 2 = 0 →
    m % 9 = 4 → False

/-- H2r16: CASE B child (m % 9 = 7 → False), fully packaged. R16 (t93):
    the 3-adic witness premise is REPLACED by its strict strengthening
    `q % 60 ∈ {7, 13, 19, 37, 43, 49}` (witness_mod60_B_r16); two new
    premises join - the PARITY LAW (filter card even, parity_B_r16)
    and the t42/card97 sharpening to `q % 60 ∈ {7, 19, 43}`
    (witness_mod60_B_t42_r16). H1r16 is unchanged from R15. -/
def H2r16 : Prop :=
  ∀ m : ℕ, 12 * m.totient = 5 * m + 1 → Squarefree m → m % 2 = 1 →
    ¬ 3 ∣ m → ¬ 5 ∣ m → 96 ≤ m.primeFactors.card → m % 96 = 19 →
    (∀ q ∈ m.primeFactors, q % 5 ≠ 1) →
    (∀ p ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p ≠ q → ¬ p ∣ q - 1) →
    (∃ q ∈ m.primeFactors,
      q % 60 = 7 ∨ q % 60 = 13 ∨ q % 60 = 19 ∨ q % 60 = 37 ∨
      q % 60 = 43 ∨ q % 60 = 49) →
    m % 2 ^ 98 = (2 ^ 100 - 1) / 5 →
    1 ≤ m / 2 ^ 98 →
    m / 2 ^ 98 % 3 = 1 →
    m / 2 ^ 98 % 2 = 0 →
    (m / 2 ^ 98 % 4 = 2 →
      (m.primeFactors.card = 97 ∧ ∀ q ∈ m.primeFactors, q % 4 = 3) ∨
      (m.primeFactors.card = 96 ∧ ∃ q ∈ m.primeFactors,
        q % 20 = 9 ∨ q % 20 = 13 ∨ q % 20 = 17)) →
    (m / 2 ^ 98 % 4 = 2 → m / 2 ^ 98 % 12 = 10) →
    (m / 2 ^ 98 % 4 = 2 → m.totient % 2 ^ 98 = 2 ^ 97) →
    (m / 2 ^ 98 % 4 = 0 →
      (99 ≤ m.primeFactors.card ∧ (m / 2 ^ 98) / 4 % 2 = 1 ∧
        ∀ q ∈ m.primeFactors, q % 4 = 3) ∨
      (∃ q ∈ m.primeFactors,
        q % 20 = 9 ∨ q % 20 = 13 ∨ q % 20 = 17)) →
    (m / 2 ^ 98 % 4 = 0 → m / 2 ^ 98 % 12 = 4) →
    (∀ q ∈ m.primeFactors, q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4) →
    (m % 9 = 7 → m / 2 ^ 98 % 9 = 1) →
    m / 2 ^ 98 % 18 = 10 →
    ¬ 5 ∣ m / 2 ^ 98 →
    m.totient % 5 = 3 →
    (m % 9 = 7 → m.totient % 3 = 0) →
    (m.primeFactors.filter (fun q => q % 3 = 2)).card % 2 = 0 →
    (m / 2 ^ 98 % 4 = 2 → m.primeFactors.card = 97 →
      ∃ q ∈ m.primeFactors, q % 60 = 7 ∨ q % 60 = 19 ∨ q % 60 = 43) →
    m % 9 = 7 → False

theorem main : H1r16 → H2r16 → OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1.H2 :=
  fun h1 h2 p hp hsq h3 hcard h96 h5 h97 heq => by
    set m := (p - 2) / 5 with hmdef
    obtain ⟨hodd, hsqm, h3m, h5n, hbig, heqm⟩ :=
      bridge_m_world_r16 p m hp hsq h3 h96 h5 h97 heq hmdef
    have hp2 : 2 ≤ p := hp.one_lt
    have hp5m2 : p = 5 * m + 2 := by
      have h5m : p - 2 = 5 * m := by
        rw [hmdef]
        exact (Nat.mul_div_cancel' h5).symm
      omega
    have hg1 : m % 96 = 19 := g1_residue_r16 p m h96 hp5m2
    have hm0 : m ≠ 0 := by
      intro hz
      rw [hz] at heqm
      omega
    -- the two shaping gates, supplied by the kernel-proven copies above
    -- (RESTORED t90: the R7->R8 generation dropped these blocks; g8/g9 were
    -- undefined identifiers in every call site of `main`):
    have g8 : ∀ q ∈ m.primeFactors, q % 5 ≠ 1 := by
      intro q hq hq1
      exact l5_no_factor_one_mod5_r16 m hm0 hsqm heqm q hq hq1
    have g9 : ∀ p' ∈ m.primeFactors, ∀ q ∈ m.primeFactors, p' ≠ q → ¬ p' ∣ q - 1 := by
      intro p' hp' q hq hne hdvd
      exact l1_pair_kill_m_r16 m hm0 hsqm heqm p' q hp' hq hne hdvd
    -- 2-adic pin (R6), derived in situ:
    have hpins : m % 2 ^ 98 = (2 ^ 100 - 1) / 5 :=
      pin_mod_2pow98_r16 m (two_pow_98_dvd_r16 m hm0 hsqm hodd heqm hbig)
    -- R7 t-package, derived in situ (zero cost):
    have ht1 : 1 ≤ m / 2 ^ 98 := t_ne_zero_r16 m heqm hpins
    have ht3 : m / 2 ^ 98 % 3 = 1 := t_mod3_r16 m heqm hpins
    have hstr : m / 2 ^ 98 % 2 = 1 →
        m.primeFactors.card = 96 ∧ ∀ q ∈ m.primeFactors, q % 4 = 3 :=
      fun ht => odd_t_structure_r16 m hsqm hodd heqm hbig hpins ht
    -- R14 (t91) mod-4 product-parity kill, derived in situ (zero cost):
    -- the t-odd branch contradicts hg1 (m % 96 = 19 → m % 4 = 3):
    have ht_even : m / 2 ^ 98 % 2 = 0 :=
      fun ht => t_odd_dead_r16 m (m / 2 ^ 98) hg1 hsqm hstr ht
    -- R8 even-t1 package, derived in situ (zero cost):
    have hevt1 : m / 2 ^ 98 % 4 = 2 →
        (m.primeFactors.card = 97 ∧ ∀ q ∈ m.primeFactors, q % 4 = 3) ∨
        (m.primeFactors.card = 96 ∧ ∃ q ∈ m.primeFactors, q % 4 = 1) :=
      fun ht => even_t1_structure_r16 m hsqm hodd heqm hbig hpins ht
    have hevt12 : m / 2 ^ 98 % 4 = 2 → m / 2 ^ 98 % 12 = 10 :=
      fun ht => t_mod12_r16 (m / 2 ^ 98) ht3 ht
    -- R9 zero-t1 package, derived in situ (zero cost):
    have hevt0 : m / 2 ^ 98 % 4 = 0 →
        (m.primeFactors.card = 98 ∧ (m / 2 ^ 98) / 4 % 2 = 0 ∧
          ∀ q ∈ m.primeFactors, q % 4 = 3) ∨
        (99 ≤ m.primeFactors.card ∧ (m / 2 ^ 98) / 4 % 2 = 1 ∧
          ∀ q ∈ m.primeFactors, q % 4 = 3) ∨
        (∃ q ∈ m.primeFactors, q % 4 = 1) :=
      fun ht => zero_t_structure_r16 m hsqm hodd heqm hbig hpins ht
    have hevt12z : m / 2 ^ 98 % 4 = 0 → m / 2 ^ 98 % 12 = 4 :=
      fun ht => t_mod12_zero_r16 (m / 2 ^ 98) ht3 ht
    -- R14 mod-9 compatibility, derived in situ (zero cost):
    have hdecomp : m = 2 ^ 98 * (m / 2 ^ 98) + (2 ^ 100 - 1) / 5 := by
      have hdiv := Nat.div_add_mod m (2 ^ 98)
      rw [hpins] at hdiv
      omega
    have hc9a2 : m % 9 = 4 → m / 2 ^ 98 % 9 = 7 :=
      fun h => mod9_compat_A2_r16 m (m / 2 ^ 98) hdecomp h
    have hc9b : m % 9 = 7 → m / 2 ^ 98 % 9 = 1 :=
      fun h => mod9_compat_B_r16 m (m / 2 ^ 98) hdecomp h
    -- R14 (t91): the crtfuse odd-branch implications are GONE - the
    -- t-odd branch is dead (ht_even above); the exact fused even pins
    -- are derived per-branch (fuse_A2_even_r16 / fuse_B_even_r16).
    -- R14 5-adic pins, derived in situ (zero cost): 125 | 2^100 - 1
    -- gives pin = 0 mod 5, so m = 4*t mod 5 (m_mod5_r16), and the
    -- equation itself gives phi(m) = 3 mod 5:
    have ht5 : ¬ 5 ∣ m / 2 ^ 98 :=
      t_not_dvd5_r16 m (m / 2 ^ 98) hdecomp h5n
    have hphi5 : m.totient % 5 = 3 := totient_mod5_r16 m heqm
    -- case split (ISOLATED steps - T3A; fat-context omega in wires hits
    -- heartbeat timeouts, t79 lesson):
    have hm3 : m % 3 = 1 := mod3_eq_r16 m heqm
    have h9 : m % 9 = 1 ∨ m % 9 = 4 ∨ m % 9 = 7 := mod9_split_r16 m hm3
    rcases h9 with h | h | h
    · have gres : ∀ q ∈ m.primeFactors, q % 3 = 2 :=
        caseA_factor_mod3_r16 m hm0 hsqm heqm (Or.inl h) h3m
      have g15 : ∀ q ∈ m.primeFactors, q % 15 = 2 ∨ q % 15 = 8 ∨ q % 15 = 14 :=
        caseA_support_mod15_r16 m hm0 hsqm heqm (Or.inl h) h3m h5n
      have gne2 : ∀ q ∈ m.primeFactors, q ≠ 2 :=
        fun q hq => caseA_factor_ne_two_r16 m hodd q hq
      -- R14: the m % 9 = 1 branch is DEAD - killed in situ, no child call:
      -- structure gives phi = 1 mod 3, the equation gives phi = 2 mod 3.
      exact caseA1_dead_r16 m hm0 hsqm heqm h gres
    · have gres : ∀ q ∈ m.primeFactors, q % 3 = 2 :=
        caseA_factor_mod3_r16 m hm0 hsqm heqm (Or.inr h) h3m
      have g15 : ∀ q ∈ m.primeFactors, q % 15 = 2 ∨ q % 15 = 8 ∨ q % 15 = 14 :=
        caseA_support_mod15_r16 m hm0 hsqm heqm (Or.inr h) h3m h5n
      have gne2 : ∀ q ∈ m.primeFactors, q ≠ 2 :=
        fun q hq => caseA_factor_ne_two_r16 m hodd q hq
      -- R13 free pins, derived in situ (zero cost): phi = 1 mod 3 from the
      -- case-A structure; card even from structure + m % 3 = 1:
      have hphi3 : m.totient % 3 = 1 := phi_mod3_struct_r16 m hm0 hsqm gres
      have hceven : m.primeFactors.card % 2 = 0 := card_even_r16 hsqm gres hm3
      -- R14 (t91) + R16 (t92) strengthenings, derived in situ (zero
      -- cost): witnesses sharpen to exact mod-60 residues, the global
      -- support lands on the 6-residue set, and the 2-adic phi pin
      -- fires in the t = 2 mod 4 branch:
      have hm43 : m % 4 = 3 := m4_eq_3_r16 m hg1
      have hoddq : ∀ q ∈ m.primeFactors, q % 2 = 1 :=
        fun q hq => factor_odd_r16 m hodd q hq
      have g60 : ∀ q ∈ m.primeFactors, q % 60 = 17 ∨ q % 60 = 23 ∨
          q % 60 = 29 ∨ q % 60 = 47 ∨ q % 60 = 53 ∨ q % 60 = 59 :=
        fun q hq => support_mod60_r16 q (hoddq q hq) (g15 q hq)
      have hpin : m / 2 ^ 98 % 4 = 2 → m.totient % 2 ^ 98 = 2 ^ 97 :=
        fun ht => phi_v2_pin_r16 m (m / 2 ^ 98) heqm hdecomp ht
          (by omega)
      have hevt1s : m / 2 ^ 98 % 4 = 2 →
          m.primeFactors.card = 96 ∧ ∃ q ∈ m.primeFactors,
            q % 60 = 17 ∨ q % 60 = 29 ∨ q % 60 = 53 := by
        intro ht
        rcases hevt1 ht with ⟨hc97, _⟩ | ⟨hc96, hex⟩
        · exfalso
          omega
        · obtain ⟨q, hq, hq4⟩ := hex
          exact ⟨hc96, q, hq, witness_mod60_r16 q (hoddq q hq) hq4 (g15 q hq)⟩
      have hevt0s : m / 2 ^ 98 % 4 = 0 →
          ∃ q ∈ m.primeFactors, q % 60 = 17 ∨ q % 60 = 29 ∨ q % 60 = 53 := by
        intro ht
        rcases hevt0 ht with ⟨hc98, _, hall⟩ | ⟨_, _, hall⟩ | hex
        · exfalso
          have hm41 : m % 4 = 1 :=
            mod4_of_all3_even_r16 m hsqm (by omega) hall
          omega
        · exfalso
          have hm41 : m % 4 = 1 :=
            mod4_of_all3_even_r16 m hsqm (by omega) hall
          omega
        · obtain ⟨q, hq, hq4⟩ := hex
          exact ⟨q, hq, witness_mod60_r16 q (hoddq q hq) hq4 (g15 q hq)⟩
      have ht18a : m / 2 ^ 98 % 18 = 16 :=
        fuse_A2_even_r16 (m / 2 ^ 98) (hc9a2 h) ht_even
      exact h1 m heqm hsqm hodd h3m h5n hbig hg1 g8 g9 gres g15 gne2 hpins ht1 ht3 ht_even hevt1s hevt12 hpin hevt0s hevt12z g60 hc9a2 ht18a ht5 hphi5 hphi3 hceven h
    · have gex : ∃ q ∈ m.primeFactors,
          q % 3 = 1 ∧ (q % 15 = 4 ∨ q % 15 = 7 ∨ q % 15 = 13) :=
        caseB_witness_mod15_r16 m hm0 hsqm heqm h h5n
      -- R13 case-B pin, derived in situ (zero cost): m % 9 = 7 forces
      -- phi = 0 mod 3 (equation mod 9):
      have hphi3b : m % 9 = 7 → m.totient % 3 = 0 :=
        fun h' => phi_mod3_eq_B_r16 m heqm h'
      -- R16 (t92) refinements, derived in situ (zero cost): the 5-free
      -- factor support, the exact-residue witness sharpening in both
      -- t%4 branches, and the 2-adic phi pin (case B: t = 1 mod 9 also
      -- gives 3 | 5t + 4):
      have hoddq : ∀ q ∈ m.primeFactors, q % 2 = 1 :=
        fun q hq => factor_odd_r16 m hodd q hq
      have g5 : ∀ q ∈ m.primeFactors, q % 5 = 2 ∨ q % 5 = 3 ∨ q % 5 = 4 :=
        fun q hq => support_mod5_r16 m hm0 hsqm hodd hphi5 h5n q hq
      have hpin : m / 2 ^ 98 % 4 = 2 → m.totient % 2 ^ 98 = 2 ^ 97 :=
        fun ht => phi_v2_pin_r16 m (m / 2 ^ 98) heqm hdecomp ht
          (by omega)
      have hevt1b : m / 2 ^ 98 % 4 = 2 →
          (m.primeFactors.card = 97 ∧ ∀ q ∈ m.primeFactors, q % 4 = 3) ∨
          (m.primeFactors.card = 96 ∧ ∃ q ∈ m.primeFactors,
            q % 20 = 9 ∨ q % 20 = 13 ∨ q % 20 = 17) := by
        intro ht
        rcases hevt1 ht with a | ⟨hc96, hex⟩
        · exact Or.inl a
        · obtain ⟨q, hq, hq4⟩ := hex
          exact Or.inr ⟨hc96, q, hq,
            witness_mod20_r16 q (hoddq q hq) hq4 (g5 q hq)⟩
      have hevt0b : m / 2 ^ 98 % 4 = 0 →
          (99 ≤ m.primeFactors.card ∧ (m / 2 ^ 98) / 4 % 2 = 1 ∧
            ∀ q ∈ m.primeFactors, q % 4 = 3) ∨
          (∃ q ∈ m.primeFactors,
            q % 20 = 9 ∨ q % 20 = 13 ∨ q % 20 = 17) := by
        intro ht
        rcases hevt0 ht with ⟨hc98, _, hall⟩ | rest | hex
        · exfalso
          have hm41 : m % 4 = 1 :=
            mod4_of_all3_even_r16 m hsqm (by omega) hall
          have hm43 : m % 4 = 3 := m4_eq_3_r16 m hg1
          omega
        · exact Or.inl rest
        · obtain ⟨q, hq, hq4⟩ := hex
          exact Or.inr ⟨q, hq,
            witness_mod20_r16 q (hoddq q hq) hq4 (g5 q hq)⟩
      have ht18b : m / 2 ^ 98 % 18 = 10 :=
        fuse_B_even_r16 (m / 2 ^ 98) (hc9b h) ht_even
      -- R16 (t93) 3-adic layer, derived in situ (zero cost): the
      -- witness pins to the 6-residue mod-60 set, the parity law
      -- fires from m % 3 = 1 (hm3) + no factor 3, and the
      -- t42/card97 sharpening uses the all-3-mod-4 structure:
      have gex60 : ∃ q ∈ m.primeFactors,
          q % 60 = 7 ∨ q % 60 = 13 ∨ q % 60 = 19 ∨ q % 60 = 37 ∨
          q % 60 = 43 ∨ q % 60 = 49 := by
        obtain ⟨q, hq, hq3, hq15⟩ := gex
        exact ⟨q, hq, witness_mod60_B_r16 q (hoddq q hq) hq15⟩
      have hparity : (m.primeFactors.filter (fun q => q % 3 = 2)).card % 2 = 0 :=
        parity_B_r16 m hsqm hm3 (fun q hq => factor_ne_three_r16 m h3m q hq)
      have hw97 : m / 2 ^ 98 % 4 = 2 → m.primeFactors.card = 97 →
          ∃ q ∈ m.primeFactors, q % 60 = 7 ∨ q % 60 = 19 ∨ q % 60 = 43 := by
        intro ht hc97
        obtain ⟨q, hq, hq3, hq15⟩ := gex
        rcases hevt1 ht with ⟨_, hall⟩ | ⟨hc96, _⟩
        · exact ⟨q, hq, witness_mod60_B_t42_r16 q (hoddq q hq) hq15 (hall q hq)⟩
        · omega
      exact h2 m heqm hsqm hodd h3m h5n hbig hg1 g8 g9 gex60 hpins ht1 ht3 ht_even hevt1b hevt12 hpin hevt0b hevt12z g5 hc9b ht18b ht5 hphi5 hphi3b hparity hw97 h

end OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1_H2_R16
