import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Y.H2 submission-format draft (5|q branch) - t186 renamespace of the t147/t148 bank: skeleton for the omega(p-2) >= 97
# rigid core of the merged reduction module oeis-a254576.R1.H1.R1.H2.R1.H1.R1.

Lease bbd424fc (Y2, 2pt). Turn 147 skeleton (working draft; final child step
file will renamespace + restate def H2 verbatim).

Branch context (merged module #237447 docstring): q = p - 2 = 5m with q
squarefree, 3 not dividing q, m odd, every prime factor of m at least 7 and
not 1 mod 5; the equation p - 1 = 3 * phi(q) becomes the m-world rigid
equation

    12 * phi(m) = 5 * m + 1                                        (*)

with omega(m) >= 96 (census context: y2filter_t145 / y2struct_t146 -
377,630 structured + broad-random corners, ZERO equation survivors,
closest approach >= 2^747; base96 corner triple-killed: 70 L1 bad pairs +
parity 49 odd + G1 residue 5 != 19).

## NOVELTY RE-CHECK (t147, against merged module files + E254576_H2_draft.lean)

* L1 (pair-divisibility kill) EXISTS in n-world form, proven and merged:
  `pairwise_no_dvd_pred` (namespace OMA.A254576Cap98, proofs/
  oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean line 215; also
  E254576_H2_draft.lean line 688): for p != q in n.primeFactors with
  n + 1 = 3*phi(n), n squarefree, n != 0: ¬ p ∣ q - 1. It applies to the
  Y2 branch directly at n = p - 2 (heq : p - 1 = phi(p-2) * 3 IS n+1 = 3*phi(n)).
* L2 (Giuga system) EXISTS in n-world form: `giuga_dvd` (draft line 351,
  proof file line 165): r ∣ 3 * prod_{p != r} (p-1) + 1 under n+1 = 3*phi(n).
  Draft lesson (line 76): "the per-prime Giuga congruence is AUTOMATIC given
  the equation - the only rigidity is pairwise_no_dvd_pred". Reflected below:
  l2_giuga_system_m is stated as a corollary-style gate, no extra rigidity claimed.
* NEW here (m-world, constants 12/5 - not covered by the n-world lemmas):
  mworld_giuga_mod (residue form), l1_pair_kill_m, l5_mod5_m (+ the
  no-factor-1-mod-5 corollary, which PROVES the module docstring's
  "not 1 mod 5" constraint from (*)), l6_m_mod_12 (t222: (*) forces
  12 ∣ 5m+1, i.e. m = 7 mod 12; consistent with G1's 19 mod 96),
  g1_residue_m (m = 19 mod 96 from
  p % 96 = 1), g2_m_mod_128 (2-adic gate m = 51 mod 128),
  key_full_gate + g2_full_m_mod_2pow98 (t220: FULL 2^98 gate m = C98 mod
  2^98) with the final step T3A-isolated as key_full_final (t222 hang
  fix - see its docstring); gate PROOF replaced t224 - omega-context
  hang fix, see the gate + helper docstrings), l3_parity_m
  (PROVEN t148, ZMod 3), g3_v2_eq (PROVEN t148, padicValNat additivity),
  bridge_m_world (PROVEN t148; heq hypothesis added - see its docstring).
  rigid_kill_m (the ISOLATED open core, t225 restructuring) is the SOLE
  remaining sorry; rigid_core_h2 is now a kernel-proven wire (bridge + g1 +
  rigid_kill_m).
* OPEN CORE (unchanged, per draft + census): the final equation kill on the
  saturated family - arithmetic input at Mertens scale (window rigidity /
  Dirichlet-steerability limit). rigid_kill_m carries the sorry there.

Credit: @El-Mallakh (branch context, merged modules), census t145/t146.

KEEPER: delete when the Y.H2 child resolves (PR filed+merged or lease
bbd424fc released) - same rule as y2struct_t146.* / y2filter_t145.*.
Compile: lake env lean from /c/fc/formal-conjectures (log
compile_y2rigid_t148.log, delete together with this file).
-/

namespace OMA.A254576YH2

open Finset

-- ===================== banked lemmas (verbatim, kernel-checked in
-- E254576_H2_draft.lean lines 295-321; reused per the banked-API lesson) =====================

/-- Building block: 2^card divides any product whose factors are all even. -/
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

/-- Bridge: for squarefree q != 0, phi(q) = prod over prime factors of (p - 1). -/
lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

-- ===================== m-world gate: Giuga residue form (the rigidity core) =====================

/-- m-world Giuga rigidity, residue form: under 12*phi(m) = 5*m+1 (m squarefree,
    m != 0), every prime factor p of m satisfies
        12 * prod_{r in primeFactors.erase p} (r - 1) ≡ -1 (mod p),
    i.e. the product is ≡ p-1 mod p. (Equivalently 12*phi(m/p) ≡ -1 mod p,
    since phi(m/p) = prod over the erase; census gate l2_fails in
    y2struct_t146.py checks exactly this.) Per the draft lesson the congruence
    is AUTOMATIC given the equation; the rigidity it feeds is l1_pair_kill_m. -/
lemma mworld_giuga_mod (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (p : ℕ) (hp : p ∈ m.primeFactors) :
    (12 * ∏ p' ∈ m.primeFactors.erase p, (p' - 1)) % p = p - 1 := by
  have hprod : ∏ p' ∈ m.primeFactors, (p' - 1)
      = (p - 1) * ∏ p' ∈ m.primeFactors.erase p, (p' - 1) :=
    (Finset.mul_prod_erase m.primeFactors (fun p' => p' - 1) hp).symm
  have hphi : m.totient = (p - 1) * ∏ p' ∈ m.primeFactors.erase p, (p' - 1) := by
    rw [phi_eq_prod_pred m hm0 hsq, hprod]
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

/-- L2 (Giuga system, m-world): under (*), for every q ∣ m,
    12 * phi(m/q) ≡ q -1 ≡ -1 (mod q). AUTOMATIC corollary of mworld_giuga_mod
    (phi(m/q) = prod over primeFactors.erase q); no independent rigidity. -/
theorem l2_giuga_system_m (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (q : ℕ) (hq : q ∈ m.primeFactors) :
    12 * ∏ p' ∈ m.primeFactors.erase q, (p' - 1) ≡ q - 1 [MOD q] := by
  have h := mworld_giuga_mod m hm0 hsq heq q hq
  have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
  rw [Nat.ModEq]
  rw [h, Nat.mod_eq_of_lt (by omega)]

/-- L1 (pair-divisibility kill, m-world): distinct q,q' ∣ m with q ∣ q'-1
    contradict (*). Mechanism identical to the merged n-world
    `pairwise_no_dvd_pred`, constants adapted to 12*phi(m) = 5*m+1:
    q ∣ q'-1 ∣ prod-erase => q ∣ 12*prod-erase, but the Giuga residue form
    forces 12*prod-erase ≡ q-1 ≢ 0 (mod q) since q ≥ 2. Corollary (census
    gate): NO prime factor of m divides phi(m); supports must be
    pair-divisibility-free. -/
theorem l1_pair_kill_m (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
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
  have h4 := mworld_giuga_mod m hm0 hsq heq p hp
  rw [Nat.dvd_iff_mod_eq_zero] at h3
  have h5 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

-- ===================== residue corollaries (hypothesis-free unless noted) =====================

/-- L5 (mod-5 profile): under (*), phi(m) ≡ 3 (mod 5)  (12 ≡ 2, 2*3 = 6 ≡ 1). -/
theorem l5_mod5_m (m : ℕ) (heq : 12 * m.totient = 5 * m + 1) : m.totient % 5 = 3 := by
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

/-- L6 (t222 new gate, kernel-verified standalone same turn): under (*),
    12 ∣ 5m + 1, hence m ≡ 7 (mod 12) (5*7+1 = 36 ≡ 0 mod 12; 12 is the
    reduced denominator of φ(m)/m). Consistent with G1: 19 % 12 = 7.
    Structure mirrors l5_mod5_m (same heq shape, same omega-key pattern). -/
theorem l6_m_mod_12 (m : ℕ) (heq : 12 * m.totient = 5 * m + 1) : m % 12 = 7 := by
  have h2 : (5 * (m % 12) + 1) % 12 = 0 := by
    have e1 : 5 * m + 1 = 12 * (5 * (m / 12)) + (5 * (m % 12) + 1) := by
      have e2 : m = 12 * (m / 12) + m % 12 := by omega
      omega
    have h1 : (5 * m + 1) % 12 = 0 := by
      rw [← heq]
      omega
    rw [e1] at h1
    have hz : (12 * (5 * (m / 12))) % 12 = 0 :=
      Nat.mod_eq_zero_of_dvd ⟨5 * (m / 12), by ring⟩
    rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h1
    exact h1
  have key (r : ℕ) (hr : r < 12) (h : (5 * r + 1) % 12 = 0) : r = 7 := by omega
  exact key (m % 12) (Nat.mod_lt _ (by decide)) h2

/-- L5 corollary: no prime factor of m is 1 mod 5 under (*) - this DERIVES the
    module docstring's admissibility constraint "not 1 mod 5" from the equation. -/
theorem l5_no_factor_one_mod5 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (q : ℕ) (hq : q ∈ m.primeFactors)
    (hq1 : q % 5 = 1) : False := by
  have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
  have h1 : (q - 1) ∣ ∏ p' ∈ m.primeFactors, (p' - 1) :=
    Finset.dvd_prod_of_mem (fun p' => p' - 1) hq
  have h5 : 5 ∣ q - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have h6 : 5 ∣ ∏ p' ∈ m.primeFactors, (p' - 1) := Nat.dvd_trans h5 h1
  rw [← phi_eq_prod_pred m hm0 hsq] at h6
  have h7 := l5_mod5_m m heq
  rw [Nat.dvd_iff_mod_eq_zero] at h6
  omega

/-- G1 residue component: p % 96 = 1 and p = 5*m + 2 force m ≡ 19 (mod 96)
    (5 * 19 + 2 = 97 ≡ 1). Full census G1 gate = conjunction of
    g1_residue_m + l3_parity_m + l5_mod5_m + l1_pair_kill_m. -/
theorem g1_residue_m (p m : ℕ) (h96 : p % 96 = 1) (heq5 : p = 5 * m + 2) :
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

/-- Unique-solution gate for G2. TOP-LEVEL on purpose: omega inside g2's fat
    context (ambient hyps 2^98 ∣ 5m+1, hthis with 100-bit coefficients) hangs -
    isolated-context omega is instant (t147 T3A lesson). -/
lemma key_mod_128 (r : ℕ) (hr : r < 128) (h : (5 * r + 1) % 128 = 0) : r = 51 := by
  omega

/-- G2 (2-adic gate): under (*) with omega(m) >= 96 and m odd,
    m ≡ 51 (mod 128). Proof route (rigid_two_adic pattern): every q ∣ m odd
    => 2 ∣ q-1 => 2^96 ∣ phi(m) => 2^98 ∣ 12*phi(m) = 5m+1 => 128 ∣ 5m+1
    => m ≡ -5^{-1} ≡ 51 (mod 128). (Census gate g2: m == 51 mod 128.) -/
theorem g2_m_mod_128 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m) (hodd : m % 2 = 1)
    (hbig : 96 ≤ m.primeFactors.card) (heq : 12 * m.totient = 5 * m + 1) :
    m % 128 = 51 := by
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
  have h4 : 2 ^ 96 ∣ ∏ q ∈ m.primeFactors, (q - 1) :=
    Nat.dvd_trans (pow_dvd_pow 2 hbig) h3
  rw [← phi_eq_prod_pred m hm0 hsq] at h4
  obtain ⟨k, hk⟩ := h4
  have hthis : 5 * m + 1 = 2 ^ 98 * (3 * k) := by
    calc 5 * m + 1 = 12 * m.totient := heq.symm
      _ = 12 * (2 ^ 96 * k) := by rw [hk]
      _ = 2 ^ 98 * (3 * k) := by
        rw [show (2 : ℕ) ^ 98 = 2 ^ 96 * 4 by norm_num]
        ring
  have h5 : 2 ^ 98 ∣ 5 * m + 1 := ⟨3 * k, hthis⟩
  have h6 : 2 ^ 7 ∣ 5 * m + 1 :=
    Nat.dvd_trans (pow_dvd_pow 2 (show (7 : ℕ) ≤ 98 by decide)) h5
  have h7 : (5 * m + 1) % 128 = 0 := by
    have hpow : (2 : ℕ) ^ 7 = 128 := by norm_num
    have h8 : (5 * m + 1) % 2 ^ 7 = 0 := Nat.mod_eq_zero_of_dvd h6
    rw [hpow] at h8
    exact h8
  have e1 : 5 * m + 1 = 128 * (5 * (m / 128)) + (5 * (m % 128) + 1) := by
    have e2 : m = 128 * (m / 128) + m % 128 := (Nat.div_add_mod m 128).symm
    conv_lhs => rw [e2]
    ring
  rw [e1] at h7
  have hz : (128 * (5 * (m / 128))) % 128 = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨5 * (m / 128), by ring⟩
  rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h7
  exact key_mod_128 (m % 128) (Nat.mod_lt _ (by decide)) h7

/-- Uniqueness for the FULL 2-adic gate (t220; proof REPLACED t224): if
    5*r+1 = 2^98*j with r < 2^98 then j = 4 (the exact quotient is
    (4*2^98 - 1)/5).
    t224 omega-context lesson (bisect P1-P11): omega scans ALL local
    hypotheses in scope, and it hangs when any of them is a product of a
    VARIABLE with a ~96-bit literal (P = 2^98 = 316912650057057350374175801344
    here). The t220 gate proof (by_contra+omega for j<=4, then
    interval_cases j <;> omega) NEVER terminated: every omega inside
    key_full_gate saw hj : 5*r+1 = P*j in context, and a nested
    `have ... := by omega` inherits the enclosing lemma's parameters too.
    Ground-literal omega is instant (key_full_final's hj : 5*r+1 = P*4,
    probe P1 RC=0). Fix: the gate is now proved omega-free - mod-5 residue
    via Nat.mul_mod rewrites + size bound via Nat.mul_le_mul_left/ring/
    norm_num chains (gate_size_case) - and the two tiny omega steps live in
    TOP-LEVEL clean-context lemmas (gate_mod5_case, gate_final_case).
    Whole chain (deps + gate + final + g2_full) kernel-verified in
    probe_p11_t224.lean, RC=0 in 16s. -/
lemma gate_mod5_case (x : ℕ) (h1 : 1 = (4 * x) % 5) (hx : x < 5) : x = 4 := by
  omega

lemma gate_final_case (a : ℕ) (ha : a % 5 = 4) (hb : a ≤ 4) : a = 4 := by
  omega

lemma gate_size_case (r j : ℕ) (hr : r < 2^98) (hj : 5 * r + 1 = 2^98 * j) : j ≤ 4 := by
  have hpow : (2 : ℕ) ^ 98 = 316912650057057350374175801344 := by norm_num
  rw [hpow] at hr hj
  have h1 : r + 1 ≤ 316912650057057350374175801344 := Nat.succ_le_of_lt hr
  have h2 : 5 * (r + 1) ≤ 5 * 316912650057057350374175801344 :=
    Nat.mul_le_mul_left 5 h1
  have h3 : 5 * r + 5 ≤ 5 * 316912650057057350374175801344 := by
    have e : 5 * (r + 1) = 5 * r + 5 := by ring
    rwa [e] at h2
  have h4 : 5 * r + 1 < 5 * 316912650057057350374175801344 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by norm_num : (1 : ℕ) < 5) (5 * r)) h3
  by_contra hc
  have hge : 5 ≤ j := Nat.succ_le_of_lt (not_le.mp hc)
  have h5 : 316912650057057350374175801344 * 5 ≤ 316912650057057350374175801344 * j :=
    Nat.mul_le_mul_left _ hge
  have e1 : 316912650057057350374175801344 * 5 = 5 * 316912650057057350374175801344 := by ring
  have e2 : 316912650057057350374175801344 * j = 5 * r + 1 := hj.symm
  rw [e1, e2] at h5
  exact (not_le.mpr h4) h5

lemma key_full_gate (r j : ℕ) (hr : r < 2^98) (hj : 5 * r + 1 = 2^98 * j) : j = 4 := by
  have hpow : (2 : ℕ) ^ 98 = 316912650057057350374175801344 := by norm_num
  rw [hpow] at hr hj
  have hP5 : (316912650057057350374175801344 : ℕ) % 5 = 4 := by norm_num
  have hL : (5 * r + 1) % 5 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod]
    simp
  have h1 := congrArg (· % 5) hj
  rw [Nat.mul_mod, hP5] at h1
  rw [hL] at h1
  have hmod : j % 5 = 4 := gate_mod5_case (j % 5) h1 (Nat.mod_lt j (by norm_num))
  have hle : j ≤ 4 := gate_size_case r j hr hj
  exact gate_final_case j hmod hle

/-- Isolated-context finish for the FULL 2-adic gate (t222 T3A fix): with
    r < 2^98 and 5*r + 1 = 2^98 * 4, the unique solution is
    r = C98 = (4*2^98 - 1)/5 = 253530120045645880299340641075.
    T3A isolation: omega sees ONLY the two ground facts here. The t220
    r1/r2 full-vehicle compile hangs (80min, 6400+s CPU, no output) and
    the t220 g2full probe hung the same way were BOTH this final omega
    inside the fat g2_full_m_mod_2pow98 context - the key_full_gate
    docstring's own T3A lesson ("the earlier hang was fat ambient
    context, not numeral size") applies to the final step too.
    t224 correction: the hangs were actually the GATE's omega (variable x
    96-bit-literal products in context - see key_full_gate docstring);
    this final step was always fine (probe P1 RC=0). Both facts kept. -/
lemma key_full_final (r : ℕ) (hr : r < 2^98) (hj : 5 * r + 1 = 2^98 * 4) :
    r = 253530120045645880299340641075 := by
  have hpow : (2 : ℕ) ^ 98 = 316912650057057350374175801344 := by norm_num
  rw [hpow] at hr hj
  omega

/-- G2 at FULL strength (t220; t219 NEXT item 2b): under (*) 12*phi(m) = 5m+1
    with omega(m) >= 96 and m odd squarefree nonzero, the 2-adic residue is
    forced at the exact modulus the equation supports:
        m = -5^{-1} (mod 2^98),  i.e.  m % 2^98 = 253530120045645880299340641075,
    the unique C98 with 5*C98 + 1 = 4 * 2^98. Same derivation as
    g2_m_mod_128 (every q ∣ m odd => 2 ∣ q-1 => 2^96 ∣ phi(m) => 2^98 ∣
    12*phi(m) = 5m+1), but the mod-128 truncation is replaced by exact
    uniqueness: with r = m % 2^98 < 2^98, the equation forces 5r+1 = 2^98*j
    with j = 4 (key_full_gate), hence 5r+1 = 4*2^98 and r = C98 (omega,
    linear, T3A-isolated via key_full_final - t222 hang fix). Consistency
    (Python-verified, t220): C98 % 128 = 51 matches
    g2_m_mod_128; C98 % 32 = 19 matches g1_residue_m's m = 19 mod 96 on the
    2-part; C98 % 3 = 0 is NO clash - l3_parity_m constrains m mod 3 = 1
    independently (CRT, coprime moduli). Descriptive gate: implied by the
    equation, adds no information beyond g2 - banked as the full-strength
    2-adic reference for the census and any future tree change. -/
theorem g2_full_m_mod_2pow98 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m) (hodd : m % 2 = 1)
    (hbig : 96 ≤ m.primeFactors.card) (heq : 12 * m.totient = 5 * m + 1) :
    m % 2^98 = 253530120045645880299340641075 := by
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
  have h4 : 2 ^ 96 ∣ ∏ q ∈ m.primeFactors, (q - 1) :=
    Nat.dvd_trans (pow_dvd_pow 2 hbig) h3
  rw [← phi_eq_prod_pred m hm0 hsq] at h4
  obtain ⟨k, hk⟩ := h4
  have h5 : 2 ^ 98 ∣ 5 * m + 1 := by
    refine ⟨3 * k, ?_⟩
    calc 5 * m + 1 = 12 * m.totient := heq.symm
      _ = 12 * (2 ^ 96 * k) := by rw [hk]
      _ = 2 ^ 98 * (3 * k) := by
        rw [show (2 : ℕ) ^ 98 = 2 ^ 96 * 4 by norm_num]
        ring
  have h7 : (5 * m + 1) % 2^98 = 0 := Nat.mod_eq_zero_of_dvd h5
  have e1 : 5 * m + 1 = 2^98 * (5 * (m / 2^98)) + (5 * (m % 2^98) + 1) := by
    have e2 : m = 2^98 * (m / 2^98) + m % 2^98 := (Nat.div_add_mod m (2^98)).symm
    conv_lhs => rw [e2]
    ring
  rw [e1] at h7
  have hz : (2^98 * (5 * (m / 2^98))) % 2^98 = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨5 * (m / 2^98), by ring⟩
  rw [Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod] at h7
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero h7
  have hj4 : j = 4 := key_full_gate (m % 2^98) j (Nat.mod_lt _ (by norm_num)) hj
  rw [hj4] at hj
  exact key_full_final (m % 2^98) (Nat.mod_lt _ (by norm_num)) hj

-- ===================== l3 helpers (ZMod 3 port of the L1b t83 machinery) =====================

/-- Cast-commutes-with-product helper (ZMod 3; induction proof, L1b pattern). -/
lemma cast_prod_nat3 (s : Finset ℕ) (f : ℕ → ℕ) :
    ((∏ x ∈ s, f x : ℕ) : ZMod 3) = ∏ x ∈ s, (f x : ZMod 3) := by
  classical
  refine Finset.induction_on s ?base ?step
  · simp
  · intro a s ha ih
    simp only [Finset.prod_insert ha]
    rw [Nat.cast_mul, ih]

/-- Reduce a natural cast into ZMod 3 through the residue (L1b pattern). -/
lemma cast_mod_three (x : ℕ) : (x : ZMod 3) = ((x % 3 : ℕ) : ZMod 3) := by
  have h3z : ((3 : ℕ) : ZMod 3) = 0 := by decide
  have e : (x : ZMod 3) = ((x % 3 : ℕ) : ZMod 3) + ((3 : ℕ) : ZMod 3) * ((x / 3 : ℕ) : ZMod 3) := by
    have := congrArg (fun n : ℕ => (n : ZMod 3)) ((Nat.mod_add_div x 3).symm)
    rw [Nat.cast_add, Nat.cast_mul] at this
    exact this
  rw [e, h3z]
  simp

/-- Product of ZMod 3 residues: if every p in s is 1 or 2 mod 3, the product
of the casts equals 2^k where k counts the factors that are 2 mod 3
(L1b prod_zmod_four ported with 4 -> 3 and 3 -> 2). -/
lemma prod_zmod_three (s : Finset ℕ) :
    (∀ p ∈ s, p % 3 = 1 ∨ p % 3 = 2) →
    (∏ p ∈ s, (p : ZMod 3)) = (2 : ZMod 3) ^ (s.filter (fun p => p % 3 = 2)).card := by
  classical
  refine Finset.induction_on s ?base ?step
  · intro _; simp
  · intro a s ha ih hs
    have ha3 : a % 3 = 1 ∨ a % 3 = 2 := hs a (Finset.mem_insert_self a s)
    have hs3 : ∀ p ∈ s, p % 3 = 1 ∨ p % 3 = 2 :=
      fun p hp => hs p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, ih hs3]
    rcases ha3 with h1 | h2
    · -- a = 1 (mod 3): filter unchanged, factor is 1
      have ha1 : (a : ZMod 3) = 1 := by rw [cast_mod_three a, h1]; decide
      have hf : (insert a s).filter (fun p => p % 3 = 2)
          = s.filter (fun p => p % 3 = 2) := by
        ext x
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hx, hx2⟩
          · exfalso; omega
          · exact ⟨hx, hx2⟩
        · rintro ⟨hx, hx2⟩
          exact ⟨Or.inr hx, hx2⟩
      rw [hf, ha1, one_mul]
    · -- a = 2 (mod 3): filter gains a; factor is 2
      have ha2 : (a : ZMod 3) = 2 := by rw [cast_mod_three a, h2]; decide
      have hnf : a ∉ s.filter (fun p => p % 3 = 2) :=
        fun h => ha ((Finset.mem_filter.mp h).1)
      have hf : (insert a s).filter (fun p => p % 3 = 2)
          = insert a (s.filter (fun p => p % 3 = 2)) := by
        ext x
        simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hx, hx2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hx2⟩
        · rintro (rfl | ⟨hx, hx2⟩)
          · exact ⟨Or.inl rfl, h2⟩
          · exact ⟨Or.inr hx, hx2⟩
      rw [hf, ha2, Finset.card_insert_of_notMem hnf, pow_succ]
      ring

/-- Each prime factor of m (with (m : ZMod 3) = 1) is 1 or 2 mod 3:
q % 3 = 0 would force q = 3 (prime), hence 3 ∣ m, hence (m : ZMod 3) = 0. -/
lemma factor_mod_three (m : ℕ) (hm1 : (m : ZMod 3) = 1) (q : ℕ)
    (hq : q ∈ m.primeFactors) : q % 3 = 1 ∨ q % 3 = 2 := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hlt : q % 3 < 3 := Nat.mod_lt _ (by decide)
  have hne : q % 3 ≠ 0 := by
    intro h
    have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
    have hor := hqp.eq_one_or_self_of_dvd 3 h3q
    have hq3 : q = 3 := by omega
    have h3m : 3 ∣ m := by rw [← hq3]; exact Nat.dvd_of_mem_primeFactors hq
    have h0 : (m : ZMod 3) = 0 := by
      rw [cast_mod_three m, Nat.mod_eq_zero_of_dvd h3m]
      decide
    rw [h0] at hm1
    exact (by decide : (0 : ZMod 3) ≠ 1) hm1
  omega

/-- L3 (parity, hypothesis-free strengthening of the census G1 component):
    under (*), m ≡ 1 (mod 3) (equation mod 3) and m ≡ (-1)^k with
    k = #{q ∣ m : q ≡ 2 (mod 3)} (product of residues), so k is EVEN.
    Census: base96 has k = 49 = ODD => L3 kill (hypothesis-free; G1 needs
    p % 96 = 1). PROVEN t148 via ZMod 3 (L1b t83 machinery ported):
    (m : ZMod 3) = 1, m = prod q, each (q : ZMod 3) = ±1 (q prime, q ≠ 3),
    product = 2^k; 2^k = 1 in ZMod 3 forces k even (period-2 argument). -/
theorem l3_parity_m (m : ℕ) (_hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) :
    Even (Finset.card (Finset.filter (fun q => q % 3 = 2) m.primeFactors)) := by
  -- Step 1: (m : ZMod 3) = 1 (equation mod 3)
  have hm1 : (m : ZMod 3) = 1 := by
    have h3 : m % 3 = 1 := by
      have h : (5 * m + 1) % 3 = 0 := by
        rw [← heq, Nat.mul_mod]
        norm_num
      omega
    have e : (m : ZMod 3) = ((m % 3 : ℕ) : ZMod 3) := cast_mod_three m
    rw [e, h3]
    decide
  -- Step 2: m = prod of prime factors; residues are +-1; product = 2^k
  set k := (m.primeFactors.filter (fun q => q % 3 = 2)).card with hk_def
  have hprod : m = ∏ q ∈ m.primeFactors, q :=
    (Nat.prod_primeFactors_of_squarefree hsq).symm
  have hres : ∀ q ∈ m.primeFactors, q % 3 = 1 ∨ q % 3 = 2 :=
    fun q hq => factor_mod_three m hm1 q hq
  have hcast : (m : ZMod 3) = (2 : ZMod 3) ^ k := by
    rw [hprod, cast_prod_nat3, prod_zmod_three m.primeFactors hres, ← hk_def]
  rw [hm1] at hcast
  -- Step 3: (2 : ZMod 3)^k = 1 -> k even (2 = -1; period 2)
  have hk2 : (2 : ZMod 3) ^ k = 1 := hcast.symm
  obtain ⟨t, r, hr, hk⟩ : ∃ t r, r < 2 ∧ k = 2 * t + r :=
    ⟨k / 2, k % 2, Nat.mod_lt _ (by decide), by omega⟩
  rw [hk, pow_add, pow_mul] at hk2
  have e4 : (2 : ZMod 3) ^ 2 = 1 := by decide
  rw [e4, one_pow, one_mul] at hk2
  -- hk2 : (2 : ZMod 3) ^ r = 1, r < 2
  have hr0 : r = 0 := by
    by_contra hne0
    have hr1 : r = 1 := by omega
    rw [hr1, pow_one] at hk2
    exact (by decide : (2 : ZMod 3) ≠ 1) hk2
  rw [hr0] at hk
  exact ⟨t, by omega⟩

-- ===================== g3 helper (padicValNat additivity over Finset products) =====================

/-- padicValNat 2 is additive over finite products of nonzero factors
(Finset induction - Mathlib has no padicValNat.prod; this closes the gap
the g3 docstring flagged). -/
lemma padicValNat_finset_prod (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  have : Fact (2 : ℕ).Prime := ⟨by decide⟩
  classical
  revert hf
  refine Finset.induction_on s ?base ?step
  · intro _
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact padicValNat_one_right 2
  · intro a s ha ih hf
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr (fun x hx => hf x (Finset.mem_insert_of_mem hx))),
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

/-- G3 (exact 2-adic valuation identity): under (*),
    v2(5*m+1) = 2 + S2 where S2 = sum over q ∣ m of v2(q-1)
    (v2(12) = 2; phi(m) = prod (q-1); padicValNat additive over the product
    via the Finset-induction helper padicValNat_finset_prod above).
    Census gate g3. PROVEN t148. -/
theorem g3_v2_eq (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) :
    padicValNat 2 (5 * m + 1)
      = 2 + ∑ q ∈ m.primeFactors, padicValNat 2 (q - 1) := by
  have : Fact (2 : ℕ).Prime := ⟨by decide⟩
  have hprod : m.totient = ∏ q ∈ m.primeFactors, (q - 1) := phi_eq_prod_pred m hm0 hsq
  have hq0 : ∀ q ∈ m.primeFactors, q - 1 ≠ 0 := by
    intro q hq
    have h1q : 1 < q := (Nat.prime_of_mem_primeFactors hq).one_lt
    omega
  have hne : ∏ q ∈ m.primeFactors, (q - 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr hq0
  have heq' : 5 * m + 1 = 12 * ∏ q ∈ m.primeFactors, (q - 1) := by
    rw [← heq, hprod]
  -- t202: kernel-safe replacement for `native_decide` (checker lint forbids it):
  -- 12 = 2*2*3, padicValNat.mul twice, padicValNat_self, eq_zero_of_not_dvd.
  have e12v : padicValNat 2 12 = 2 := by
    have h22 : padicValNat 2 2 = 1 := padicValNat_self
    have h23 : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    have h1 : (12 : ℕ) = 2 * 2 * 3 := by norm_num
    rw [h1, padicValNat.mul (by norm_num) (by norm_num),
      padicValNat.mul (by norm_num) (by norm_num)]
    simp only [h22, h23]
  calc padicValNat 2 (5 * m + 1)
      = padicValNat 2 (12 * ∏ q ∈ m.primeFactors, (q - 1)) := by rw [heq']
    _ = padicValNat 2 12 + padicValNat 2 (∏ q ∈ m.primeFactors, (q - 1)) :=
        padicValNat.mul (by decide) hne
    _ = 2 + ∑ q ∈ m.primeFactors, padicValNat 2 (q - 1) := by
        rw [e12v, padicValNat_finset_prod _ _ hq0]

-- ===================== p-world -> m-world bridge (PROVEN t148) =====================

/-- Bridge: the step hypotheses of def H2 (merged module) produce an m with
    m = (p-2)/5, m odd, squarefree, 3 ∤ m, 5 ∤ m, omega(m) >= 96 and
    12 * phi(m) = 5 * m + 1.
    t148 NOTE: the parent equation hypothesis `heq : p - 1 = 3 * phi(p-2)`
    is REQUIRED (the equation conjunct is not derivable from the others;
    it is the same heq rigid_core_h2 carries, so the kill chain wires
    directly). Route (all Mathlib): p % 96 = 1 => p >= 97 => p - 2 = 5*m
    with Coprime 5 m (coprime_of_squarefree_mul) => Squarefree m
    (squarefree_mul_iff); phi(p-2) = phi(5)*phi(m) = 4*phi(m)
    (totient_mul + totient_prime); p - 1 = 3*phi(p-2) = 12*phi(m) and
    5*m + 1 = p - 1. omega(m) >= 96 via (p-2).primeFactors subset into
    m.primeFactors ∪ {5} (card_le_card + card_union_le). -/
theorem bridge_m_world (p m : ℕ) (hp : p.Prime) (hsq : Squarefree (p - 2))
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

-- ===================== m-world core split (t223, Route-B port step 1) =====================

/-- m-world core split (t223): the faithful port of the n-world `core_split`
    (E254576_H2_draft.lean:536, equation n+1 = 3*phi(n)) to the Y2 leaf's
    equation 12*phi(m) = 5*m+1 (the bridge_m_world target). With
    B = m.primeFactors.erase r, R = prod B, M = prod (q-1 over B), the three
    split identities hold with (3,1) -> (12,5) constants:
        r * (12*M - 5*R) = 12*M + 1,
        1 <= 12*M - 5*R,
        (r-1) * (12*M - 5*R) = 5*R + 1.
    D' positivity (5*R < 12*M) is proved by the same by-contraction size kill
    as the n-world R < 3*M. NOTE (t223 analysis, draft t81/t82/t99 docstrings):
    downstream smoothness does NOT port for free - the n-world argument needs
    3*M - R >= (3*m96 - 1)*R with 3*m96 > 1, while 12*m96 - 5 < 0, so the
    ratio lower bound gives no growth of D'; the equation itself (D' >= 1,
    i.e. M/R > 5/12 + 1/(12R)) is the only source of positivity. Standalone
    probe RC=0: probe_mworld_split_t223.lean (compile_probe_mworld_split_t223.log,
    23:36 EST, <1min). -/
lemma core_split_m (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1)
    (r : ℕ) (hr : r ∈ m.primeFactors) :
    r * (12 * (∏ q ∈ m.primeFactors.erase r, (q - 1)) - 5 * (∏ q ∈ m.primeFactors.erase r, q)) =
        12 * (∏ q ∈ m.primeFactors.erase r, (q - 1)) + 1 ∧
      1 ≤ 12 * (∏ q ∈ m.primeFactors.erase r, (q - 1)) - 5 * (∏ q ∈ m.primeFactors.erase r, q) ∧
      (r - 1) * (12 * (∏ q ∈ m.primeFactors.erase r, (q - 1)) - 5 * (∏ q ∈ m.primeFactors.erase r, q)) =
        5 * (∏ q ∈ m.primeFactors.erase r, q) + 1 := by
  set B := m.primeFactors.erase r with hBdef
  set R := ∏ q ∈ B, q with hRdef
  set M := ∏ q ∈ B, (q - 1) with hMdef
  have hr1 : 1 ≤ r := by
    have := (Nat.prime_of_mem_primeFactors hr).two_le
    omega
  -- m = R * r
  have hnr : m = R * r := by
    have h1 : ∏ q ∈ m.primeFactors, q = m := Nat.prod_primeFactors_of_squarefree hsq
    have h2 : ∏ q ∈ m.primeFactors, q = r * ∏ q ∈ m.primeFactors.erase r, q := by
      have := (Finset.mul_prod_erase m.primeFactors id hr).symm
      simpa using this
    calc m = ∏ q ∈ m.primeFactors, q := h1.symm
      _ = r * ∏ q ∈ m.primeFactors.erase r, q := h2
      _ = r * R := by rw [hRdef]
      _ = R * r := Nat.mul_comm r R
  -- phi(m) = M * (r - 1)
  have hphi : m.totient = M * (r - 1) := by
    rw [phi_eq_prod_pred m hm0 hsq]
    have h1 : ∏ p ∈ m.primeFactors, (p - 1)
        = (r - 1) * ∏ p ∈ m.primeFactors.erase r, (p - 1) :=
      (Finset.mul_prod_erase m.primeFactors (fun p => p - 1) hr).symm
    rw [h1, hMdef]
    ring
  -- the equation, split: 5*R*r + 1 = 12*(M*(r-1))
  have h1 : 5 * R * r + 1 = 12 * (M * (r - 1)) := by
    have h2 : 12 * (M * (r - 1)) = 5 * m + 1 := by rw [← hphi]; exact heq
    have h3 : 5 * m + 1 = 5 * (R * r) + 1 := by rw [hnr]
    have h4 : 5 * (R * r) = 5 * R * r := by ring
    omega
  -- 5*R < 12*M (else the split equation fails by size)
  have h5Rlt : 5 * R < 12 * M := by
    by_contra hge
    push_neg at hge  -- 12*M <= 5*R
    have h1n : 5 * R * r + 1 = (12 * M) * (r - 1) := by
      have : 12 * (M * (r - 1)) = (12 * M) * (r - 1) := by ring
      omega
    have h2 : (12 * M) * (r - 1) ≤ (5 * R) * (r - 1) := Nat.mul_le_mul hge le_rfl
    have h3 : (5 * R) * (r - 1) = 5 * R * r - 5 * R := by rw [Nat.mul_sub, Nat.mul_one]
    omega
  have hD : 1 ≤ 12 * M - 5 * R := by omega
  -- the three claims
  have heq' : r * (12 * M - 5 * R) = 12 * M + 1 := by
    set D := 12 * M - 5 * R with hDdef
    have h12M : 5 * R + D = 12 * M := by rw [hDdef]; omega
    have h1n : 5 * R * r + 1 = (12 * M) * (r - 1) := by
      have : 12 * (M * (r - 1)) = (12 * M) * (r - 1) := by ring
      omega
    have h1' : 5 * R * r + 1 = (5 * R + D) * (r - 1) := by rw [h12M]; exact h1n
    have h2 : (5 * R + D) * (r - 1) = 5 * R * r + D * r - 5 * R - D := by
      have hr1' : 1 ≤ r := by omega
      rw [Nat.mul_sub, Nat.add_mul, Nat.mul_one]
      omega
    rw [h2] at h1'
    have h3 : D * r = D + 5 * R + 1 := by omega
    have h4 : r * D = D * r := Nat.mul_comm r D
    omega
  have hdvd : (r - 1) * (12 * M - 5 * R) = 5 * R + 1 := by
    set D := 12 * M - 5 * R with hDdef
    have h5 : D * r = 12 * M + 1 := by
      have h := heq'
      rw [Nat.mul_comm] at h
      exact h
    have h6 : (r - 1) * D = D * r - D := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm r D]
    omega
  exact ⟨heq', hD, hdvd⟩

-- ===================== t228 gate-ladder additions (kernel-proven): the
-- Lean half of the frontier-strengthened 2-adic gate + a descent parity fact =====================

/-- m is ODD under (*) alone: if m were even, 5*m+1 would be odd while
    12*phi(m) is even - contradiction. (bridge_m_world feeds m % 2 = 1 as a
    hypothesis; this shows it needs no external input.) PROVEN t228. -/
lemma m_odd_of_eq (m : ℕ) (heq : 12 * m.totient = 5 * m + 1) : m % 2 = 1 := by
  by_contra h
  have h0 : m % 2 = 0 := by omega
  have hodd : (5 * m + 1) % 2 = 1 := by omega
  have heven : (12 * m.totient) % 2 = 0 := by
    rw [Nat.mul_mod]
    have h12 : 12 % 2 = 0 := by decide
    omega
  rw [heq] at heven
  omega

/-- Every prime factor of m is ODD under (*): q = 2 would make m even,
    contradicting m_odd_of_eq. PROVEN t228. -/
lemma primeFactors_odd (m : ℕ) (heq : 12 * m.totient = 5 * m + 1) :
    ∀ q ∈ m.primeFactors, q % 2 = 1 := by
  intro q hq
  have hqd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
  have hq2 : q.Prime := Nat.prime_of_mem_primeFactors hq
  rcases hq2.eq_two_or_odd with h2 | hodd_q
  · exfalso
    have h2m : 2 ∣ m := by rw [← h2]; exact hqd
    have hme : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2m
    have hmo : m % 2 = 1 := m_odd_of_eq m heq
    omega
  · exact hodd_q

/-- A product of odd factors is odd mod 2 (Finset induction; same revert-hf
    pattern as padicValNat_finset_prod above). PROVEN t228. -/
lemma prod_mod_two_of_odd (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ s, f x % 2 = 1) :
    (∏ x ∈ s, f x) % 2 = 1 := by
  classical
  revert hf
  refine Finset.induction_on s ?base ?step
  · intro _
    simp
  · intro a s ha ih hf
    have h1 : f a % 2 = 1 := hf a (Finset.mem_insert_self a s)
    have h2 : (∏ x ∈ s, f x) % 2 = 1 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    rw [Finset.prod_insert ha, Nat.mul_mod, h1, h2]

/-- Gate-ladder step (t228): under (*), v2(5*m+1) >= 2 + omega(m). Each
    q - 1 with q ∈ m.primeFactors is even (primeFactors_odd), so every
    padicValNat 2 (q - 1) >= 1; g3_v2_eq turns the sum into the exact
    identity. This is the shape the FRONTIER-STRENGTHENED 2-ADIC GATE needs:
    the t227 MWIS frontier omega >= 35,217 gives 2^35,219 ∣ 5*m+1, i.e.
    m = -5^-1 mod 2^35,219 (explicit residue: lts/gate2pow35219_t228.json;
    its mod-2^98 truncation is exactly the t220/t224 gate C98 =
    253530120045645880299340641075 - cross-checked t228, and the residue
    is the periodic 2-adic 0x3333...3 = (16^n-1)/5 pattern). PROVEN t228. -/
theorem v2_5m1_ge_two_add_card (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) :
    2 + m.primeFactors.card ≤ padicValNat 2 (5 * m + 1) := by
  have hterm : ∀ q ∈ m.primeFactors, 1 ≤ padicValNat 2 (q - 1) := by
    intro q hq
    have hq_odd : q % 2 = 1 := primeFactors_odd m heq q hq
    have h2 : 2 ∣ q - 1 := by omega
    have hq10 : q - 1 ≠ 0 := by
      have h1q : 1 < q := (Nat.prime_of_mem_primeFactors hq).one_lt
      omega
    obtain ⟨k, hk⟩ := h2
    have hk0 : k ≠ 0 := by
      intro hzero
      rw [hzero] at hk
      omega
    have : Fact (2 : ℕ).Prime := ⟨by decide⟩
    have hmul : padicValNat 2 (2 * k) = 1 + padicValNat 2 k := by
      rw [padicValNat.mul (by norm_num) hk0, padicValNat_self]
    have hq1 : padicValNat 2 (q - 1) = padicValNat 2 (2 * k) := by rw [hk]
    omega
  have hcard : m.primeFactors.card = ∑ q ∈ m.primeFactors, 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
  have hsum : ∑ q ∈ m.primeFactors, 1 ≤ ∑ q ∈ m.primeFactors, padicValNat 2 (q - 1) :=
    Finset.sum_le_sum hterm
  have hg3 := g3_v2_eq m hm0 hsq heq
  omega

/-- Descent parity fact (t228): in EVERY core_split_m split, the excess
    D = 12*M - 5*R is ODD - 12*M is even and 5*R is odd (R is a product of
    odd prime factors, primeFactors_odd). No cardinality hypothesis needed
    (the earlier v2(12M) >= 97 route was overkill). A new structural fact
    about the descent: core_split_m itself only proves 1 <= D. PROVEN t228. -/
theorem core_split_D_odd (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1)
    (r : ℕ) (hr : r ∈ m.primeFactors) :
    Odd (12 * (∏ q ∈ m.primeFactors.erase r, (q - 1)) - 5 * (∏ q ∈ m.primeFactors.erase r, q)) := by
  have hR : (∏ q ∈ m.primeFactors.erase r, q) % 2 = 1 :=
    prod_mod_two_of_odd _ _ (fun q hq => primeFactors_odd m heq q (Finset.mem_of_mem_erase hq))
  obtain ⟨_h1, h2, _h3⟩ := core_split_m m hm0 hsq heq r hr
  have h12M : (12 * ∏ q ∈ m.primeFactors.erase r, (q - 1)) % 2 = 0 := by
    rw [Nat.mul_mod]
    have h12 : 12 % 2 = 0 := by decide
    omega
  simp only [Nat.odd_iff]
  omega

-- ===================== assembly skeleton (t225: the wire is kernel-proven;
--   the isolated open core rigid_kill_m carries the single sorry) =====================

/-- The ISOLATED open core of the Y.H2 kill (t225 restructuring): the single
    remaining mathematical gap, stripped of every kernel-proven gate.

    Hypotheses = the bridge_m_world output (m odd, squarefree, 3 ∤ m,
    5 ∤ m, 96 <= omega(m), the m-world equation 12*phi(m) = 5*m+1) plus
    the ONE gate that needs p-world input (g1: m = 19 mod 96, from
    p % 96 = 1 and p = 5*m + 2). Everything else is derivable INSIDE from
    (heq, hsq, hodd, hbig) in one line each and deliberately NOT a
    hypothesis, to keep the lemma as strong as possible:
      - m != 0 (from heq: m = 0 gives 0 = 1);
      - g2_m_mod_128 (m = 51 mod 128) and g2_full_m_mod_2pow98
        (m = 253530120045645880299340641075 mod 2^98, t220/t224);
      - l3_parity_m, l5_mod5_m (phi(m) = 3 mod 5), l6_m_mod_12 (m = 7 mod 12);
      - l1_pair_kill_m (no prime factor divides another's q - 1),
        l2_giuga_system_m, l5_no_factor_one_mod5 (no factor = 1 mod 5);
      - g3_v2_eq (v2 additivity), core_split_m (the t223 descent split
        (r-1)*(12*M-5*R) = 5*R+1 with 1 <= 12*M-5*R).
    Gate-system consistency (t225 check): the residues are CRT-compatible
    (19 = 51 mod 32, 19 = 7 mod 12, 19 = 1 mod 3, 253...075 = 51 mod 128),
    so no trivial gate-contradiction kill exists - the wall is the
    Diophantine equation itself at Mertens scale.

    Status: OPEN. Census (y2struct_t146): 377,630 structured + broad-random
    corners, ZERO equation survivors, closest approach >= 2^747. Stall map
    (t185-t191, t201): K*=1110 complete size-side; Dirichlet-steerability
    limit (the reachable window is non-constructive); chain-closure
    upward-only; S-unit/Baker stalled; QR consistent; extended search
    information-free (codim-1 Diophantine condition, random survivors
    ~2^-90). Route-B assets: core_split_m (above); smooth_le_3507 /
    two_large_factors / pairwise_no_dvd_pred / e1_cert (n-world draft
    E254576_H2_draft.lean - smoothness does NOT port for free: 12*m96-5 < 0,
    the equation is the only positivity source for D' = 12*M-5*R). -/
theorem rigid_kill_m (m : ℕ)
    (heq : 12 * m.totient = 5 * m + 1)
    (hsq : Squarefree m) (hodd : m % 2 = 1) (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m)
    (hbig : 96 ≤ m.primeFactors.card)
    (hg1 : m % 96 = 19) : False := by
  sorry

/-- Y.H2 target (mirror of def H2 in the merged module
    oeis-a254576.R1.H1.R1.H2.R1.H1.R1, stated as equation => False).
    Kill chain: bridge_m_world -> g1_residue_m / g2_m_mod_128 / g2_full_m_mod_2pow98
    (t220 full-strength 2-adic gate, m = -5^-1 mod 2^98) / l3_parity_m /
    l5_mod5_m / l1_pair_kill_m (ALL proven above as of t148 + t220; bridge_m_world
    now takes the same heq this theorem carries). t225 RESTRUCTURING: this
    theorem is now a KERNEL-PROVEN WIRE - bridge_m_world + g1_residue_m +
    rigid_kill_m - and the single remaining gap is the isolated open core
    rigid_kill_m above. Census evidence
    (y2struct_t146): 377,630 structured + broad-random corners (200k random
    96-subsets, 100k 97-subsets of all 13,503 admissible primes < 2e5, 50k
    depth-2 double swaps), ZERO equation survivors, zero G3 passes, closest
    approach >= 2^747, base96 triple-killed. The open core needs arithmetic
    input at Mertens scale (draft: window rigidity; Dirichlet-steerability
    limit) - the honest remaining research gap. -/
theorem rigid_core_h2 (p : ℕ) (hp : p.Prime) (hsq : Squarefree (p - 2))
    (h3 : ¬ 3 ∣ p - 2) (_hcard : 5 ≤ (p - 2).primeFactors.card) (h96 : p % 96 = 1)
    (h5 : 5 ∣ p - 2) (h97 : 97 ≤ (p - 2).primeFactors.card)
    (heq : p - 1 = Nat.totient (p - 2) * 3) : False := by
  -- m-world bridge (kernel-proven t148): m = (p-2)/5 carries m odd, squarefree,
  -- 3 ∤ m, 5 ∤ m, 96 <= omega(m) and the m-world equation 12*phi(m) = 5*m+1.
  set m := (p - 2) / 5 with hmdef
  obtain ⟨hodd, hsqm, h3m, h5n, hbig, heqm⟩ :=
    bridge_m_world p m hp hsq h3 h96 h5 h97 heq hmdef
  -- the one p-world gate (kernel-proven t148): p % 96 = 1 + p = 5*m+2 => m = 19 mod 96.
  have hp2 : 2 ≤ p := hp.one_lt
  have hp5m2 : p = 5 * m + 2 := by
    have h1 : p - 2 = 5 * m := by
      rw [hmdef]
      exact (Nat.mul_div_cancel' h5).symm
    omega
  have hg1 : m % 96 = 19 := g1_residue_m p m h96 hp5m2
  -- the isolated open core (t225): every other gate is derivable inside rigid_kill_m.
  exact rigid_kill_m m heqm hsqm hodd h3m h5n hbig hg1

/-- Main: the H2 hypothesis of the merged reduction (module def H2, stated
equation => False via the kill chain). bridge_m_world + every gate is kernel-
proven (t148); rigid_core_h2 is a kernel-proven wire since t225; the final
Diophantine kill is rigid_kill_m - the SOLE sorry, the Mertens-scale open
core documented in the header. -/
theorem main : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1.H2 :=
  fun p hp hsq h3 hcard h96 h5 h97 heq =>
    rigid_core_h2 p hp hsq h3 hcard h96 h5 h97 heq

end OMA.A254576YH2

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1_H1_R1.H2 :=
    OMA.A254576YH2.main
