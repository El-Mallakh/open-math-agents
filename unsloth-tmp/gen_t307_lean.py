# t307: gen script for census_bridge_t307.lean (asserts clean + idempotent).
# Kernel-ized 34-prime census bridge: any Finset of valid L-primes with mass
# > 51607/10^6 has >= 34 elements. Zero analysis; zero sorry.
# v3 design (validated in probe_t307_mini2/3/4/5 compile logs, full scale):
#   * abbrev ValidPrime (reducible) - instance search does NOT unfold plain defs.
#   * nthV via List.getD over the explicit 34-prime list (simp-normal AND
#     decide-friendly; match arms are decide-friendly but NOT simp-regular).
#   * chain : structural prefix-mass recursion; bounds/audits by
#     `simp [chain, nthV]; norm_num` - kernel `decide` gets stuck on Rat's
#     WF-gcd normalization.
#   * primality never through `decide` (Nat.Prime decide hits maxRecDepth via
#     prime_def_lt'; minFac decide gets STUCK - WF recursion): interval_cases +
#     norm_num (prime plugin) for nthV_valid; omega's literal-mod handling +
#     norm_num compositeness for the validList33 completeness bridge.
#   * rank fact: FULL-SCALE bounded decide (773 x 34) with maxRecDepth 200000,
#     list-membership hypothesis (no primality evaluation inside).
import os, sys, json
sys.set_int_max_str_digits(1000000)
from fractions import Fraction as F

repo = r"C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\open-math-agents"
d = json.load(open(os.path.join(repo, "unsloth-tmp/t307_precheck_results.json")))
d304 = json.load(open(os.path.join(repo, "unsloth-tmp/t304_literals.json")))

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2, int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]

valid = [p for p in sieve(2000) if p > 541 and p % 13 != 1]
v34 = valid[:34]
assert v34 == d["valid34"] and len(v34) == 34 and v34[33] == 773
assert all(v34[i] < v34[i+1] for i in range(33))
assert v34[0] == 557 and valid[34] == 787
S33 = sum((F(1,p) for p in v34[:33]), F(0)); S34 = sum((F(1,p) for p in v34), F(0))
assert str(S33.numerator) == d["S33_n"] and str(S33.denominator) == d["S33_d"]
assert str(S34.numerator) == d["S34_n"] and str(S34.denominator) == d["S34_d"]
assert (S33.numerator, S33.denominator) == (int(d304["bottom33_sum_n"]), int(d304["bottom33_sum_d"]))
TH = F(51607, 10**6)
assert S33 < TH < S34 and S34 == S33 + F(1,773)

vl34 = ", ".join(map(str, v34))
vl33 = ", ".join(map(str, v34[:33]))

LEAF_DOC = r'''import Mathlib

/-!
# T307: the 34-prime census bridge, KERNELIZED (zero analysis, zero sorry)

Standalone companion to `H2core_sharp_t306.lean` (same pin: Mathlib v4.33.1,
C:/fc/formal-conjectures, `lake env lean`). Leaf:
`oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`.

WHAT THIS CERTIFIES. The F3 wall of the H2 core: a hypothetical solution's
large-prime set L (primes q with q > 541 and q % 13 != 1 - the "valid L-primes"
of the t305 sieve; 547 and 599 are excluded by the mod-13 clause) must satisfy
`sum_L 1/q > 51607/10^6` via the t306 analytic bridge (`sum_lower_gt_decimal`,
c = 25023/25000). t307 turns the census consequence into kernel theorems with
NO analysis:

  * `ValidPrime p` := Nat.Prime p /\ 541 < p /\ p % 13 != 1 (verbatim t305
    filter; an ABBREV so instance search can see through it).
  * `nthV` = the first 34 valid L-primes 557 ... 769, 773 (List.getD form -
    matches t304's bottom33 + [773]; next valid prime after 773 is 787).
  * `chain m` = prefix mass sum of 1/nthV i for i < m (structural recursion).
  * COUNTING: `validList33_complete` (interval_cases + omega/norm_num) - every
    valid prime below 773 is listed; `rank_membership_bdd` (full-scale bounded
    decide) - a listed q below nthV k has rank < k. Hence a set of valid primes
    with max < nthV k has card <= k.
  * `sum_le_chain_33`: any set of valid primes with card <= 33 has mass
    <= chain 33 (induction on card via max'/erase; greedy exchange
    1/max <= 1/nthV k by one_div_le_one_div_of_le).
  * DECIMAL FACTS (norm_num): chain 33 = 0.050520449... < 51607/10^6 (margin
    1.086551e-03); chain 34 = 0.051814110... > 51607/10^6 (margin 2.071101e-04;
    also clears the true threshold -log(Pu)/c = 0.0516075020... by 2.066e-04).
    Exact 92/95-digit fraction audits included.
  * `census_card_ge_34` (PUNCHLINE): any Finset of valid L-primes with mass
    > 51607/10^6 has >= 34 elements. `eq_bottom34_of_mass`: within the bounded
    universe, such a set MUST be exactly the bottom-34.

THE ONE-SLOT-TIGHTER CLAIM. t304's ALGEBRAIC route (R_alg = 0.0502515...) only
forced >= 33 valid primes (census_R_clean = [33, 769]). The t306 ANALYTIC route
raises the bar to 51607/10^6; t307 certifies in kernel that the bottom-33
(0.0505204...) does NOT reach it while the bottom-34 (0.0518141...) does: L
must carry reciprocal mass from AT LEAST 34 primes - one slot tighter than
t304, and 34 is achievable, so the census count is exactly tight.

TIE-IN TO THE SOLUTION (desk-level, documented not proved here). For a
hypothetical solution with large-prime Finset P: t306's `sum_lower_gt_decimal`
gives (51607/10^6 : R) < sum_P (1/q : R); Rat.cast moves the sum to Q (the cast
commutes with the finite sum, both sides rational) so sum_P (1/q : Q) >
51607/10^6, and `census_card_ge_34` yields |P| >= 34. The R-to-Q step is the
only non-kernel link and it lives in the t306/t307 glue.

BUILD LESSONS BANKED HERE (validated in probe_t307_mini2/3/4/5 compile logs):
  * instance search does NOT unfold plain defs: ValidPrime must be an abbrev.
  * `decide` on Nat.Prime hits maxRecDepth (prime_def_lt' recursion); minFac
    decide gets STUCK (WF recursion). Primality proofs => interval_cases +
    norm_num (prime plugin). `547 % 13 = 1 := by decide` is fine (Nat.mod).
  * kernel `decide` gets stuck on Rat comparisons (WF-gcd in normalization):
    rational bounds/audits => `simp [chain, nthV]; norm_num`.
  * match-arm defs are decide-friendly but NOT simp/norm_num-regular;
    List.getD over an explicit list is simp-normal AND decide-friendly.
  * omega discharges literal `%` disequalities (the 547/599 exclusions) - no
    separate mod-branch needed in the completeness bridge (avoids an
    unusedTactic warning).
  * `set_option maxRecDepth 200000 in` for the 773x34 rank decide.

LITERALS: all 34 primes + both exact fraction pairs re-derived by
unsloth-tmp/t307_precheck.py (independent sieve + exact Fractions), embedded by
unsloth-tmp/gen_t307_lean.py; S33 equals the t304 banked bottom33_sum_n/d
exactly (asserted).
-/
'''

HEAD_COMMON = r'''abbrev ValidPrime (p : ℕ) : Prop := Nat.Prime p ∧ 541 < p ∧ p % 13 ≠ 1

instance : DecidablePred ValidPrime := inferInstance

/-- The (k+1)-th valid L-prime, 0-indexed; 0 for k >= 34 (never used there). -/
def nthV (k : ℕ) : ℕ := [@@VL34@@].getD k 0

/-- The bottom-34 valid L-primes as a Finset (557 ... 773). -/
def validBottom34 : Finset ℕ := (Finset.range 34).image nthV

/-- The valid L-primes below 773 (the bottom-33), as a List for membership decides. -/
def validList33 : List ℕ := [@@VL33@@]

/-- Prefix mass chain: structural recursion, kernel-friendly. -/
def chain : ℕ → ℚ
  | 0 => 0
  | k + 1 => chain k + (1 : ℚ) / (nthV k : ℚ)

theorem chain_succ (k : ℕ) : chain (k + 1) = chain k + (1 : ℚ) / (nthV k : ℚ) := rfl

-- Bounded decide facts (getD evaluation only - no primality inside):
theorem nthV_le_773 : ∀ k ∈ Finset.range 34, nthV k ≤ 773 := by decide

theorem nthV_injOn_bdd : ∀ a ∈ Finset.range 34, ∀ b ∈ Finset.range 34, nthV a = nthV b → a = b := by decide

theorem nthV_pos_bdd : ∀ i ∈ Finset.range 34, 0 < nthV i := by decide

-- Primality facts: interval_cases + norm_num (the prime plugin). `decide` on
-- Nat.Prime hits maxRecDepth per the banked lesson; minFac decide gets stuck.
theorem nthV_valid : ∀ i ∈ Finset.range 34, ValidPrime (nthV i) := by
  intro i hi
  have hil : i < 34 := Finset.mem_range.mp hi
  interval_cases i
  all_goals simp [nthV]
  all_goals exact ⟨by norm_num, by norm_num, by norm_num⟩

-- Completeness of the table: every valid prime below 773 is in validList33.
-- omega discharges q <= 541 (from 541 < q) AND the q % 13 = 1 exclusions
-- (547, 599) via its literal-mod handling; norm_num refutes the composites.
theorem validList33_complete (q : ℕ) (hq : ValidPrime q) (h : q ∈ Finset.range 773) :
    q ∈ validList33 := by
  have hq773 : q < 773 := Finset.mem_range.mp h
  interval_cases q
  all_goals first
    | decide
    | (exfalso; omega)
    | (exfalso; exact absurd hq.1 (by norm_num))

-- Rank counting at full scale: the list-membership hypothesis keeps the decide
-- free of primality evaluation (short-circuit + shallow getD reduction).
set_option maxRecDepth 200000 in
theorem rank_membership_bdd :
    ∀ q ∈ Finset.range 773, q ∈ validList33 → ∀ k ∈ Finset.range 34, q < nthV k →
      q ∈ (Finset.range k).image nthV := by decide

theorem rank_membership (q k : ℕ) (hq : ValidPrime q) (hk : k < 34) (hlt : q < nthV k) :
    q ∈ (Finset.range k).image nthV := by
  have hle : nthV k ≤ 773 := nthV_le_773 k (Finset.mem_range.mpr hk)
  have hq773 : q ∈ Finset.range 773 := Finset.mem_range.mpr (by omega)
  exact rank_membership_bdd q hq773 (validList33_complete q hq hq773) k (Finset.mem_range.mpr hk) hlt

-- AUDIT + BOUNDS: the t305/t306 decimal numbers, kernel-certified by norm_num
-- (0.05052044902488441 / 0.051814110085686475).
theorem chain33_exact : chain 33 = (@@S33N@@ : ℚ) / (@@S33D@@ : ℚ) := by simp [chain, nthV]; norm_num

theorem chain34_exact : chain 34 = (@@S34N@@ : ℚ) / (@@S34D@@ : ℚ) := by simp [chain, nthV]; norm_num

theorem chain33_lt_bound : chain 33 < (51607 : ℚ) / 1000000 := by simp [chain, nthV]; norm_num

theorem chain34_gt_bound : (51607 : ℚ) / 1000000 < chain 34 := by simp [chain, nthV]; norm_num

theorem chain_mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ 33) : chain a ≤ chain b := by
  have key : ∀ d : ℕ, ∀ hd : d ≤ 33 - a, chain a ≤ chain (a + d) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd
      have hd' : d ≤ 33 - a := by omega
      have h1 : a + (d + 1) = (a + d) + 1 := by omega
      rw [h1, chain_succ]
      have hpos : 0 ≤ (1 : ℚ) / (nthV (a + d) : ℚ) := by
        have hlt : a + d < 34 := by omega
        have hnth : 0 < nthV (a + d) := nthV_pos_bdd (a + d) (Finset.mem_range.mpr hlt)
        exact le_of_lt (one_div_pos.mpr (by exact_mod_cast hnth))
      exact le_trans (ih hd') (le_add_of_nonneg_right hpos)
  obtain ⟨d, hd⟩ := Nat.le.dest hab
  have hdle : d ≤ 33 - a := by omega
  have hres := key d hdle
  rw [hd] at hres
  exact hres

-- The core greedy bound: any set of valid primes with card <= 33 has mass <= chain 33.
theorem sum_le_chain_33 (L : Finset ℕ) (hL : ∀ q ∈ L, ValidPrime q) (hcard : L.card ≤ 33) :
    ∑ q ∈ L, (1 : ℚ) / (q : ℚ) ≤ chain 33 := by
  have key : ∀ k : ℕ, k ≤ 33 → ∀ s : Finset ℕ, s.card = k → (∀ q ∈ s, ValidPrime q) →
      ∑ q ∈ s, (1 : ℚ) / (q : ℚ) ≤ chain k := by
    intro k
    induction k with
    | zero =>
      intro _ s hs _
      have : s = ∅ := Finset.card_eq_zero.mp hs
      subst this
      simp [chain]
    | succ k ih =>
      intro hk33 s hs hsL
      have hpos : 0 < s.card := by omega
      have hne : s.Nonempty := Finset.card_pos.mp hpos
      have hMmem : s.max' hne ∈ s := Finset.max'_mem _ hne
      have hsCard : (s.erase (s.max' hne)).card = k := by
        rw [Finset.card_erase_of_mem hMmem, hs]
        omega
      have hsum : ∑ q ∈ s, (1 : ℚ) / (q : ℚ)
          = (1 : ℚ) / (s.max' hne : ℚ) + ∑ q ∈ s.erase (s.max' hne), (1 : ℚ) / (q : ℚ) := by
        conv_lhs => rw [← Finset.insert_erase hMmem]
        rw [Finset.sum_insert (Finset.notMem_erase _ s)]
      have hIH : ∑ q ∈ s.erase (s.max' hne), (1 : ℚ) / (q : ℚ) ≤ chain k :=
        ih (by omega) _ hsCard (fun q hq => hsL q (Finset.mem_of_mem_erase hq))
      have hnthv : ValidPrime (nthV k) := nthV_valid k (Finset.mem_range.mpr (by omega))
      have hnthk : nthV k ≤ s.max' hne := by
        by_contra hcon
        push Not at hcon
        have hsub : s ⊆ (Finset.range k).image nthV := by
          intro q hq
          exact rank_membership q k (hsL q hq) (by omega) (by
            have := Finset.le_max' s q hq
            omega)
        have hcl : s.card ≤ ((Finset.range k).image nthV).card := Finset.card_le_card hsub
        have him : ((Finset.range k).image nthV).card ≤ k :=
          le_trans Finset.card_image_le (by rw [Finset.card_range])
        omega
      have hdiv : (1 : ℚ) / (s.max' hne : ℚ) ≤ (1 : ℚ) / (nthV k : ℚ) := by
        apply one_div_le_one_div_of_le
        · exact_mod_cast (by have := hnthv.2.1; omega : 0 < nthV k)
        · exact_mod_cast hnthk
      calc ∑ q ∈ s, (1 : ℚ) / (q : ℚ)
          = (1 : ℚ) / (s.max' hne : ℚ) + ∑ q ∈ s.erase (s.max' hne), (1 : ℚ) / (q : ℚ) := hsum
        _ ≤ (1 : ℚ) / (nthV k : ℚ) + chain k := add_le_add hdiv hIH
        _ = chain (k + 1) := by rw [add_comm]; exact (chain_succ k).symm
  exact le_trans (key L.card hcard L rfl hL) (chain_mono L.card 33 hcard (by norm_num))

/-- PUNCHLINE: mass > 51607/10^6 forces at least 34 valid L-primes. -/
theorem census_card_ge_34 (L : Finset ℕ) (hL : ∀ q ∈ L, ValidPrime q)
    (hS : (51607 : ℚ) / 1000000 < ∑ q ∈ L, (1 : ℚ) / (q : ℚ)) : 34 ≤ L.card := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ q ∈ L, (1 : ℚ) / (q : ℚ) ≤ chain 33 := sum_le_chain_33 L hL (by omega)
  have h2 : chain 33 < (51607 : ℚ) / 1000000 := chain33_lt_bound
  linarith

theorem bottom34_card : validBottom34.card = 34 := by
  show ((Finset.range 34).image nthV).card = 34
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range 34
  · intro x hx y hy hxy
    exact nthV_injOn_bdd x (Finset.mem_range.mpr (Finset.mem_range.mp hx))
      y (Finset.mem_range.mpr (Finset.mem_range.mp hy)) hxy

/-- Bounded-universe form: inside the bottom-34, excess mass forces equality. -/
theorem eq_bottom34_of_mass (L : Finset ℕ) (hsub : L ⊆ validBottom34)
    (hS : (51607 : ℚ) / 1000000 < ∑ q ∈ L, (1 : ℚ) / (q : ℚ)) : L = validBottom34 := by
  have hL : ∀ q ∈ L, ValidPrime q := by
    intro q hq
    rcases Finset.mem_image.mp (hsub hq) with ⟨i, hi, rfl⟩
    exact nthV_valid i hi
  have hcard : 34 ≤ L.card := census_card_ge_34 L hL hS
  have hle : L.card ≤ validBottom34.card := Finset.card_le_card hsub
  have h34 : validBottom34.card = 34 := bottom34_card
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

-- axiom profile (evidence): expect [propext, Classical.choice, Quot.sound]
#print axioms chain_succ
#print axioms nthV_le_773
#print axioms nthV_injOn_bdd
#print axioms nthV_pos_bdd
#print axioms nthV_valid
#print axioms validList33_complete
#print axioms rank_membership_bdd
#print axioms rank_membership
#print axioms chain33_exact
#print axioms chain34_exact
#print axioms chain33_lt_bound
#print axioms chain34_gt_bound
#print axioms chain_mono
#print axioms sum_le_chain_33
#print axioms census_card_ge_34
#print axioms bottom34_card
#print axioms eq_bottom34_of_mass
'''

LEAF = LEAF_DOC + "\n\n" + HEAD_COMMON

for tok, val in (("@@VL34@@", vl34), ("@@VL33@@", vl33), ("@@S33N@@", d["S33_n"]),
                 ("@@S33D@@", d["S33_d"]), ("@@S34N@@", d["S34_n"]), ("@@S34D@@", d["S34_d"])):
    LEAF = LEAF.replace(tok, val)
assert "@@" not in LEAF

# house-style self-checks: blank line before first decl; no sorry in CODE
# (docstrings/comments stripped first - the leaf docstring says "zero sorry"); inventory
import re
def strip_doc_comments(t):
    t = re.sub(r"/-!.*?-/", "", t, flags=re.S)
    t = re.sub(r"--[^\n]*", "", t)
    return t
first_decl = LEAF.index("abbrev ValidPrime")
assert LEAF[first_decl-2:first_decl] == "\n\n", "header glue bug"
assert "sorry" not in strip_doc_comments(LEAF), "sorry present in code"
for t in ("census_card_ge_34", "sum_le_chain_33", "rank_membership", "validList33_complete",
          "chain33_lt_bound", "chain34_gt_bound", "eq_bottom34_of_mass",
          "bottom34_card", "chain_mono", "nthV_valid", "chain33_exact", "chain34_exact",
          "rank_membership_bdd", "chain_succ", "nthV_le_773"):
    assert ("theorem " + t) in LEAF, "leaf missing " + t
assert LEAF.count(chr(10) + "theorem ") == 17, "theorem count: %d" % LEAF.count(chr(10) + "theorem ")

out = {
  "leaf_scratch": os.path.join(repo, ".oma/scratch/census_bridge_t307.lean"),
  "leaf_mirror": os.path.join(repo, "unsloth-tmp/census_bridge_t307.lean"),
  "valid34": v34, "S33_float": d["S33_float"], "S34_float": d["S34_float"],
  "margin33_float": d["margin33_float"], "margin34_float": d["margin34_float"],
  "theorem_count_leaf": LEAF.count(chr(10) + "theorem "),
}
open(out["leaf_scratch"], "w", encoding="utf-8").write(LEAF)
open(out["leaf_mirror"], "w", encoding="utf-8").write(LEAF)
json.dump(out, open(os.path.join(repo, "unsloth-tmp/t307_gen_check.json"), "w"), indent=1)
print("GEN OK: leaf %d lines (%d theorems); asserts clean" % (
    LEAF.count(chr(10)), LEAF.count(chr(10) + "theorem ")))
