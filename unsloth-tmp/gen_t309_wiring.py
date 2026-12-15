# gen_t309_wiring.py - builds wiring_t309.lean (t309): END-TO-END kernel file
# for leaf oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.
# = t306 analysis section VERBATIM (H2core_sharp_t306.lean, set_option line to
# EOF) + t307/t308 census+glue section VERBATIM (glue_bridge_t308.lean,
# abbrev ValidPrime to EOF) + NEW t309 wiring section (probe-validated,
# probe_t309.lean r2 RC=0). Asserts: boundaries unique, kit markers present,
# zero name collisions (A vs B vs wiring), no sorry in wiring, mirror identity,
# idempotence.
import re, hashlib

A_PATH = ".oma/scratch/H2core_sharp_t306.lean"
B_PATH = ".oma/scratch/glue_bridge_t308.lean"
OUT    = ".oma/scratch/wiring_t309.lean"
MIRROR = "unsloth-tmp/wiring_t309.lean"

HEADER = """-- wiring_t309.lean (t309) - END-TO-END kernel file for leaf
-- oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 ("13-in-S branch kill").
-- = t306 analysis section VERBATIM (H2core_sharp_t306.lean, set_option line to
-- EOF: factor/Pun/Pud/uPu + 10 analytic theorems incl. sum_lower_gt_decimal)
-- + t307/t308 census+glue section VERBATIM (glue_bridge_t308.lean, abbrev
-- ValidPrime to EOF: ValidPrime + census + R_to_Q + census_step)
-- + NEW t309 wiring section (probe-validated: probe_t309.lean r1 RC=1 ->
-- r2 RC=0 zero warnings). Zero name collisions between source sections
-- (asserted below). Zero sorry. Pin: Mathlib v4.33.1.

"""

WIRING = """-- ============================================================================
-- t309 WIRING SECTION (new): the desk tie-in for this leaf. H1's hypotheses
-- feed the kit above as follows:
--   * h13 (13 in n.primeFactors) + hmut (mutual q % r != 1) give
--     q % 13 != 1 for every q in primeFactors  -> ValidPrime's mod clause;
--   * the >= 1024 filter bound gives 547 <= q (hence 541 < q) by omega;
--   * primality comes from Nat.prime_of_mem_primeFactors;
--   * t306's product hypothesis (P = prod factor, 0 < P <= Pun/Pud) yields
--     the mass bound sum 1/q > 51607/10^6 via sum_lower_gt_decimal;
--   * census_step then closes 34 <= (largeP n).card.
-- HONEST NOTE 1: this leaf ALSO hypothesizes 244 <= card(filter >= 1024),
-- which subsumes the 34 bound (big_subsumes below). The kit's force lands
-- on sibling nodes where the large-prime count is NOT a hypothesis.
-- HONEST NOTE 2: the remaining H1 steps - instantiating the product bound
-- for the actual large-prime set, and the final contradiction
-- n + 1 != 3 * n.totient from hdiv/h2pow/hmod/hmut - are the
-- literature-side work, outside this file.
-- ============================================================================

def largeP (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun q => 1024 ≤ q)

/-- The wiring core: H1's h13 + hmut + the filter bound make every large
prime a ValidPrime (t307's sieve predicate, verbatim). -/
theorem valid_of_mem_largeP (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (q : ℕ) (hq : q ∈ largeP n) : ValidPrime q := by
  obtain ⟨hqF, -⟩ := Finset.mem_filter.mp hq
  have hqB : 1024 ≤ q := (Finset.mem_filter.mp hq).2
  exact ⟨Nat.prime_of_mem_primeFactors hqF, by omega, hmut 13 h13 q hqF⟩

/-- Mass-bound route: any lane holding the t306 R-side mass bound for
largeP closes the census in one call. -/
theorem census_of_leaf_mass (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (hMass : ∑ q ∈ largeP n, (1:ℝ)/q > 51607/10^6) :
    34 ≤ (largeP n).card :=
  census_step (largeP n) (fun q hq => valid_of_mem_largeP n h13 hmut q hq) hMass

/-- Product-bound route: t306's product hypothesis (P = prod (q-1)/q over
largeP, positive, <= Pun/Pud) feeds sum_lower_gt_decimal, so the product
bound is the ONLY literature-side hypothesis left for the census stage. -/
theorem census_of_leaf_prod (n : ℕ) (h13 : 13 ∈ n.primeFactors)
    (hmut : ∀ r ∈ n.primeFactors, ∀ q ∈ n.primeFactors, q % r ≠ 1)
    (P : ℝ) (hPdef : P = ∏ q ∈ largeP n, factor q) (hPpos : 0 < P)
    (hPLE : P ≤ (Pun:ℝ)/(Pud:ℝ)) :
    34 ≤ (largeP n).card :=
  census_step (largeP n) (fun q hq => valid_of_mem_largeP n h13 hmut q hq)
    (sum_lower_gt_decimal (largeP n) (fun q hq => by
      have h : 1024 ≤ q := (Finset.mem_filter.mp hq).2
      omega) P hPdef hPpos hPLE)

/-- The subsumption note: this leaf's own hbig hypothesis (244 <= card)
already implies the census bound. -/
theorem big_subsumes (k : ℕ) (h : 244 ≤ k) : 34 ≤ k := by omega

-- t309 axiom profile (evidence): expect subsets of [propext, Classical.choice, Quot.sound]
#print axioms valid_of_mem_largeP
#print axioms census_of_leaf_mass
#print axioms census_of_leaf_prod
#print axioms big_subsumes
"""

SEP = "\n-- ============ t307/t308 census + glue section (verbatim) ============\n\n"

def build():
    a_lines = open(A_PATH, encoding="utf-8").read().splitlines(keepends=True)
    b_lines = open(B_PATH, encoding="utf-8").read().splitlines(keepends=True)
    a_starts = [i for i, l in enumerate(a_lines) if l.startswith("set_option maxHeartbeats")]
    b_starts = [i for i, l in enumerate(b_lines) if l.startswith("abbrev ValidPrime")]
    assert len(a_starts) == 1, f"A boundary not unique: {a_starts}"
    assert len(b_starts) == 1, f"B boundary not unique: {b_starts}"
    A = "".join(a_lines[a_starts[0]:])
    B = "".join(b_lines[b_starts[0]:])
    for m in ["noncomputable def factor", "def Pun : ℕ", "def Pud : ℕ",
              "theorem sum_lower_gt_decimal", "#print axioms sum_lower_gt_decimal"]:
        assert m in A, f"A missing {m}"
    for m in ["abbrev ValidPrime", "theorem census_card_ge_34", "theorem R_to_Q",
              "theorem census_step", "#print axioms census_step"]:
        assert m in B, f"B missing {m}"
    pat = re.compile(r"^(?:noncomputable\s+)?(?:abbrev|def|theorem|lemma|instance)"
                     r"\s+([A-Za-z_][\w.]*)", re.M)
    na, nb, nw = set(pat.findall(A)), set(pat.findall(B)), set(pat.findall(WIRING))
    assert not (na & nb), f"A/B collisions: {sorted(na & nb)}"
    assert not (na & nw) and not (nb & nw), f"wiring collisions: {sorted((na|nb) & nw)}"
    for m in ["def largeP", "theorem valid_of_mem_largeP", "theorem census_of_leaf_mass",
              "theorem census_of_leaf_prod", "theorem big_subsumes",
              "#print axioms census_of_leaf_prod"]:
        assert m in WIRING, f"wiring missing {m}"
    assert "sorry" not in WIRING, "sorry in wiring"
    doc = HEADER + "import Mathlib\n\n" + A
    if not doc.endswith("\n"): doc += "\n"
    doc += SEP + B
    if not doc.endswith("\n"): doc += "\n"
    doc += "\n" + WIRING
    return doc, len(A.splitlines()), len(B.splitlines())

doc, la, lb = build()
doc2, _, _ = build()
assert doc == doc2, "idempotence failed"
open(OUT, "w", encoding="utf-8", newline="\n").write(doc)
open(MIRROR, "w", encoding="utf-8", newline="\n").write(doc)
assert open(OUT, encoding="utf-8").read() == open(MIRROR, encoding="utf-8").read(), "mirror differs"
n_lines = len(doc.splitlines())
sha = hashlib.sha256(doc.encode("utf-8")).hexdigest()[:16]
print(f"OK wiring_t309.lean: {n_lines} lines (A={la} + B={lb} verbatim + header/wiring), sha256:{sha}")
print(f"mirrored to {MIRROR}; idempotent; zero collisions; no sorry in wiring")
