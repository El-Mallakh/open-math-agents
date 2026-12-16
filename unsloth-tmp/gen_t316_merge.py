import json, os, re, shutil

# gen_t316_merge.py (t316) - merge wall_t315.lean + wiring_t309.lean ->
# wiring_t316.lean; emit probe_t316.lean + t316_section.lean +
# t316_precheck.json. Verbatim-move discipline: every literal (Pun/Pud/...)
# copied by line-match, never retyped. Collisions {factor, Pun, Pud}:
# asserted byte-identical in both sources; wall-side copies win, wiring-side
# dropped. Merge order: wall_t315.lean stays byte-verbatim (import line
# stripped); wiring text appended after - bare-identifier audit showed all
# unqualified `log` occurrences in wiring are comment-only, so the wall-side
# `open Nat` bleed is safe (probe + full compile are the real check).

TMP = r"C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\open-math-agents\unsloth-tmp"
SC  = r"C:\Users\George\Documents\Unsloth Studio\Projects\Math-problems-863f7f93\open-math-agents\.oma\scratch"

wall_lines   = open(os.path.join(TMP, "wall_t315.lean"),  encoding="utf-8").read().splitlines()
wiring_lines = open(os.path.join(TMP, "wiring_t309.lean"), encoding="utf-8").read().splitlines()
pre = {}

# ---------- wall side: strip its single import line ----------
imp_w = sum(1 for l in wall_lines if l.strip() == "import Mathlib")
assert imp_w == 1, imp_w
wall_body = "\n".join(l for l in wall_lines if l.strip() != "import Mathlib")
pre["wall_imports_stripped"] = imp_w

# ---------- wiring side: split at import; header (before import) replaced ----------
i_imp = next(i for i, l in enumerate(wiring_lines) if l.strip() == "import Mathlib")
wire_tail = wiring_lines[i_imp + 1:]

# ---------- colliding defs: byte-identical assert, drop from wiring tail ----------
COLLIDE = ["noncomputable def factor", "def Pun :", "def Pud :"]
coll = {}
for pref in COLLIDE:
    hw = [l for l in wall_lines if l.startswith(pref)]
    hc = [l for l in wiring_lines if l.startswith(pref)]
    assert len(hw) == 1 and len(hc) == 1, (pref, len(hw), len(hc))
    assert hw[0] == hc[0], pref          # byte-identical - the merge hinge
    coll[pref] = True
pre["collisions_identical"] = coll

kept, dropped = [], 0
for l in wire_tail:
    if any(l.startswith(p) for p in COLLIDE):
        dropped += 1
        continue
    kept.append(l)
assert dropped == 3, dropped

# t316 r1 lesson (compile_wiring_t316_r1.log): the wall-side `open Nat` bleed
# (wall_t315 lines 203/304) makes bare `div_mul_div_comm` resolve to
# Nat.div_mul_div_comm (Data/Nat/Prime/Basic.lean) - its pattern displays the
# same ?a/?b*(?c/?d) but is Nat-typed and never matches an RD goal; standalone
# wiring_t309.lean is RC=0 (compile_wiring_t309_r2.log). ONE targeted
# qualification below; everything else stays verbatim.
QUAL_OLD = "rw [h1, div_mul_div_comm]"
QUAL_NEW = "rw [h1, _root_.div_mul_div_comm]"
assert any(l.startswith("noncomputable def uPu") for l in kept)   # uPu survives
assert any(l.strip() == "open Set Real" for l in kept)
assert any(l.strip() == "set_option maxHeartbeats 800000" for l in kept)
pre["wiring_defs_dropped"] = dropped
wire_tail_txt = "\n".join(kept)
assert wire_tail_txt.count(QUAL_OLD) == 1, wire_tail_txt.count(QUAL_OLD)
wire_tail_txt = wire_tail_txt.replace(QUAL_OLD, QUAL_NEW)
assert QUAL_NEW in wire_tail_txt and "div_mul_div_comm]" in wire_tail_txt
pre["qualified_rewrites"] = 1

# ---------- verbatim lines the probe needs (extracted, never retyped) ----------
def one_line(lines, pref, tag):
    hits = [l for l in lines if l.startswith(pref)]
    assert len(hits) == 1, (tag, len(hits))
    return hits[0]

l_factor = one_line(wall_lines, "noncomputable def factor", "factor")
l_pun   = one_line(wall_lines, "def Pun :", "Pun")
l_pud   = one_line(wall_lines, "def Pud :", "Pud")
l_wlp   = one_line(wall_lines, "def wallLp", "wallLp")
l_vp    = one_line(wiring_lines, "abbrev ValidPrime", "ValidPrime")

# ---------- signature-drift guards for the probe axiom stubs ----------
wall_txt   = "\n".join(wall_lines)
wiring_txt = "\n".join(wiring_lines)
for guard, src in [
    ("lemma wall_r547_bridge (r : \u2115) (hr : r.Prime) (h541 : 541 < r) (hne : r \u2260 547) :", wall_txt),
    ("theorem census_step (L : Finset \u2115) (hVP : \u2200 q \u2208 L, ValidPrime q)", wiring_txt),
    ("(hPLE : P \u2264 (Pun:\u211D)/(Pud:\u211D)) :", wiring_txt),
    ("theorem sum_lower_gt_decimal (L : Finset \u2115) (hL : \u2200 q \u2208 L, 547 \u2264 q)", wiring_txt),
    ("theorem wall_mass_upper_Lp (n : \u2115) (hsq : Squarefree n) (hodd : n % 2 = 1)", wall_txt),
    ("(hbig : 244 \u2264 (n.primeFactors.filter (fun q => 1024 \u2264 q)).card) :", wall_txt),
]:
    assert guard in src, guard
pre["sig_guards"] = 6

# ---------- the new t316 section ----------
T316 = """-- ============================================================================
-- t316 WIRING SECTION (new): census_of_leaf_Lp - the L'-route census with the
-- product bound PROVED from leaf hypotheses (wall_mass_upper_Lp, t315
-- milestone) instead of hypothesized. Contrast census_of_leaf_prod (t309,
-- largeP route): that one takes (P, hPdef, hPpos, hPLE) as hypotheses - the
-- census's only literature-side hypothesis. Here hPLE is discharged by
-- wall_mass_upper_Lp and hPpos is kernel-proved from 547 <= q.
-- HONEST NOTE 1: for THIS leaf the conclusion is subsumed by its own hbig
-- (244-count, and wallLp n >= largeP n elementwise); the value of the chain
-- is (i) sibling nodes without a count hypothesis, (ii) a fully kernel-verified
-- census stage - when the final contradiction n + 1 != 3*phi(n) is landed,
-- nothing above it is literature-side.
-- HONEST NOTE 2: instantiation at the leaf needs heq by exact_mod_cast from
-- the Nat-form equation; hsq/h3/h5/hodd/h13/hmut/hbig come from the leaf's
-- hypothesis set (see NOTES t315/t316 for the per-hypothesis sourcing).
-- ============================================================================

/-- Every q \u2208 wallLp n is a ValidPrime: primality from primeFactors,
541 < q from the filter, q % 13 \u2260 1 from hmut applied at r = 13. -/
theorem valid_of_mem_wallLp (n : \u2115) (h13 : 13 \u2208 n.primeFactors)
    (hmut : \u2200 r \u2208 n.primeFactors, \u2200 q \u2208 n.primeFactors, q % r \u2260 1)
    (q : \u2115) (hq : q \u2208 wallLp n) : ValidPrime q := by
  obtain \u27e8hqF, hq541\u27e9 := Finset.mem_filter.mp hq
  exact \u27e8Nat.prime_of_mem_primeFactors hqF, by omega, hmut 13 h13 q hqF\u27e9

/-- wallLp members are >= 547: q is prime and > 541; q = 547 gives 547 \u2264 q,
otherwise the kernel 541 -> 557 bridge (wall_r547_bridge) does. -/
theorem wallLp_ge_547 (n q : \u2115) (hq : q \u2208 wallLp n) : 547 \u2264 q := by
  obtain \u27e8hqF, hq541\u27e9 := Finset.mem_filter.mp hq
  have hp : q.Prime := Nat.prime_of_mem_primeFactors hqF
  by_cases h : q = 547
  \u00b7 omega
  \u00b7 have hbridge := wall_r547_bridge q hp hq541 h
    omega

/-- The product over wallLp is positive: every factor is positive at q >= 547
(same div_pos spine as t306's factor_ne_zero, via Finset.prod_pos). -/
theorem wallLp_prod_pos (n : \u2115) (hq547 : \u2200 q \u2208 wallLp n, 547 \u2264 q) :
    0 < \u220f q \u2208 wallLp n, factor q := by
  refine Finset.prod_pos fun q hq => ?_
  have hqR : (547:\u211D) \u2264 q := by exact_mod_cast hq547 q hq
  have hqpos : (0:\u211D) < q := by linarith
  have hpos : (0:\u211D) < factor q := by
    simp only [factor]
    exact div_pos (by linarith) (by linarith)
  exact hpos

/-- **census_of_leaf_Lp (t316 MILESTONE)**: the L'-route census. From the
leaf's own hypotheses - squarefree, odd, \u00ac3\u2223n, \u00ac5\u2223n, 13 \u2208 primeFactors,
mutual q % r \u2260 1, the equation cast, and the 244-count - the product bound
over wallLp n = primeFactors.filter (541 < \u00b7) is PROVED
(wall_mass_upper_Lp), so census_step fires: 34 \u2264 (wallLp n).card.
No literature-side hypothesis anywhere in the chain. -/
theorem census_of_leaf_Lp (n : \u2115) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (h3 : \u00ac 3 \u2223 n) (h5 : \u00ac 5 \u2223 n) (h13 : 13 \u2208 n.primeFactors)
    (hmut : \u2200 r \u2208 n.primeFactors, \u2200 q \u2208 n.primeFactors, q % r \u2260 1)
    (heq : (n : \u211D) + 1 = 3 * (n.totient : \u211D))
    (hbig : 244 \u2264 (n.primeFactors.filter (fun q => 1024 \u2264 q)).card) :
    34 \u2264 (wallLp n).card :=
  census_step (wallLp n) (fun q hq => valid_of_mem_wallLp n h13 hmut q hq)
    (sum_lower_gt_decimal (wallLp n) (fun q hq => wallLp_ge_547 n q hq)
      (\u220f q \u2208 wallLp n, factor q) rfl
      (wallLp_prod_pos n (fun q hq => wallLp_ge_547 n q hq))
      (wall_mass_upper_Lp n hsq hodd h3 h5 h13 hmut heq hbig))

-- t316 axiom profile evidence (expect subsets of [propext, Classical.choice,
-- Quot.sound]; census_of_leaf_Lp additionally shows the t315 milestone):
#print axioms valid_of_mem_wallLp
#print axioms wallLp_ge_547
#print axioms wallLp_prod_pos
#print axioms census_of_leaf_Lp
"""

pre["t316_new_decls"] = sorted(set(re.findall(
    r"^theorem ([A-Za-z_]\w*)", T316, re.M)))
assert pre["t316_new_decls"] == ["census_of_leaf_Lp", "valid_of_mem_wallLp",
                                 "wallLp_ge_547", "wallLp_prod_pos"], pre["t316_new_decls"]
open(os.path.join(TMP, "t316_section.lean"), "w", encoding="utf-8").write(
    "-- t316_section.lean - the new section standalone (kit handoff artifact)\n\n" + T316)

# ---------- assemble wiring_t316.lean ----------
header = """-- wiring_t316.lean (t316) - L'-ROUTE CENSUS WIRING for leaf
-- oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.
-- = wall_t315.lean VERBATIM (import line stripped; 83 decls: t304 window
-- slice + wall_t314 kit + t315 coverage package incl. wall_mass_upper_Lp)
-- + wiring_t309.lean sections (t306 analysis + t307/t308 census/glue + t309
-- wiring; header/import stripped; the three colliding defs factor/Pun/Pud
-- DROPPED here - byte-identical copies in the t304 slice above win)
-- + t316 section (4 decls: valid_of_mem_wallLp, wallLp_ge_547,
-- wallLp_prod_pos, census_of_leaf_Lp = census with the product bound PROVED
-- from leaf hypotheses via wall_mass_upper_Lp - no literature-side
-- hypothesis anywhere in the census chain).
-- Deviations from pure verbatim: wiring header/import stripped; wiring-side
-- factor/Pun/Pud defs dropped (identical wall copies win); ONE rewrite
-- qualified (_root_.div_mul_div_comm - open-Nat bleed lesson, see the
-- provenance comment at the wiring section boundary).
-- Probe: probe_t316.lean (stubbed kit signatures as axioms; see compile
-- logs). Precheck: t316_precheck.json (all asserts clean). Pin: Mathlib
-- v4.33.1 (C:/fc/formal-conjectures, lake env lean).

import Mathlib

"""

prov = ("-- ============ wiring_t309.lean sections VERBATIM (from its line 13; "
        "header + import stripped;\n-- factor/Pun/Pud defs DROPPED - the "
        "byte-identical copies in the t304 slice above win; uPu kept; ONE\n"
        "-- rewrite QUALIFIED: div_mul_div_comm -> _root_. (open-Nat bleed "
        "resolves the bare name to\n-- Nat.div_mul_div_comm, whose Nat-typed "
        "pattern cannot match the RD goal - r1 error\n-- evidence: "
        "compile_wiring_t316_r1.log; standalone baseline RC=0: "
        "compile_wiring_t309_r2.log)) ============\n\n")

final = header + wall_body + "\n\n" + prov + wire_tail_txt + "\n\n" + T316

# ---------- final-text assertions ----------
def declnames(txt):
    return re.findall(r"^(?:noncomputable )?(?:lemma|theorem|def|abbrev|structure|instance)\s+([A-Za-z_][\w.']*)", txt, re.M)

names = declnames(final)
assert len(names) == len(set(names)), [n for n in set(names) if names.count(n) > 1]
assert len(names) == 83 + 42 + 4, len(names)
for c in ["census_of_leaf_Lp", "valid_of_mem_wallLp", "wallLp_ge_547", "wallLp_prod_pos",
          "wall_mass_upper_Lp", "census_step", "sum_lower_gt_decimal", "ValidPrime",
          "wall_r547_bridge", "largeP", "census_of_leaf_prod", "mass_upper"]:
    assert c in names, c
assert final.count("noncomputable def factor") == 1
assert final.count("def Pun :") == 1
assert final.count("def Pud :") == 1
assert final.count("import Mathlib") == 1
assert "\nsorry" not in final and " sorry" not in final.replace("Zero sorry", "").replace("no sorryAx", "")
assert not any(l.startswith("axiom ") for l in final.splitlines())
for must in ["census_step (wallLp n)", "wall_mass_upper_Lp n hsq hodd h3 h5 h13 hmut heq hbig",
             "Finset.prod_pos", "wall_r547_bridge q hp hq541 h",
             "(\u220f q \u2208 wallLp n, factor q) rfl"]:
    assert must in final, must
pre["final_decl_count"] = len(names)
pre["final_lines"] = final.count("\n") + 1

open(os.path.join(TMP, "wiring_t316.lean"), "w", encoding="utf-8", newline="\n").write(final + "\n")

# ---------- probe file: real defs + exact-sig axiom stubs + the section ----------
stubs = """-- probe_t316.lean (t316) - validates the 4 new t316 decls' proof terms
-- against real defs + EXACT-signature axiom stubs of the kit they consume
-- (stubbed, not proved - banked probe lesson). census_of_leaf_Lp's axiom
-- profile here shows the 4 stubs; in wiring_t316.lean they are proved.

import Mathlib

open Set Real

""" + "\n".join([l_factor, l_pun, l_pud, l_wlp, l_vp]) + """

axiom wall_r547_bridge (r : \u2115) (hr : r.Prime) (h541 : 541 < r) (hne : r \u2260 547) :
    557 \u2264 r

axiom census_step (L : Finset \u2115) (hVP : \u2200 q \u2208 L, ValidPrime q)
    (hR : \u220f\u2208\u2208 placeholder) : 34 \u2264 L.card

axiom sum_lower_gt_decimal (L : Finset \u2115) (hL : \u2200 q \u2208 L, 547 \u2264 q)
    (P : \u211D) (hPdef : P = \u220f q \u2208 L, factor q) (hPpos : 0 < P)
    (hPLE : P \u2264 (Pun:\u211D)/(Pud:\u211D)) :
    \u2211 q \u2208 L, (1:\u211D)/q > 51607/10^6

axiom wall_mass_upper_Lp (n : \u2115) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (h3 : \u00ac 3 \u2223 n) (h5 : \u00ac 5 \u2223 n) (h13 : 13 \u2208 n.primeFactors)
    (hmut : \u2200 r \u2208 n.primeFactors, \u2200 q \u2208 n.primeFactors, q % r \u2260 1)
    (heq : (n : \u211D) + 1 = 3 * (n.totient : \u211D))
    (hbig : 244 \u2264 (n.primeFactors.filter (fun q => 1024 \u2264 q)).card) :
    \u220f q \u2208 wallLp n, factor q \u2264 (Pun : \u211D) / (Pud : \u211D)

""" + T316

stubs = stubs.replace("(hR : \u220f\u2208\u2208 placeholder) : 34 \u2264 L.card",
                      "(hR : \u2211 q \u2208 L, (1:\u211D)/q > 51607/10^6) : 34 \u2264 L.card")
assert "placeholder" not in stubs

open(os.path.join(TMP, "probe_t316.lean"), "w", encoding="utf-8", newline="\n").write(stubs)

pre["probe_stub_acks"] = 4
pre["status"] = "OK"
json.dump(pre, open(os.path.join(TMP, "t316_precheck.json"), "w", encoding="utf-8"), indent=1)
for f in ["wiring_t316.lean", "probe_t316.lean", "t316_section.lean", "t316_precheck.json", "gen_t316_merge.py"]:
    shutil.copy(os.path.join(TMP, f), os.path.join(SC, f))
print("PRECHECK OK:", json.dumps(pre))
