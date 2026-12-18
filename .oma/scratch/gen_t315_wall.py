import os, re, shutil
repo = os.path.dirname(os.path.abspath(__file__)).rsplit("unsloth-tmp", 1)[0] if "unsloth-tmp" in os.path.abspath(__file__) else os.getcwd()
sc = os.path.join(repo, ".oma", "scratch")

t304 = open(os.path.join(sc, "H2core_window_t304.lean"), encoding="utf-8").read().splitlines()
wall = open(os.path.join(sc, "wall_t314.lean"), encoding="utf-8").read().splitlines()
sect = open(os.path.join(repo, "unsloth-tmp", "t315_section.lean"), encoding="utf-8").read()

i0 = next(i for i,l in enumerate(t304) if l.startswith("def Wlist"))
i1 = next(i for i,l in enumerate(t304) if l.startswith("-- ============ F3"))
slice304 = t304[i0:i1]
stxt = "\n".join(slice304)
for must in ["def Wlist", "def W : Finset ℕ := Wlist.toFinset", "def Pun", "def Pud",
             "theorem mass_upper", "theorem F1_window_lower", "theorem W_spec",
             "noncomputable def factor", "theorem P0_val", "theorem Pu_val"]:
    assert must in stxt, must
assert "factor_log_bound" not in stxt and "sum_lower" not in stxt

wall_noimp = [l for l in wall if l.strip() != "import Mathlib"]
assert sum(1 for l in wall if l.strip() == "import Mathlib") == 1
wtxt = "\n".join(wall_noimp)
for must in ["lemma pinned_totient", "lemma wall_dichotomy", "lemma wall_r_ne_547",
             "lemma wall_main_prod_not_dvd_3", "open Nat"]:
    assert must in wtxt, must

def declnames(txt):
    return set(re.findall(r"^(?:noncomputable )?(?:lemma|theorem|def|abbrev|structure|instance)\s+([A-Za-z_][\w.']*)", txt, re.M))
n304, nwall, nsect = declnames(stxt), declnames(wtxt), declnames(sect)
assert not (n304 & nwall), n304 & nwall
assert not (n304 & nsect), n304 & nsect
assert not (nwall & nsect), nwall & nsect
assert len(nsect) == 12, (len(nsect), sorted(nsect))
for must in ["wall_mass_upper_Lp", "wall_five_rigidity", "wall_mem_W",
             "wall_cov_A_subset_W", "wall_cov_split", "wall_cov_prod",
             "wall_cov_phi", "wall_cov_disjoint", "wall_n_ge_million_of_244",
             "wall_not_mem_of_mod13", "wallA", "wallLp"]:
    assert must in nsect, must
for l in sect.splitlines():
    ls = l.strip()
    assert not ls.startswith("sorry") and not ls.startswith("axiom "), ls
for must in ["mass_upper (wallA n)", "factor q", "(Pun : ℝ)", "(Pud : ℝ)", "W "]:
    assert must in sect, must
# phi signature must carry h3/h5 (split rewrite needs them) - t315 r1 lesson
assert "(h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :" in sect.split("lemma wall_cov_phi")[1].split(":= by")[0]
assert "(wall_cov_phi n hsq hodd h3 h5)" in sect

header = """-- wall_t315.lean (t315) - COVERAGE PACKAGE + PRODUCT-BOUND MILESTONE for leaf
-- oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.
-- = t304 window slice VERBATIM (H2core_window_t304.lean, def Wlist to the
-- F3 header: W/E13/P0/Pu data + factor + F1_window_lower + mass_upper;
-- the F3 sum_lower family is EXCLUDED - the L'-route census uses t306's
-- sharpened constants in wiring_t309.lean, not t304's)
-- + wall_t314.lean VERBATIM (its import line stripped: pinned t290 kit +
-- t311 slice + t312/t313/t314 wall sections, 41 decls)
-- + t315 section (12 decls: coverage package A subset-of W + S = A u L'
-- split + squarefree Euler products + n >= 10^6 from the 244-count +
-- wall_mass_upper_Lp = mass_upper instantiated from LEAF hypotheses, and
-- wall_five_rigidity = equation-only L5 mod-5 rigidity).
-- Probe: probe_t315.lean r1 RC=0 zero warnings (21 s). Precheck:
-- t315_precheck.json (all asserts clean). Pin: Mathlib v4.33.1.

import Mathlib

"""
assert header.count("import Mathlib") == 1

merged = header + stxt + "\n\n" + wtxt + "\n\n" + sect
assert merged.count("\nimport Mathlib") == 1

out = os.path.join(repo, "unsloth-tmp", "wall_t315.lean")
open(out, "w", encoding="utf-8", newline="\n").write(merged)
shutil.copyfile(out, os.path.join(sc, "wall_t315.lean"))
assert open(os.path.join(sc, "wall_t315.lean"), "rb").read() == open(out, "rb").read()
print("merged:", len(merged.splitlines()), "lines,", len(merged.encode("utf-8")), "bytes")
print("decl counts: t304slice", len(n304), "wall", len(nwall), "t315sect", len(nsect))
