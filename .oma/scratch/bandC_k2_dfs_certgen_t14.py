#!/usr/bin/env python3
"""bandC_k2_dfs_certgen_t14.py - generates unsloth-tmp/bandC_k2_dfs_cert.lean.

Input : .oma/scratch/bandC_k2_soundcaps.json (t380_soundcaps.py replay: 35 dfs +
        13 sound_dead among the 676 Band-C k=2, m>=3 skeletons of oeis-a215486 H1).
Base  : unsloth-tmp/bandC_k2_dfs_core.lean (t13, RC=0, ZERO sorry).
Output: unsloth-tmp/bandC_k2_dfs_cert.lean (mirrored to .oma/scratch/), = core +
        48 eliminations via bandC_elim + native_decide, plus node-count
        cross-checks: 28 cap-effective dfs skeletons EXACT (``= json nodes``),
        7 ceiling (cap=10^6) dfs skeletons ``json nodes <= Lean nodes``
        (completeness only; ceiling scans may add nodes), 13 sound_dead get
        elimination examples only (Python replay had no DFS for them).

r1 lesson (banked): the block-comment close line must be exactly `-/`; writing
`-/-` closes the comment mid-token and leaves a stray `-` -> "unexpected token
'-'" at the header. r1 still validated every generated example (Lean error
recovery continues past a parse error): the ONLY r1 error was the header typo.
"""
import json

CORE = r"unsloth-tmp\\bandC_k2_dfs_core.lean"
SRC  = r".oma\\scratch\\bandC_k2_soundcaps.json"
OUT  = [r"unsloth-tmp\\bandC_k2_dfs_cert.lean", r".oma\\scratch\\bandC_k2_dfs_cert.lean"]

core = open(CORE, encoding="utf-8").read()
assert core.startswith("import Mathlib")
core_body = core[len("import Mathlib"):].lstrip("\n")

data = json.load(open(SRC, encoding="utf-8"))
dfs = [x for x in data if x["cls"] == "dfs"]
sdd = [x for x in data if x["cls"] == "sound_dead"]
dfs_eff  = [x for x in dfs if not any(c >= 1000000 for c in x["caps"])]
dfs_ceil = [x for x in dfs if     any(c >= 1000000 for c in x["caps"])]
assert (len(dfs_eff), len(dfs_ceil), len(sdd)) == (28, 7, 13)

L = []
A = L.append
A("import Mathlib")
A("")
A("/-")
A("bandC_k2_dfs_cert.lean (t14, GENERATED from bandC_k2_soundcaps.json by")
A(".oma/scratch/bandC_k2_dfs_certgen_t14.py - do not edit by hand).")
A("")
A("Machine certificate for the LAST 48 Band-C k=2, m>=3 skeletons of the")
A("oeis-a215486 H1 kit: 35 dfs + 13 sound_dead (676 = 623 death-pair + 5 cap-dead")
A("+ 48 here; see bandC_k2_death_cert.lean for the first 628).")
A("")
A("Each elimination is  bandC_elim m C D _ _ _ _ (by native_decide) :")
A("not-BandCSol m C D, i.e. the kernel-checked DFS soundness core")
A("(bandC_k2_dfs_core.lean, ZERO sorry, RC=0 at t13) applied to a compiled")
A("evaluation of bandC_rootRun = (m-1, 0, 39, 1, 1). Trust model: native_decide")
A("(compiled eval), standard for the ~559K-node trees; the PRUNING logic itself")
A("is kernel-checked, only the search trace rides on compiled eval.")
A("")
A("Node-count cross-check vs the Python replay (t380_soundcaps.py):")
A("  * 28 cap-effective dfs skeletons: EXACT equality  nodes = JSON nodes;")
A("  * 7 ceiling (cap=10^6) dfs skeletons:  JSON nodes <= Lean nodes")
A("    (Lean may explore extra scan nodes at the ceiling; completeness only);")
A("  * 13 sound_dead skeletons: no DFS in the Python replay (dead_level cap")
A("    predicate is unsatisfiable), so no node-count example - the Lean DFS")
A("    re-derives the kill directly (small trees).")
A("-/")
A("")
A(core_body.rstrip())
A("")
A("")
A("-- ============================================================================")
A("-- GENERATED CERTIFICATE SECTION (t14)")
A("-- ============================================================================")
A("")

def skel_header(x, kind):
    extra = (f", JSON nodes={x['nodes']}, caps={x['caps']}" if "nodes" in x
             else f", dead_level={x['dead_level']}")
    return (f"-- [{kind}] omega={x['omega']}, T={x['T']}, m={x['m']}, "
            f"C={x['C']}, D={x['D']}" + extra)

def elim(x):
    m, C, D = x["m"], x["C"], x["D"]
    A(f"example : \u00ac BandCSol {m} {C} {D} :=")
    A(f"  bandC_elim {m} {C} {D} (by decide) (by decide) (by decide) (by decide) (by native_decide)")
    A("")

A("-- ---------- PART 1: 28 cap-effective dfs skeletons (EXACT node counts) ----------")
for x in dfs_eff:
    A(skel_header(x, "dfs cap-effective"))
    elim(x)
    A(f"example : (bandC_rootRun {x['m']} {x['C']} {x['D']}).2 = {x['nodes']} := by native_decide")
    A("")
A("-- ---------- PART 2: 13 sound_dead skeletons (cap-predicate kills, no DFS) ----------")
for x in sdd:
    A(skel_header(x, "sound_dead"))
    elim(x)
A("-- ---------- PART 3: 7 ceiling (cap=10^6) dfs skeletons (node counts >=, completeness) ----------")
for x in dfs_ceil:
    A(skel_header(x, "dfs ceiling"))
    elim(x)
    A(f"example : {x['nodes']} \u2264 (bandC_rootRun {x['m']} {x['C']} {x['D']}).2 := by native_decide")
    A("")
A("-- END OF CERTIFICATE: 48 eliminations (35 dfs + 13 sound_dead), "
  "28 exact + 7 bound node-count cross-checks.")
A("")

out = "\n".join(L)
for p in OUT:
    open(p, "w", encoding="utf-8", newline="\n").write(out)
print("wrote", OUT, out.count("\n") + 1, "lines")
