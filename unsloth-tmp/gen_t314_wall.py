# gen_t314_wall.py - build wall_t314.lean = wall_t313.lean VERBATIM + t314 section.
# Asserts (merge-safety, t312/t313 pattern): declaration-name sets disjoint;
# 33 base / 8 new expected name sets; no probe stub leakage; kit references
# exist in base; exactly one import; no sorry/axiom in section; header marker
# ordering; mirror byte-identical.
import re, os
base = open(".oma/scratch/wall_t313.lean", newline="").read().replace("\r\n", "\n")
section = open(".oma/scratch/t314_section.lean", newline="").read().replace("\r\n", "\n")
names313 = set(re.findall(r"^(?:lemma|theorem|def|axiom|example)\s+([A-Za-z_][\w]*)", base, re.M))
names314 = set(re.findall(r"^(?:lemma|theorem|def|axiom|example)\s+([A-Za-z_][\w]*)", section, re.M))
assert not (names313 & names314), names313 & names314
assert len(names313) == 33, len(names313)
assert len(names314) == 8, len(names314)
expected = {"wall_r_ne_547", "wall_r547_bridge", "wall_r_ge_557", "wall_main_m_ge_2779",
            "wall_main_n_ge_million", "wall_twin_n_ge_million", "wall_main_m_odd",
            "wall_main_prod_not_dvd_3"}
assert names314 == expected, names314 ^ expected
assert not re.search(r"\b\w+_s\b", section), "stub name leaked"
assert "import Mathlib" not in section, "section must not import"
for k in ["pinned_D_id_2", "wall_m_not_dvd_3", "wall_D_ge_5_m_lower", "wall_D_eq_1_forces"]:
    assert re.search(r"^lemma %s\b" % k, base, re.M), k
assert not re.search(r"\b(sorry|axiom)\b", section), "sorry/axiom in section"
out = base.rstrip("\n") + "\n\n" + section.lstrip("\n")
assert out.count("import Mathlib") == 1, "import count"
assert "lemma pinned_totient" in out and "lemma wall_dichotomy" in out
assert out.index("# t314 SECTION") > out.index("lemma wall_dichotomy")
assert "\n\n-- r=547 is excluded by hmut" in out, "header blank-line discipline"
for p in (".oma/scratch/wall_t314.lean", "unsloth-tmp/wall_t314.lean"):
    open(p, "w", newline="\n").write(out)
assert open(".oma/scratch/wall_t314.lean", "rb").read() == open("unsloth-tmp/wall_t314.lean", "rb").read()
print("t313 base:", len(names313), "| t314 new:", len(names314), "| lines:", out.count("\n") + 1, "| bytes:", len(out))
