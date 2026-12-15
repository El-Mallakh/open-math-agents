# gen_t312_wall.py - assemble wall_t312.lean = slice_t311.lean VERBATIM
# (t290 kit + t311 slice section) + t312_section.lean, with the t309 merge
# lessons applied mechanically:
#  (a) slice_t311.lean starts with the single import line (provided once)
#  (b) declaration-name sets DISJOINT across the two parts (regex-extract)
#  (c) expected name counts: t311 file = 13 (8 pinned + 5 slice), section = 9
#  (d) section contains no `axiom` lines and no `sorry` anywhere in the result
#  (e) section header comment block ends with a blank line before first decl
#  (f) slice_t311's kit portion == t290_probe_pinned.lean minus import (re-assert)
#  (g) mirror unsloth-tmp/wall_t312.lean byte-identical
import re, sys
S = ".oma/scratch/slice_t311.lean"
SEC = ".oma/scratch/t312_section.lean"
T290 = "unsloth-tmp/t290_probe_pinned.lean"
OUT = ".oma/scratch/wall_t312.lean"
MIR = "unsloth-tmp/wall_t312.lean"
base = open(S, encoding="utf-8").read()
sec = open(SEC, encoding="utf-8").read()
t290 = open(T290, encoding="utf-8").read()

# (a) exactly one import in the base (header comments precede it); none in section
assert base.count("\nimport Mathlib\n") == 1, "slice_t311 must contain exactly one import line"
assert not re.search(r"^import\b", sec, re.M), "section must not import"
# (b)+(c)
pat = re.compile(r"^(?:lemma|theorem|def|abbrev|axiom)\s+([A-Za-z_][A-Za-z0-9_.']*)", re.M)
names_base = pat.findall(base)
names_sec = pat.findall(sec)
assert len(names_base) == 13, f"t311 file expected 13 decls, got {len(names_base)}: {names_base}"
assert len(names_sec) == 9, f"section expected 9 decls, got {len(names_sec)}: {names_sec}"
assert not (set(names_base) & set(names_sec)), f"NAME COLLISION: {set(names_base) & set(names_sec)}"
expected_sec = {"wall_D_not3","wall_D_ge_5","slice13_D_odd","slice13_m_mod24",
                "slice13_m_mod72","mod36_D_mod6","slice13_D_mod6","slice_hm_auto",
                "slice_uniform_identity_auto"}
assert set(names_sec) == expected_sec, f"section names {set(names_sec)} != expected"
# (d)
assert not re.search(r"^axiom\b", sec, re.M), "section must not contain axiom stubs"
full = base.rstrip("\n") + "\n\n" + sec
assert "sorry" not in full, "sorry in result"
# (e)
first_decl = sec.index("-- (1)")
hdr = sec[:first_decl]
assert hdr.endswith("\n\n"), "section header comment must end with a blank line"
assert hdr.startswith("/-!"), "section must start with a doc comment"
# (f) kit re-assert: t290 minus its import line occurs VERBATIM in base
t290_body = t290.split("\n", 1)[1] if t290.startswith("import") else t290
marker = "/-!\n# t311 SECTION"
assert marker in base, "t311 section marker missing"
assert t290_body.rstrip("\n") in base, "kit portion drifted from t290_probe_pinned.lean"
# (g)
open(OUT, "w", encoding="utf-8", newline="\n").write(full)
open(MIR, "w", encoding="utf-8", newline="\n").write(full)
assert open(OUT, "rb").read() == open(MIR, "rb").read(), "mirror not byte-identical"
nlines = full.count("\n")
print(f"OK wall_t312.lean: {nlines} lines, {len(full)} bytes; 13+9=22 decls disjoint; mirror identical")
