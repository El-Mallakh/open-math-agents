# gen_t313_wall.py - build wall_t313.lean = wall_t312.lean VERBATIM + t313 section.
# Asserts (merge-safety): declaration-name sets disjoint; 11 new decls; no probe
# stub (_s) leakage; every referenced kit lemma exists in the base file; header
# comment blocks end with a blank line; first decl present.
import re
base = open(".oma/scratch/wall_t312.lean", newline="").read().replace("\r\n", "\n")
section = open(".oma/scratch/t313_section.lean", newline="").read().replace("\r\n", "\n")
names312 = set(re.findall(r"^(?:lemma|theorem|def|axiom|example)\s+([A-Za-z_][\w]*)", base, re.M))
names313 = set(re.findall(r"^(?:lemma|theorem|def|axiom|example)\s+([A-Za-z_][\w]*)", section, re.M))
assert not (names312 & names313), names312 & names313
assert len(names313) == 11, len(names313)
assert not re.search(r"\b\w+_s\b", section), "stub name leaked"
for k in ["pinned_three_phi_gt", "pinned_D_dvd", "pinned_D_id_2", "pinned_D_odd", "wall_D_not3"]:
    assert re.search(r"^lemma %s\b" % k, base, re.M), k
out = base.rstrip("\n") + "\n\n" + section.lstrip("\n")
open(".oma/scratch/wall_t313.lean", "w", newline="\n").write(out)
assert "lemma pinned_totient" in out and "lemma wall_dichotomy" in out
assert out.index("# t313 SECTION") > out.index("lemma slice_uniform_identity_auto")
print("t312:", len(names312), "t313 new:", len(names313), "lines:", out.count("\n") + 1)
