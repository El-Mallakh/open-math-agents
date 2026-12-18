import re
LP = "proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.lean"
src = open(LP, encoding="utf-8").read()
lines = src.split("\n")
new = open(".oma/scratch/t345_new_thms.txt", encoding="utf-8").read()
# strip the trailing #print block from the insert text (leaf keeps prints AFTER end)
i = new.index("#print axioms")
thms = new[:i].rstrip("\n")
prints = [l for l in new[i:].split("\n") if l.startswith("#print axioms")]
assert len(prints) == 4, prints
assert "equal_radius_center_dichotomy" in thms and "block_pair_same_or_mirrored" in thms
assert "end OMA.Mirror827" not in thms
# sanity: no duplicate decls in leaf yet (sqdist_ne_zero EXISTS in OMA.OrthoClass
# line ~101 - different namespace, no fully-qualified collision; verify it sits
# inside OrthoClass and the other three are absent)
io = next(i for i,l in enumerate(lines) if l.strip() == "namespace OMA.OrthoClass")
ioe = next(i for i,l in enumerate(lines) if l.strip() == "end OMA.OrthoClass")
isq = next(i for i,l in enumerate(lines) if l.strip().startswith("theorem sqdist_ne_zero"))
assert io < isq < ioe, (io, isq, ioe)
for name in ["eq_zero_of_mul_dir", "equal_radius_center_dichotomy", "block_pair_same_or_mirrored"]:
    assert src.count("theorem " + name) == 0, name
ie = next(i for i,l in enumerate(lines) if l.strip() == "end OMA.Mirror827")
ip = next(i for i,l in enumerate(lines) if l.strip() == "#print axioms OMA.Mirror827.mirror_second_circle")
assert ip > ie
out = lines[:ie] + thms.split("\n") + lines[ie:]
# recompute print index after insertion
shift = len(thms.split("\n"))
ip2 = ip + shift
out = out[:ip2+1] + prints + out[ip2+1:]
open(LP, "w", encoding="utf-8", newline="\n").write("\n".join(out))
n = len(out)
sorry_decl = next(i+1 for i,l in enumerate(out) if l.startswith("theorem OMA.solution"))
sorry_tac = next(i+1 for i,l in enumerate(out) if l.strip() == "sorry")
print(f"leaf {len(lines)} -> {n} lines; solution decl {sorry_decl}, sorry tactic {sorry_tac}")
