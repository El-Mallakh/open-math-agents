import sys
leaf = open("proofs/Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3.lean", encoding="utf-8").read()
lines = leaf.split("\n")
i0 = next(i for i,l in enumerate(lines) if l.strip() == "namespace OMA.Mirror827")
i1 = next(i for i,l in enumerate(lines) if l.strip() == "end OMA.Mirror827")
kit = "\n".join(lines[i0:i1])
assert "mirror_second_circle" in kit, "kit missing mirror theorem"
assert kit.count("theorem") == 3, kit.count("theorem")
new = open(".oma/scratch/t345_new_thms.txt", encoding="utf-8").read()
header = """import Mathlib

-- t345 scratch: BLOCK-LEVEL REFLECTION-PAIRING BRIDGE (t344 queue item 1).
-- Two equal-radius circles through a pair {u, v} (u != v) have centers that
-- are EQUAL or related by the midpoint point-reflection o' = u + v - o
-- (equal_radius_center_dichotomy): both centers lie on the perpendicular
-- bisector; the only freedom is which side of the pair line.
-- Proof is purely polynomial: a = o-u, b = o'-u, d = v-u, dd = |d|^2 != 0,
-- e = a+b-d, w = a-b. Equidistance linearizes to 2(e.d) = 2(w.d) = 0 and
-- 2(e.w) = 2|a|^2 - 2|b|^2 - 2a.d + 2b.d = 0; cross(e,w) = 0 via the
-- component identity cross.d1 = w2(e.d) - e2(w.d) (both perp to nonzero d);
-- Lagrange (e.w)^2 + cross^2 = |e|^2|w|^2 forces e = 0 or w = 0.
-- Census consequence (block_pair_same_or_mirrored): two blocks {u,v,x},
-- {u,v,y} at one radius either share a circle or are reflection-linked
-- across the pair line (y and mirror of x both on the reflected circle).
-- Precheck: t345_bridge_precheck.py, 1317/1317 exact-Fraction trials PASS.

"""
out = header + kit + "\n" + new + "end OMA.Mirror827\n"
assert out.count("theorem") == 3 + 5, out.count("theorem")
assert out.rstrip().endswith("end OMA.Mirror827")
open(".oma/scratch/t345_bridge.lean", "w", encoding="utf-8", newline="\n").write(out)
print("OK", len(out.split(chr(10))), "lines")
