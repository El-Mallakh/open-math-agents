# t379_lemgen.py -- generates bandC_k2_death_cert.lean from bandC_k2_cert.json:
# one instantiated bandC_death_pair_kill per death-pair skeleton + one decide per cap-dead.
import json
from fractions import Fraction
from math import prod

cert = json.load(open("bandC_k2_cert.json"))
sk = cert["skeletons"]
dps = [e for e in sk if e["cls"] == "death_pair"]
cds = [e for e in sk if e["cls"] == "cap_dead"]
dfs = [e for e in sk if e["cls"] == "dfs"]
assert (len(dps), len(cds), len(dfss := dfs)) == (623, 5, 48)

L = []
L.append("import Mathlib\n\n")
L.append("""-- bandC_k2_death_cert.lean (t379, GENERATED from bandC_k2_cert.json by t379_lemgen.py)
-- Machine certificate: 623 death-pair + 5 cap-dead eliminations among the 676
-- Band-C k=2, m>=3 skeletons (omega 9..13) of the oeis-a215486 H1 kit.
-- The 48 "dfs" skeletons: certified by t379_certverify.py exact replay (caps + (C)
-- order-bound + linear leaf solve, 5349 nodes, 0 solutions); their Lean formalization
-- (window + linearity argument) is the NEXT step, not covered by this file.

""")
L.append("""theorem bandC_death_pair_kill (C D p xprod : ℕ) (hp : 2 ≤ p) (hC : p ∣ C) (hD : p ∣ 2 * D)
    (h : C * xprod = 2 * D * (xprod - 1) + 1) : False := by
  obtain ⟨a, ha⟩ := hC
  obtain ⟨b, hb⟩ := hD
  rw [ha, hb] at h
  have h1 : p * (a * xprod) = p * (b * (xprod - 1)) + 1 := by
    rw [← mul_assoc, ← mul_assoc]; exact h
  have h2 : b * (xprod - 1) < a * xprod := by
    by_contra hc
    push Not at hc
    have hle : p * (a * xprod) ≤ p * (b * (xprod - 1)) := by gcongr
    omega
  have h3 : p * (a * xprod - b * (xprod - 1)) = 1 := by
    rw [Nat.mul_sub]
    omega
  have h4 : p ∣ 1 := ⟨a * xprod - b * (xprod - 1), h3.symm⟩
  have h5 : p ≤ 1 := Nat.le_of_dvd (by decide) h4
  omega

""")
for e in dps:
    T = e["T"]; m = e["m"]; C = prod(T); D = prod(p-1 for p in T); p = e["witness_p"]
    assert C == e["C"] and D == e["D"] and p in T and (2*D) % p == 0
    L.append("-- omega=%d T=%s m=%d: p=%d in T, %d | 2D=%d\n" % (e["omega"], T, m, p, p, 2*D))
    L.append("example (xprod : ℕ) (h : %d * xprod = 2 * %d * (xprod - 1) + 1) : False :=\n" % (C, D))
    L.append("  bandC_death_pair_kill %d %d %d xprod (by decide) (by decide) (by decide) h\n\n" % (C, D, p))
for e in cds:
    i = e["dead_level"]; m = e["m"]
    G = Fraction(2*e["D"], e["C"]); nG, dG = G.numerator, G.denominator
    # cap scan at x=41 fails: 41^i * 43^(m-i) * dG <= 40^i * 42^(m-i) * nG
    assert 41**i * 43**(m-i) * dG <= 40**i * 42**(m-i) * nG
    L.append("-- cap-dead omega=%d T=%s m=%d level=%d: x=41 already fails the monotone cap\n" % (e["omega"], e["T"], m, i))
    L.append("example : \u00ac (%d^%d * %d^%d * %d > %d^%d * %d^%d * %d) := by decide\n\n"
             % (41, i, 43, m-i, dG, 40, i, 42, m-i, nG))
src = "".join(L)
open("bandC_k2_death_cert.lean", "w", newline="\n").write(src)
print("WROTE bandC_k2_death_cert.lean: %d lines, %d death examples + %d cap-dead examples"
      % (src.count("\n"), len(dps), len(cds)))
