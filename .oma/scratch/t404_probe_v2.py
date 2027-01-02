# t404 probe v2: factor the twin hits, widen (a,c) grids, verify
# candidate UNIFORM SWAP FAMILIES as exact integer identities.
from sympy import factorint


def phi(n):
    r = n
    for p, e in factorint(n).items():
        r = r // p * (p - 1)
    return r


print("== factor the W2 hits ==")
for T in (2759432, 4112784, 3820909, 4112953, 7641818, 8225906,
          5518864, 8225568, 11462727, 12338859, 15283636, 16451812,
          22925454, 24676704, 24677718):
    print(f"  {T:>10d} = {T} -> {factorint(T)}")

# ---- candidate uniform families: verify over a=2..10, c/wide ----
fails = []


def check(tag, fD, fT, astride, crange):
    """fD(a,c), fT(a,c): D and T bases; verify phi equal for all a,c."""
    for a in astride:
        for c in crange:
            D, T = fD(a, c), fT(a, c)
            ok = phi(D) == phi(T) and D != T
            if not ok:
                fails.append((tag, a, c, D, T, phi(D), phi(T)))
    print(f"  {tag}: {'ALL PASS' if not any(f[0]==tag for f in fails) else 'FAIL'}")


print("== family verification (a = v2 >= 2, c = gate exp) ==")
# F1 (W3/L1): 2^a*3  <->  2^(a+1)
check("F1 2^a*3 <-> 2^(a+1)",
      lambda a, c: 2**a * 3, lambda a, c: 2**(a + 1), range(2, 11), [1])
# F2 (W3/L3): 2^a*3^c <-> 2^(a-2)*13*3^(c-1), a>=3, c>=2
check("F2 2^a*3^c <-> 2^(a-2)*13*3^(c-1)",
      lambda a, c: 2**a * 3**c, lambda a, c: 2**(a - 2) * 13 * 3**(c - 1),
      range(3, 11), range(2, 7))
# F3 (W4 c=1): 2^a*3*13^e <-> 2^(a+1)*13^e, e=1..3
for e in (1, 2, 3):
    check(f"F3e{e} 2^a*3*13^{e} <-> 2^(a+1)*13^{e}",
          lambda a, c, e=e: 2**a * 3 * 13**e,
          lambda a, c, e=e: 2**(a + 1) * 13**e, range(2, 11), [1])
# F4 (W4 e=1 c=2): 2^a*9*13 <-> 2^(a+2)*27
check("F4 2^a*9*13 <-> 2^(a+2)*27",
      lambda a, c: 2**a * 9 * 13, lambda a, c: 2**(a + 2) * 27,
      range(2, 11), [2])
# F5 (W4 e=2 c=2): a=2 -> 13*157 ; a>=3 -> 2^(a-2)*3*13*157
check("F5a2 4*9*13^2 <-> 13*157",
      lambda a, c: 2**a * 9 * 13**2, lambda a, c: 13 * 157, [2], [2])
check("F5 2^a*9*13^2 <-> 2^(a-2)*3*13*157 (a>=3)",
      lambda a, c: 2**a * 9 * 13**2, lambda a, c: 2**(a - 2) * 3 * 13 * 157,
      range(3, 11), [2])
# F6 (W4 e=3 c=2): a=2 -> 24337 ; a>=3 -> 2^(a-2)*3*24337
check("F6a2 4*9*13^3 <-> 24337",
      lambda a, c: 2**a * 9 * 13**3, lambda a, c: 24337, [2], [2])
check("F6 2^a*9*13^3 <-> 2^(a-2)*3*24337 (a>=3)",
      lambda a, c: 2**a * 9 * 13**3, lambda a, c: 2**(a - 2) * 3 * 24337,
      range(3, 11), [2])
# F7 (W2a c=1): 2^a*3*13^3*157 <-> 2^(a+2)*9*13^4
check("F7 2^a*3*13^3*157 <-> 2^(a+2)*3^2*13^4",
      lambda a, c: 2**a * 3 * 13**3 * 157, lambda a, c: 2**(a + 2) * 3**2 * 13**4,
      range(2, 11), [1])

print()
print(f"family failures: {len(fails)}")
for f in fails[:10]:
    print("  FAIL", f)
