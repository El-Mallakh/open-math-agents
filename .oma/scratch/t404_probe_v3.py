# t404 probe v3: frontier mapping. W4 c>=3, W2a c>=3, W2b c>=2,
# plus verification of the two new clean families (W2b uniform,
# W2a c=2 two-piece).
from sympy import factorint


def phi(n):
    r = n
    for p, e in factorint(n).items():
        r = r // p * (p - 1)
    return r


def controlled_twins(target, allowed, exclude):
    sols = []

    def dfs(i, t, n):
        if t == 1:
            if n != exclude:
                sols.append(n)
            return
        if i == len(allowed):
            return
        p = allowed[i]
        dfs(i + 1, t, n)
        if t % (p - 1) == 0:
            dfs(i + 1, t // (p - 1), n * p)
        pk, cur = p - 1, p
        while t % (pk * p) == 0:
            pk *= p
            cur *= p
            dfs(i + 1, t // pk, n * cur)

    dfs(0, target, 1)
    return sorted(set(sols))


assert 27 in controlled_twins(18, [3, 19], exclude=19)
assert phi(4 * 7 * 13**3 * 157) == phi(2 * 157 * 24337)   # W2b a=2
assert phi(8 * 7 * 13**3 * 157) == phi(4 * 157 * 24337)   # W2b a=3

print("== new family verification ==")
fails = []
# F8 (W2b uniform): 2^a*7*13^3*157 <-> 2^(a-1)*157*24337, a >= 2
for a in range(2, 11):
    D, T = 2**a * 7 * 13**3 * 157, 2**(a - 1) * 157 * 24337
    if phi(D) != phi(T) or D == T:
        fails.append(("F8", a))
print("  F8 2^a*7*13^3*157 <-> 2^(a-1)*157*24337:",
      "ALL PASS" if not any(f[0] == "F8" for f in fails) else f"FAIL {fails}")
# F9 (W2a c=2): a=2 <-> 157*24337 ; a>=3 <-> 2^(a-2)*3*157*24337
for a in (2,):
    D, T = 2**a * 9 * 13**3 * 157, 157 * 24337
    if phi(D) != phi(T):
        fails.append(("F9a2", a))
for a in range(3, 11):
    D, T = 2**a * 9 * 13**3 * 157, 2**(a - 2) * 3 * 157 * 24337
    if phi(D) != phi(T) or D == T:
        fails.append(("F9", a))
print("  F9 W2a c=2 two-piece:",
      "ALL PASS" if not any(f[0].startswith("F9") for f in fails) else f"FAIL {fails}")
print(f"  family failures: {len(fails)} {fails[:5]}")

print()
print("== frontier: W4 c=3,4 (e=1..3, a=2..4) ==")
for e in (1, 2, 3):
    for a in (2, 3, 4):
        for c in (3, 4):
            D = 2**a * 3**c * 13**e
            tw = controlled_twins(phi(D), [2, 3, 13, 157, 24337], exclude=D)
            print(f"  W4 e={e} a={a} c={c} D={D} phi={phi(D)} -> "
                  f"{[ (T, factorint(T)) for T in tw ] if tw else '(none)'}")

print()
print("== frontier: W2a c=3 (a=2..4), W2b c=2,3 (a=2..4) ==")
for a in (2, 3, 4):
    D = 2**a * 27 * 13**3 * 157
    tw = controlled_twins(phi(D), [2, 3, 7, 13, 157, 24337], exclude=D)
    print(f"  W2a c=3 a={a} D={D} phi={phi(D)} -> "
          f"{[ (T, factorint(T)) for T in tw ] if tw else '(none)'}")
for a in (2, 3, 4):
    for c in (2, 3):
        D = 2**a * 7**c * 13**3 * 157
        tw = controlled_twins(phi(D), [2, 3, 7, 13, 157, 24337], exclude=D)
        print(f"  W2b c={c} a={a} D={D} phi={phi(D)} -> "
              f"{[ (T, factorint(T)) for T in tw ] if tw else '(none)'}")
