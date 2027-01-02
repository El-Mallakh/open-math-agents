# t405 FINAL family verification for the R13 kernelization - exact integers,
# zero failures required before kernelization (standing lesson).
# Result 2027-01-02: TOTAL FAILURES: 0 (re-runnable).
from sympy import factorint

def phi(n):
    r = n
    for p, e in factorint(n).items():
        r = r // p * (p - 1)
    return r

fails = []
def check(name, B, T):
    if phi(B) != phi(T) or B == T:
        fails.append((name, B, T, phi(B), phi(T)))

# G1 (R2corner): a>=2, k>=2
for a in range(2, 9):
    for k in range(2, 6):
        check("G1", 2**a*7**k*13**3*157, 2**(a-1)*3*7**k*13**3*157)
# F3 (R4', c=1): a>=2, e=1..3
for a in range(2, 9):
    for e in range(1, 4):
        check("F3", 2**a*3*13**e, 2**(a+1)*13**e)
# F11 (R4', c>=2, UNIFIED a>=2 - absorbs G6/F10a/F10b): e=1..3
for a in range(2, 9):
    for c in range(2, 6):
        for e in range(1, 4):
            check("F11", 2**a*3**c*13**e, 2**(a-1)*3**(c-1)*7*13**e)
# G8 (R4', 7|x, e=1): a>=2, c>=1, g>=1
for a in range(2, 8):
    for c in range(1, 6):
        for g in range(1, 5):
            check("G8", 2**a*3**c*7**g*13, 2**(a+2)*3**(c+1)*7**g)
# G9 (R4', 7|x, e=2, S1 lift - absorbs G14 cell c=1): a>=1, c>=1, g>=1
for a in range(1, 8):
    for c in range(1, 6):
        for g in range(1, 5):
            check("G9", 2**a*3**c*7**g*13**2, 2**a*3**c*7**g*157)
# G7 (R4', 7|x, e=3): a>=3, c>=2, g>=1
for a in range(3, 8):
    for c in range(2, 6):
        for g in range(1, 5):
            check("G7", 2**a*3**c*7**g*13**3, 2**(a-2)*3**(c-1)*7**g*13**2*157)

print(f"TOTAL FAILURES: {len(fails)}")
for f in fails[:10]:
    print("  FAIL:", f)
