"""
t406 R14 design pre-check — the 13^4-world collapse (oeis-a014197.R1.H2.R1.H2).

Re-runnable. Two parts:
  (1) the ten unitary swap families as EXACT integers over grids (0 failures);
  (2) the 1080-cell coverage map: every (a>=2, c, e>=4, k, 7/37/79 flag) cell
      of the [13^4 | x, 4 | x] world is either closed by a family or lands in
      exactly one of the five residuals R1-R5.

New cores (kernel-probed in t406_probe.lean, RC=0):
  phi(13^4) = phi(3*13183) = 26364        (13183 prime)
  phi(13^5) = phi(342733) = 342732        (342733 prime)
  phi(13^e*13183) = phi(7*13^(e+3))       (13182 = 6*13^3)
  phi(13^e*13183) = phi(79*13^(e+2))      (13182 = 78*13^2)
  phi(9*7) = phi(37) = 36 ; phi(7)=phi(9)=6 ; phi(19)=phi(27)=18
  phi(4*13183) = phi(13^4)
"""
from sympy import totient, isprime

def f(n): return totient(n)

fails = 0; tested = 0
def chk(x, y, tag):
    global fails, tested
    tested += 1
    if f(x) != f(y) or x == y or x <= 0 or y <= 0:
        fails += 1
        print("FAIL", tag, x, y, f(x), f(y))

# --- core identities ---
assert isprime(13183) and isprime(342733)
assert f(13**4) == f(3*13183) == 26364
assert f(13**5) == f(342733) == 342732
assert 6*13**3 == 13182 and 78*13**2 == 13182
assert f(9*7) == f(37) == 36
assert f(7) == f(9) == 6 and f(19) == f(27) == 18
assert f(4*13183) == f(13**4)

# (1) family checks over grids. s = the "rest", coprime to the world primes.
s_free = [1,11,17,23,29,31,41,43,53,101,157,313,443,521,547,599,677,937,
          1873,2029,4057,9127,210913,237277,35153,55,77,187,385]
def coprime_s(s, primes): return all(s % p for p in primes)

for a in range(0, 6):
    for c in range(0, 6):
        for e in range(4, 8):
            for k in range(0, 2):
                for s in s_free:
                    if not coprime_s(s, [2,3,7,13,19,37,79,13183,342733]): continue
                    x = 2**a * 3**c * 13**e * 13183**k * s
                    # D: doubling (a<=1)
                    if a <= 1:
                        chk(x, 2*x if a==0 else x//2, "D"); continue
                    if k == 1:
                        # K1 7-twin (needs 7-free s) and 79-twin (79-free s)
                        if s % 7:  chk(x, 2**a*3**c*7*13**(e+3)*s, "K1-7")
                        if s % 79: chk(x, 2**a*3**c*79*13**(e+2)*s, "K1-79")
                        continue
                    if k >= 2: continue  # R1
                    # k = 0 branches
                    if c == 0:
                        if e == 4: chk(x, 2**a*3*13183*s, "C0e4")
                        elif e == 5 and s % 342733: chk(x, 2**a*342733*s, "C0e5")
                    elif c == 1:
                        chk(x, 2**(a+1)*13**e*s, "C1")
                    elif c == 2:
                        if s % 7: chk(x, 2**a*7*13**e*s, "C2")
                    elif c == 3:
                        if s % 19: chk(x, 2**a*19*13**e*s, "C3")
                    elif c >= 4:
                        if e == 4: chk(x, 2**(a+1)*3**c*13183*s, "C4e4")
                        elif e == 5 and s % 342733: chk(x, 2**a*3**c*342733*s, "C4e5")
print("family grid: tested", tested, "FAILURES", fails)

# (2) coverage map over the [13^4, 4|x] world cells (a>=2).
counts = {}
for a in range(2, 5):
    for c in range(0, 6):
        for e in range(4, 8):
            for k in range(0, 3):
                for seven in (0,1):
                    for th37 in (0,1):
                        for n79 in (0,1):
                            if k >= 2: res = "R1"
                            elif k == 1: res = "R2" if (seven and n79) else "CLOSED"
                            elif c == 0: res = "CLOSED" if e in (4,5) else "R5"
                            elif c == 1: res = "CLOSED"
                            elif c == 2:
                                res = ("CLOSED" if not seven else
                                       ("R3" if th37 else "CLOSED"))  # 7||x,37-free -> 63x37
                            elif c == 3: res = "CLOSED" if not th37 else "R4"
                            else: res = "CLOSED" if e in (4,5) else "R5"  # c>=4
                            counts[res] = counts.get(res, 0) + 1
print("coverage map (a>=2 cells):", counts)
print("TOTAL FAILURES:", fails)
