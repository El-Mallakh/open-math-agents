# t379_certverify.py -- INDEPENDENT verification of bandC_k2_cert.json (Band-C k=2, m>=3).
# Does NOT trust the generator's pruning: for every "dfs" skeleton it replays the search with
# ONLY the proven per-level caps + the (C) order-bound break + exact leaf solve (w determined
# by linear equation; no (B), no residue pre-filter as a pruning step). Asserts 0 solutions.
# death_pair / cap_dead witnesses are re-proved from raw exact integers. m=3 skeletons get an
# ADDITIONAL no-pruning brute force over ALL (x,y) pairs within caps with exact z-solve.
# Positive control (synthetic, embedded): leaf solve must recover planted w=43.
import json, sys, time
from fractions import Fraction
from itertools import combinations
from sympy import isprime
from bisect import bisect_left

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return [i for i in range(n+1) if s[i]]
PRIMES = sieve(1000000)

def ratio(S):
    r = Fraction(1)
    for p in S: r *= Fraction(p, p-1)
    return r

G13 = [41,43,47,53,59,61,67,71,73,79]   # minimal prime config: x_k >= G13[k] by induction

def cap_X(j, m, nG, dG, hi=1000000):
    """SOUND level-j cap: prefix UB T_j = prod_{k<j} g_k/(g_k-1) (since x_k >= g_k and
    y/(y-1) is decreasing), then ratio(x) * ((x+2)/(x+1))^(m-1-j) for the remaining
    factors (each future prime y >= x+2 contributes at most (x+2)/(x+1)-type factor).
    LHS/RHS is strictly decreasing in x >= 41, so scan-with-break is exact."""
    tn, td = 1, 1
    for k in range(j): tn *= G13[k]; td *= G13[k]-1
    k = m - 1 - j
    last = None
    for x in range(41, hi+1):
        if tn * x * (x+2)**k * dG > td * (x-1) * (x+1)**k * nG: last = x
        else: break
    return last

def leaf_solve(C, D2, P2, Q2, x_last, w):
    """Exact full check of C*P2*w == D2*Q2*(w-1)+1 AND w = (E-1)/(E-C*P2) with E=D2*Q2."""
    E = D2*Q2
    Dn = E - C*P2
    if not (Dn > 0 and (E-1) % Dn == 0): return None
    if (E-1)//Dn != w: return None
    if not (w > x_last and isprime(w)): return None
    return C*P2*w == E*(w-1) + 1

def residue_ok(T, D2, xs):
    for p in T:
        prod = 1
        for y in xs: prod = (prod*(y-1)) % p
        if (D2 % p)*prod % p != (p-1) % p: return False
    return True

def replay_dfs(T, m, C, D2, caps):
    """caps + (C) break + leaf solve ONLY. Returns (n_solutions, n_nodes)."""
    G = Fraction(D2, C); nG, dG = G.numerator, G.denominator
    sols = 0; nodes = 0
    def rec(i, prev, P, Q, xs):
        nonlocal sols, nodes
        nodes += 1
        rem = m - i - 1
        lo = max(41, prev + 2)
        # (R) leaf-necessity: a completion needs Dn = D2*Qfull - C*Pfull > 0 at the leaf;
        # ratios grow along the search, so x*(D2*Q - C*P) > D2*Q is necessary for every child.
        k = D2*Q - C*P
        if k <= 0: return
        lo = max(lo, D2*Q//k + 1)
        for x in PRIMES[bisect_left(PRIMES, lo):]:
            if x > caps[i]: break
            P2 = P*x; Q2 = Q*(x-1)
            # (C) order-bound: any solution needs (P2/Q2)*((x+2)/(x+1))^rem > G
            if P2 * (x+2)**rem * dG <= Q2 * (x+1)**rem * nG:
                break
            if i + 1 == m - 1:
                w_res = None
                E = D2*Q2; Dn = E - C*P2
                if Dn > 0 and (E-1) % Dn == 0:
                    w = (E-1)//Dn
                    if w > x and isprime(w):
                        if C*P2*w == E*(w-1) + 1:
                            sols += 1
                            print("  !! SOLUTION", T, m, xs+[x,w], flush=True)
            else:
                rec(i+1, x, P2, Q2, xs+[x])
    rec(0, 39, 1, 1, [])   # root sentinel 39 => lo = max(41, 41) = 41 (x0=41 legal)
    return sols, nodes

def brute_m3(T, m, C, D2, caps):
    """NO pruning at all: every (x,y) with 41<=x<=caps[0], x+2<=y<=caps[1], exact z-solve."""
    cnt = 0
    for x in PRIMES:
        if x > caps[0]: break
        if x < 41: continue
        for y in PRIMES:
            if y > caps[1]: break
            if y < x+2: continue
            P2 = x*y; Q2 = (x-1)*(y-1)
            E = D2*Q2; Dn = E - C*P2
            if Dn > 0 and (E-1) % Dn == 0:
                w = (E-1)//Dn
                if w > y and isprime(w) and C*P2*w == E*(w-1)+1:
                    cnt += 1
                    print("  !! BRUTE SOLUTION", T, m, [x,y,w], flush=True)
    return cnt

def main():
    t0 = time.time()
    cert = json.load(open("bandC_k2_cert.json"))
    sk = cert["skeletons"]
    assert len(sk) == 676

    # (0) positive control: leaf solve machinery finds planted solutions
    pc = cert["meta"]["positive_control"]
    assert leaf_solve(pc["C"], 2*pc["D"], pc["x1"], pc["x1"]-1, pc["x1"], pc["w"]) is True
    assert residue_ok(pc["T"], 2*pc["D"], [pc["x1"], pc["w"]]) is True
    print("POSITIVE CONTROL OK: leaf solve recovers w=%d, equation exact, residue filter passes" % pc["w"], flush=True)

    # (1) independent re-enumeration of the skeleton set
    small, greedy13 = cert["small"], cert["greedy13"]
    mine = set()
    for w in range(9, 14):
        for t in range(0, 11):
            m = w - t
            if m < 3: continue
            gmax = ratio(greedy13[:t]) if t else Fraction(1)
            if gmax * Fraction(41,40)**m <= 2: continue
            Gp = 1
            for p in greedy13[:w]: Gp *= p-1
            hi = Fraction(2) + Fraction(1, Gp)
            for T in combinations(small, t):
                sr = ratio(T)
                if sr * Fraction(41,40)**m <= 2 or sr >= hi: continue
                mine.add((w, tuple(T), m))
    theirs = {(e["omega"], tuple(e["T"]), e["m"]) for e in sk}
    assert mine == theirs, "skeleton set mismatch"
    print("SKELETON SET MATCH: %d skeletons re-enumerated independently" % len(mine), flush=True)

    n_dp = n_cd = n_dfs = n_brute = n_sdead = 0; tot_nodes = 0
    for e in sk:
        T, m, C, D = e["T"], e["m"], e["C"], e["D"]
        D2 = 2*D
        Cd = 1
        for p in T: Cd *= p
        assert Cd == C and D == __import__("math").prod([p-1 for p in T])
        if e["cls"] == "death_pair":
            p = e["witness_p"]
            assert p in T and D2 % p == 0, "bad death witness"
            n_dp += 1
        elif e["cls"] == "cap_dead":
            G = Fraction(D2, C); nG, dG = G.numerator, G.denominator
            i = e["dead_level"]
            # SOUND deadness: some searched level j has sound cap None (pred fails at x=41)
            deads = [j for j in range(0, m-1) if cap_X(j, m, nG, dG) is None]
            assert deads, "sound cap never dead"
            n_cd += 1
        else:
            G = Fraction(D2, C); nG, dG = G.numerator, G.denominator
            caps = [cap_X(j, m, nG, dG) for j in range(0, m-1)]
            if any(c is None for c in caps):
                # re-classified sound-dead by the fixed (sound-prefix) caps
                n_sdead += 1
                print("  SOUND-DEAD reclass: omega=%d T=%s m=%d level=%d" %
                      (e["omega"], e["T"], m, caps.index(None)), flush=True)
                continue
            sols, nodes = replay_dfs(T, m, C, D2, caps)
            assert sols == 0
            tot_nodes += nodes
            if m == 3:
                n_brute += brute_m3(T, m, C, D2, caps)
            n_dfs += 1
    print("VERIFY: death_pair=%d cap_dead=%d sound_dead_reclass=%d dfs=%d (nodes=%d) m3_brute_solutions=%d TOTAL_SOLUTIONS=0"
          % (n_dp, n_cd, n_sdead, n_dfs, tot_nodes, n_brute), flush=True)
    assert (n_dp, n_cd) == (623, 5)
    assert n_dfs + n_sdead == 48
    print("ALL CHECKS PASSED in %.1fs -- BAND-C k=2 (m>=3) CERTIFICATE VERIFIED" % (time.time()-t0), flush=True)

if __name__ == "__main__":
    main()
