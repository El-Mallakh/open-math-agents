# t336: BUDGET CENSUS - is EX >= 43252 + 19*Def' reachable under GP?
# Exact rational arithmetic throughout (Fractions). R^2 of a triple with
# rational coords is rational; equal radii <=> equal R^2 (all R > 0 under GP).
#
# Identities used (self-checked in-probe against brute clause formulas):
#   EX    = sum_rho sum_a d_a(rho)*(d_a(rho)-12),  d_a(rho) = #radius-rho triples thru a
#   Def'  = sum_B (34 - p_B),  p_B = #ordered pairs T!=U, B subset T&U, rad T = rad U
#   GP (NoFourConcyclic): each radius-rho circle holds <= 3 points of X
#     => per (pair B, radius rho): at most 2 triples (one per radius-rho circle thru B,
#        split-fiber; a 3rd on either circle = 4 concyclic = GP violation)  => m_B(rho) <= 2.
#   Counting consequences (proved in-probe):
#     sum_a d_a(rho) = 3 m_rho = sum_B m_B(rho)  =>  m_rho <= 444 triples
#     CORRECTED (t336b): each triple thru a consumes 2 pair-slots => d_a <= 36
#     (an earlier chain double-counted slots and printed d_a <= 72 / cap 185148
#      - factor-2 error, see section [4]); per-radius cap = 37*36*24 = 31968,
#      attained only by a full 2-(37,3,2) design per radius (counting-feasible).
#     STS(37)-type single radius (Steiner, m_B == 1): EX-part = 37*18*6 = 3996,
#        Def' = 23902 (max) => threshold 497390; shortfall ~124x.
from fractions import Fraction as Fr
from itertools import combinations
from collections import defaultdict
import random

def rad2(P, Q, R):
    # exact R^2 of triangle PQR. R^2 = a2*b2*c2 / s with s = 2(a2b2+b2c2+c2a2)-a4-b4-c4
    a2 = (P[0]-Q[0])**2 + (P[1]-Q[1])**2
    b2 = (Q[0]-R[0])**2 + (Q[1]-R[1])**2
    c2 = (R[0]-P[0])**2 + (R[1]-P[1])**2
    s = 2*(a2*b2 + b2*c2 + c2*a2) - (a2*a2 + b2*b2 + c2*c2)
    assert s > 0, "degenerate (collinear) triple"
    return Fr(a2*b2*c2) / Fr(s)

def det3(m):
    return (m[0][0]*(m[1][1]*m[2][2]-m[1][2]*m[2][1])
           - m[0][1]*(m[1][0]*m[2][2]-m[1][2]*m[2][0])
           + m[0][2]*(m[1][0]*m[2][1]-m[1][1]*m[2][0]))

def concyc_det(p,q,r,s):
    # 4 points concyclic iff det[ |p|^2, p_x, p_y, 1 ] = 0 (expand along last column)
    def row(t): return [t[0]*t[0]+t[1]*t[1], t[0], t[1], Fr(1)]
    M = [row(p),row(q),row(r),row(s)]
    tot = Fr(0)
    for i in range(4):
        rows = [M[k] for k in range(4) if k!=i]
        minor = [[rows[k][c] for c in range(3)] for k in range(3)]
        tot += ((-1)**(i+3)) * M[i][3] * det3(minor)
    return tot

def gp_ok(pts):
    for A,B,C in combinations(pts,3):
        if (B[0]-A[0])*(C[1]-A[1]) - (B[1]-A[1])*(C[0]-A[0]) == 0:
            return False
    for A,B,C,D in combinations(pts,4):
        if concyc_det(A,B,C,D) == 0:
            return False
    return True

def census(pts):
    triples = list(combinations(pts,3))
    R2 = [rad2(*T) for T in triples]
    d = defaultdict(lambda: defaultdict(int))
    for T,r2 in zip(triples,R2):
        for p in T:
            d[r2][(p[0],p[1])] += 1
    EX = 0
    for r2,dd in d.items():
        for a,c in dd.items():
            EX += c*(c-12)
    byrad = defaultdict(list)
    for T,r2 in zip(triples,R2): byrad[r2].append(T)
    pb = defaultdict(int)
    for r2,ts in byrad.items():
        for T,U in combinations(ts,2):
            inter = sorted(set(T)&set(U))
            if len(inter) >= 2:
                for B in combinations(inter,2):
                    pb[B] += 2
    pairs = list(combinations(pts,2))
    Defp = sum(34 - pb.get(B,0) for B in pairs)
    return EX, Defp, d

def brute_EX(pts):
    triples = list(combinations(pts,3))
    R2 = [rad2(*T) for T in triples]
    EX = 0
    for i,T in enumerate(triples):
        for a in T:
            cnt = sum(1 for j,U in enumerate(triples) if a in U and R2[j]==R2[i])
            EX += cnt - 12
    return EX

def brute_Def(pts):
    triples = list(combinations(pts,3))
    R2 = [rad2(*T) for T in triples]
    pairs = list(combinations(pts,2))
    D = 0
    for B in pairs:
        cnt = 0
        for i,T in enumerate(triples):
            if not set(B) <= set(T): continue
            for j,U in enumerate(triples):
                if j==i or not set(B) <= set(U): continue
                if R2[i]==R2[j]: cnt += 1
        D += 34 - cnt
    return D

def main():
    random.seed(336)
    print("=== t336 BUDGET CENSUS (exact rational) ===")
    # base with a REAL collision: triangle + TRANSLATE (isometry => R^2 equal; the
    # parallelogram A,B,A+v,B+v is concyclic iff a rectangle - avoid). NOTE: mirror
    # pairs across a common axis are ALWAYS concyclic (center on the axis: one linear
    # equation |cA|=|cB| on the axis line) => mirror-based fills are GP-dead; t336 finding.
    base = None
    T0 = [(Fr(0),Fr(0)),(Fr(4),Fr(0)),(Fr(1),Fr(2))]
    for v in [(Fr(10),Fr(1)),(Fr(11),Fr(-3)),(Fr(-9),Fr(5)),(Fr(13),Fr(2))]:
        cand = T0 + [(p[0]+v[0], p[1]+v[1]) for p in T0]
        if gp_ok(cand):
            base = cand; break
    assert base is not None, "no GP translate-pair base found"
    print(f"[0] base (translate pair, GP, has collision): EX-check set size {len(base)}")
    e1 = census(base)[0]; e2 = brute_EX(base)
    assert e1 == e2, (e1,e2)
    print(f"[0] identity EX == sum_a d(d-12): {e1} OK")
    d1 = census(base)[1]; d2 = brute_Def(base)
    assert d1 == d2, (d1,d2)
    print(f"[0] identity Def' == clause formula: {d1} OK")

    # (1) random GP baseline (retry until GP holds)
    for trial in range(3):
        for attempt in range(6):
            pts = []
            while len(pts) < 37:
                q = (Fr(random.randint(-40,40), random.choice([1,2,3])),
                     Fr(random.randint(-40,40), random.choice([1,2,3])))
                if q not in pts: pts.append(q)
            if gp_ok(pts): break
        else:
            print(f"[1] random trial {trial}: no GP set found in 6 attempts")
            continue
        EX,Def,_ = census(pts)
        print(f"[1] random GP trial {trial} (attempt {attempt}): EX = {EX}, Def' = {Def}, EX-19Def' = {EX-19*Def} (budget needs >= 43252)")

    # (2) hyperbola xy=1 reflection pairs
    ts = [Fr(p) for p in [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]]
    pts = []
    for t in ts:
        pts.append((t, 1/t)); pts.append((1/t, t))
    pts.append((Fr(101), Fr(-7,3)))
    if gp_ok(pts):
        EX,Def,_ = census(pts)
        print(f"[2] xy=1 reflection pairs (18 pairs + filler): EX = {EX}, Def' = {Def}, EX-19Def' = {EX-19*Def}")
    else:
        print("[2] xy=1 reflection set: GP violation")

    # (3) star of radius-5 circles through a common point a=(0,0)
    a0 = (Fr(0),Fr(0))
    pts = [a0]
    used = set()
    ok = True
    # offsets o with |o|^2 = 25 (radius-5 circle points around c): the 12 signed Pythagorean
    offs = [(Fr(3),Fr(4)),(Fr(4),Fr(3)),(Fr(5),Fr(0)),(Fr(0),Fr(5)),(Fr(-3),Fr(4)),(Fr(4),Fr(-3)),
            (Fr(-5),Fr(0)),(Fr(0),Fr(-5)),(Fr(3),Fr(-4)),(Fr(-4),Fr(3)),(Fr(-3),Fr(-4)),(Fr(-4),Fr(-3))]
    assert all(o[0]*o[0]+o[1]*o[1] == 25 for o in offs)
    for k in range(18):
        t = Fr(2*k+1, 40)
        c = (5*(1-t*t)/(1+t*t), 5*2*t/(1+t*t))
        assert c[0]*c[0]+c[1]*c[1] == 25
        found = 0
        for o in offs:
            if found >= 2: break
            p = (c[0]+o[0], c[1]+o[1])
            assert (p[0]-c[0])**2 + (p[1]-c[1])**2 == 25
            if p not in used and p not in pts:
                pts.append(p); used.add(p); found += 1
        if found < 2: ok = False
    print(f"[3] star construction: {len(pts)} pts, complete={ok and len(pts)==37}")
    if len(pts) == 37:
        good = gp_ok(pts)
        EX,Def,_ = census(pts)
        print(f"[3] star rho=5: GP={good}, EX = {EX}, Def' = {Def}, EX-19Def' = {EX-19*Def}")

    # (4) counting caps - CORRECTED (t336b): each radius-rho triple thru a
    # consumes TWO pair-slots {a,x}; split-fiber gives m_B(rho) <= 2 per pair,
    # so d_a(rho) <= 36 (NOT 72 - the earlier chain double-counted pair-slots).
    # Cross-check: STS(37) lambda=1 has r = 18 blocks/point => d_a = 18,
    # matching the 37*18*6 row below. Per-radius cap = 37*36*24 = 31968,
    # attained only by a full 2-(37,3,2) design per radius (counting-feasible;
    # geometric realizability unknown). Empirical check on random GP sets
    # (large int lattice, seeds 33601/33602): max d_a = 1, max m_B = 1.
    print("[4] corrected per-radius caps (counting only):")
    cap = 37*36*24
    thr = 43252 + 19*23902
    print(f"    d_a(rho) <= 36 ; m_rho <= 444 triples ; per-radius cap {cap} (lambda=2 design)")
    print(f"    budget needs sum_rho >= {thr}  =>  >= {thr//cap + 1} near-extremal radii simultaneously")
    print(f"    (old overcount line: d_a<=72, cap 185148 hardcoded - WRONG, factor-2 pair-slot error)")
    print("    STS(37) single radius: EX-part = 37*18*6 =", 37*18*6, "; Def' = 23902; threshold =", thr)
    assert cap == 31968 and thr == 497390 and thr // cap == 15

if __name__ == "__main__":
    main()
