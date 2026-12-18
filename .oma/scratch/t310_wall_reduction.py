#!/usr/bin/env python3
# t310: D>=3 WALL reduced-form analysis - EXACT rational arithmetic (Fractions).
# (1) rebuild W/E13/P0, assert banked t304 values
# (2) P_min(k) = product of (1-1/q) over the k SMALLEST admissible primes > 541
#     - valid lower bound on P(L) ONLY at |L| = k exactly (P_min DECREASING in k -
#     t310 r1 assert caught the uniform-use error)
# (3) uniform equation windows: P(L_m) in (13/36, (1670/5001)/P0]; |L_m| <= K_cap
#     via sum_{L_m} 1/q < ln(36/13); conditional |L_m|=844 pinning V844
# (4) census of wall-core (m,D,r): D = 3phi(m)-m >= 3, D | m+1, r = (m+1)/D+1 prime
# (5) missing-set boundary + L1 conflict graph
# (6) trap documentation: subset-product REVERSAL + P_min monotonicity
from fractions import Fraction as F
import json, math, sys
from decimal import Decimal, getcontext
getcontext().prec = 50
OUT = {}
def chk(name, cond, extra=""):
    if not cond:
        print(f"ASSERT FAIL: {name} {extra}"); sys.exit(1)
    print(f"ok: {name}")
def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2, int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(range(i*i, n+1, i)))
    return s
def prodrange(pr):
    p = F(1)
    for q in pr: p *= F(q-1, q)
    return p
# ---------- (1) ----------
s541 = sieve(541)
W = [p for p in range(7,542) if s541[p] and p % 13 != 1]
E13 = [p for p in range(7,542) if s541[p] and p % 13 == 1]
chk("E13", E13 == [53,79,131,157,313,443,521], str(E13))
chk("W len 90", len(W) == 90)
P0 = prodrange(W)
chk("P0 t304", abs(float(P0) - 0.35100447449432953) < 1e-15, str(float(P0)))
Wnosl = [q for q in W if q != 13]
P_Wnosl = prodrange(Wnosl)
chk("P(W\13) = 13P0/12", P_Wnosl == P0*F(13,12))
OUT["P0_float"] = float(P0); OUT["P_Wnosl_float"] = float(P_Wnosl)
# ---------- (2) ----------
SB = 40_000_000
sbig = sieve(SB)
adm = [q for q in range(542, SB) if sbig[q] and q % 13 != 1]
chk("adm >= 2e6", len(adm) > 2_000_000, str(len(adm)))
P_min = {}
for k in (33, 34, 844, 845):
    P_min[k] = prodrange(adm[:k])
chk("P_min845 < P_min844 (monotone DECREASING)", P_min[845] < P_min[844])
chk("P_min34 < P_min33", P_min[34] < P_min[33])
print(f"   P_min844 = {float(P_min[844]):.9f}; P_min845 = {float(P_min[845]):.9f}")
OUT["P_min844_float"] = float(P_min[844]); OUT["P_min845_float"] = float(P_min[845])
OUT["q844"] = adm[843]; OUT["q845"] = adm[844]
# t303/t305 census cross-check: 34 smallest admissible carry >= 0.0516075
s34 = sum(F(1,q) for q in adm[:34]); s33 = sum(F(1,q) for q in adm[:33])
chk("s34 >= 0.0516075", float(s34) >= 0.0516075, str(float(s34)))
chk("s33 < 0.0516075", float(s33) < 0.0516075, str(float(s33)))
print(f"   census: sum34 = {float(s34):.7f} (>= need), sum33 = {float(s33):.7f} (< need)")
OUT["s34"] = float(s34); OUT["s33"] = float(s33)
# ---------- (3) uniform windows ----------
from decimal import Decimal as Dc
LN3613 = float((Dc(36)/Dc(13)).ln())
print(f"   ln(36/13) = {LN3613:.10f}")
chk("547 = 42*13+1 (excluded)", 547 % 13 == 1)
chk("first admissible > 541 is 557", adm[0] == 557, str(adm[0]))
phimax = F(1,3) + F(1,1667)
chk("phimax = 1670/5001", phimax == F(1670,5001))
PLm_lo = F(13,36)
PLm_hi = F(13,12)*phimax/P_Wnosl
chk("PLm_hi = (1670/5001)/P0", PLm_hi == F(1670,5001)/P0)
print(f"   r>541: P(L_m) in ({float(PLm_lo):.6f}, {float(PLm_hi):.6f}]")
OUT["PLm_window"] = [float(PLm_lo), float(PLm_hi)]
mass_lo = -math.log(float(PLm_hi))*float(F(546,547))
mass_hi = -math.log(float(PLm_lo))*float(F(25023,25000))
print(f"   => sum_Lm 1/q in [{mass_lo:.6f}, {mass_hi:.6f})")
OUT["mass_window"] = [mass_lo, mass_hi]
run = 0.0; K_cap = 0; lim = LN3613 - 1e-9; crossed = False
for q in adm:
    run += 1.0/q
    if run >= lim:
        crossed = True
        break
    K_cap += 1
print(f"   K_cap: |L_m| <= {K_cap} (crossed={crossed}, sum {run:.6f} vs ln(36/13) {LN3613:.6f}, X <= {SB})")
if not crossed:
    print(f"   -> LOWER BOUND only: sum of 1/q over {K_cap} smallest admissible primes (to {SB}) is {run:.6f} < {LN3613:.6f}; true cap ~1e7 (Mertens model, X ~ 2e8)")
chk("K_cap >= 845", K_cap >= 845)
OUT["K_cap"] = K_cap if crossed else f">{K_cap} (uncrossed at X={SB})"
OUT["K_cap_sum"] = run
V_unif = P_Wnosl
print(f"   uniform: prod_M(1-1/q) >= P_Wnosl = {float(V_unif):.6f} (from P(A_m') <= 1)")
OUT["V_unif_float"] = float(V_unif)
U844 = F(13,12)*phimax/P_min[844]
V844 = P_Wnosl/U844
print(f"   |L_m|=844 conditional: U844 = {float(U844):.6f}, V844 = {float(V844):.6f}")
OUT["U844_float"] = float(U844); OUT["V844_float"] = float(V844)
Pu = F(1000001,3000000)/P0
chk("Pu t304", abs(float(Pu) - 0.9496564599265577) < 1e-15)
chk("mass_upper repro (r/(r-1) cancels)",
    all(F(13,12)*F(1000001,3000000)*F(r,r-1)/(P_Wnosl*F(r,r-1)) == Pu for r in Wnosl))
r_worst = max(Wnosl)
lim2 = float((Dc(36)*Dc(r_worst-1)/(Dc(13)*Dc(r_worst))).ln()) - 1e-9
print(f"   r<=541: sum_Ln 1/q < ln(36(r-1)/(13r)) <= {lim2:.6f} (worst r={r_worst})")
run = 0.0; K_cap2 = 0; crossed2 = False
for q in adm:
    run += 1.0/q
    if run >= lim2:
        crossed2 = True
        break
    K_cap2 += 1
print(f"   K_cap(r<=541 worst) = {K_cap2} (crossed={crossed2})")
OUT["K_cap_r541"] = K_cap2 if crossed2 else f">{K_cap2} (uncrossed)"
Vs = {}
for r in Wnosl:
    U_r = F(13,12)*F(r,r-1)*F(1000001,3000000)/P_min[845]
    Vs[r] = (P_Wnosl*F(r,r-1))/U_r
vmin = min(Vs.values()); vmax = max(Vs.values())
print(f"   |L|=845 conditional: V_r in [{float(vmin):.6f}, {float(vmax):.6f}]")
OUT["V845_range"] = [float(vmin), float(vmax)]
# ---------- (4) census of wall cores, odd m <= 2e6 ----------
NC = 2_000_000
phi = list(range(NC+1))
for p in range(2, NC+1):
    if phi[p] == p:
        for q in range(p, NC+1, p): phi[q] -= phi[q]//p
snc = sieve(NC)
sf = bytearray([1])*(NC+1)
for p in range(2, int(NC**0.5)+1):
    if snc[p]:
        pp = p*p
        for q in range(pp, NC+1, pp): sf[q] = 0
sols = []
n_d3 = 0; n_d3_dvd = 0
for m in range(3, NC+1, 2):
    ph = phi[m]
    D = 3*ph - m
    if D < 3: continue
    n_d3 += 1
    if (m+1) % D: continue
    n_d3_dvd += 1
    r = (m+1)//D + 1
    if r > NC+1 or not snc[r]: continue
    rec = {"m": m, "D": D, "r": r, "has13": (m % 13 == 0), "sqfree_m": bool(sf[m]),
           "r_dvd_m": (m % r == 0), "n96": (r*m) % 96, "m96": m % 96}
    if not rec["r_dvd_m"]:
        chk(f"converse eq m={m}", r*m + 1 == 3*(r-1)*ph)
    sols.append(rec)
OUT["census_D3"] = n_d3; OUT["census_D3_dvd"] = n_d3_dvd
print(f"   relaxed census: D>=3: {n_d3}; +D|m+1: {n_d3_dvd}; +r prime: {len(sols)}")
print(f"   census m<={NC} odd: {len(sols)} wall-core (m,D,r) triples")
for rec in sols[:40]: print("   ", rec)
n13 = [x for x in sols if x["has13"]]
n96 = [x for x in sols if x["n96"] == 95]
sfq = [x for x in sols if x["sqfree_m"] and not x["r_dvd_m"]]
print(f"   13|m: {len(n13)}; n%96==95: {len(n96)}; squarefree+coprime: {len(sfq)}")
OUT["census_total"] = len(sols); OUT["census_has13"] = len(n13)
OUT["census_n96"] = len(n96); OUT["census_sqfree"] = len(sfq)
OUT["census_samples"] = sols[:40]
# ---------- (5) missing-set boundary at the SHARP conditional bound V844 ----------
small = Wnosl[:26]
bounds = []
infeas = []
def rec_bt(i, cur, pr):
    if pr < V844 and len(cur) >= 5: return
    if i >= len(small):
        if pr >= V844:
            bounds.append((tuple(cur), pr))
        elif 2 <= len(cur) <= 4:
            infeas.append((tuple(cur), pr))
        return
    q = small[i]
    rec_bt(i+1, cur, pr)
    rec_bt(i+1, cur+[q], pr*F(q-1,q))
rec_bt(0, [], F(1))
maxcard = max((len(b[0]) for b in bounds), default=0)
b3 = sorted([b for b in bounds if len(b[0])==3], key=lambda b: -float(b[1]))
b4 = sorted([b for b in bounds if len(b[0])==4], key=lambda b: -float(b[1]))
i3 = sorted([b for b in infeas if len(b[0])==3], key=lambda b: -float(b[1]))
i4 = sorted([b for b in infeas if len(b[0])==4], key=lambda b: -float(b[1]))
print(f"   |L_m|=844: max |M| in first-26 = {maxcard}; feasible3 {len(b3)}/2600, feasible4 {len(b4)}/14950")
print(f"   INFEASIBLE 3-subsets ({len(i3)}): {[b[0] for b in i3]}")
print(f"   INFEASIBLE 4-subsets: {len(i4)}; tightest feasible 3: {[(b[0], round(float(b[1]),6)) for b in b3[:3]]}")
OUT["maxM_card26"] = maxcard; OUT["n3feas"] = len(b3); OUT["n4feas"] = len(b4)
OUT["infeas3"] = [list(b[0]) for b in i3]; OUT["infeas4_count"] = len(i4)
OUT["top3"] = [[list(b[0]), float(b[1])] for b in b3[:3]]
big = [q for q in Wnosl if q >= 199]
P_big = prodrange(big)
chk("all primes >=199 of W-13 freely missable (prod >= V844)", P_big >= V844, f"{float(P_big)} vs {float(V844)}")
print(f"   freely-missable set: all {len(big)} primes >= 199 of W-13, prod = {float(P_big):.6f} >= V844 = {float(V844):.6f}")
OUT["big_freely_missable"] = len(big); OUT["P_big_float"] = float(P_big)
edges = []
for i in range(len(Wnosl)):
    for j in range(i+1, len(Wnosl)):
        s, t = Wnosl[i], Wnosl[j]
        if t % s == 1 or s % t == 1: edges.append((s,t))
deg = {}
for s,t in edges: deg[s] = deg.get(s,0)+1; deg[t] = deg.get(t,0)+1
top_deg = sorted(deg.items(), key=lambda kv: -kv[1])[:8]
print(f"   L1 conflict edges on W\13 (89 primes): {len(edges)}; top degrees {top_deg}")
OUT["l1_edges"] = len(edges); OUT["l1_top_deg"] = top_deg
# ---------- (6) traps ----------
chk("reversal: P({7}) > P(W\13)", F(6,7) > P_Wnosl)
chk("reversal: P({7}) > 13/36", F(6,7) > F(13,36))
threeP0 = 3*P0
chk("mirage 19/18 > 3P0", F(19,18) > threeP0)
print(f"   mirage margin: 19/18 - 3P0 = {float(F(19,18)-threeP0):.2e} (NOT a forcing: direction reversed)")
chk("P_min monotone decreasing: P_min(845) < P_min(844)", P_min[845] < P_min[844])
chk("uniform V vacuous at A=empty: P_Wnosl >= V_unif", P_Wnosl >= V_unif)
print(f"   uniform prod_M >= V_unif = {float(V_unif):.6f} is VACUOUS (A_m'=empty saturates it)")
print(f"   true direction: P(A_m') >= P(W\13) = {float(P_Wnosl):.6f} > 13/36 (no forcing)")
with open("unsloth-tmp/t310_wall_reduction.json","w") as f:
    json.dump(OUT, f, indent=1, default=str)
print("ALL ASSERTS PASSED; wrote unsloth-tmp/t310_wall_reduction.json")
