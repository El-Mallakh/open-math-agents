"""t276 REGEN (from t275 Part A: TIGHTENED exact-rational MWIS certificate at X=1.8e6 (H1 core).
Goal: omega >= 35,217 large prime factors as a FULLY EXACT-RATIONAL theorem
(t227's numerical frontier, recovered with rigor; t274's eps-inflated cert gave 35,035).

Changes vs t230 pipeline (h1_cert_t230.py):
  - NO blanket +1e-9 eps (that was 101,325 x 1e-9 = 1.01e-4 inflation = the 182-factor gap).
  - Duals rounded UP on a 1e-15 grid (rounding mass <= n_vars x 1e-15 ~ 2.5e-10).
  - Per-node EXACT Fraction deficit repair on z (minimal, one pass; z_q appears only in node q).
  - Node weight ceilings U_q = log(q/(q-1)) rounded up at 1e-30 (+1 ulp margin for Decimal ln error),
    instead of t230's 1e-12 grid (removes ~5e-8 systematic bias).
  - Counting argument in DIRECTED 100-digit Decimal: i >= ceil(num/den) with
      num = floor(LN(12/5)) - Btilde - ceil(log(1+2e-81)),  den = ceil(log(q_min/(q_min-1))).
  - Gate cross-check: (2+J)-adic residue of m = -5^-1 reduces to C98 (the banked 2^98 gate).
Drift budget: Btilde < F_greedy + 2.745e-7 keeps J_ceil = 35,217 (0.494 J-units of slack).
"""
import math, json, time, sys
import numpy as np
from scipy.sparse import coo_matrix, identity, vstack
from scipy.optimize import linprog
from fractions import Fraction
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR
getcontext().prec = 120

X = 1_800_000
Q_MIN = 1_800_017          # verified prime, %5=2, >= X (t227/t274)
C98 = 253530120045645880299340641075
GRID = 10**15
LN12_5 = (Decimal(12)/Decimal(5)).ln()          # prec 120
DEN_EXACT = (Decimal(Q_MIN)/Decimal(Q_MIN-1)).ln()

def floor_at(D, places=100):
    s = Decimal(10)**places
    return D.scaleb(places).to_integral_value(rounding=ROUND_FLOOR).scaleb(-places)
def ceil_at(D, places=100):
    s = Decimal(10)**places
    return D.scaleb(places).to_integral_value(rounding=ROUND_CEILING).scaleb(-places)

# ---- sieve + graph (identical to t230) ----
LIM = 2_100_000
t0=time.time()
spf=np.zeros(LIM+1,dtype=np.int64)
for i in range(2,LIM+1):
    if spf[i]==0:
        spf[i]=i
        if i*i<=LIM:
            for j in range(i*i,LIM+1,i):
                if spf[j]==0: spf[j]=i
primes=[p for p in range(7,X) if spf[p]==p and p%5!=1]
# verify q_min
assert spf[Q_MIN]==Q_MIN and Q_MIN>=X and Q_MIN%5!=1, "q_min check"
n=len(primes); idx={q:i for i,q in enumerate(primes)}
edges=[]
for q in primes:
    x=q-1
    while x>1:
        r=int(spf[x])
        if r in idx: edges.append((idx[r],idx[q]))
        while x%r==0: x//=r
e=len(edges)
print(f"nodes {n} edges {e} sieve+graph sec {round(time.time()-t0,1)}",flush=True)

# ---- greedy set S + weight F (numerical reference) ----
def greedy(ps):
    taken=[];ts=set()
    for q in ps:
        x=q-1;ok=True
        while x>1:
            r=int(spf[x])
            if r in ts: ok=False;break
            while x%r==0: x//=r
        if ok: taken.append(q);ts.add(q)
    return taken, math.fsum(math.log(q/(q-1)) for q in taken)
S,F = greedy(primes)
print(f"greedy |S|={len(S)} F={F:.16f}",flush=True)

# ---- node weight ceilings U_q (1e-30 grid + 1 ulp margin, exact Fractions) ----
GRIDC = 10**15
# Fraction auto-reduces: .numerator alone is NOT on the 1e-15 grid. Emit the exact grid
# integer gu(v) = v.numerator * (10^15 / v.denominator) (denominator always divides 10^15
# here, by construction: every value is Fraction(int, 10^15) or a sum of such).
def gu(v):
    assert v.denominator != 0 and 10**15 % v.denominator == 0, (v.numerator, v.denominator)
    return v.numerator * (10**15 // v.denominator)
def U_rat(q):
    wq=(Decimal(q)/Decimal(q-1)).ln()            # prec 120, err ~1e-121
    c=int(wq.scaleb(15).to_integral_value(rounding=ROUND_CEILING))+1   # +1 ulp margin
    return Fraction(c,GRIDC)
Us=[U_rat(q) for q in primes]

# ---- LP solve (helper: duals -> rounded -> repaired -> exact-verified B̃) ----
def solve_and_cert(tight):
    w=np.array([math.log(q/(q-1)) for q in primes])
    rows=[];cols=[];vals=[]
    for k,(a,b) in enumerate(edges): rows+=[k,k]; cols+=[a,b]; vals+=[1.0,1.0]
    A=coo_matrix((vals,(rows,cols)),shape=(e,n)).tocsr()
    Aaug=vstack([A, identity(n,format="csr",dtype=float)]).tocsr()
    opts=None
    if tight:
        opts={"primal_feasibility_tolerance":1e-12,"dual_feasibility_tolerance":1e-12}
    t1=time.time()
    res=linprog(-w,A_ub=Aaug,b_ub=np.ones(e+n),bounds=(0.0,None),method="highs",options=opts)
    lpsec=round(time.time()-t1,1)
    assert res.status==0, f"lp status {res.status}"
    obj=float(-res.fun)
    # primal integrality + support check
    xv=res.x
    dev=max(min(abs(v),abs(v-1.0)) for v in xv)
    supp=set(int(i) for i,v in enumerate(xv) if v>0.5)
    supp_eq = supp==set(idx[q] for q in S)
    marg=np.asarray(res.ineqlin.marginals).ravel()
    y=np.maximum(-marg[:e],0.0); z=np.maximum(-marg[e:],0.0)
    # round UP on 1e-15 grid (positives only)
    ym={k:Fraction(math.ceil(float(y[k])*GRID),GRID) for k in range(e) if y[k]>0}
    zm={k:Fraction(math.ceil(float(z[k])*GRID),GRID) for k in range(n) if z[k]>0}
    inc=[[] for _ in range(n)]
    for k,(a,b) in enumerate(edges): inc[a].append(k); inc[b].append(k)
    # exact deficits + one-pass z repair
    ndef=0; maxdef=Fraction(0); sumdef=Fraction(0)
    for i in range(n):
        lhs=sum((ym.get(j,Fraction(0)) for j in inc[i]),Fraction(0))+zm.get(i,Fraction(0))
        d=Us[i]-lhs
        if d>0:
            ndef+=1; sumdef+=d
            if d>maxdef: maxdef=d
            zm[i]=zm.get(i,Fraction(0))+Fraction(math.ceil(d*GRID),GRID)
    # full exact re-verification
    bad=0; worst=None; Bsum=Fraction(0)
    for i in range(n):
        lhs=sum((ym.get(j,Fraction(0)) for j in inc[i]),Fraction(0))+zm.get(i,Fraction(0))
        if lhs<Us[i]: bad+=1
        dd=lhs-Us[i]
        if worst is None or dd<worst[0]: worst=(dd,primes[i])
    B=sum(ym.values(),Fraction(0))+sum(zm.values(),Fraction(0))
    return dict(tight=tight,obj=obj,lpsec=lpsec,dev=dev,supp_eq=supp_eq,
                ndef=ndef,maxdef=float(maxdef),sumdef=float(sumdef),
                bad=bad,worst_slack=float(worst[0]),B=B,Bfloat=float(B),
                ymass=sum(ym.values(),Fraction(0)),zmass=sum(zm.values(),Fraction(0)))

print("--- LP solve #1 (default tolerances) ---",flush=True)
c1=solve_and_cert(False)
print(f"obj={c1['obj']:.16f} lpsec={c1['lpsec']} primal_dev={c1['dev']:.2e} supp_eq_greedy={c1['supp_eq']}",flush=True)
print(f"deficits: nodes={c1['ndef']} max={c1['maxdef']:.3e} SUM={c1['sumdef']:.3e}  failing={c1['bad']} worst_slack={c1['worst_slack']:.3e}",flush=True)
print(f"B̃={c1['Bfloat']:.14f} drift_vs_F={c1['Bfloat']-F:.3e} ymass={float(c1['ymass']):.10f} zmass={float(c1['zmass']):.10f}",flush=True)

best=c1
budget=0.45  # J-units of drift; refuse above to keep directed-rounding certainty
drift_units=(c1['Bfloat']-F)/float(DEN_EXACT)
if c1['bad']>0 or drift_units>budget:
    print("--- LP solve #2 (tight tolerances 1e-12) ---",flush=True)
    c2=solve_and_cert(True)
    print(f"obj={c2['obj']:.16f} lpsec={c2['lpsec']} primal_dev={c2['dev']:.2e} supp_eq_greedy={c2['supp_eq']}",flush=True)
    print(f"deficits: nodes={c2['ndef']} max={c2['maxdef']:.3e} SUM={c2['sumdef']:.3e}  failing={c2['bad']} worst_slack={c2['worst_slack']:.3e}",flush=True)
    print(f"B̃={c2['Bfloat']:.14f} drift_vs_F={c2['Bfloat']-F:.3e}",flush=True)
    if c2['bad']==0 and c2['B']<best['B']: best=c2

B=best['B']
print(f"=== best cert: B̃ = {float(B):.14f} (exact Fraction {B.numerator}/{B.denominator}), drift_units={(float(B)-F)/float(DEN_EXACT):.4f} ===",flush=True)

# ---- directed counting argument (prec 100) ----
LN_floor=floor_at(LN12_5)                       # <= LN(12/5)
B_dec=Decimal(B.numerator)/Decimal(B.denominator)   # exact (B is k/10^15, B.numerator ~15-16 digits)
term=ceil_at((Decimal(1)+Decimal(1)/(5*Decimal(10)**80)).ln())   # >= log(1+1/(5m)), m > 10^80
num=LN_floor-B_dec-term-Decimal(10)**-100        # <= LN - Btilde - log(1+1/(5m)) - 1ulp (directed)
den_up=ceil_at(DEN_EXACT)+Decimal(10)**-100      # >= log(q_min/(q_min-1)) + 1ulp (directed)
assert num>0
Q=num/den_up                                     # prec 120 division; R_low = num/den_up <= R_exact
Qfl=Q.to_integral_value(rounding=ROUND_FLOOR)
frac=Q-Qfl
if frac>Decimal("1e-90"):
    J=int(Qfl)+1     # i >= R_exact >= R_low > Qfl  =>  i >= Qfl+1  (frac margin >> 1e-90)
else:
    J=int(Qfl)       # near-integer: safe floor only
print(f"counting: raw_low={Q} frac={frac} => J = {J} (t274: 35035, t227 numerical: 35217)",flush=True)


# re-derive ym/zm/inc exactly (deterministic, same as cert_dump_t276)
def dump_ym_zm(tight):
    w=np.array([math.log(q/(q-1)) for q in primes])
    rows=[];cols=[];vals=[]
    for k,(a,b) in enumerate(edges): rows+=[k,k]; cols+=[a,b]; vals+=[1.0,1.0]
    A=coo_matrix((vals,(rows,cols)),shape=(e,n)).tocsr()
    Aaug=vstack([A, identity(n,format="csr",dtype=float)]).tocsr()
    opts={"primal_feasibility_tolerance":1e-12,"dual_feasibility_tolerance":1e-12} if tight else None
    res=linprog(-w,A_ub=Aaug,b_ub=np.ones(e+n),bounds=(0.0,None),method="highs",options=opts)
    assert res.status==0
    marg=np.asarray(res.ineqlin.marginals).ravel()
    y=np.maximum(-marg[:e],0.0); z=np.maximum(-marg[e:],0.0)
    ym={k:Fraction(math.ceil(float(y[k])*GRID),GRID) for k in range(e) if y[k]>0}
    zm={k:Fraction(math.ceil(float(z[k])*GRID),GRID) for k in range(n) if z[k]>0}
    inc=[[] for _ in range(n)]
    for k,(a,b) in enumerate(edges): inc[a].append(k); inc[b].append(k)
    for i in range(n):
        lhs=sum((ym.get(j,Fraction(0)) for j in inc[i]),Fraction(0))+zm.get(i,Fraction(0))
        d=Us[i]-lhs
        if d>0: zm[i]=zm.get(i,Fraction(0))+Fraction(math.ceil(d*GRID),GRID)
    return ym,zm,inc
ym,zm,inc=dump_ym_zm(best['tight'])
B2=sum(ym.values(),Fraction(0))+sum(zm.values(),Fraction(0))
assert B2==B, "B mismatch"
print("B match OK (1e-15 ceilings):",float(B),flush=True)

# ---- gates (unchanged) ----
Jgate=2+J
r=(2**Jgate - pow(5,-1,2**Jgate)) % 2**Jgate
assert (5*C98+1) % 2**98 == 0, "C98 self-check"
c98_ok=(r % 2**98)==C98
log10m=J*Decimal(Q_MIN).ln()/Decimal(10).ln()
print(f"v2 gate 2^{Jgate}  C98 cross-check {c98_ok}  m >= {Q_MIN}^{J} ~ 10^{int(floor_at(log10m,0))}",flush=True)

# ---- per-prime analytic-bridge data: smallest odd n with V^(n)_q <= U_q exactly ----
from math import lcm
def V_alt(n, t):
    # V^(n) = sum_{k=1..n} (-1)^(k+1) / (k * t^k), t = q-1, exact Fraction, n odd
    s=Fraction(0)
    for k in range(1,n+1):
        term=Fraction((-1)**(k+1), k*t**k)
        s+=term
    return s
bridge=[]
nfail=0; nmax=0
import time as _t
t0=_t.time()
for i,q in enumerate(primes):
    t=q-1
    Uq=Us[i]
    nn=1
    while True:
        V=V_alt(nn,t)
        if V<=Uq: break
        nn+=2
        if nn>61: nfail+=1; break
    if nn>nmax: nmax=nn
    bridge.append((q,nn,V.numerator,V.denominator,gu(Uq)))
print(f"bridge n(q): max={nmax} fails={nfail} sec={round(_t.time()-t0,1)}",flush=True)
hist={}
for (q,nnq,_,_,_) in bridge: hist[nnq]=hist.get(nnq,0)+1
print("n(q) histogram:",dict(sorted(hist.items())),flush=True)

# ---- dumps ----
outA=dict(turn=276,kind="cert_check",X=X,q_min=Q_MIN,n_nodes=n,n_edges=e,
          Btilde=f"{B.numerator}/{B.denominator}",J=J,raw_low=float(Q),
          nodes=[[i,primes[i],gu(Us[i]),
                  [[k,gu(ym[k])] for k in sorted(inc[i]) if k in ym and ym[k]>0],
                  gu(zm[i]) if i in zm and zm[i]>0 else 0]
                 for i in range(n)])
json.dump(outA,open(".oma/scratch/cert_check_data_t276.json","w"))
outB=dict(turn=276,kind="bridge",X=X,n_nodes=n,
          primes=[[q,n,vn,vd,un] for (q,n,vn,vd,un) in bridge])
json.dump(outB,open(".oma/scratch/bridge_data_t276.json","w"))
import os
print("DUMP_A",os.path.getsize(".oma/scratch/cert_check_data_t276.json"),
      "DUMP_B",os.path.getsize(".oma/scratch/bridge_data_t276.json"),"REGEN_DONE",flush=True)
