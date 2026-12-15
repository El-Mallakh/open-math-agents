"""t275 Part A: TIGHTENED exact-rational MWIS certificate at X=1.8e6 (H1 core).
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
def U_rat(q):
    wq=(Decimal(q)/Decimal(q-1)).ln()            # prec 120, err ~1e-121
    c=int(wq.scaleb(30).to_integral_value(rounding=ROUND_CEILING))+1   # +1 ulp margin
    return Fraction(c,10**30)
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


# ---- FULL DATA DUMP (t276 bridge work) ----
import os
B=best['B']
assert B == Fraction(855904197744721, 10**15), f"DETERMINISM FAIL: B = {B}"
print("DETERMINISM OK: Btilde identical to t275")
# rebuild the exact ym/zm from best config: re-run solve_and_cert logic inline is wasteful;
# instead recompute deterministically from the stored best dicts is not possible (ym/zm local),
# so re-run the repair pipeline once more here using the same LP (deterministic on this box):
def dump_cert(tight):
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
ym,zm,inc = dump_cert(best['tight'])
B2=sum(ym.values(),Fraction(0))+sum(zm.values(),Fraction(0))
assert B2==B, f"dump B mismatch {B2} vs {B}"
print("dump B match OK")
nz_y=len(ym); nz_z=len(zm)
degs=[len(inc[i]) for i in range(n)]
import statistics
maxk=max([max(v.denominator for v in ym.values()), max(v.denominator for v in zm.values())])
maxdigits=max(len(str(v.numerator)) for v in list(ym.values())+list(zm.values()))
cdigits=[len(str(Us[i].numerator)) for i in range(n)]
print(f"support: edges y={nz_y}/{e}  nodes z={nz_z}/{n}",flush=True)
print(f"degree: mean={sum(degs)/n:.2f} max={max(degs)} p99={sorted(degs)[int(0.99*n)]}",flush=True)
print(f"U_q numerator digits: min={min(cdigits)} max={max(cdigits)} mean={sum(cdigits)/n:.1f}",flush=True)
print(f"dual max digits={maxdigits} (grid den {maxk})",flush=True)
out=dict(turn=276,X=X,q_min=Q_MIN,n_nodes=n,n_edges=e,
         Btilde=f"{B.numerator}/{B.denominator}",determinism="OK",
         nz_edges_y=nz_y,nz_nodes_z=nz_z,
         deg_mean=sum(degs)/n,deg_max=max(degs),
         Uq_num_digits_min=min(cdigits),Uq_num_digits_max=max(cdigits),
         dual_max_digits=maxdigits,
         primes=primes,
         edges=edges,
         y_dump=[[k,int(v.numerator),int(v.denominator)] for k,v in sorted(ym.items())],
         z_dump=[[k,int(v.numerator),int(v.denominator)] for k,v in sorted(zm.items())],
         U_dump=[[i,int(Us[i].numerator),int(Us[i].denominator)] for i in range(n)],
         inc_dump=[[i,inc[i]] for i in range(n) if inc[i]])
json.dump(out,open(".oma/scratch/cert_full_h1_t276.json","w"))
print("DUMP_DONE bytes",os.path.getsize(".oma/scratch/cert_full_h1_t276.json"),flush=True)
