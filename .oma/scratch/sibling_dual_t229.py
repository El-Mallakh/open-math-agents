
import math, time, json
import numpy as np
from scipy.sparse import coo_matrix, identity, vstack
from scipy.optimize import linprog
from fractions import Fraction
from decimal import Decimal, getcontext
getcontext().prec = 60

XMAX = 1_800_000
spf = np.load("sibling_spf_t229.npy")
primes = [p for p in range(7, XMAX) if spf[p] == p]
n = len(primes); idx = {q: i for i, q in enumerate(primes)}
w = np.array([math.log(q/(q-1)) for q in primes])

rows=[];cols=[];vals=[];e=0
for q in primes:
    x=q-1
    while x>1:
        r=int(spf[x])
        if r in idx:
            rows.append(e);cols.append(idx[r]);vals.append(1.0)
            rows.append(e);cols.append(idx[q]);vals.append(1.0); e+=1
        while x%r==0: x//=r
A = coo_matrix((vals,(rows,cols)),shape=(e,n)).tocsr()
Aaug = vstack([A, identity(n, format="csr", dtype=float)]).tocsr()
b = np.ones(e+n)
print("nodes",n,"edges",e,"aug rows",Aaug.shape[0], flush=True)

t0=time.time()
res = linprog(-w, A_ub=Aaug, b_ub=b, bounds=(0.0, None), method="highs")
print("status",res.status,"obj",-res.fun,"sec",round(time.time()-t0,1), flush=True)
marg = np.asarray(res.ineqlin.marginals).ravel()
y = marg[:e]; z = marg[e:]
print("dual sign: y min/max", float(y.min()), float(y.max()), " z min/max", float(z.min()), float(z.max()), flush=True)
yn = np.maximum(-y, 0.0); zn = np.maximum(-z, 0.0)   # try sign convention
# verify A^T y + z >= w  (numeric, using nonneg parts)
lhs = A.T @ yn + zn
slack = lhs - w
print("numeric check: min slack", float(slack.min()), " B =", float(yn.sum()+zn.sum()), flush=True)
nnz_y = int(np.count_nonzero(yn)); nnz_z = int(np.count_nonzero(zn))
print("nonzero duals: edges", nnz_y, "of", e, " nodes", nnz_z, "of", n, flush=True)
vals_y = sorted(set(np.round(yn[yn>0],9).tolist()))[:12]
vals_z = sorted(set(np.round(zn[zn>0],9).tolist()))[:12]
print("sample edge duals", vals_y, flush=True)
print("sample node duals", vals_z, flush=True)
np.save("sibling_dual_y_t229.npy", yn); np.save("sibling_dual_z_t229.npy", zn)
json.dump({"X":XMAX,"nodes":n,"edges":e,"lp_obj":float(-res.fun),
           "B_yn_zn":float(yn.sum()+zn.sum()),"min_slack":float(slack.min()),
           "nnz_edges":nnz_y,"nnz_nodes":nnz_z}, open("sibling_dual_stage_t229.json","w"), indent=1)
