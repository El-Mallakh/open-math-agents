# t381c_divcheck.py -- FULL divisor-certificate pre-check for every gap node.
# For each gap node (hiScan > 10^6) of the 2 big ceiling skeletons:
#   N0 = 4 D^2 Q^2 - k (2DQ+1),  k = 2DQ - CP
#   identity: k*(E-1) = N0 + 2DQ*Dn  for Dn = kx - 2DQ, E = 2DQ(x-1)   (spot-checked)
#   leaf x in [lo,bnd]  =>  Dn | N0  and  k | Dn + 2DQ  and  x prime  and  w > x
# Verify: the divisor cascade (AP -> range -> prime -> w>x) leaves ZERO survivors
# for every gap node. Also record AP-survivor counts (Lean case-tree sizing).
import json, time, random, sys
from math import gcd
from multiprocessing import Pool
import sympy as sp

random.seed(7)
TARGETS = {"13_7_3380195": (3380195, 1824768), "13_6_125067215": (125067215, 65691648)}

def divisors_of(fac):
    divs = [1]
    for p, e in fac.items():
        new = []
        for d in divs:
            pe = 1
            for _ in range(e+1):
                new.append(d*pe); pe *= p
        divs = new
    return sorted(set(divs))

def check_node(args):
    key, m, C, D, i, lo, bnd, P, Q, k = args
    D2 = 2*D
    N0 = 4*(D*Q)**2 - k*(2*D*Q + 1)
    if N0 <= 0:
        return (key, i, lo, bnd, P, Q, "N0<=0", None, None, None, None)
    fac = sp.factorint(N0)
    squarefree = all(e == 1 for e in fac.values())
    divs = divisors_of(fac)
    # identity spot-check
    ok_id = True
    for x in random.sample(range(lo, bnd+1), min(2, bnd-lo+1)):
        E = D2*Q*(x-1); Dn = k*x - 2*D*Q
        if k*(E-1) != N0 + 2*D*Q*Dn: ok_id = False; break
    ap = [d for d in divs if (d + 2*D*Q) % k == 0]
    rng = []
    for d in ap:
        x = (d + 2*D*Q)//k
        if lo <= x <= bnd: rng.append((d, x))
    prm = [(d, x) for d, x in rng if sp.isprime(x)]
    surv = []
    for d, x in prm:
        E = D2*Q*(x-1)
        if E - 1 > x*d: surv.append(x)
    return (key, i, lo, bnd, P, Q, "ok" if ok_id else "IDENTITY-FAIL",
            len(divs), len(ap), len(surv), squarefree, len(prm), sorted(fac.items()))

def main():
    census = json.load(open("t381b_census.json"))
    jobs = []
    for key, (C, D) in TARGETS.items():
        om_m = key.replace("13_","")
        data = census[[k for k in census if k.endswith("_"+om_m)][0]]
        m = 7 if "7_" in key else 6
        for (i, lo, hiScan, w, P, Q, k) in data["gap_nodes"]:
            jobs.append((key, m, C, D, i, lo, hiScan, P, Q, k))
    print("jobs:", len(jobs), flush=True)
    t0 = time.time()
    results = []
    with Pool(10) as pool:
        for n, r in enumerate(pool.imap_unordered(check_node, jobs, chunksize=16)):
            results.append(r)
            if (n+1) % 500 == 0:
                print("  %d/%d  %.0fs" % (n+1, len(jobs), time.time()-t0), flush=True)
    bad = [r for r in results if r[6] != "ok"]
    surv = [r for r in results if r[9] and r[9] > 0]
    apnz = [r for r in results if r[8] and r[8] > 0]
    nonsq = [r for r in results if r[10] is False]
    print("DONE %.0fs" % (time.time()-t0))
    print("total nodes:", len(results))
    print("identity failures:", len(bad), bad[:3])
    print("non-squarefree N0:", len(nonsq), nonsq[:3])
    print("nodes with AP survivors (>0):", len(apnz))
    for r in apnz[:20]: print("   ", r)
    print("nodes with FINAL survivors (leaf solutions!):", len(surv))
    for r in surv[:20]: print("   ", r)
    json.dump({"n": len(results), "identity_fail": len(bad), "ap_survivor_nodes": len(apnz),
               "final_survivor_nodes": len(surv),
               "ap_detail": [list(map(str, r)) for r in apnz]},
              open("t381c_divcheck.json","w"), indent=1)
    # factorization table for the Lean gapCheck: (skeleton, i, lo, bnd, P, Q) -> [(p,e),...]
    table = {}
    for r in results:
        if r[6] == "ok":
            k = "%s|%d|%d|%d|%d|%d" % (r[0], r[1], r[2], r[3], r[4], r[5])
            table[k] = [[p, e] for p, e in r[11]]
    json.dump(table, open("t381c_fac_table.json","w"))
    print("WROTE t381c_divcheck.json + t381c_fac_table.json (%d entries)" % len(table))

if __name__ == "__main__":
    main()
