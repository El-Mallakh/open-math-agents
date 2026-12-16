# t313_census.py - wall-core census at N (argv[1], default 2e8) with CHUNKED
# scan (bounded memory: phi int32 sieve + 10M-element int32 blocks).
# Cross-checks of the t313 kernel lemmas: D==1 zero (twin branch empty below N),
# D%3==0 <=> m%3==0 EXACT (wall_D_mod3_eq), D%6 in {1,5} for odd m, D>=1, m%3!=0
# (wall_D_mod6_cases), D odd (pinned_D_odd); slice 36phi=13m+1 zero hits computed
# in INT64 (no wrap); t312 reproductions (ge3@1e8 = 49,999,999; boundary
# odd primorial-8 = 111,546,435 with 3*phi < m).
import numpy as np, json, time, sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2 * 10**8
t0 = time.time()
phi = np.arange(N + 1, dtype=np.int32)
sieve = np.ones(N + 1, dtype=bool); sieve[0:2] = False
for p in range(2, int(N**0.5) + 1):
    if sieve[p]:
        sieve[p*p::p] = False
primes = np.nonzero(sieve)[0]
del sieve
half = N // 2
for p in primes:
    if p > half:
        break
    sl = phi[p::p]
    sl //= p
    sl *= (p - 1)
big = primes[primes > half]
phi[big] -= 1
del primes, big
assert int(phi[0]) == 0 and int(phi[1]) == 1 and int(phi[2]) == 1 and int(phi[97]) == 96
assert int(phi[1024]) == 512 and int(phi[999983]) == 999982
assert int(phi[4849845]) == 2*4*6*10*12*16*18
b = 3*5*7*11*13*17*19*23
assert b == 111546435
phib = 2*4*6*10*12*16*18*22
assert phib == 36495360 and 3*phib < b   # D truncates at b (twin-bound anchor)
print("sieve ok N=%d %.1fs" % (N, time.time()-t0), flush=True)
hits = d1 = evenD = d3D = d3m = d6bad = ge3_1e8 = n_odd = 0
hit_ex = []
CH = 10**7
start = 3
while start <= N:
    stop = min(start + CH, N + 1)
    m = np.arange(start, stop, 2, dtype=np.int32).astype(np.int64)
    ph = phi[np.arange(start, stop, 2, dtype=np.int32)].astype(np.int64)
    D = 3*ph - m
    n_odd += len(m)
    ge = D >= 1
    Dsafe = np.where(D > 0, D, 1)
    h = ge & (((m + 1) % Dsafe) == 0)
    nh = int(h.sum())
    hits += nh
    if nh and len(hit_ex) < 20:
        hit_ex += [(int(m[i]), int(D[i])) for i in np.nonzero(h)[0][:20-len(hit_ex)]]
    d1 += int((D == 1).sum())
    evenD += int(((D % 2) == 0).sum())
    d3D += int(((D % 3) == 0).sum())
    d3m += int(((m % 3) == 0).sum())
    bad6 = ge & ((D % 2) == 1) & ((D % 3) != 0) & ~(((D % 6) == 1) | ((D % 6) == 5))
    d6bad += int(bad6.sum())
    ge3_1e8 += int(((D >= 3) & (m <= 10**8)).sum())
    del m, ph, D, Dsafe, h, ge, bad6
    start += CH
print("wall-core done %.1fs" % (time.time()-t0), flush=True)
ms = np.arange(11, N+1, 36, dtype=np.int64)
phs = phi[ms].astype(np.int64)
sl_hits = int((36*phs == 13*ms + 1).sum())
Ds = 3*phs - ms
sl_d6 = {str(r): int(((Ds % 6) == r).sum()) for r in range(6)}
exp_odd = (N - 3)//2 + 1
assert n_odd == exp_odd, (n_odd, exp_odd)
out = {
 "tag": "t313_census", "N": N, "seconds": round(time.time()-t0, 1),
 "odd_m_range": [3, N], "n_odd_m": n_odd,
 "D_dvd_mplus1_hits": hits, "hit_examples_m_D": hit_ex,
 "D_eq_1_hits": d1, "D_even": evenD,
 "D_mod3_0_count": d3D, "m_mod3_0_count": d3m, "D_mod3_eq_m_mod3_exact": d3D == d3m,
 "D_mod6_bad_count": d6bad,
 "t312_repro_ge3_le_1e8": ge3_1e8, "t312_expected_ge3_le_1e8": 49999999,
 "boundary_odd_primorial8": {"m": b, "phi": phib, "3phi_lt_m": True},
 "slice_mod36": {"n": int(len(ms)), "identity_36phi_eq_13m_p1_hits": sl_hits,
                 "int64_safe": True},
 "slice_D_mod6_counts": sl_d6,
 "kernel_crosschecks": {
   "wall_D_mod3_eq": d3D == d3m,
   "wall_D_mod6_cases": d6bad == 0,
   "pinned_D_odd": evenD == 0,
   "twin_branch_D_eq_1_empty": d1 == 0},
}
ok = (hits == 0 and d1 == 0 and evenD == 0 and d6bad == 0 and d3D == d3m
      and sl_hits == 0 and (ge3_1e8 == 49999999 if N >= 10**8 else True))
out["verdict"] = ("ALL ZERO/EXACT at N=%d" % N) if ok else "CHECK FAILED"
json.dump(out, open(".oma/scratch/t313_census.json", "w"), indent=1)
print("DONE", out["verdict"], "%.1fs" % (time.time()-t0))
