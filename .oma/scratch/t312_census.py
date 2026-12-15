# t312 census: wall-core D | m+1 push to 1e7 + r=13 slice identity scan
# + empirical cross-checks of the new t312 kernel invariants (D odd, D>=3 auto).
# D := 3*phi(m) - m. Wall core needs D | m+1 (pinned_D_id_2) AND D >= 3.
# t310: odd m <= 2e6, D | m+1 held for ZERO candidates (999,999 had D >= 3).
# t312: same scan to 1e7 + slice 36*phi(m) = 13*m+1 over m = 11 mod 36.
import numpy as np, json, time
N = 10**7
t0 = time.time()
phi = np.arange(N + 1, dtype=np.int64)
sieve = np.ones(N + 1, dtype=bool); sieve[0:2] = False
for p in range(2, int(N**0.5) + 1):
    if sieve[p]:
        sieve[p*p::p] = False
primes = np.nonzero(sieve)[0]
half = N // 2
for p in primes:
    if p > half:
        break
    sl = phi[p::p]
    sl //= p
    sl *= (p - 1)
big = primes[primes > half]
phi[big] -= 1
# correctness asserts (incl. the phi/m-ratio minimizer m=4849845=3*5*7*11*13*17*19)
assert phi[0] == 0 and phi[1] == 1 and phi[2] == 1 and phi[97] == 96
assert phi[4849845] == 2*4*6*10*12*16*18, phi[4849845]
assert phi[1024] == 512 and phi[999983] == 999982
print("sieve ok", round(time.time()-t0, 1), "s", flush=True)
# --- wall-core census: odd m in [3, N] ---
m = np.arange(3, N + 1, 2, dtype=np.int64)
ph = phi[m]
D = 3 * ph - m
ge3 = int((D >= 3).sum())
lt3 = int((D < 3).sum())          # theorem cross-check: expect 0 (D>=3 automatic)
evenD = int(((D % 2) == 0).sum()) # pinned_D_odd cross-check: expect 0
dvd3D = int(((D % 3) == 0).sum()) # informational (wall_D_not3 needs the equation)
Dsafe = np.where(D > 0, D, 1)
hits = (D >= 1) & (((m + 1) % Dsafe) == 0)
n_hits = int(hits.sum())
hit_list = [(int(a), int(b)) for a, b in zip(m[hits][:20], D[hits][:20])]
ge3_2e6 = int(((D >= 3) & (m <= 2*10**6)).sum())  # t310 reproduction: expect 999999
print("wall-core: ge3=%d lt3=%d evenD=%d dvd3D=%d hits=%d ge3_2e6=%d"
      % (ge3, lt3, evenD, dvd3D, n_hits, ge3_2e6), flush=True)
# --- r=13 slice census: m = 11 mod 36, check 36*phi(m) = 13*m + 1 ---
ms = np.arange(11, N + 1, 36, dtype=np.int64)
phs = phi[ms]
sl_hits = np.nonzero(36 * phs == 13 * ms + 1)[0]
Ds = 3 * phs - ms
sl_even = int(((Ds % 2) == 0).sum())   # expect 0 (D odd on slice)
sl_d6 = {}
for r in range(6):
    sl_d6[r] = int(((Ds % 6) == r).sum())
print("slice: n=%d hits=%d evenD=%d Dmod6=%s" % (len(ms), len(sl_hits), sl_even, sl_d6), flush=True)
out = {
  "tag": "t312", "N": N, "seconds": round(time.time()-t0, 1),
  "odd_m_range": [3, N], "n_odd_m": int(len(m)),
  "D_ge_3": ge3, "D_lt_3": lt3, "D_even": evenD, "D_dvd3": dvd3D,
  "D_dvd_mplus1_hits": n_hits, "hit_examples_m_D": hit_list,
  "t310_repro_D_ge_3_le_2e6": ge3_2e6,
  "slice_mod36": {"n": int(len(ms)), "identity_36phi_eq_13m_p1_hits": int(len(sl_hits)),
                   "hit_examples": [(int(ms[i]), int(Ds[i])) for i in sl_hits[:10]]},
  "slice_D_even": sl_even, "slice_D_mod6_counts": sl_d6,
  "verdict": "D | m+1 ZERO hits to 1e7" if n_hits == 0 else "HITS FOUND",
}
json.dump(out, open(".oma/scratch/t312_census.json", "w"), indent=1)
print("DONE", out["verdict"], round(time.time()-t0, 1), "s")
