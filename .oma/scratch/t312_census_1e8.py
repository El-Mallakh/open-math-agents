# t312 census EXTENSION: odd m in [3, 1e8] (int32 arrays to fit memory).
# Cross-checks: D>=3 automatic boundary (first failure predicted at the
# odd primorial-8 111,546,435 = 3*5*7*11*13*17*19*23, phi = 36,495,360,
# 3*phi = 109,486,080 < m => D truncates to 0); D odd; slice D%6 == 1.
import numpy as np, json, time
N = 10**8
t0 = time.time()
try:
    phi = np.arange(N + 1, dtype=np.int32)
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
    del sieve, primes, big
    assert int(phi[4849845]) == 2*4*6*10*12*16*18
    # boundary check: odd primorial-8
    b = 3*5*7*11*13*17*19*23
    assert b == 111546435
    phib = 2*4*6*10*12*16*18*22
    assert phib == 36495360 and 3*phib < b  # D truncates to 0 at b
    print("sieve ok", round(time.time()-t0, 1), "s; boundary m =", b, "phi =", phib, flush=True)
    m = np.arange(3, N + 1, 2, dtype=np.int32)
    ph = phi[m]
    D = 3 * ph - m          # int32: 3*phi <= 3e8 fits
    ge3 = int((D >= 3).sum()); lt3 = int((D < 3).sum())
    evenD = int(((D % 2) == 0).sum())
    Dsafe = np.where(D > 0, D, 1)
    hits = (D >= 1) & (((m + 1) % Dsafe) == 0)
    n_hits = int(hits.sum())
    hit_list = [(int(a), int(c)) for a, c in zip(m[hits][:20], D[hits][:20])]
    print("wall-core 1e8: ge3=%d lt3=%d evenD=%d hits=%d" % (ge3, lt3, evenD, n_hits), flush=True)
    ms = np.arange(11, N + 1, 36, dtype=np.int32)
    phs = phi[ms]
    sl_hits = int((36 * phs == 13 * ms + 1).sum())
    Ds = 3 * phs - ms
    sl_d6 = {r: int(((Ds % 6) == r).sum()) for r in range(6)}
    print("slice 1e8: n=%d hits=%d Dmod6=%s" % (len(ms), sl_hits, sl_d6), flush=True)
    out = {"tag": "t312_1e8", "N": N, "seconds": round(time.time()-t0, 1),
           "odd_m_range": [3, N], "n_odd_m": int(len(m)),
           "D_ge_3": ge3, "D_lt_3": lt3, "D_even": evenD,
           "D_dvd_mplus1_hits": n_hits, "hit_examples_m_D": hit_list,
           "first_D_lt3_candidate": {"m": b, "phi": phib, "note": "odd primorial-8; 3*phi < m, D truncates to 0"},
           "slice_mod36": {"n": int(len(ms)), "identity_hits": sl_hits, "D_mod6_counts": sl_d6},
           "verdict": "D | m+1 ZERO hits to 1e8" if n_hits == 0 else "HITS FOUND"}
    json.dump(out, open(".oma/scratch/t312_census_1e8.json", "w"), indent=1)
    print("DONE", out["verdict"], round(time.time()-t0, 1), "s")
except MemoryError:
    print("MemoryError at 1e8 - 1e7 result stands as banked")
