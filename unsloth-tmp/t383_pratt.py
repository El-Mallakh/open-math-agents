# t383_pratt.py -- Pocklington/Pratt certificate pipeline for oeis-a215486.R1.H2.R1.H2
# Input : t381c_fac_table.json (14,243 gap nodes; 31,131 distinct primes, max 123 bits)
# Output: t383_pratt_certs.json -- flat map over the PRIME CLOSURE:
#           "<p>" -> {"f": [[q,e],...] (full factorization of p-1, all q prime),
#                     "base": a, "checks": [[q, a^((p-1)/q) mod p], ...]}
#         + stats block under key "__stats__".
# Pocklington criterion (the Lean theorem to be proved once):
#   1 < p, a^(p-1) = 1 [MOD p], and for EVERY prime q | p-1:
#   gcd(a^((p-1)/q) - 1, p) = 1   =>   p is prime.
# Recursion: each prime factor q of p-1 needs its own certificate (q < p; process ascending).
# Usage: python t383_pratt.py [smoke]   -- smoke = top-6 largest + random 200 sample.
import json, sys, math, time, random, os
from sympy import factorint, isprime
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
SMOKE = len(sys.argv) > 1 and sys.argv[1] == 'smoke'
OUT = os.path.join(HERE, 't383_pratt_certs_smoke.json' if SMOKE else 't383_pratt_certs.json')
WORKERS = 14
# Any a with ord(a) = p-1 works (primitive root; need not be prime -- 5641 needs 14=2*7).
BASES = range(2, 128)

def phase1(p):
    """Per-prime Pocklington data. Independent of any sub-certificate."""
    if p == 2:
        return p, {'f': [], 'base': None, 'checks': [], 'ok': True, 'trivial': True}
    N = p - 1
    try:
        fac = factorint(N)
    except Exception as e:
        return p, {'f': None, 'base': None, 'checks': [], 'ok': False, 'err': 'factorint: %r' % e}
    flist = sorted(fac.items())
    prod = 1
    for q, e in flist:
        prod *= q ** e
    facok = (prod == N) and all(isprime(q) for q, _ in flist)
    if not facok:
        return p, {'f': flist, 'base': None, 'checks': [], 'ok': False, 'err': 'facprod'}
    for a in BASES:
        if a >= p or math.gcd(a, p) != 1:
            continue
        if pow(a, N, p) != 1:
            continue
        ch = [[q, pow(a, N // q, p)] for q, _ in flist]
        good = True
        for _, v in ch:
            if math.gcd(v - 1, p) != 1:
                good = False
                break
        if good:
            return p, {'f': flist, 'base': a, 'checks': ch, 'ok': True}
    return p, {'f': flist, 'base': None, 'checks': [], 'ok': False, 'err': 'nobase'}

def verify(p, d):
    """Independent re-verification of a phase1 result (recomputes everything)."""
    if d.get('trivial'):
        return p == 2
    N = p - 1
    flist = d['f']
    prod = 1
    for q, e in flist:
        prod *= q ** e
        if not isprime(q):
            return False
    if prod != N:
        return False
    a = d['base']
    if a is None or pow(a, N, p) != 1:
        return False
    if len(d['checks']) != len(flist):
        return False
    for (q, _), (q2, v) in zip(flist, d['checks']):
        if q != q2 or v != pow(a, N // q, p) or math.gcd(v - 1, p) != 1:
            return False
    return True

def main():
    tab = json.load(open(os.path.join(HERE, 't381c_fac_table.json')))
    primes = set()
    for v in tab.values():
        for p, e in v:
            primes.add(p)
    if SMOKE:
        top = sorted(primes, key=lambda x: -x.bit_length())[:6]
        rnd = random.Random(383)
        sample = rnd.sample(sorted(primes), 200)
        primes = set(top) | set(sample)
        print('SMOKE mode: %d primes' % len(primes), flush=True)
    else:
        print('FULL mode: %d root primes' % len(primes), flush=True)

    done = {}   # p -> data
    pending = set(primes)
    t0 = time.time()
    round_no = 0
    while pending:
        round_no += 1
        batch = sorted(p for p in pending if p not in done)
        newfactors = set()
        with Pool(WORKERS) as pool:
            for p, d in pool.imap_unordered(phase1, batch, chunksize=16):
                done[p] = d
                if d['ok']:
                    for q, _ in d['f']:
                        newfactors.add(q)
        pending = (pending | newfactors) - set(done)
        okc = sum(1 for d in done.values() if d['ok'])
        print('round %d: done=%d ok=%d pending=%d elapsed=%.0fs' %
              (round_no, len(done), okc, len(pending), time.time() - t0), flush=True)

    # tree assembly check: every prime factor q of every p-1 has a cert
    missing = []
    for p, d in done.items():
        for q, _ in (d['f'] or []):
            if q not in done:
                missing.append((p, q))
    bad = [p for p, d in done.items() if not d['ok']]
    verr = [p for p, d in done.items() if d['ok'] and not verify(p, d)]
    stats = {
        'roots': len(primes), 'closure': len(done), 'rounds': round_no,
        'cert_ok': sum(1 for d in done.values() if d['ok']),
        'failures': sorted(bad)[:50], 'missing_sub_certs': missing[:50],
        'verify_failures': verr[:50], 'elapsed_s': round(time.time() - t0, 1),
        'max_bits': max(p.bit_length() for p in done),
    }
    out = {'__stats__': stats}
    for p, d in sorted(done.items()):
        out[str(p)] = d
    with open(OUT, 'w') as f:
        json.dump(out, f)
    print(json.dumps(stats, indent=1)[:2000], flush=True)
    print('wrote', OUT, flush=True)

if __name__ == '__main__':
    main()
