# t35_vmcost.py (t35) -- corrected VM cost model for t385_gapCheckBool probing.
#
# SUPERSEDES t34's `inwin` predictor (which measured KERNEL forcing -- lazy --
# and wrongly concluded "no slow-entry class"). The VM forces the 3rd+ conjunct
# of a >=3-operand `&&` chain even when earlier conjuncts are false (t35 probes
# N/N'''/O), so `decide (Nat.Prime x_d)` runs for EVERY enumerated divisor d,
# regardless of ap/rng. Lean-core Nat.Prime decide = minFac-based trial division.
#
# Per-x cost model (x = (d + 2*D*Q)/k, integer division, ALWAYS computed):
#   x < 2                -> 0 divisions
#   factor found p<=65536 -> i+1 trial divisions (i = #primes below p): FAST
#   x prime with p*p > x, p<=65536 -> i divisions: FAST (minFac stops < 65536^2)
#   no factor <= 65536, x > 65536^2 -> HANG CLASS: minFac runs to sqrt(x) or spf,
#     >= 65536 divisions and unbounded (prime x: sqrt(x) ~ 8.8e9 for 67-bit x).
# Entry cost = sum over the (<=8192) divisors of bandEnumPow pe. Entry hang flag
# = any divisor x in hang class.
#
# Verified anchor: entry 399 must come out HANG (divisor d=750820573780568265609500461274485
# -> x=77779790927940557293, 67-bit prime) -- matches the observed VM timeout.

import json, time, sys

BASE = 'C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch'

LIM = 65536
_s = bytearray([1]) * (LIM + 1)
_s[0] = _s[1] = 0
for i in range(2, int(LIM ** 0.5) + 1):
    if _s[i]:
        _s[i * i::i] = bytearray(len(_s[i * i::i]))
SMALL = [i for i in range(2, LIM + 1) if _s[i]]  # 6542 primes
NS = len(SMALL)

def minfac_cost(x):
    """Return (divisions, hang) for VM minFac-based Nat.Prime decide on x."""
    if x < 2:
        return (0, False)
    for i, p in enumerate(SMALL):
        if p * p > x:
            return (i, False)          # x prime, fully resolved below 65536^2
        if x % p == 0:
            return (i + 1, False)      # composite, spf found
    return (NS, True)                  # spf > 65536 or prime: minFac unbounded

def divisors(pe):
    out = [1]
    for p, e in pe:
        out = [d * p ** a for d in out for a in range(e + 1)]
    return out

idx = json.load(open(BASE + '/t385_gc_index.json'))
keys = sorted(idx.keys(), key=lambda s: int(s))
res = {}
t0 = time.time()
for n, key in enumerate(keys):
    e = idx[key]
    C, D, P, Q = e['C'], e['D'], e['P'], e['Q']
    lo, hi, k = e['lo'], e['hi'], e['k']
    D2Q = 2 * D * Q
    total = 0
    hang = []
    worst = 0
    cache = {}
    for d in divisors([(p, q) for p, q in e['pe']]):
        x = (d + D2Q) // k
        if x in cache:
            c, h = cache[x]
        else:
            c, h = minfac_cost(x)
            cache[x] = (c, h)
        total += c
        if c > worst:
            worst = c
        if h and len(hang) < 8:
            hang.append(x)
    res[key] = {'n_div': len(cache), 'cost': total, 'worst_x_cost': worst,
                'hang': bool(hang), 'hang_x_samples': [str(x) for x in hang]}
    if (n + 1) % 500 == 0:
        print(f'{n+1}/{len(keys)} elapsed={time.time()-t0:.0f}s', flush=True)
        json.dump(res, open(BASE + '/t35_vmcost_partial.json', 'w'))

hangs = [k for k, v in res.items() if v['hang']]
slow = sorted(((v['cost'], k) for k, v in res.items() if not v['hang']), reverse=True)[:20]
summary = {
    'n_entries': len(res),
    'n_hang_entries': len(hangs),
    'hang_entries_sample': hangs[:40],
    'top20_nonhang_by_cost': [{'key': k, 'cost': c} for c, k in slow],
    'entry_399': res.get('399'),
    'elapsed_s': round(time.time() - t0, 1),
}
json.dump({'summary': summary, 'per_entry': res}, open(BASE + '/t35_vmcost_result.json', 'w'))
print(json.dumps(summary, indent=1)[:3000], flush=True)
print('DONE', flush=True)
