# t35_vmcost_guarded.py (t35) -- SECOND PASS: guarded-cascade VM cost.
# t35_vmcost.py modeled the UNGUARDED chain (VM forces prm for every divisor ->
# 11,720/14,243 entries carry a hang-class x). The GUARDED def forces
# decide (Nat.Prime x) ONLY when `ap && rng` holds. This pass computes the true
# slow-entry list for VM re-probing with t385_cascadeBool_guarded:
#   per entry: for each divisor d, if (d + 2DQ) % k == 0 and lo <= x <= hi then
#   charge minfac_cost(x); hang flag = any charged x in hang class.

import json, time

BASE = 'C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch'

LIM = 65536
_s = bytearray([1]) * (LIM + 1)
_s[0] = _s[1] = 0
for i in range(2, int(LIM ** 0.5) + 1):
    if _s[i]:
        _s[i * i::i] = bytearray(len(_s[i * i::i]))
SMALL = [i for i in range(2, LIM + 1) if _s[i]]
NS = len(SMALL)

def minfac_cost(x):
    if x < 2:
        return (0, False)
    for i, p in enumerate(SMALL):
        if p * p > x:
            return (i, False)
        if x % p == 0:
            return (i + 1, False)
    return (NS, True)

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
    D, Q, lo, hi, k = e['D'], e['Q'], e['lo'], e['hi'], e['k']
    D2Q = 2 * D * Q
    total = 0
    hang = []
    ncand = 0
    cache = {}
    for d in divisors([(p, q) for p, q in e['pe']]):
        t = d + D2Q
        if t % k != 0:
            continue
        x = t // k
        if x < lo or x > hi:
            continue
        ncand += 1
        if x in cache:
            c, h = cache[x]
        else:
            c, h = minfac_cost(x)
            cache[x] = (c, h)
        total += c
        if h and len(hang) < 8:
            hang.append(x)
    res[key] = {'n_cand': ncand, 'cost': total, 'hang': bool(hang),
                'hang_x_samples': [str(x) for x in hang]}
    if (n + 1) % 2000 == 0:
        print(f'{n+1}/{len(keys)} elapsed={time.time()-t0:.0f}s', flush=True)

hangs = [k for k, v in res.items() if v['hang']]
slow = sorted(((v['cost'], k) for k, v in res.items() if not v['hang']), reverse=True)[:20]
nc = [v['n_cand'] for v in res.values()]
summary = {
    'n_entries': len(res),
    'n_guarded_hang_entries': len(hangs),
    'guarded_hang_entries': hangs[:200],
    'top20_nonguardedhang_by_cost': [{'key': k, 'cost': c} for c, k in slow],
    'candidates_total': sum(nc), 'candidates_max': max(nc), 'candidates_mean': round(sum(nc)/len(nc), 3),
    'entry_399': res.get('399'),
    'elapsed_s': round(time.time() - t0, 1),
}
json.dump({'summary': summary, 'per_entry': res}, open(BASE + '/t35_vmcost_guarded_result.json', 'w'))
print(json.dumps(summary, indent=1)[:3500], flush=True)
print('DONE', flush=True)
