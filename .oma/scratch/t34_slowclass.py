import json
idx = json.load(open('t385_gc_index.json'))
rows = []
for s, e in idx.items():
    idx_i = int(s)
    C, D, P, Q, lo, hi, k = e['C'], e['D'], e['P'], e['Q'], e['lo'], e['hi'], e['k']
    N0 = int(e['N0']); pe = [(p, x) for p, x in e['pe']]
    enum = 1
    for p, x in pe: enum *= (x + 1)
    D2 = 2 * D
    # divisors of N0 from pe
    divs = [1]
    for p, x in pe:
        divs = [d * p**a for d in divs for a in range(x + 1)]
    inwin = 0; maxbits = 0; primes = 0
    for d in divs:
        t = d + D2 * Q
        if t % k != 0: continue
        x = t // k
        if lo <= x <= hi:
            inwin += 1
            if x.bit_length() > maxbits: maxbits = x.bit_length()
    rows.append((idx_i, e['key'], enum, len(divs), inwin, maxbits, N0.bit_length()))
rows.sort(key=lambda r: -r[4])  # rank by in-window divisor count
e399 = [r for r in rows if r[0] == 399][0]
print("entry 399:", e399)
print("top-15 by inwin:")
for r in rows[:15]: print(r)
import statistics
ins = [r[4] for r in rows]
print("inwin distribution: max", max(ins), "p99", sorted(ins)[int(len(ins)*0.99)], "median", statistics.median(ins), "zeros", sum(1 for i in ins if i==0))
# rank of 399
rank = sorted(range(len(rows)), key=lambda i: -rows[i][4]).index([i for i,r in enumerate(rows) if r[0]==399][0])
print("399 rank by inwin:", rank)
json.dump([{"idx": r[0], "key": r[1], "enum": r[2], "ndiv": r[3], "inwin": r[4], "maxbits": r[5], "N0bits": r[6]} for r in rows],
          open('t34_cost_predictors.json','w'))
print("wrote t34_cost_predictors.json", len(rows))
