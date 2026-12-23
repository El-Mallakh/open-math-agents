# t385 pre-check: exact mirror of the planned kernel gapCheckBool semantics, per node.
# k is NOT derivable from (C,P,D,Q) -- it is a per-node census parameter; join census
# gap_nodes (i, lo, hiScan, w, P, Q, k) keyed by (skeleton, i, lo, hiScan, P, Q).
# kernel plan:
#   bandEnumPowAux acc pe = foldr (fun z out => flatMap (fun a => out.map (z.1^a * .)) (range (z.2+1))) [acc] pe
#   cascadeBool C D P Q lo hi k d = ap && rng && prm && wgt   (short-circuit &&)
#     D2 = 2*D ; ap = (d + D2*Q) % k == 0 ; x = (d + D2*Q)/k ; rng = lo <= x <= hi
#     prm = x prime ; E = D2*Q*(x-1) ; wgt = E - 1 > x*d
#   gapCheckBool = (prod p^e over pe == N0) && all (!cascadeBool) over bandEnumPow pe
#     N0 = 4*(D*Q)^2 - k*(2*D*Q+1)  [2*D*Q = D2*Q, D2 = 2*D]
import json, time
t0 = time.time()
TARGETS = {"13_7_3380195": (3380195, 1824768), "13_6_125067215": (125067215, 65691648)}
census = json.load(open("t381b_census.json"))
kmap = {}
for skel in TARGETS:
    for (i, lo, hi, w, P, Q, k) in census[skel]["gap_nodes"]:
        key = (skel, i, lo, hi, P, Q)
        assert key not in kmap or kmap[key] == k, ("dup key diff k", key)
        kmap[key] = k
print("census gap_nodes keys:", len(kmap))

def enum_pe(pe):
    out = [1]
    for p, e in pe:
        nxt = []
        for a in range(e + 1):
            pa = p ** a
            nxt += [pa * d for d in out]
        out = nxt
    return out

table = json.load(open("t381c_fac_table.json"))
n_ens = 0; max_ens = 0; worst = None; fails = []; ap_surv = 0; kmin = None
for key, pe in table.items():
    skel, i, lo, hi, P, Q = key.split("|")
    i, lo, hi, P, Q = int(i), int(lo), int(hi), int(P), int(Q)
    C, D = TARGETS[skel]
    k = kmap.get((skel, i, lo, hi, P, Q))
    if k is None: fails.append((key, "no census k")); continue
    if kmin is None or k < kmin: kmin = k
    D2, DQ = 2 * D, D * Q
    N0 = 4 * DQ * DQ - k * (D2 * Q + 1)
    if N0 <= 0: fails.append((key, "N0<=0")); continue
    prods = 1
    for p, e in pe: prods *= p ** e
    if prods != N0: fails.append((key, "prod mismatch")); continue
    ens = enum_pe(pe)
    n_ens += len(ens)
    if len(ens) > max_ens: max_ens = len(ens)
    if worst is None or len(ens) > worst[0]: worst = (len(ens), N0.bit_length(), key, pe, k)
    for d in ens:
        if (d + D2 * Q) % k == 0:
            ap_surv += 1; fails.append((key, "AP survivor")); break
print("nodes:", len(table), "fails:", len(fails), fails[:5])
print("total enum elems:", n_ens, "max per node:", max_ens)
print("AP survivors (expect 0):", ap_surv, " kmin:", kmin)
print("worst node: %d divisors, N0 bits %d" % (worst[0], worst[1]))
print("worst key:", worst[2]); print("worst pe:", worst[3]); print("worst k:", worst[4])
print("elapsed:", round(time.time() - t0, 1), "s")
# also: smallest node for a quick probe + a NON-squarefree node of moderate size
small = min(table.items(), key=lambda kv: sum(e*p.bit_length() for p,e in kv[1]))
print("smallest pe node:", small[0], small[1])
