# gen_t37_split.py -- t38: SPLIT-CERTIFICATE GENERATOR (t37 route).
# Consumes t37_splitcensus.json (EXACT-verified level-3 cut frontier + subtree
# stats), adaptively DEEPENS over-budget states to deeper levels (the t37
# reduction is table-parameterized: any (F,i,prev,P,Q) key may be cut), packs
# states into chunks, and emits:
#   * chunk_t37_sN_NNNN.lean : per-state native_decide on bandCRecDivG (the
#     guarded def, pointwise = bandCRecDiv via bandCRecDivG_eq) + membership
#     assembly lemma chunk_sN_NNNN_ok : s in tab -> (bandCRecDivG ...).1 = true
#   * trunk_t37_sN.lean      : cutSkel (Bool decider over per-chunk membership),
#     route/hcut/transfer + hrun native_decide on bandCRecCut + final
#     elimDiv_sN_t37 := bandC_elimDiv_via_chunks ...
# Table keys are FULL 5-tuples (F, i, prev, P, Q), F = m-1-i (the fuel argument
# at which the trunk walk reaches level i) so hcut's forall-fuel obligation is
# safe: bogus fuel -> no membership -> none.
# All cut values are `true`; correctness flows from the PROVEN
# bandCRecDiv_sound + per-state native_decide certificates (a wrong `true`
# would simply fail to compile).
# Usage: python gen_t37_split.py [--smoke] [--budget W] [--chunk-w W] [--maxs N]
import json, sys, time, argparse, os
from math import gcd
from bisect import bisect_left, bisect_right

CG = [41,43,47,53,59,61,67,71,73,79,83,89]
CTN = [1]*13; CTD = [1]*13
for j in range(12):
    CTN[j+1] = CTN[j]*CG[j]; CTD[j+1] = CTD[j]*(CG[j]-1)

def sieve(n):
    s = bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i] = bytearray(len(s[i*i::i]))
    return s
S = sieve(2*10**6)
PRIMES = [i for i in range(2*10**6+1) if S[i]]

def primes_in(lo, hi):
    if hi < lo: return []
    if hi > 2*10**6: hi = 2*10**6
    return PRIMES[bisect_left(PRIMES, lo):bisect_right(PRIMES, hi)]

def bsearch(pred, lo, hi, f):
    while f > 0:
        if lo + 1 == hi: return lo
        mid = (lo + hi)//2
        if pred(mid): lo = mid
        else: hi = mid
        f -= 1
    return lo

class Skel:
    def __init__(self, m, C, D):
        self.m, self.C, self.D = m, C, D
        g = gcd(2*D, C); self.nG = (2*D)//g; self.dG = C//g
        self.caps = {}
    def cap_pred(self, i, x):
        e = self.m - 1 - i
        return CTD[i]*(x-1)*(x+1)**e*self.nG < CTN[i]*x*(x+2)**e*self.dG
    def cap_at(self, i):
        if i in self.caps: return self.caps[i]
        if not self.cap_pred(i, 41): c = None
        elif self.cap_pred(i, 10**6): c = 10**6
        else:
            c = bsearch(lambda x: self.cap_pred(i, x), 41, 10**6, 10**6-41)
            assert c < 10**6
        self.caps[i] = c
        return c
    def ok_pred(self, rem, P, Q, x):
        return Q*(x-1)*(x+1)**rem*self.nG < P*x*(x+2)**rem*self.dG
    def subtree_width(self, fuel, i, prev, P, Q):
        st = {"width":0, "gaps":0}
        def walk(fuel, i, prev, P, Q):
            D2 = 2*self.D
            k = D2*Q - self.C*P
            if k == 0: return
            lo = max(41, prev+2, D2*Q//k + 1)
            cap = self.cap_at(i)
            if cap is None: return
            X0 = fuel + 3 + (fuel+1)*self.C*P//k
            if not self.ok_pred(fuel, P, Q, lo): return
            bnd = bsearch(lambda x: self.ok_pred(fuel, P, Q, x), lo, X0, X0-lo)
            if fuel == 1:
                hiScan = min(bnd, min(cap, 10**6))
                if (10**6 <= cap) and (10**6 < bnd): st["gaps"] += 1
                if lo <= hiScan: st["width"] += hiScan - lo + 1
                return
            hiScan = min(bnd, cap) if cap < 10**6 else bnd
            if lo > hiScan: return
            st["width"] += hiScan - lo + 1
            for x in primes_in(lo, hiScan):
                walk(fuel-1, i+1, x, P*x, Q*(x-1))
        walk(fuel, i, prev, P, Q)
        return st

def plan_one(sk, F, i, prev, P, Q, budget):
    """Single-pass bottom-up cut planning for one state's subtree.
    Returns (cuts, width): cuts = list of (F,i,prev,P,Q) to certify in this
    subtree (either this state itself, if its subtree fits the budget, or the
    recursive cut lists of its children); width = total scan width."""
    D2 = 2 * sk.D
    k = D2 * Q - sk.C * P
    if k == 0:
        return [], 0                       # dead node: trunk returns true trivially
    lo = max(41, prev + 2, D2 * Q // k + 1)
    cap = sk.cap_at(i)
    if cap is None:
        return [], 0
    X0 = F + 3 + (F + 1) * sk.C * P // k
    if not sk.ok_pred(F, P, Q, lo):
        return [], 0
    bnd = bsearch(lambda x: sk.ok_pred(F, P, Q, x), lo, X0, X0 - lo)
    leaf = (F == 1)
    hiScan = min(bnd, min(cap, 10**6)) if leaf else (min(bnd, cap) if cap < 10**6 else bnd)
    # the node's OWN window counts toward its subtree width (census semantics)
    w = 0 if lo > hiScan else hiScan - lo + 1
    cuts = []
    if lo <= hiScan:
        for x in primes_in(lo, hiScan):
            cl, cw = plan_one(sk, F - 1, i + 1, x, P * x, Q * (x - 1), budget)
            cuts.extend(cl)
            w += cw
    if w <= budget or leaf:
        # cut HERE (children's cuts discarded); leaves always cut (terminates)
        return [(F, i, prev, P, Q)], w
    return cuts, w                          # over budget: descend, cut children

def verify_plan(sk, cuts_set, m):
    """Walk the trunk path (stop AT cut states); every terminal must be listed.
    (Correctness does not depend on this -- only trunk speed does.)"""
    terminals = []
    def walk(F, i, prev, P, Q):
        if (F, i, prev, P, Q) in cuts_set:
            terminals.append((F, i, prev, P, Q)); return
        D2 = 2 * sk.D
        k = D2 * Q - sk.C * P
        if k == 0: return
        lo = max(41, prev + 2, D2 * Q // k + 1)
        cap = sk.cap_at(i)
        if cap is None: return
        X0 = F + 3 + (F + 1) * sk.C * P // k
        if not sk.ok_pred(F, P, Q, lo): return
        bnd = bsearch(lambda x: sk.ok_pred(F, P, Q, x), lo, X0, X0 - lo)
        if F == 1:
            hiScan = min(bnd, min(cap, 10**6)); return   # unlisted leaf: fine
        hiScan = min(bnd, cap) if cap < 10**6 else bnd
        if lo > hiScan: return
        for x in primes_in(lo, hiScan):
            walk(F - 1, i + 1, x, P * x, Q * (x - 1))
    walk(m - 1, 0, 39, 1, 1)
    return terminals

TUPLE = "\u2115 \u00d7 \u2115 \u00d7 \u2115 \u00d7 \u2115 \u00d7 \u2115"

def emit_chunk(path, sk, chunk, k):
    m, C, D = sk.m, sk.C, sk.D
    name = "chunk_t37_s%d_%04d" % (sk.tag, k)
    L = []
    L.append("import bandCRecDivG_stage_norun")
    # t39: options AFTER imports (t387 lesson); the _ok assembly lemma's
    # `simp only [tab, List.mem_cons, ...] at h` nests one Or-congruence level
    # per list entry and overflows the default maxRecDepth 512 at 400 entries
    # (chunk s1_0000 t39 log). All native_decide certs were green; only this
    # lemma needed the bump.
    L.append("")
    L.append("set_option maxRecDepth 400000")
    L.append("set_option maxHeartbeats 1600000")
    L.append("")
    L.append("def tab_%s : List (%s) :=" % (name, TUPLE))
    rows = ["(%d, %d, %d, %d, %d)" % t for t in chunk]
    L.append("[\n" + ",\n".join(rows) + "\n]")
    L.append("")
    for j, (F, i, prev, P, Q) in enumerate(chunk):
        L.append("theorem cert_%s_%03d : (bandCRecDivG %d %d %d %d %d %d %d %d).1 = true := by" %
                 ((name, j, m, C, D, F, i, prev, P, Q)))
        L.append("  native_decide")
        L.append("")
    L.append("theorem %s_ok (s : %s) (h : s \u2208 tab_%s) :" % (name, TUPLE, name))
    L.append("    (bandCRecDivG %d %d %d s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2).1 = true := by" % (m, C, D))
    # t40: shallow peel chain replaces the t39 giant `simp only [tab, List.mem_cons, ...] at h`
    # (simp nests one Or-congruence level per list entry and loops on the 400-entry
    # tab equation lemma -> 16GB grind, killed). Instead: one depth-1
    # `List.mem_cons.mp` destruct per entry, each a single Or elim on a literal
    # cons; `subst` turns h_j : (tuple) = s into s := (tuple), whereupon the
    # goal's projections iota-reduce to the cert's arguments. Proof term depth
    # is ~2n, not exponential (cf. t387 400k-depth precedent).
    L.append("  unfold %s at h" % ("tab_" + name))
    for j in range(len(chunk)):
        L.append("  rcases (List.mem_cons.mp h) with h%d | h" % j)
        L.append("  \u00b7 subst h%d; exact cert_%s_%03d" % (j, name, j))
    L.append("  \u00b7 cases h")   # t40: absurd/not_mem_nil failed to unify (¬s ∈ [] stuck); cases on empty Mem closes the goal
    L.append("")
    open(path, "w").write("\n".join(L))

def emit_trunk(path, sk, chunks, nchunks):
    m, C, D = sk.m, sk.C, sk.D
    tag = sk.tag
    names = ["chunk_t37_s%d_%04d" % (tag, k) for k in range(nchunks)]
    tabs = ["tab_%s" % nm for nm in names]
    # Prop-disjunction condition: Decidable instance synthesizes (decidable
    # membership over literal lists + Or instances); VM-evaluates for hrun.
    cond = " \u2228 ".join(["((f, i, prev, P, Q) \u2208 %s)" % t for t in tabs])
    L = []
    L.append("import bandCRecDivG_stage_norun")
    L.append("import t37_split_reduction_t37")
    for nm in names:
        L.append("import %s" % nm)
    # t39: same bump as chunks (route/hcut over up-to-346-way Or chains).
    L.append("")
    L.append("set_option maxRecDepth 400000")
    L.append("set_option maxHeartbeats 1600000")
    # t43: THE WIDTH WALL - Decidable-instance synthesis for an n-way Or of
    # list memberships fails (lean.synthInstanceFailed) at n>=17 under the
    # DEFAULT synthInstance.maxSize; deterministic, NOT heartbeat/recdepth
    # bound (probe_t43_width3: 1e8 fixes n=32 AND n=127; maxRecDepth/heartbeats
    # bumps do NOT help). cutSkel's `if` needs this instance or the def gets a
    # sorryAx and hrun native_decide dies with "cutSkel uses sorry".
    L.append("set_option synthInstance.maxSize 1000000000")
    L.append("")
    L.append("def cutSkel_s%d (f i prev P Q : %s) : Option Bool :=" % (tag, "\u2115"))
    L.append("  if %s then some true else none" % cond)
    L.append("")
    # routing: Or chain -> per-chunk assembly lemma (direct rcases, no conversion)
    L.append("theorem route_s%d (f i prev P Q : %s)" % (tag, "\u2115"))
    L.append("    (h : %s) :" % cond)
    L.append("    (bandCRecDivG %d %d %d f i prev P Q).1 = true := by" % (m, C, D))
    L.append("  rcases h with " + " | ".join(["h"] * nchunks))
    for k in range(nchunks):
        L.append("  \u00b7 exact %s_ok _ h" % names[k])
    L.append("")
    # hcut: listed state -> original DFS .1 = b (b : Bool, per the reduction sig)
    L.append("theorem hcut_s%d (f i prev P Q : %s) (b : Bool) (h : cutSkel_s%d f i prev P Q = some b) :" % (tag, "\u2115", tag))
    L.append("    (bandCRecDiv %d %d %d f i prev P Q).1 = b := by" % (m, C, D))
    L.append("  by_cases hb : %s" % cond)
    L.append("  \u00b7 have hc : cutSkel_s%d f i prev P Q = some true := by simp [cutSkel_s%d, hb]" % (tag, tag))
    L.append("    rw [hc] at h")
    L.append("    simp only [Option.some.injEq] at h")
    L.append("    subst h")
    L.append("    rw [\u2190 bandCRecDivG_eq %d %d %d f i prev P Q]" % (m, C, D))
    L.append("    exact route_s%d f i prev P Q hb" % tag)
    L.append("  \u00b7 have hc : cutSkel_s%d f i prev P Q = none := by simp [cutSkel_s%d, hb]" % (tag, tag))
    L.append("    rw [hc] at h")
    L.append("    cases h")
    L.append("")
    # trunk run: the cut DFS at the root
    L.append("theorem hrun_s%d : (bandCRecCut cutSkel_s%d %d %d %d %d 0 39 1 1).1 = true := by" % (tag, tag, m, C, D, m - 1))
    L.append("  native_decide")
    L.append("")
    L.append("theorem elimDiv_s%d_t37 : \u00ac BandCSol %d %d %d :=" % (tag, m, C, D))
    L.append("  bandC_elimDiv_via_chunks %d %d %d (by decide) (by decide) cutSkel_s%d hcut_s%d hrun_s%d" % (m, C, D, tag, tag, tag))
    L.append("")
    open(path, "w").write("\n".join(L))

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--smoke", action="store_true")
    ap.add_argument("--budget", type=int, default=2 * 10**7)
    ap.add_argument("--chunk-w", type=int, default=2 * 10**8)
    ap.add_argument("--maxs", type=int, default=400)
    ap.add_argument("--out", default="gen")
    args = ap.parse_args()

    census = json.load(open("t37_splitcensus.json"))
    if args.smoke:
        targets = [(6, 146965, 82944, 10, 3), (9, 7735, 4608, 11, 3)]
        budget = min(args.budget, 10**5)   # force deepening on tiny skeletons
    else:
        targets = [(7, 3380195, 1824768, 136133, 3), (6, 125067215, 65691648, 406107, 3)]
        budget = args.budget

    manifest = {"budget": budget, "chunk_w": args.chunk_w, "maxs": args.maxs,
                "smoke": args.smoke, "skeletons": {}}
    for m, C, D, json_nodes, cut_level in targets:
        sk = Skel(m, C, D)
        # deterministic tags: big skeletons s1/s2; smoke skels s11/s12 (no collisions)
        if args.smoke:
            sk.tag = 11 if (m, C) == (6, 146965) else 12
        elif (m, C) == (7, 3380195):
            sk.tag = 1
        else:
            sk.tag = 2
        key = "13_%d_%d" % (m, C) if not args.smoke else None
        t0 = time.time()
        cuts, widths = [], []
        # plan cache: the expensive part (deepening re-walks + width recompute)
        cache_path = "t37_plancache_s%d.json" % sk.tag
        if not args.smoke and os.path.exists(cache_path):
            cd_ = json.load(open(cache_path))
            cuts = [tuple(c) for c in cd_["cuts"]]
            widths = cd_["widths"]
            print("  s%d: plan loaded from cache (%d states)" % (sk.tag, len(cuts)), flush=True)
        elif key:
            front = census[key]["cut_states"]
            fstats = census[key]["subtree_stats"]
            assert len(front) == len(fstats)
            for cs, st in zip(front, fstats):
                i, prev, P, Q = cs
                F = (m - 1) - i
                if st["width"] <= budget:
                    cuts.append((F, i, prev, P, Q)); widths.append(st["width"])
                else:
                    print("  deepen (%d,%d,%d) state i=%d prev=%d width=%.3e" % (m, C, D, i, prev, st["width"]), flush=True)
                    cl, cw = plan_one(sk, F, i, prev, P, Q, budget)
                    assert cw == st["width"], "planner width drift: %d vs %d" % (cw, st["width"])
                    cuts.extend(cl); widths.extend([0] * len(cl))  # refined widths unknown; chunking uses totals
            # recompute per-state widths for chunking via subtree_width (cheap for small states)
            widths = []
            for (F, i, prev, P, Q) in cuts:
                widths.append(sk.subtree_width(F, i, prev, P, Q)["width"])
        else:
            cl, cw = plan_one(sk, m - 1, 0, 39, 1, 1, budget)
            cuts = cl
            widths = [sk.subtree_width(F, i, prev, P, Q)["width"] for (F, i, prev, P, Q) in cuts]
            print("  smoke plan: %d cut states, total width %d" % (len(cuts), cw), flush=True)
        # dedup (stable)
        seen = set(); cuts2, widths2 = [], []
        for c, w in zip(cuts, widths):
            if c not in seen:
                seen.add(c); cuts2.append(c); widths2.append(w)
        cuts, widths = cuts2, widths2
        # cache the plan (post-dedup) for re-runs
        if not args.smoke:
            json.dump({"cuts": [list(c) for c in cuts], "widths": widths},
                      open("t37_plancache_s%d.json" % sk.tag, "w"))
        # verify trunk coverage
        terms = verify_plan(sk, seen, m)
        unlisted = [t for t in terms if t not in seen]
        print("  trunk terminals: %d, unlisted: %d (speed-only check)" % (len(terms), len(unlisted)), flush=True)
        # chunk partition
        chunks, cur, curw = [], [], 0
        for c, w in zip(cuts, widths):
            if cur and (len(cur) >= args.maxs or (curw + w > args.chunk_w and w <= args.chunk_w)):
                chunks.append(cur); cur, curw = [], 0
            cur.append(c); curw += w
        if cur: chunks.append(cur)
        # per-chunk widths for the audit line
        idx = 0; cw_list = []
        for ch in chunks:
            cw_list.append(sum(widths[idx:idx + len(ch)])); idx += len(ch)
        print("  s%d: %d cut states -> %d chunks (max width/chunk %.3e, max states/chunk %d)" %
              (sk.tag, len(cuts), len(chunks), max(cw_list) if cw_list else 0,
               max(len(ch) for ch in chunks) if chunks else 0), flush=True)
        # emit
        for k, ch in enumerate(chunks):
            emit_chunk("%s/chunk_t37_s%d_%04d.lean" % (args.out, sk.tag, k), sk, ch, k)
        emit_trunk("%s/trunk_t37_s%d.lean" % (args.out, sk.tag), sk, chunks, len(chunks))
        manifest["skeletons"]["s%d" % sk.tag] = {
            "m": m, "C": C, "D": D, "n_cut_states": len(cuts), "n_chunks": len(chunks),
            "total_width": sum(widths), "max_state_width": max(widths),
            "levels": sorted(set(c[1] for c in cuts)),
            "cut_table": [list(c) for c in cuts]}
        print("  emitted %d chunk files + trunk (tag s%d) in %.1fs" % (len(chunks), sk.tag, time.time() - t0), flush=True)
    json.dump(manifest, open("t37_split_manifest%s.json" % ("_smoke" if args.smoke else ""), "w"))
    print("MANIFEST_DONE", flush=True)

if __name__ == "__main__":
    main()
