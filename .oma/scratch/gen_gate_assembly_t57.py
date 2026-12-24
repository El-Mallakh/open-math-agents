# t57 GATE ASSEMBLY GENERATOR: emits gate_kill_t57.lean (all-small kill).
# Architecture v2 (NOTES t63 add4) - ZERO flat-list scans in any decide:
#   * info table (chunked 512-blocks, recChunks pattern) over q in [7,1.8e6):
#     (KOV = 2000000 offset: core Lean has NO Neg Nat, so negatives are shifted)
#       e < KOV  : e = KOV-(r+1), q is the r-th ADMISSIBLE prime (node index r)
#       e = KOV  : q % 5 = 1
#       e = KOV+k, k >= 2 : composite, k = smallest prime factor
#   * comp/corr audit (t76 design lock): 880 .all-bool span lemmas (440+440,
#     spans of 4096 over [7,1.8e6)) in audit_bundle_t76_b0..b31 (imported);
#     compB/corrB predicates + bridges + plistAt/infoAt/rankOf in audit_base_t76.
#     (instance-form bounded-forall decides die bad_alloc <=16384; ~24ms/case
#     kernel floor in EVERY form - bool predicates measured identical.)
#   * (old comp_r/corr_r: e < KOV OR q%5=1 OR spf-clause; e < KOV -> lineage -
#     now carried by the bundles via compB_true/corrB_true bridges.)
#     where plistAt reads the CHUNKED prime list (198 blocks of 512) - access
#     ~710 list steps, no joins, no indexOf, no membership scans.
#   * rankOf q := KOV - infoAt q - 1 (the node index, straight from the table).
#   * chunkmatch_k (32 decide lemmas): MasterC{k}.qslices local entry = plistAt
#     of the global rank - the master/certificate index-lineage bridge.
#   * log_le_W: master dispatch (r/3167 -> chunk, r%3167 -> local) + chunkmatch.
#   * kill_all_small: h1_dual_mass upper (S = rankOf image, hdisj from re-emitted
#     m-world l1_pair_kill_m + bounded edge facts) vs forced lower
#     log(m/phi m) = log(12m/(5m+1)) >= log(12*323323/1616616) > Btilde.
#   * m-world l1/l5 bodies re-emitted verbatim from the proof file (lineage).
# Usage: python gen_gate_assembly_t57.py smoke | full
import json, math, re, sys

S = "C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
STAGE = "C:/fc/formal-conjectures/scratch_stage"
REPO = "C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents"
PROOF = REPO + "/proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean"
X = 1800000
LO = 7
NCH = 32
PER = 3167
BLK = 512
PBLK = 512
NRANGE = 16
NQ = 101325
BQUIV = "855904197833751"
SCALE = "1000000000000000"
KOV = 2000000   # table offset: in-list entry = KOV-(r+1); KOV = q%5==1; KOV+spf = composite
NAT = "\u2115"
RL = "\u2264"
GE = "\u2265"
NE = "\u2260"
FORALL = "\u2200"
EX = "\u2203"
MEM = "\u2208"
AND = "\u2227"
IMP = "\u2192"
OR = "\u2228"
NOT = "\u00ac"
DVD = "\u2223"

d = json.load(open(S + "/bridge_data_t276.json"))
primes = [p[0] for p in d["primes"]]
assert primes == sorted(set(primes)) and primes[0] == 7 and primes[-1] < X
pset = {q: i for i, q in enumerate(primes)}

sieve = bytearray([1]) * X
sieve[0] = sieve[1] = 0
for i in range(2, int(math.isqrt(X)) + 1):
    if sieve[i]:
        for j in range(i * i, X, i):
            sieve[j] = 0
N = X - LO
info = [0] * N
for qi in range(N):
    q = LO + qi
    if q in pset:
        info[qi] = -(pset[q] + 1)
    elif q % 5 == 1:
        info[qi] = 0
    elif sieve[q]:
        info[qi] = -999999        # MUST NOT HAPPEN
    else:
        f = 2
        while q % f:
            f += 1
        info[qi] = f
assert not any(v == -999999 for v in info)
info = [KOV + v for v in info]   # shift to all-nonneg: Neg Nat does not exist in core!

def chunks(vals, blk):
    out = []
    for i in range(0, len(vals), blk):
        b = vals[i:i + blk]
        out.append(b)
    return out

ichunks = chunks(info, BLK)
pchunks = chunks(primes, PBLK)

pf = open(PROOF, encoding="utf-8").read()
def grab(name):
    m = re.search(r"((?:lemma|theorem) " + name + r"\b.*?)(?=\n/--|\nlemma |\ntheorem |\nend )", pf, re.S)
    assert m, name
    return m.group(1).rstrip()
L1 = grab("l1_pair_kill_m")
L5 = grab("l5_no_factor_one_mod5")

# t72 SPLIT REWRITE: 256 sub-module imports (t69 split architecture replaced the
# 32 OOM'd 3167-leaf masters). Staging writes top-level oleans; namespaces inside
# the gate body (OMA.SplitCkSj.qslices etc.) are unaffected.
SPLIT_BLK = 400
sub_ranges = []  # (k, j, base, n) per sub-file, global order preserved
for k in range(NCH):
    base_k = k * PER
    n_k = min(PER, NQ - base_k)
    if n_k <= 0:
        break
    for j in range((n_k + SPLIT_BLK - 1) // SPLIT_BLK):
        base = base_k + j * SPLIT_BLK
        n = min(SPLIT_BLK, base_k + n_k - base)
        sub_ranges.append((k, j, base, n))
assert sum(n for _, _, _, n in sub_ranges) == NQ
imports = "\n".join(
    "import bridge_split_c" + str(k) + "_s" + str(j) + "_t276" for k, j, _, _ in sub_ranges)
span = (N + NRANGE - 1) // NRANGE

out = []
w = out.append
w("/- t57 GENERATED (gen_gate_assembly_t57.py): the ALL-SMALL kill for rigid_kill_m.")
w("   Upper: certificate duality (h1_dual_mass, wire tail t56) over the rankOf image")
w("   of m.primeFactors; per-prime log bound via the 32 named index masters (t57/v2;")
w("   W(i) = U_i exact, verified over all " + str(NQ) + " nodes). Lower: log(m/phi(m))")
w("   = log(12m/(5m+1)) >= log(12*323323/1616616) > Btilde (forced weight;")
w("   omega >= 96 x factors >= 7 give m >= 7^96). Completeness + table/list lineage")
w("   via " + str(NRANGE) + " bounded decide lemmas each (chunked access, no scans).")
w("   m-world l1/l5 bodies re-emitted from proofs/" + PROOF.split("/")[-1] + ". -/")
w("")
w("import Mathlib")
w(imports)
# t76 AUDIT BASE + BUNDLES: plistAt/infoAt/rankOf live in audit_base_t76 (shared
# with the 32 sieve-audit bundle modules, which import audit_base and the table
# shards transitively - the gate no longer imports the raw shards). The 880
# .all-bool audit lemmas live in audit_bundle_t76_b0..b31 (t76 design lock).
w("import audit_base_t76")
for b in range(32):
    w("import audit_bundle_t76_b" + str(b))
w("import h1_wire_tail_t56")  # t66 FIX: top-level staged module name (was OMA.A254576WireTailT56)
w("")
w("namespace OMA.GateKillT57")
w("open OMA.A254576WireTailT56")
w("open OMA.AuditBaseT76")
w("")
# t76: the 16+16 instance-form comp/corr decides are REPLACED by the 880
# .all-bool span lemmas imported above:
#   OMA.AuditBundleT76B{b}.comp_s{a} : (List.range n).all (fun j => compB (a + j)) = true
#   OMA.AuditBundleT76B{b}.corr_s{a} : same for corrB   (a = 7 + 4096*s, n <= 4096)
# Consumed at compile round via all_range_eq_true + compB_true/corrB_true.
# t72: per-sub-file lineage decides (chunkmatch: certificate prime list; wmatch:
# tail W-table vs certificate c-constant, as Rationals). maxRecDepth 200000
# REQUIRED: probe_dispatch_t72 r1 - default 512 dies on getD 400 + plistAt getD 512.
for k, j, base, n in sub_ranges:
    ns = "OMA.SplitC" + str(k) + "S" + str(j)
    w("/-- sub-chunk " + str(k) + "/" + str(j) + " index lineage: local getD = plistAt of global rank. -/")
    w("set_option maxRecDepth 200000 in")
    w("theorem chunkmatch_c" + str(k) + "_s" + str(j) + " : " + FORALL + " i < " + str(n) + ",")
    w("    " + ns + ".qslices.getD i 0 = plistAt (" + str(base) + " + i) := by")
    w("  decide")
    w("")
    w("/-- sub-chunk " + str(k) + "/" + str(j) + " W-lineage: tail weight table = certificate c (exact, as Q). -/")
    w("set_option maxRecDepth 200000 in")
    w("theorem wmatch_c" + str(k) + "_s" + str(j) + " : " + FORALL + " i < " + str(n) + ",")
    w("    W (" + str(base) + " + i) = (" + ns + ".cslices.getD i 0 : " + "\u211A" + ") := by")
    w("  decide")
    w("")
# t76: rankOf_valid is now a PROOF (no sorry). Structure: interval_cases on the
# span expression (probe_intervalcases_t76 RC=0: flat 440 same-depth goals with
# an omega-derived bound) + the probe-validated leaf block (probe_rankof_t76
# RC=0: all_range_eq_true -> omega bridge -> compB_true case kills -> corrB_true).
# Bundle indices replicate gen_audit_bundles_t76 chunking: comp span s is lemma
# index s (bundle s//28), corr span s is index 440+s (bundle (440+s)//28),
# 28 lemmas per module.
SPAN = 4096
TOTAL = X - LO
NSPAN = (TOTAL + SPAN - 1) // SPAN
PER_BUNDLE = 28
w("/-- THE validity bundle for admissible primes of the range. -/")
w("theorem rankOf_valid (q : " + NAT + ") (hq : q.Prime) (h7 : 7 " + RL + " q)")
w("    (hX : q < " + str(X) + ") (h5 : q % 5 " + NE + " 1) :")
w("    rankOf q < " + str(NQ) + " " + AND + " plistAt (rankOf q) = q := by")
w("  have hb : (q - " + str(LO) + ") / " + str(SPAN) + " < " + str(NSPAN) + " := by omega")
w("  interval_cases (q - " + str(LO) + ") / " + str(SPAN))
for s in range(NSPAN):
    a = LO + s * SPAN
    n = min(SPAN, TOTAL - s * SPAN)
    cb = s // PER_BUNDLE
    rb = (NSPAN + s) // PER_BUNDLE
    w("  \u00b7 -- span " + str(s) + " (a = " + str(a) + ", n = " + str(n) + ")")
    w("    have hj : q - " + str(a) + " < " + str(n) + " := by omega")
    w("    have hcomp : compB q = true := by")
    w("      have := all_range_eq_true OMA.AuditBundleT76B" + str(cb) + ".comp_s" + str(a) + " (q - " + str(a) + ") hj")
    w("      have hq' : " + str(a) + " + (q - " + str(a) + ") = q := by omega")
    w("      rw [\u2190 hq']")
    w("      exact this")
    w("    have hlt : infoAt q < " + str(KOV) + " := by")
    w("      rcases compB_true q hcomp with h | h | \u27e8h2, hkq, hdvd\u27e9")
    w("      \u00b7 exact h")
    w("      \u00b7 exact absurd h h5")
    w("      \u00b7 have := hq.eq_one_or_self_of_dvd (infoAt q - " + str(KOV) + ") hdvd")
    w("        omega")
    w("    have hcorr : corrB q = true := by")
    w("      have := all_range_eq_true OMA.AuditBundleT76B" + str(rb) + ".corr_s" + str(a) + " (q - " + str(a) + ") hj")
    w("      have hq' : " + str(a) + " + (q - " + str(a) + ") = q := by omega")
    w("      rw [\u2190 hq']")
    w("      exact this")
    w("    exact corrB_true q hcorr hlt")
w("")
# t72: THE dispatch proof, generated. Shape probe-validated (probe_dispatch_t72 r3
# RC=0): simp only [P, dfltN] at hm BEFORE rw (def-hiding), master-side rewrite
# chain + exact. Chain-style by_cases (probe_depth2: depth-3167 chain OK with
# trivial leaves). k-chain 32 branches x j-chain 8 = 256 leaves; leaf = master +
# chunkmatch + wmatch + hbi(omega) + push_cast. Goal RHS fixed to (W r : R) - the
# old (W r : N) ascription was a latent type error (W : Q, no Q-to-N cast).
REAL = "\u211D"
w("/-- dispatch: every rank r carries its certificate bound, via the 256 sub-masters. -/")
w("theorem master_dispatch : " + FORALL + " r < " + str(NQ) + ",")
w("    Real.log ((plistAt r : " + REAL + ") / ((plistAt r : " + REAL + ") - 1)) " + RL
  + " (W r : " + REAL + ") / " + SCALE + " := by")
w("  intro r hr")
def build_j2(k, base_k, n_k):
    nj = (n_k + SPLIT_BLK - 1) // SPLIT_BLK
    def rec(j, ind):
        base = base_k + j * SPLIT_BLK
        n = min(SPLIT_BLK, base_k + n_k - base)
        ns = "OMA.SplitC" + str(k) + "S" + str(j)
        leaf = [ind + "set i := r - " + str(base) + " with hi_def",
                ind + "have hbi : " + str(base) + " + i = r := by omega",
                ind + "have hm := " + ns + ".master i (List.mem_range.mpr (by omega))",
                ind + "have hc := chunkmatch_c" + str(k) + "_s" + str(j) + " i (by omega)",
                ind + "have hw := wmatch_c" + str(k) + "_s" + str(j) + " i (by omega)",
                ind + "simp only [" + ns + ".P, " + ns + ".dfltN] at hm",
                ind + "rw [hc, hbi] at hm",
                ind + "have hw' : (W r : " + "\u211D" + ") = (" + ns + ".cslices.getD i 0 : " + "\u211D" + ") := by",
                ind + "  rw [hbi.symm, hw]",
                ind + "  push_cast",
                ind + "rw [hw']",
                ind + "exact hm"]
        if j == nj - 1:
            return leaf
        outl = [ind + "by_cases hj" + str(j) + " : r < " + str(base + n), ind + "\u00b7"]
        outl += [ind + "  " + x for x in leaf]
        outl.append(ind + "\u00b7")
        outl += rec(j + 1, ind + "  ")
        return outl
    return rec(0, "  ")

def build_k2():
    res = []
    ks = [k for k, j, b, n in sub_ranges if j == 0]
    def rec(idx, ind):
        k = ks[idx]
        base_k = k * PER
        n_k = min(PER, NQ - base_k)
        if idx == len(ks) - 1:
            outl = [ind + "\u00b7 -- chunk " + str(k) + " (last: bounds from negations + hr)"]
            outl += [ind + "  " + l for l in build_j2(k, base_k, n_k)]
            return outl
        outl = [ind + "by_cases hk" + str(idx) + " : r < " + str(base_k + n_k), ind + "\u00b7"]
        outl += [ind + "  " + l for l in build_j2(k, base_k, n_k)]
        outl.append(ind + "\u00b7")
        outl += rec(idx + 1, ind + "  ")
        return outl
    return rec(0, "  ")
for l in build_k2():
    w(l)
w("")
w("/-- THE per-prime real bound: log(q/(q-1)) <= W(rankOf q)/10^15. -/")
w("theorem log_le_W (q : " + NAT + ") (hq : q.Prime) (h7 : 7 " + RL + " q)")
w("    (hX : q < " + str(X) + ") (h5 : q % 5 " + NE + " 1) :")
w("    Real.log ((q : " + REAL + ") / ((q : " + REAL + ") - 1)) " + RL
  + " (W (rankOf q) : " + REAL + ") / " + SCALE + " := by")
w("  obtain ⟨hrlt, hqr⟩ := rankOf_valid q hq h7 hX h5")
w("  have hd := master_dispatch (rankOf q) hrlt")
w("  rw [hqr] at hd")
w("  exact hd")
w("")
w("-- ===================== re-emitted m-world lemmas (verbatim lineage) =====================")
w(L1)
w("")
w(L5)
w("")
w("-- ===================== the all-small kill =====================")
w("theorem kill_all_small (m : " + NAT + ")")
w("    (heq : 12 * m.totient = 5 * m + 1) (hsq : Squarefree m) (hodd : m % 2 = 1)")
w("    (h3 : " + NOT + " 3 " + DVD + " m) (h5 : " + NOT + " 5 " + DVD + " m)")
w("    (hbig : 96 " + RL + " m.primeFactors.card) (hg1 : m % 96 = 19)")
w("    (hX : " + FORALL + " q " + MEM + " m.primeFactors, q < " + str(X) + ") : False := by sorry")
w("  -- compile-round assembly:")
w("  -- (1) q in PF -> q odd (hodd) -> q >= 3; h3 -> q >= 5... q = 5 excluded by h5 ->")
w("  --     q >= 7; l5_no_factor_one_mod5 (above) -> q % 5 != 1; rankOf_valid applies.")
w("  -- (2) S := PF.toList.map rankOf; hSlt: rankOf_lt; Nodup: rankOf injective on PF")
w("  --     (plistAt (rankOf q) = q, List.Pairwise of PF).")
w("  -- (3) hdisj: k in (inc q1).map fst x (inc q2).map fst -> emitted edge fact")
w("  --     (edge k names nodes i,j with PX i | PX j - 1, bounded decide over the")
w("  --     142857-edge data, re-emitted) -> l1_pair_kill_m contradiction.")
w("  -- (4) upper: h1_dual_mass: (S.map W).sum <= " + BQUIV + ";")
w("  --     sum_{q in PF} log(q/(q-1)) <= (S.map (fun i => (W i : " + NAT + "))).sum / 10^15")
w("  --     via Finset.sum_le_sum + log_le_W + cast_sum -> <= " + BQUIV + "/10^15.")
w("  -- (5) lower: sum_{q in PF} log(q/(q-1)) = log(prod q/(q-1)) = log(m/phi(m))")
w("  --     (phi_eq_prod_pred, squarefree; prod q = m via radical) = log(12m/(5m+1))")
w("  --     (heq, 12 | 5m+1 from l6) >= log(12*323323/1616616): m >= 7^96 (prod_le_prod',")
w("  --     factors >= 7, card >= 96) and monotonicity of 12x/(5x+1).")
w("  -- (6) " + BQUIV + "/10^15 < log(12*323323/1616616): SOLVED, no exp needed -")
w("  --     3879876/1616616 = 2 * (1939938/1616616); log(1939938/1616616) >= 323322/1939938")
w("  --     (Real.log_le_sub_one_of_pos on the reciprocal, field_simp, linarith); log 2 >")
w("  --     0.6931471803 (Real.log_two_gt_d9); sum 0.8598132... > " + BQUIV + "/" + SCALE)
w("  --     (norm_num). PROBE-VERIFIED: scratch_stage/probe_forcedconst_t65.lean RC=0")
w("  --     15.5 s zero warnings. -> " + BQUIV + "/10^15 < lower <= upper. linarith.")
w("")
w("end OMA.GateKillT57")

txt = "\n".join(out) + "\n"
mode = sys.argv[1] if len(sys.argv) > 1 else "smoke"
if mode == "smoke":
    open(STAGE + "/gate_kill_probe_t57.lean", "w", encoding="utf-8").write(txt)
    print("smoke: wrote gate_kill_probe_t57.lean", len(txt))
else:
    open(STAGE + "/gate_kill_t57.lean", "w", encoding="utf-8").write(txt)
    open(S + "/gate_kill_t57.lean", "w", encoding="utf-8").write(txt)
    print("full: wrote gate_kill_t57.lean", len(txt), "bytes;", len(ichunks), "info blocks;", len(pchunks), "prime blocks")
