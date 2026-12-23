# t385: generate probe_t385_gapcheck.lean -- kernel gapCheckBool semantics on 2 nodes
# (worst-case 8192-divisor node + smallest node). All literals computed here, never transcribed.
import json
census = json.load(open("t381b_census.json"))
table = json.load(open("t381c_fac_table.json"))
TARGETS = {"13_7_3380195": (3380195, 1824768), "13_6_125067215": (125067215, 65691648)}
kmap = {}
for skel in TARGETS:
    for (i, lo, hi, w, P, Q, k) in census[skel]["gap_nodes"]:
        kmap[(skel, i, lo, hi, P, Q)] = k

def node_data(key):
    skel, i, lo, hi, P, Q = key.split("|")
    i, lo, hi, P, Q = int(i), int(lo), int(hi), int(P), int(Q)
    C, D = TARGETS[skel]
    k = kmap[(skel, i, lo, hi, P, Q)]
    DQ = D * Q
    N0 = 4 * DQ * DQ - k * (2 * D * Q + 1)
    return C, D, P, Q, lo, hi, k, N0, table[key]

def pe_lit(pe):
    return "[(%d, %d), %s]" % (pe[0][0], pe[0][1],
        ", ".join("(%d, %d)" % tuple(t) for t in pe[1:]))

worst_key = "13_7_3380195|5|867098|1734192|2253073209469|2086795576320"
small_key = "13_7_3380195|5|515426|1030849|1323887371|1226184960"

HDR = """import Mathlib

-- t385 probe: kernel gapCheckBool over bandEnumPow. Semantics mirror t385_gapcheck_precheck.py
-- exactly. Pre-check (14243/14243 nodes): prod pe-powers == N0, k > 0, ZERO AP survivors
-- => the `&&` chain short-circuits at the AP conjunct, so the decide (Nat.Prime x) branch
-- is NEVER forced by the kernel (primality of fac primes comes from the Pocklington cert
-- substrate, outside the decide). Max enumeration = 8192 elems (2^13), total 3.07M elems.
-- bandEnumPow copied verbatim from probe_t384_pow.lean (RC=0 there).

def bandEnumPowAux (acc : ℕ) (pe : List (ℕ × ℕ)) : List ℕ :=
  List.foldr (fun (z : ℕ × ℕ) (out : List ℕ) =>
    List.flatMap (fun a => out.map (z.1 ^ a * ·)) (List.range (z.2 + 1))) [acc] pe

def bandEnumPow (pe : List (ℕ × ℕ)) : List ℕ := bandEnumPowAux 1 pe

def t385_cascadeBool (_C D _P Q lo hi k d : ℕ) : Bool :=
  let D2 := 2 * D
  let ap := (d + D2 * Q) % k == 0
  let x := (d + D2 * Q) / k
  let rng := lo ≤ x && x ≤ hi
  let prm := decide (Nat.Prime x)
  let E := D2 * Q * (x - 1)
  let wgt := x * d < E - 1
  ap && rng && prm && wgt

def t385_gapCheckBool (C D P Q lo hi k N0 : ℕ) (pe : List (ℕ × ℕ)) : Bool :=
  ((pe.map (fun x => x.1 ^ x.2)).prod == N0) &&
  (List.all (bandEnumPow pe) (fun d => !t385_cascadeBool C D P Q lo hi k d))

"""

out = [HDR]
for tag, key in [("worst", worst_key), ("small", small_key)]:
    C, D, P, Q, lo, hi, k, N0, pe = node_data(key)
    out.append("""-- %s node: %s
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 4000000 in
theorem t385_gapcheck_%s :
    t385_gapCheckBool %d %d %d %d %d %d %d %d %s = true := by
  decide
""" % (tag, key, tag, C, D, P, Q, lo, hi, k, N0, pe_lit(pe)))
open("probe_t385_gapcheck.lean", "w").write("\n".join(out))
print("wrote probe_t385_gapcheck.lean,", len("\n".join(out)), "bytes")
for tag, key in [("worst", worst_key), ("small", small_key)]:
    C, D, P, Q, lo, hi, k, N0, pe = node_data(key)
    print(tag, "N0 bits:", N0.bit_length(), "enum:", 1)
    n = 1
    for p, e in pe: n *= e + 1
    print(tag, "enum len:", n)
