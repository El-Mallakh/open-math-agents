# t56 gen_wire_tail: FULL-SCALE H1 wire tail (Design B', t52 architecture).
# Emits h1_wire_tail_t56.lean: the certificate_duality instantiation with
# hdisj as the SOLE hypothesis. All proof objects probe-validated (t51 probe_wire
# r11, t53 probe_wire_tail r9, t56 bridge_gen RC=0).
#
# KEY DESIGN DECISION (t56): the tail re-establishes a NODE-ALIGNED record
# layout itself - rc00 := a2indivT56 ++ FileA2T52.a2c00b (nodes 0-499 as one
# 500-record chunk, restoring node alignment lost by fileA2's 0-4/5-499 split),
# recChunks := [rc00, a2c001, ..., a2c202] - and proves THREE uniform
# all-theorems over recChunks (f_rec_all_a2 / f_rec_all_rng / f_rec_all_sl),
# so every discharge is UNIFORM: all_getD x2 + of_decide_eq_true (structure
# eta), NO interval_cases, NO per-q case splits, NO cross-structure literal
# comparisons. W q := ((recAt q).1 : Q) and kap q := ((recAt q).2.2 : Q) read
# the SAME records, so hnode's File-A fact matches fileA2's okNodeA2 exactly.
# Z side: ZQchunks := recChunks.map (fun ch => ch.map (fun r => r.2.2)) -
# hkap closes by getD_map x3 + the GENERALIZED bridge (short-last-block, t56
# RC=0) - fully structural.
# Y side: YNat := FileA2T52.yblocks.foldr - hcons by getD_map + gen bridge;
# sums via foldr_append_sum + f_ybmap/f_zchunksmap (rfl block-sum recompute)
# + inject's f_ymass/f_zmass/f_mass_total.
#
# Python pre-checks (all must pass before emitting):
#   P1  JSON re-derivation: node order, 169,642 pairs, ascending, File-A, E/Z/B
#   P2  fileA2 file parse: a2c00b = nodes[5:500] (495 recs, endpoints match),
#       a2c001..a2c202 = nodes[500j:500j+500] (last 325), record counts
#   P3  FileA2.yb000 == inject.yb000 (string), yblocks = 286 names both files
#   P4  inject yblkSums/zblkSums == recomputed block sums; E + Z == B
import json, re

S = "C:/Users/George/Documents/Unsloth Studio/Projects/Math-problems-863f7f93/open-math-agents/.oma/scratch"
d = json.load(open(S + "/cert_check_data_t276.json"))
nodes = d["nodes"]
n_edges, n_nodes = d["n_edges"], d["n_nodes"]
assert (n_edges, n_nodes) == (142857, 101325)
E_TARGET, Z_TARGET, B = 608145378634098, 247758819199653, 855904197833751

# ---- P1: JSON re-derivation ----
assert len(nodes) == n_nodes
assert all(nodes[i][0] == i for i in range(n_nodes)), "node index order"
emap = {}
tot_pairs = 0
for idx, q, c, pairs, kz in nodes:
    tot_pairs += len(pairs)
    s = 0
    for e, y in pairs:
        assert 0 <= e < n_edges, (idx, e)
        assert emap.get(e, y) == y, ("conflict", idx, e)
        emap[e] = y
        s += y
    assert c <= s + kz, ("FileA", idx)
    is_ = [e for e, y in pairs]
    assert is_ == sorted(is_) and len(set(is_)) == len(is_), ("ascending", idx)
assert tot_pairs == 169642, tot_pairs
Yfull = [emap.get(e, 0) for e in range(n_edges)]
assert sum(Yfull) == E_TARGET
Zall = [n[4] for n in nodes]
assert sum(Zall) == Z_TARGET and E_TARGET + Z_TARGET == B
qs = [n[1] for n in nodes]
assert all(qs[i] < qs[i + 1] for i in range(len(qs) - 1)), "q ascending"
print("P1 OK: pairs", tot_pairs, "E", E_TARGET, "Z", Z_TARGET, "B", B)

# ---- P2/P3: parse the certificate files ----
fa2 = open(S + "/cert_fileA2_t52.lean", encoding="utf-8").read()
inj = open(S + "/cert_inject_t50.lean", encoding="utf-8").read()

def rec_str(n):
    idx, q, c, pairs, kz = n
    is_ = ",".join(str(e) for e, y in pairs)
    return f"({c},[{is_}],{kz})"

m = re.search(r"def a2c00b : List \(Nat . List Nat . Nat\) := \[\n(.*?)\n\]\n", fa2, re.S)
assert m, "a2c00b not found"
recs = [r.strip().rstrip(",") for r in m.group(1).strip().split("\n")]
assert len(recs) == 495, ("a2c00b rec count", len(recs))
assert recs[0] == rec_str(nodes[5]), "a2c00b head mismatch"
assert recs[-1] == rec_str(nodes[499]), "a2c00b tail mismatch"
for j in range(1, 203):
    ch = nodes[j * 500:(j + 1) * 500]
    m = re.search(rf"def a2c{j:03d} : List \(Nat . List Nat . Nat\) := \[\n(.*?)\n\]\n", fa2, re.S)
    assert m, f"a2c{j:03d} not found"
    rr = [r.strip().rstrip(",") for r in m.group(1).strip().split("\n")]
    assert len(rr) == len(ch), (f"a2c{j:03d} count", len(rr), len(ch))
    if j in (1, 100, 202):
        assert rr[0] == rec_str(ch[0]), f"a2c{j:03d} head"
        assert rr[-1] == rec_str(ch[-1]), f"a2c{j:03d} tail"
print("P2 OK: a2c00b=nodes[5:500], a2c001..202 node-aligned, last chunk 325")

def yb_body(txt, name):
    m = re.search(rf"def {name} : List Nat := \[(.*?)\n\]\n", txt, re.S)
    assert m, name
    return re.sub(r"\s+", "", m.group(1))
for nm in ("yb000", "yb143", "yb285"):
    assert yb_body(fa2, nm) == yb_body(inj, nm), f"{nm} mismatch"
mfa = re.search(r"def yblocks : List \(List Nat\) := \[(.*?)\]\n", fa2)
mij = re.search(r"def yblocks : List \(List Nat\) := \[(.*?)\]\n", inj)
assert mfa and mij and mfa.group(1) == mij.group(1), "yblocks name list mismatch"
assert len(mfa.group(1).split(",")) == 286
print("P3 OK: FileA2.yblocks == inject.yblocks (286 blocks)")

# ---- P4: block sums ----
PAD_TO = 143000
Ypad = Yfull + [0] * (PAD_TO - n_edges)
yblocks_exp = [sum(Ypad[i:i + 500]) for i in range(0, PAD_TO, 500)]
zblocks_exp = [sum(Zall[i:i + 500]) for i in range(0, n_nodes, 500)]
def parse_list_of_ints(txt, name):
    m = re.search(rf"def {name} : List Nat := \[\n(.*?)\n\]\n", txt, re.S)
    assert m, name
    return [int(x) for x in re.findall(r"\d+", m.group(1))]
assert parse_list_of_ints(inj, "yblkSums") == yblocks_exp, "yblkSums mismatch"
assert parse_list_of_ints(inj, "zblkSums") == zblocks_exp, "zblkSums mismatch"
assert sum(n[4] for n in nodes[0:500]) == zblocks_exp[0]
print("P4 OK: yblkSums/zblkSums match recomputation; ck00 grouping consistent")

# ================= EMIT =================
FA = "OMA.A254576FileA2T52"
INJ = "OMA.A254576InjectT50"
BM = "OMA.A254576BridgeMass"
BG = "OMA.BridgeGenT56"
BUMP = "set_option maxRecDepth 2000000 in\nset_option maxHeartbeats 200000000 in\n"

# recChunks member names: short (tail-local rc00) + qualified fileA2 chunks
short = ["rc00"] + [f"a2c{j:03d}" for j in range(1, 203)]
qual = ["rc00"] + [f"{FA}.a2c{j:03d}" for j in range(1, 203)]

out = []
w = out.append
w("/- t56 GENERATED (gen_wire_tail_t53.py): the FULL-SCALE H1 wire tail - the")
w("   certificate_duality instantiation (bridge_mass_t277) with hdisj as the SOLE")
w("   remaining hypothesis. Design B' (NOTES t52): node-aligned record access")
w("   recAt via recChunks = [rc00, a2c001..a2c202] (rc00 = a2indivT56 ++")
w("   FileA2T52.a2c00b restores node alignment); three uniform all-theorems over")
w("   recChunks make every discharge all_getD x2 + structure-eta, no case splits.")
w("   W/kap read the same records as fileA2's okNodeA2 -> hnode matches exactly.")
w("   Z side structural via ZQchunks = recChunks.map gchunk + getD_map x3 + the")
w("   generalized short-last-block bridge (bridge_gen_t56, RC=0 t56). Y side:")
w("   YNat = FileA2T52.yblocks.foldr; sums via foldr_append_sum + rfl block-sum")
w("   recompute + inject's f_ymass/f_zmass. Credit: @El-Mallakh. -/")
w("")
w("import Mathlib")
w("import bridge_mass_t277")
w("import bridge_gen_t56")
w("import cert_fileA2_t52")
w("import cert_inject_t50")
w("")
w("namespace OMA.A254576WireTailT56")
w("")
w("/-- The five oversized node records (nodes 0-4: 13,973/6,382/4,580/4,035/3,256")
w("    indices) as one list, restoring the node-aligned 500-chunk layout. -/")
w("def a2indivT56 : List (Nat × List Nat × Nat) := [")
for i, n in enumerate(nodes[:5]):
    w("  " + rec_str(n) + ("," if i < 4 else ""))
w("]\n")
w("def rc00 : List (Nat × List Nat × Nat) := a2indivT56 ++ " + FA + ".a2c00b\n")
w("def recChunks : List (List (Nat × List Nat × Nat)) := [rc00, " +
  ", ".join(qual[1:]) + "]\n")
w("def recdef : Nat × List Nat × Nat := (0, [], 0)\n")
w("def recAt (q : Nat) : Nat × List Nat × Nat :=")
w("    (recChunks.getD (q / 500) []).getD (q % 500) recdef\n")
w("def nodeIdx (q : Nat) : List Nat := (recAt q).2.1\n")
w("def inc (q : Nat) : List (Nat × ℚ) :=")
w(f"    (nodeIdx q).map (fun e => (e, ({FA}.yAt e : ℚ)))\n")
w("def W (q : Nat) : ℚ := ((recAt q).1 : ℚ)\n")
w("def kap (q : Nat) : ℚ := ((recAt q).2.2 : ℚ)\n")
w(f"def YNat : List Nat := {FA}.yblocks.foldr (fun a b => a ++ b) []\n")
w("def YQ : List ℚ := YNat.map (fun x => (x : ℚ))\n")
w("def gchunk : List (Nat × List Nat × Nat) → List Nat :=")
w("    fun ch => ch.map (fun r => r.2.2)\n")
w("def ZQchunks : List (List Nat) := recChunks.map gchunk\n")
w("def ZNat : List Nat := ZQchunks.foldr (fun a b => a ++ b) []\n")
w("def ZQ : List ℚ := ZNat.map (fun x => (x : ℚ))\n")

# ---- probe-validated lemma kit ----
w("/- ==== probe-validated lemma kit (t51 probe_wire r11 / t53 probe r9) ==== -/")
w(BUMP + """def sortedLt : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => a < b && sortedLt (b :: t)

def okSl (r : Nat × List Nat × Nat) : Bool := sortedLt r.2.1

theorem pairwise_lt_of_sortedLt : ∀ (l : List Nat), sortedLt l = true → List.Pairwise (· < ·) l
  | [], _ => .nil
  | [_], _ => List.Pairwise.cons (by simp) .nil
  | a :: b :: t, h => by
    simp [sortedLt, Bool.and_eq_true] at h
    obtain ⟨hab, ht⟩ := h
    have hpt : List.Pairwise (· < ·) (b :: t) := pairwise_lt_of_sortedLt (b :: t) ht
    have hhead : ∀ y ∈ t, b < y := (List.pairwise_cons.mp hpt).1
    refine List.Pairwise.cons (fun x hx => ?_) hpt
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hab
    · exact Nat.lt_trans hab (hhead x hx')

theorem nodup_of_sortedLt {l : List Nat} (h : sortedLt l = true) : l.Nodup :=
  (pairwise_lt_of_sortedLt l h).imp (fun h => Nat.ne_of_lt h)

theorem all_true_of_mem {α : Type} (p : α → Bool) :
    ∀ (l : List α), l.all p = true → ∀ x ∈ l, p x = true := by
  intro l
  induction l with
  | nil => intro _ x hx; exact absurd hx (by simp)
  | cons a t ih =>
    intro h x hx
    have ha : p a = true := by
      cases hpa : p a
      · simp [hpa] at h
      · rfl
    have ht : t.all p = true := by
      cases hpa : p a
      · simp [hpa] at h
      · simpa [hpa] using h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact ih ht x hx'

theorem all_getD {α : Type} (p : α → Bool) (l : List α) (j : Nat) (d : α)
    (h : l.all p = true) (hj : j < l.length) : p (l.getD j d) = true := by
  have key : ∀ (l' : List α), l'.all p = true → ∀ (j' : Nat), j' < l'.length → p (l'.getD j' d) = true := by
    intro l'
    induction l' with
    | nil => intro _ j' hj'; exact absurd hj' (by simp)
    | cons a t ih =>
      intro h' j' hj
      have h2 : (p a && t.all p) = true := by
        rw [← List.all_cons]
        exact h'
      have hta : t.all p = true := by
        cases hpa : p a
        · rw [hpa] at h2
          simp at h2
        · rw [hpa] at h2
          simpa using h2
      cases j' with
      | zero =>
        have e : (a :: t).getD 0 d = a := by simp
        rw [e]
        cases hpa : p a
        · rw [hpa] at h2
          simp at h2
        · rfl
      | succ j =>
        have hjt : j < t.length := by simpa using hj
        have e : (a :: t).getD (j + 1) d = t.getD j d := by simp
        rw [e]
        exact ih hta j hjt
  exact key l h j hj

theorem cast_getD_nonneg (l : List Nat) :
    ∀ (j : Nat), j < l.length → 0 ≤ (l.map (fun x => (x : ℚ))).getD j 0 := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons a t ih =>
    intro j hj
    cases j with
    | zero =>
      show (0 : ℚ) ≤ ((a : ℚ))
      exact_mod_cast Nat.zero_le a
    | succ j =>
      have hjt : j < t.length := by
        have : (t.map (fun x => (x : ℚ))).length = t.length := by simp
        simpa using hj
      simpa using ih j hjt

theorem cast_sum (l : List Nat) :
    (l.map (fun x => (x : ℚ))).sum = (l.sum : ℚ) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    push_cast
    ring
""")
w(f"""theorem cast_sum_yAt (l : List Nat) :
    (l.map (fun e => ({FA}.yAt e : ℚ))).sum = (((l.map {FA}.yAt).sum : ℕ) : ℚ) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [ih]

theorem inc_snd (q : Nat) :
    (inc q).map Prod.snd = (nodeIdx q).map (fun e => ({FA}.yAt e : ℚ)) := by
  simp only [inc, List.map_map]
  congr 1

theorem inc_fst (q : Nat) : (inc q).map Prod.fst = nodeIdx q := by
  simp only [inc, List.map_map]
  rw [show (Prod.fst ∘ fun e => (e, ({FA}.yAt e : ℚ))) = id from by funext x; rfl,
    List.map_id]

theorem foldr_append_sum (l : List (List Nat)) :
    (l.foldr (fun a b => a ++ b) []).sum = (l.map List.sum).sum := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    simp [List.foldr_cons, List.sum_append, ih]
""")

# ---- layout facts ----
w("/- ==== layout facts ==== -/")
w(BUMP + "theorem f_a2indiv_len : a2indivT56.length = 5 := by rfl")
w(BUMP + "theorem f_rc00_len : rc00.length = 500 := by rfl")
w(BUMP + "theorem f_recChunks_card : recChunks.length = 203 := by rfl")
w("""theorem f_recLen (j : Nat) (hj : j < 203) :
    (recChunks.getD j []).length = if j = 202 then 325 else 500 := by
  interval_cases j <;> rfl
""")
w(BUMP + "theorem f_YNat_len : YNat.length = 143000 := by rfl")
w(BUMP + "theorem f_ZNat_len : ZNat.length = 101325 := by rfl")
w("theorem f_YQ_len : YQ.length = 143000 := by"
  " rw [show YQ.length = YNat.length from rfl, f_YNat_len]")
w("theorem f_ZQ_len : ZQ.length = 101325 := by"
  " rw [show ZQ.length = ZNat.length from rfl, f_ZNat_len]")
w("")
for j in range(203):
    nm = short[j]
    ln = 325 if j == 202 else 500
    q = qual[j]
    w(BUMP + f"theorem f_gchunk_len_{j:03d} : (gchunk {q}).length = {ln} := by rfl")
w("")

# ---- ZQchunks layout existential (generalized bridge hypothesis) ----
mlist = ", ".join(f"gchunk {qual[j]}" for j in range(202))
bullets = "".join(f"    · exact f_gchunk_len_{j:03d}\n" for j in range(202))
# t76: per-goal bullets replace the 202-alternative first-chain - the r6/r7/r8
# OOM hotspot (each failed `exact` attempt unified two distinct gchunk a2cXXX
# 500-record lists; 202 goals x O(200) attempts = INTERNAL PANIC out of memory).
rfls = " | ".join(["rfl"] * 202)
w("theorem f_zq_layout :\n"
  "    ∃ m s, ZQchunks = m ++ [s] ∧ (∀ b ∈ m, b.length = 500) ∧ s.length ≤ 500 := by\n"
  f"  refine ⟨[{mlist}], gchunk {qual[202]}, rfl, ?_, ?_⟩\n"
  "  · intro b hb\n"
  "    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb\n"
  f"    rcases hb with {rfls}\n"
  + bullets +
  "  · have := f_gchunk_len_202; omega\n")

# ---- yblocks layout existential (uniform 500 blocks) ----
ymlist = ", ".join(f"{FA}.yb{i:03d}" for i in range(285))
yrfls = " | ".join(["rfl"] * 285)
w("theorem f_yblocks_layout :\n"
  f"    ∃ m s, {FA}.yblocks = m ++ [s] ∧ (∀ b ∈ m, b.length = 500) ∧ s.length ≤ 500 := by\n"
  f"  refine ⟨[{ymlist}], {FA}.yb285, rfl, ?_, ?_⟩\n"
  "  · intro b hb\n"
  "    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb\n"
  f"    rcases hb with {yrfls}\n"
  "    all_goals rfl\n"
  "  · exact Nat.le_refl 500\n")
w(f"""theorem f_ynat_getD_eq_yAt (e : Nat) : YNat.getD e 0 = {FA}.yAt e :=
  {BG}.foldr_append_getD_block_gen {FA}.yblocks 0 e f_yblocks_layout
""")

# ---- the three uniform all-theorems ----
w("/- ==== the three uniform all-theorems (one rfl each; ~23M hb for the")
w("   File-A re-check, 200M cap = 8x margin) ==== -/")
w(BUMP + f"theorem f_rec_all_a2 : recChunks.all (fun ch => ch.all {FA}.okNodeA2) = true := by rfl")
w(BUMP + f"theorem f_rec_all_rng : recChunks.all (fun ch => ch.all {FA}.okNodeRng) = true := by rfl")
w(BUMP + "theorem f_rec_all_sl : recChunks.all (fun ch => ch.all okSl) = true := by rfl")
w("")

# ---- record-level extraction helpers ----
w("""variable {S : List Nat}

theorem chunk_len_bound (q : Nat) (hq : q < 101325) :
    q % 500 < (recChunks.getD (q / 500) []).length := by
  have hl := f_recLen (q / 500) (by omega)
  by_cases h202 : q / 500 = 202
  · rw [hl, if_pos h202]; omega
  · rw [hl, if_neg h202]; omega
""")
w(f"""theorem okNodeA2_recAt (q : Nat) (hq : q < 101325) :
    {FA}.okNodeA2 (recAt q) = true := by
  have h1 : (recChunks.getD (q / 500) []).all (fun ch => ch.all {FA}.okNodeA2) = true :=
    all_getD (fun ch => ch.all {FA}.okNodeA2) recChunks (q / 500) []
      f_rec_all_a2 (by rw [f_recChunks_card]; omega)
  exact all_getD {FA}.okNodeA2 (recChunks.getD (q / 500) []) (q % 500) recdef h1
    (chunk_len_bound q hq)

theorem okNodeRng_recAt (q : Nat) (hq : q < 101325) :
    (nodeIdx q).all (fun x => x < 142857) = true := by
  have h1 : (recChunks.getD (q / 500) []).all (fun ch => ch.all {FA}.okNodeRng) = true :=
    all_getD (fun ch => ch.all {FA}.okNodeRng) recChunks (q / 500) []
      f_rec_all_rng (by rw [f_recChunks_card]; omega)
  have h2 := all_getD {FA}.okNodeRng (recChunks.getD (q / 500) []) (q % 500) recdef h1
    (chunk_len_bound q hq)
  show (nodeIdx q).all (fun x => x < 142857) = true
  exact h2

theorem okSl_recAt (q : Nat) (hq : q < 101325) : sortedLt (nodeIdx q) = true := by
  have h1 : (recChunks.getD (q / 500) []).all (fun ch => ch.all okSl) = true :=
    all_getD (fun ch => ch.all okSl) recChunks (q / 500) []
      f_rec_all_sl (by rw [f_recChunks_card]; omega)
  have h2 := all_getD okSl (recChunks.getD (q / 500) []) (q % 500) recdef h1
    (chunk_len_bound q hq)
  show sortedLt (nodeIdx q) = true
  exact h2
""")

# ---- the hypothesis shapes ----
w("""/- ==== the certificate_duality hypothesis shapes (hdisj is the only hypothesis) ==== -/
theorem hY_shape : ∀ k < YQ.length, 0 ≤ YQ.getD k 0 :=
  fun k hk => cast_getD_nonneg YNat k hk

theorem hZ_shape : ∀ k < ZQ.length, 0 ≤ ZQ.getD k 0 :=
  fun k hk => cast_getD_nonneg ZNat k hk

theorem hSlt_shape (hS : ∀ q ∈ S, q < 101325) : ∀ q ∈ S, q < ZQ.length := by
  intro q hq
  have h : q < 101325 := hS q hq
  rw [f_ZQ_len]
  omega

theorem hidx_shape (hS : ∀ q ∈ S, q < 101325) :
    ∀ q ∈ S, ∀ kv ∈ inc q, kv.1 < YQ.length := by
  intro q hq kv hkv
  rcases List.mem_map.mp hkv with ⟨e, he, rfl⟩
  have hr := okNodeRng_recAt q (hS q hq)
  have hb := all_true_of_mem (fun x => x < 142857) (nodeIdx q) hr e he
  have hlt : e < 142857 := of_decide_eq_true hb
  rw [f_YQ_len]
  omega

theorem hcons_shape (hS : ∀ q ∈ S, q < 101325) :
    ∀ q ∈ S, ∀ kv ∈ inc q, kv.2 = YQ.getD kv.1 0 := by
  intro q hq kv hkv
  rcases List.mem_map.mp hkv with ⟨e, he, rfl⟩
  calc ((e, (""" + FA + """.yAt e : ℚ)) : Nat × ℚ).2 = (""" + FA + """.yAt e : ℚ) := by rfl
    _ = (YNat.getD e 0 : ℚ) := by rw [← f_ynat_getD_eq_yAt]
    _ = YQ.getD e 0 := by
      have hm := List.getD_map (f := fun x => (x : ℚ)) (l := YNat) (n := e) (d := 0)
      rw [Nat.cast_zero] at hm
      exact hm.symm

theorem hnd_shape (hS : ∀ q ∈ S, q < 101325) :
    ∀ q ∈ S, List.Nodup ((inc q).map Prod.fst) := by
  intro q hq
  rw [inc_fst q]
  exact nodup_of_sortedLt (okSl_recAt q (hS q hq))

theorem hnode_shape (hS : ∀ q ∈ S, q < 101325) :
    ∀ q ∈ S, W q ≤ ((inc q).map Prod.snd).sum + kap q := by
  intro q hq
  have hq1 : q < 101325 := hS q hq
  have hnat : (recAt q).1 ≤ ((recAt q).2.1.map """ + FA + """.yAt).sum + (recAt q).2.2 :=
    of_decide_eq_true (okNodeA2_recAt q hq1)
  have hc := (Nat.cast_le (α := ℚ)).mpr hnat
  rw [Nat.cast_add] at hc
  have h1 : ((inc q).map Prod.snd).sum
      = ((((recAt q).2.1.map """ + FA + """.yAt).sum : ℕ) : ℚ) := by
    rw [inc_snd q]
    exact cast_sum_yAt (nodeIdx q)
  rw [h1]
  exact hc
""")

# ---- hkap (fully structural) ----
w(f"""theorem hkap_shape (hS : ∀ q ∈ S, q < 101325) : ∀ q ∈ S, kap q = ZQ.getD q 0 := by
  intro q hq
  have e1 : ZQ.getD q 0 = (ZNat.getD q 0 : ℚ) := by
    have hm := List.getD_map (f := fun x => (x : ℚ)) (l := ZNat) (n := q) (d := 0)
    rw [Nat.cast_zero] at hm
    exact hm
  have e2 : ZNat.getD q 0 = (ZQchunks.getD (q / 500) []).getD (q % 500) 0 :=
    {BG}.foldr_append_getD_block_gen ZQchunks 0 q f_zq_layout
  have e4 : (recChunks.map gchunk).getD (q / 500) [] = gchunk (recChunks.getD (q / 500) []) := by
    have hm := List.getD_map (f := gchunk) (l := recChunks) (n := q / 500) (d := [])
    exact hm
  have e5 : (gchunk (recChunks.getD (q / 500) [])).getD (q % 500) 0 = (recAt q).2.2 := by
    have hm := List.getD_map (f := fun r => r.2.2)
      (l := recChunks.getD (q / 500) []) (n := q % 500) (d := recdef)
    exact hm
  calc kap q = ((recAt q).2.2 : ℚ) := by rfl
    _ = (((recChunks.getD (q / 500) []).getD (q % 500) recdef).2.2 : ℚ) := by rfl
    _ = ((gchunk (recChunks.getD (q / 500) [])).getD (q % 500) 0 : ℚ) := by rw [e5]
    _ = (((recChunks.map gchunk).getD (q / 500) []).getD (q % 500) 0 : ℚ) := by rw [e4]
    _ = ((ZQchunks.getD (q / 500) []).getD (q % 500) 0 : ℚ) := by rfl
    _ = (ZNat.getD q 0 : ℚ) := by rw [← e2]
    _ = ZQ.getD q 0 := by rw [← e1]
""")

# ---- sum theorems + main ----
w(f"""theorem f_ybmap : {FA}.yblocks.map List.sum = {INJ}.yblkSums := by rfl

theorem f_zchunksmap : ZQchunks.map List.sum = {INJ}.zblkSums := by rfl

theorem f_YNat_sum : YNat.sum = {E_TARGET} := by
  rw [foldr_append_sum, f_ybmap]
  exact {INJ}.f_ymass

theorem f_ZNat_sum : ZNat.sum = {Z_TARGET} := by
  rw [foldr_append_sum, f_zchunksmap]
  exact {INJ}.f_zmass

theorem f_YQ_sum : YQ.sum = ({E_TARGET} : ℚ) := by
  rw [show YQ.sum = (YNat.sum : ℚ) from cast_sum YNat, f_YNat_sum]
  norm_num

theorem f_ZQ_sum : ZQ.sum = ({Z_TARGET} : ℚ) := by
  rw [show ZQ.sum = (ZNat.sum : ℚ) from cast_sum ZNat, f_ZNat_sum]
  norm_num

theorem h1_dual_mass (hSlt : ∀ q ∈ S, q < 101325)
    (hSnd : S.Nodup)
    (hdisj : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ →
      Disjoint (((inc q₁).map Prod.fst).toFinset) (((inc q₂).map Prod.fst).toFinset)) :
    (S.map W).sum ≤ ({B} : ℚ) := by
  have hd := {BM}.certificate_duality W kap YQ ZQ S inc
    hY_shape hZ_shape (hnode_shape hSlt) (hkap_shape hSlt) (hSlt_shape hSlt) hSnd
    (hidx_shape hSlt) (hcons_shape hSlt) (hnd_shape hSlt) hdisj
  rw [f_YQ_sum, f_ZQ_sum] at hd
  have hB : ({E_TARGET} : ℚ) + ({Z_TARGET} : ℚ) = ({B} : ℚ) := by norm_num
  rw [hB] at hd
  exact hd

end OMA.A254576WireTailT56
""")

txt = "\n".join(out)
assert txt.startswith("/-"), "header must start the file"
assert "\n\n" in txt[:2000], "blank line after header"
assert "def a2indivT56" in txt and "theorem h1_dual_mass" in txt
assert txt.count("sorry") == 0, "no sorries allowed"
open(S + "/h1_wire_tail_t56.lean", "w", encoding="utf-8").write(txt)
print("emitted h1_wire_tail_t56.lean:", len(txt), "bytes,", txt.count(chr(10)), "lines")
print("theorem count:", txt.count("\ntheorem "), "| def count:", txt.count("\ndef "))
