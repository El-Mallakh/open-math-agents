# t384_emit.py -- Lean theorem emitter v2: AND-batched single native_decide per prime.
# Per theorem p:
#   hall : (a : ZMod p)^(p-1) = 1
#          AND per factor q: ((a : ZMod p)^((p-1)/q)).val = v
#             AND Nat.Coprime (if v = 0 then p-1 else v-1) p
#             AND [Nat.Prime q]  (only for inline factors q < 2^32)
#          := by native_decide      <-- ONE compilation per theorem
#   rcases hall with <names>; then prime_of_pocklington + membership tree + kit lemma.
# Factor primality for q >= 2^32: reference to inlined `private theorem depP_<q>`.
INLINE_BITS = 32

def product_expr(fac, annotate_first=False):
    parts = []
    for i, (q, e) in enumerate(fac):
        base = ("(%d : ℕ)" % q) if (i == 0 and annotate_first) else str(q)
        parts.append(("%s ^ %d" % (base, e)) if e > 1 else base)
    prod = parts[0]
    for x in parts[1:]:
        prod = "(%s * %s)" % (prod, x)
    return prod

def emit_body(p, entry, name, private, inline_factors, dep_ref):
    """inline_factors: set of q with primality inlined via native_decide in the AND.
    dep_ref(q): Lean term proving Nat.Prime q for non-inline q (e.g. 'depP%d')."""
    a = entry["base"]
    checks = {q: v for q, v in entry["checks"]}
    L = []
    head = "private theorem" if private else "theorem"
    if entry.get("trivial"):
        return "theorem primeP2 : Nat.Prime 2 := Nat.prime_two\n"
    # ---- AND batch ----
    comps = ["(%d : ZMod %d) ^ (%d - 1) = 1" % (a, p, p)]
    names = ["hc"]
    for q, e in entry["f"]:
        v = checks[q]
        comps.append("((%d : ZMod %d) ^ ((%d - 1) / %d)).val = %d" % (a, p, p, q, v))
        names.append("hv%d" % q)
        comps.append("Nat.Coprime (if %d = 0 then %d - 1 else %d - 1) %d" % (v, p, v, p))
        names.append("hp%d" % q)
        if q in inline_factors:
            comps.append("Nat.Prime %d" % q)
            names.append("hr%d" % q)
    L.append("%s %s%d : Nat.Prime %d := by" % (head, name, p, p))
    L.append("  have hall : " + comps[0])
    for c in comps[1:]:
        L.append("      ∧ " + c)
    L.append("      := by native_decide")
    L.append("  rcases hall with ⟨" + ", ".join(names) + "⟩")
    L.append("  refine prime_of_pocklington %d %d (by omega) ?_ ?_" % (p, a))
    L.append("  · exact (ZMod.natCast_eq_natCast_iff _ _ %d).mp (by rw [Nat.cast_pow, Nat.cast_one]; exact hc)" % p)
    L.append("  · intro q hq hq'")
    L.append("    have hq2 : 2 ≤ q := hq'.two_le")
    prod = product_expr(entry["f"], annotate_first=True)
    L.append("    have hfac : q ∣ %s := by" % prod)
    L.append("      have hN : %s = %d := by norm_num" % (prod, p - 1))
    L.append("      rw [hN]; exact hq")
    def leaf(indent, q, e, hyp):
        sp = " " * indent
        qi_h = hyp if e == 1 else "hq'.dvd_of_dvd_pow " + hyp
        v = checks[q]
        hpr = ("hr%d" % q) if q in inline_factors else dep_ref(q)
        L.append(sp + "have hqi : q ∣ %d := %s" % (q, qi_h))
        L.append(sp + "have hpr : Nat.Prime %d := %s" % (q, hpr))
        L.append(sp + "have hq1 : q = %d := by" % q)
        L.append(sp + "  have := hpr.eq_one_or_self_of_dvd q hqi")
        L.append(sp + "  rcases this with h' | h' <;> omega")
        L.append(sp + "subst hq1")
        L.append(sp + "exact coprime_of_zmod_val_ne_one %d %d ((%d - 1) / %d) %d (by omega) (by omega) hv%d hp%d"
                 % (p, a, p, q, v, q, q))
    def tree(remaining, indent, hyp):
        sp = " " * indent
        if len(remaining) == 1:
            leaf(indent, *entry["f"][remaining[0]], hyp=hyp)
            return
        L.append(sp + "rcases hq'.dvd_mul.mp %s with h | h" % hyp)
        L.append(sp + "·")
        tree(remaining[:-1], indent + 2, "h")
        L.append(sp + "·")
        leaf(indent + 2, *entry["f"][remaining[-1]], hyp="h")
    tree(list(range(len(entry["f"]))), 4, "hfac")
    return "\n".join(L) + "\n"

def emit_theorem(p, entry, inline_factors=None, dep_ref=None):
    """Standalone theorem for probes: all factors < 2^32 inline by default."""
    if inline_factors is None:
        inline_factors = {q for q, _ in entry["f"]}
    if dep_ref is None:
        dep_ref = lambda q: "depP%d" % q
    return emit_body(p, entry, "primeP", False, inline_factors, dep_ref)
