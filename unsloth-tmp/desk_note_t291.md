DONE: H2 wall vector (i) continuation - the PINNED-TREE FILTER CHAIN is kernel-verified.

t291_probe_tree.lean: 398 lines, 19 lemmas, 0 sorries, r4 RC=0 (r1 13 errors -> r2 1
-> r3 even_iff -> r4 clean; the only warning = the t279-baseline-inherited mem_coe
unused-simp-arg, normalized profile diff vs baseline EMPTY).

11 NEW lemmas (on 8 kernel-verified copies from t279/t290):
(a) TOP PINNING in the H2 context: pinned_top_nonempty/mem/prime/dvd (r =
    primeFactors.max' is prime + divides n), pinned_top_not_dvd (squarefree: r | n/r
    would give r*r | n -> r = 1), pinned_top_pinning (the t290 pinned equation
    (r-1)*3*phi(m) = r*m+1 INSTANTIATED at the top factor, m = n/r).
(b) MOD-4 FILTER as a tree-level tool: pinned_mod4_split (the #{q = 3 mod 4} count
    splits over primeFactors(r*m) = {r} U primeFactors(m)) + pinned_tree_parity
    (with mod4_parity, t83 bank ODD): r = 3 mod 4 => cofactor's count EVEN,
    r = 1 mod 4 => ODD - the first tree step of the t84 plan, kernel-checked.
(c) t82 NODE INVARIANT: pinned_top_m_ne_one + pinned_top_m_odd + pinned_top_D_odd
    (D := 3*phi(m) - m is ODD at the top: m >= 3, phi(m) even, 3*phi(m) > m).

Python pre-check (exact, before kernel): the mod-4 split verified on 3000 random
pairs, 0 failures; the pinned-tree node search m <= 3e7 finds EXACTLY ONE node
(m=1, r=2, n=2 - the known solution): the tree is SINGLE-branching given the cofactor
(r determined by m via D), zero H2-constrained nodes at small scale (matches t290).

Lessons banked: the missing divides-glyph class in copied statements (grep after
copy); motive-broken rewrites through proof-argument-carrying terms (use the trans
route); TWO ifs in a goal need TWO if_pos/if_neg rws; set-bound variables need their
equation hypotheses rewritten into the goal before exact; omega-on-atoms (the goal's
own if + the set-bound m + Prime) - the recurring family; Nat.even_iff is
Even n <-> n % 2 = 0 (NOT 2 | n) - the bridge is dvd_iff_mod_eq_zero.mpr ∘
even_iff.mp; totient_even returns Even.

Honest assessment: the H2 wall (the exact landing 3*prod(q-1) - prod q = 1 on the
omega >= 845 family) is still open - this turn built the KERNEL SUBSTRATE for the
exact-invariant search (vector (i)): the tree node (top pinning), the parity filter
(the mod-4 split + the cofactor parity), and the node invariant (D odd) are all
kernel-checked and ready to chain. The Python side confirms the tree is
single-branching and rigid at small scale.

PR #296670 (R2 reduction): still open ~3.2h, 0 comments, check skipped - pure queue
position in the 14k-deep batch lane. On merge: TAKE P9.R2.H1 (step file =
t289_probe_assembly2 + R2 import + OMA.solution := h1_kill) -> check -> submit.

NEXT (t292): (1) PR merge watch -> the H1 step fold on merge; (2) the tree RECURSION
in Lean (the cofactor m's own pinned structure) or the exact-invariant search over
the crown-bounded L sets for |L| in [845, 900] with the mod-4 filter applied;
(3) note-cap watch (10/12 after this note).
