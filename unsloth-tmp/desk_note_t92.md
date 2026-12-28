t92 - R15 (reduction #15): the refined support layer + the 2-adic phi pin.

Standing question, third ask: t91 notes all uploaded (desk note 3257345),
so this turn extended THIS problem's chain again. R15 is the setup
reduction for the eventual product-bound kill.

HEADLINER - the 2-adic phi pin: the wall decomposition gives
12*phi(m) = 5m+1 = 2^98*(5t+4) EXACTLY (5*pin = 2^100-1), so
v2(phi) = 96 + v2(5t+4). In the t = 2 mod 4 branch v2(5t+4) = 1 and
3 | 5t+4 holds in BOTH cases (A': t = 7 mod 9; B: t = 1 mod 9), forcing
phi(m) = 2^97 * odd, i.e. phi(m) % 2^98 = 2^97 - v2(phi) EXACTLY 97.
Read against the structure claims: card = 96 sub-branch + sum v2 = 97
forces exactly ONE factor q = 5 mod 8 and 95 factors = 3 mod 4 there.

REFINEMENTS (zero cost, wire-derived in situ):
- A' global support: q mod 60 in {17,23,29,47,53,59} for every factor.
- Witness sharpening: both "some q = 1 mod 4" witnesses become exact -
  A': q mod 60 in {17,29,53}; B: q mod 20 in {9,13,17} via the new
  5-free-phi support q % 5 in {2,3,4} (Euler-product argument).
- The special prime in A' t=2 mod 4 satisfies q mod 120 in {29,53,77};
  R16 targets exactly this.

EVIDENCE: 17/17 Python pre-checks (phi-pin identity verified on 300
random witnesses; support sets; mod-120 set; v2 budget). Kernel probe
r15_refine_probe_t92.lean (5 patterns) compiling detached; chained
script fires the R15 leaf compile at probe RC=0. Leaf: 1850 lines,
0 sorry, blind-rename from R14 (183 renames) + 9 structural edits.
Commit 853e8dab542 pushed.

HONEST ASSESSMENT: no new full kill - but every surviving claim is now
an exact residue, and the 2-adic structure went from inequalities to an
equality (v2(phi) = 97 exact). That equality is the lever R16 pulls.

NEXT: (1) read probe/R15/R14/R8-R12 compile logs as they land +
warning-profile diffs; (2) stacked PR R8-R15; (3) R16 = product-bound
kill: mod-16/32 count argument over phi = prod(q-1) with the exact
v2 and the refined support; (4) hygiene pass on subsumed disjuncts.
