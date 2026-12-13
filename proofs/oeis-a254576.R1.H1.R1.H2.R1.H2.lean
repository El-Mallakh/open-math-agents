import OMAReductions.R_oeis_a254576_R1_H1_R1_H2_R1
import Mathlib

/-!
# oeis-a254576.R1.H1.R1.H2.R1.H2 - the SIBLING H2 leaf (the 5 !| (p-2) branch)

Target (merged module `OMA.R_oeis_a254576_R1_H1_R1_H2_R1`, file
reductions/oeis-a254576.R1.H1.R1.H2.R1.lean line 50):

    def H2 : Prop := forall p : Nat, p.Prime -> Squarefree (p - 2) -> Not (3 | p - 2) ->
      5 <= (p - 2).primeFactors.card -> p % 96 = 1 -> Not (5 | p - 2) ->
      p - 1 != Nat.totient (p - 2) * 3

This is the SIBLING of the leaf the desk-note lane has been grinding since
t147 (oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2, the 5 | (p-2) branch, m-world
equation 12*phi(m) = 5*m+1). Here q = p - 2 is NOT divisible by 5, so the
equation stays in n-world form

    n + 1 = 3 * phi(n)      with n = p - 2,  n odd, squarefree, 3 !| n, 5 !| n,
                             omega(n) >= 5,  n = 95 mod 96  (from p = 1 mod 96).

## STATUS (t264)

Kernel-proven below: the whole n-world gate system - n odd, n = 95 mod 96,
every prime factor >= 7, phi(n) = prod (q-1), the per-prime Giuga system,
the L1 pair-kill (no prime factor divides another's q - 1), and the 2-adic
gate v2(n+1) >= omega(n) (NEW here: the n-world analogue of the H1 branch's
v2_5m1_ge_two_add_card, t228). The single remaining gap is the isolated
open core `sibling_kill_n` (one sorry), exactly as `rigid_kill_m` is for the
H1 branch.

NEW (t257): DESCENT + RIGIDITY - the open core is sharply reduced. Kernel
theorems added: (1) descent_id - for q the largest prime factor of a
putative solution n and m = n/q, d = 3*phi(m) - m satisfies
q*d = 3*phi(m)+1, d*(q-1) = m+1, 1 <= d (the c = 3 analogue of the classical
c = 2 Fermat-product descent that classifies 15, 255, 65535); (2)
card_ge_seven_of_eq_three - every such solution has omega >= 7
(rearrangement-free (6/7)^card <= phi/x <= 8/21); (3) sibling_kill_n is now
proved by STRONG INDUCTION with a three-way split on d: d = 1 makes m a
SMALLER solution (the IH kills it - all side conditions re-derived for m:
omega(m) >= 7 via rigidity, m = 95 mod 96 via the 2-adic gate + 3 | m+1),
d = 2 forces phi(m) odd, so m = 1, so q = 2 (impossible, q >= 7), and ONLY
d >= 3 remains - where phi(m)/m <= (7m+1)/(18m) forces omega(m) >= 40 and
m >= 3.4e73, and n itself has omega(n) >= 49, n >= 3.5e92. Also measured
(t257): the greedy L1-independent set's mass log(7/6)+log(11/10)+... DIVERGES
past log 3 around X ~ 1e8-1e9 (1.0601 at 1e7, 1.0725 at 2e7, 1.0843 at 4e7,
~0.3/decade), so the uniform L1-mass bound route is DEAD and no finite-X
certificate can ever close the core - the d >= 3 Diophantine analysis is
the only remaining route.

NEW (t258-t259): FULL PRODUCT RIGIDITY - KERNEL THEOREMS. (t258)
card_ge_forty_nine_of_eq_three: every solution of x+1 = 3*phi(x) (odd,
squarefree, 3,5 !| x, x >= 7) has omega(x) >= 49 - the SHARP threshold, via
the exact reduced fraction G 48 (norm_num-verified; G 48 = 0.380998... >
8/21 = 0.380952..., margin +4.6e-5) of the greedy product G k =
prod_{i<k} (1 - 1/p_i) over the first k primes >= 7 (list [7..239]) and the
max-peeling master bound prod_ge_G. The d = 1 descent branch now carries
omega(m) >= 49. (t259) card_ge_forty_of_core: the SIBLING rigidity for the
d >= 3 core - the descent identity 3*phi(m)*(q-1) = q*m+1 (derived from
q*d = 3*phi(m)+1 and d*(q-1) = m+1, carried as hid3q in the branch) forces
phi(m)/m <= 25/63 (tight at q = m = 7), and G39_gt/G40_le place 25/63 =
0.396825... STRICTLY between G 39 = 0.397702... and G 40 = 0.395620...
(exact reduced fractions, norm_num-verified), so omega(m) >= 40 is now
KERNEL-PROVEN in the d >= 3 branch (hcardm below the sorry). The core
itself - the nonexistence of such a (m, q) pair - remains the single open
gap.

NEW (t260-t262): SHARP SIZE, THE m-GATE, AND q-SPLIT RIGIDITY. (t260)
hmsharp: m >= P 40 = 3.4e73 (product of the 40 smallest primes >= 7,
7..191) via the max-peeling product bound prod_ge_P. (t261) m_gate_of_core:
G 43 = prod (1-1/p) over ALL 43 primes 7..199 is the exact minimum of
phi(m)/m over squarefree odd m with 3,5 !| m and all factors < 200; with
the descent identities this kills the whole small-factor case (q >= 8
collapses to G 43 <= 23/60, q = 7 with d >= 14 to G 43 <= 97/249, leaving
d <= 13, m <= 77 < P 40) - every surviving descent pair has a prime factor
of m >= 200. (t262) core_q7_card44 / core_q8_card49 / core_card_upgrade:
q = 7 pins 18*phi(m) = 7*m+1 exactly, so phi/m > 7/18, and G 43 > 7/18
force omega(m) >= 44 (SHARP: G 44 = 0.387758... is the first greedy product
below 7/18); q >= 8 gives phi/m <= (8m+1)/(21m) (difference exactly
3m(q-8)(m+1) >= 0), and G 48 > 8/21 force omega(m) >= 49 (SHARP: G 49 is
the first below 8/21). Both collapses are exact-rational: omega <= 43 (q=7)
forces m < 83 via 97/249*18 = 582/83 and 582/83 - 7 = 1/83; omega <= 48
(q>=8) forces m < 1100 via 21*G 48 - 8 > 1/1100 (norm_num on G48_val). The
open core now carries omega(m) >= 44 (strictly stronger than 40), m >=
P 40, and a prime factor >= 200 - and in the q = 7 world the only surviving
shape is 18*phi(m) = 7*m+1 with omega(m) >= 44.

NEW (t263): PER-CASE SIZE RIGIDITY + THE q = 7 CONGRUENCE PACKAGE.
prod_ge_P is generalized to k <= 49 (its body already assumed j < 49),
giving the exact products P 44 = 54859...95697 ~ 5.5e82 (product of the
44 smallest primes >= 7, 7..211) and P 49 = 35413...65351 ~ 3.5e94
(7..239), both norm_num-verified under maxRecDepth 200000. core_q7_mP44 /
core_q8_mP49: the q-split now upgrades SIZE too - q = 7 forces m >= P 44,
q >= 8 forces m >= P 49 (t262 cardinalities + prod_ge_P44/P49_of_card_ge).
q7_congruences: in the q = 7 world the descent identities are congruence-
rigid - 7*d = 3*phi(m)+1 and 6*d = m+1 with d >= 3 force d = 1 [MOD 3]
(hence d >= 4), m = 5 [MOD 18], and the combined equation 18*phi(m) =
7*m+1 (pure omega arithmetic). q7_two_adic_gate: phi(m) = prod (p-1) with
every factor even gives 2^omega(m) | phi(m), so omega(m) >= 44 forces
2^45 | 7*m + 1 - the q = 7 cofactor lives in a single residue class mod
2^45. All wired into the d >= 3 branch (hq7case / hq8case).

NEW (t264): THE q = 7 WORLD IS DEAD, AND THE CORE IS CONFINED TO q >= 239.
The descent takes q := max' of k.primeFactors - the LARGEST prime factor -
and that maximality was never fed into the q-split. q = 7 forces every
prime factor of m = k/q to satisfy 7 <= p <= 7, hence equal 7; m squarefree
then has omega(m) <= 1, contradicting core_q7_card44's omega(m) >= 44
(core_q7_dead). The entire t263 q = 7 congruence / 2-adic package is now
VACUOUS on the core - there is no q = 7 core left to constrain. Symmetrically
the m-gate strengthens in the q >= 8 world: the primes of [7, 233] are
exactly primeList100.take 48 (card 48), so all factors <= 233 would force
omega(m) <= 48 - dead by core_q8_card49 (core_q8_gate239) - and by
maximality q >= 234, q prime gives q >= 239 (234..238 composite,
not_prime_234_238). The open core is now: q >= 239, omega(m) >= 49, m >=
P 49 ~ 3.5e94, and a prime factor of m >= 234. t265 data (exact Fractions,
sympy-checked): in the q >= 239 world phi/m = (qm+1)/(3m(q-1)) <= (239m+1)/
(714m) (decreasing in q), and the greedy product first drops below 239/714
= 0.334734 at G 94 (the first 94 primes >= 7, 7..509): G 93 = 0.335368 >
target > G 94 = 0.334710 (margins +6.3e-4 / 2.4e-5, and the 1/(714m)
correction at m >= P 49 is negligible) - so omega(m) >= 94 is the next
threshold, which needs the G-table (primeList100, G, prod_ge_G) extended
past k = 49.

NEW (t265): THE SHARP CARDINALITY JUMP - omega(m) >= 94 AND m >= P 94.
The prime table is extended to the first 100 primes >= 7 (7..563,
primeList100) and the whole toolkit (G, prod_ge_G, prod_ge_P, list_minimal,
card_take_toFinset, G_anti_le) is generalized to k <= 100. In the q >= 239
world (t264) phi/m = (qm+1)/(3m(q-1)) <= (239m+1)/(714m) = 239/714 +
1/(714m) (exact ring difference 3(q-239)(m+1) >= 0), and G 93 =
0.335368... exceeds 239/714 + 1/(714*P 49) by +6.3e-4 (G93_val/G93_gt,
exact 158-digit fraction, norm_num-verified), so omega(m) >= 94 is FORCED
(core_q239_card94) and m >= P 94 = 1.0654...e211 (P94_val +
prod_ge_P94_of_card_ge, 211-digit exact product). SHARP for the greedy
method: G 94 (7..509) = 0.334709... is the FIRST greedy product below
239/714 = 0.334733... (margin -2.4e-5), and the 1/(714m) correction
vanishes as m grows - so no prod_ge_G argument can pass 94; the method is
SATURATED. The 2-adic gate generalizes (core_two_adic_95): omega(m) >= 94
plus q odd give 2^95 | q*m + 1. The open core is now: q >= 239, omega(m)
>= 94, m >= P 94, a prime factor of m >= 234, and 2^95 | q*m+1.

NEW (t268): THE CASE-(b) WORLD IS PARITY-RIGID, d IS COPRIME TO phi(m),
AND THE RE-ENTRY ITERATES TO SUB-DESCENT CONGRUENCES. core_caseb_rigidity:
in the q = 2 [MOD 3], m = 1 [MOD 3] world of core_mod3_cases, 9 | q*m+1
iff 3 | phi(m) (v_3(q*m+1) = 1 + v_3(phi(m)), since 3 !| q-1), iff some
prime factor of m is 1 [MOD 3]; and if NO prime factor of m is 1 [MOD 3]
then omega(m) is EVEN (every p | m is then 2 [MOD 3], so m = 2^omega(m) =
1 [MOD 3] forces even omega). Corollary core_nine_or_even: 9 | q*m+1 or
omega(m) even - wired as h9even. core_d_coprime: Coprime d phi(m) - a
common divisor g divides m+1 (d | m+1) and m+d (phi | m+d); m+d =
(m+1)+(d-1) gives g | d-1, then g | 1; in particular d is coprime to p-1
for every prime p | m (hcoprime; upgrades t266's gcd(d,m) = 1 comment).
core_reentry_congruences - THE RE-ENTRY ITERATION: for any prime factor r
of m (m squarefree, 3*phi(m) = m+d), phi(m) = (r-1)*phi(m/r) and
(r-1) | (m/r + d), r | (3*phi(m/r) + d), both with the SAME positive
cofactor 3*phi(m/r) - m/r; at the re-entry factor r = m.primeFactors.max'
(239 <= r < q) this is hpgiuga at r, sharpened to the cofactor (hre).
All Python-pre-checked (exact residue bookkeeping over 6000+ random
squarefree instances) before the kernel run.

NEW (t269): THE PROMOTION IS CONDITIONAL AND THE WALL IS LOCALIZED TO ONE
DIVISIBILITY. The re-entry cofactor C = 3*phi(m/r) - m/r carries the
sub-descent shape EXACTLY under (STAR) C | m/r+1: core_cofactor_id proves
the explicit identities (r-1)*C = m/r+d and r*C = 3*phi(m/r)+d with C a
forced-genuine difference; core_star_equiv proves (STAR) <-> C | d-1 (d >=
1); core_subdescent_pair builds the sub-level descent pair q' = (m/r+1)/C+1
(C*(q'-1) = m/r+1, q'*C = 3*phi(m/r)+1 - the descent pair REPLICATES);
core_subdescent_size bounds q' <= r FOR FREE (hence n' <= m < k - the
descent is well-founded, but the bound NEEDS 1 <= d: the d = 0 world
m = 6, r = 3, C = 1, q' = 4 > r is the counterexample); core_sub_solution
makes n' = q'*(m/r) a genuine solution of n'+1 = 3*phi(n') when q' is prime
and q' !| m/r. PYTHON CENSUS (exact integers, zero failures): the promotion
algebra over 458 (m',q') pairs; the exhaustive descent-instance census
(squarefree m <= 2e6, d >= 1, d | m+1) finds EXACTLY m = 1 (d=2) and
m = 2 (d=1) - the two already-dead branches - and ZERO core-shape
instances; 142254 random class-like (instance, r) pairs: (STAR) fails on
ALL of them, C >= 1 always forced, q' <= r always when it holds, and the
re-entry identities + the equivalence hold on 100% of pairs. So the
induction-closing move is CONDITIONAL: given (STAR) the core dies by
induction, and (STAR) is equivalent to the single divisibility C | d-1 -
which is not an identity and fails on every constructible instance.
Residual obligations beyond (STAR): q' prime, q' !| m/r, and the class
gates on n' (omega >= 5, n' = 95 [MOD 96], 5 !| n').

NEW (t267): THE SHARPENED WALL IS KERNEL-PROVED ON BOTH SIDES AND THE
GREEDY THRESHOLD IS UNCHANGED. At the t266 re-entry gate q >= 241 the
phi/m bound sharpens to 241/720 + 1/(720m) (exact ring difference
3*(q-241)*(m+1) >= 0), and the greedy wall G 93 = 0.335368... still
exceeds it - by +6.46e-4 with the 1/(720*P 49) correction (G93_gt241),
and by the same margin to 15 digits with the post-hoc P 94 correction
once omega >= 94 is known (G93_gt241_P94; 1/(720*P 94) ~ 1.3e-213).
So core_q241_card94 re-derives omega(m) >= 94 at the SHARPENED gate -
the branch's hcard94 is rewired to it and the t264 hq239 block (239 <= q
via maximality + not_prime_234_238) is retired, strictly subsumed.
SATURATION recorded as kernel theorems: 509 = primeList100.getD 93 0 is
the 94th prime >= 7, so G 94 = G 93 * f7 509 = G 93 * 508/509 (G94_eq),
and G 94 = 0.334709... < 241/720 = 0.334722... (G94_lt241, margin
-1.27e-5 - tighter than t265's -2.43e-5 against 239/714 but still
negative). The q >= 241 gate sharpens the CONSTANT (241/720 < 239/714)
but not the THRESHOLD: 94 remains the exact limit of every prod_ge_G
argument; the wall is still the Diophantine identity itself.

NEW (t266): THE DIOPHANTINE RIGIDITY PACKAGE - the descent equations
eliminate q COMPLETELY. The master identity 3*phi(m) = m + d (q*d =
3*phi(m)+1 and d*(q-1) = m+1 give q*d = (m+1)+d) carries the d >= 3 core
(core_master_identity), and d is rigid: d >= 4 (d = 3 would force 3 | m),
3 !| d, d | m+1, q = (m+1)/d + 1 (core_d_rigidity; gcd(d,m) = 1 follows
since a common divisor divides (m+1) - m = 1). THE q-MAXIMALITY
RE-ENTRY: the largest prime factor r of the cofactor m satisfies
239 <= r < q (r <= q by maximality; r = q would give q*q | k against
squarefreeness), so q >= 241 since 240 is composite (core_max_reentry /
core_q_ge_241). The phi/m upper bound generalizes in one line: for every
Q with 7 <= Q <= q, 3*(Q-1)*phi(m) = (Q-1)*(m+d) = (Q-1)*m + (Q-1)*d <=
(Q-1)*m + (q-1)*d = Q*m+1 (core_upper_general) - Q = 239 recovers t265's
714*phi <= 239*m+1, and Q = 241 gives the strictly sharper 720*phi <=
241*m+1 (241/720 < 239/714 by 6/(714*720)). The mod-3 trichotomy:
q*m+1 = 3*phi(m)*(q-1) forces 3 | q*m+1, so exactly one of (q = 1 [MOD 3],
m = 2 [MOD 3], 9 | q*m+1) or (q = 2 [MOD 3], m = 1 [MOD 3]) holds
(core_mod3_cases). The 2-adic gate boosts: 2^(94 + v_2(q-1)) | q*m+1
(core_two_adic_boost + pow_padicValNat_dvd), strictly stronger than
core_two_adic_95's 2^95 since q is odd. And m inherits a Giuga-type
divisibility: (p-1) | m+d for every prime p | m, because phi(m) =
prod (r-1) divides m+d. The greedy-product method remains SATURATED at
omega >= 94 (G 94 < 241/720 too); the wall is the Diophantine identity
itself.

NEW (t254-t256): THE LARGE-FACTOR GATE IS NOW A KERNEL THEOREM. Inlined above
is the closed X=200 bridge - bound_at_X200: every L1-independent set of node
indices of the X=200 instance has summed rational weight <= B200b =
0.711118419473773 (RC=0, 0 errors) - plus the application namespace
OMA.A254576ApplyT254, whose kill_all_below_200 derives False from
(n+1 = 3*phi(n), squarefree, all prime factors in [7,199], L1-independent,
n >= 16807). sibling_kill_n now carries the kernel-proven consequence
`hgate : exists q in n.primeFactors, 200 <= q` (large_factor_gate). That
supersedes the gate-level role of the external artifact below, which remains
the route to closing sibling_kill_n itself (the Mertens wall).

External (NOT in the kernel yet, t229 artifact lts/sibling_cert3m_t229.json):
an EXACT rational LP-duality certificate shows every L1-independent set of
primes >= 7 below 3e6 has weight sum log(q/(q-1)) <= 1.03717894909, while a
solution would need log(3n/(n+1)) >= log(3*323323/323324) = 1.09860919579
(n >= 7*11*13*17*19 = 323323 from omega >= 5 and factors >= 7). Hence every
candidate n has a prime factor >= 3,000,000 (the inlined kernel gate above
proves the X=200 analogue, factor >= 200, outright). Porting that certificate
into Lean (a finite MWIS optimality statement) is the natural bridge that
would turn it into a kernel theorem; until then it stays an artifact.

The gates are CRT/valuation consistent (n = 95 mod 96 => 32 | n+1, which the
2-adic gate predicts), so no gate contradiction exists - the wall is the
Diophantine equation itself, the same Mertens-scale wall as the H1 branch.
-/

-- =====================================================================
-- INLINED t244-t256: the closed X=200 bridge (bound_at_X200, RC=0) plus the
-- application namespace OMA.A254576ApplyT254 (kill_all_below_200,
-- large_factor_gate). Source: sandbox/gate_apply_t254.lean = bridge_mass_t250
-- (579 lines, closed t253) + the t254/t255 application site. Compiles RC=0
-- 0 errors under `lake env lean` in the pinned formal-conjectures checkout.
-- =====================================================================


/-!
# listed_mass - the List-shaped counting step (t244), via the abstract Finset route

t240 showed the emitted certificates' Finset-filter sums do not REDUCE in the
kernel; t242/t243 built the List-shaped side and the range-sum identity. This
file closes the counting step with the route t242's docstring prescribed - an
abstract Finset argument, no kernel computation on the certificate data:

    map_sum_toFinset  (L.map f).sum = sum over L.toFinset of f, for Nodup L
    map_f_le          a Nodup list of in-range indices has Y-value sum <= Y.sum
                      (conversion + Finset.sum_le_sum_of_subset_of_nonneg
                       + sum_getD_range)
    bind_sum          the summed node bounds equal the sum over the bound list
    listed_mass       disjoint incidence lists => summed node bounds <= Y.sum

Design note: the two purely combinatorial facts about the COLLECTED index list
(Nodup, and every index in range) are hypotheses rather than conclusions. They
are exactly what L1 independence gives, they are statements about plain List
data - so the instantiation discharges them by `decide`/`simp`, which reduces
fine where Finset sums did not (t240). Everything else is abstract.
-/

namespace OMA.A254576BridgeMass

private lemma map_sum_congr {l : List (ℕ × ℚ)} {f g : ℕ × ℚ → ℚ}
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h a List.mem_cons_self]
      rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

lemma sum_nonneg_getD : ∀ (Y : List ℚ), (∀ k < Y.length, 0 ≤ Y.getD k 0) → 0 ≤ Y.sum := by
  intro Y
  induction Y with
  | nil => intro _; simp
  | cons a l ih =>
      intro hY
      simp only [List.sum_cons]
      have ha : 0 ≤ a := by simpa using hY 0 (by simp)
      have hl : 0 ≤ l.sum :=
        ih (fun k hk => by simpa using hY (k + 1) (by simp only [List.length_cons]; omega))
      linarith

lemma sum_getD_range (Y : List ℚ) :
    ∑ k ∈ Finset.range Y.length, Y.getD k 0 = Y.sum := by
  induction Y with
  | nil => simp
  | cons a l ih =>
      have hlen : (a :: l).length = l.length + 1 := by simp
      rw [hlen, Finset.sum_range_succ']
      have h0 : (a :: l).getD 0 0 = a := by simp
      simp only [h0, List.getD_cons_succ, List.sum_cons]
      linarith [ih]

/-- Nodup conversion: the list sum equals the Finset sum over the deduplicated
carrier - the step that turns "distinct indices" into something Mathlib uses. -/
private lemma map_sum_toFinset {f : ℕ → ℚ} : ∀ (L : List ℕ), L.Nodup →
    (L.map f).sum = ∑ k ∈ L.toFinset, f k := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a t ih =>
      intro hnd
      have hsplit := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
      rw [Finset.sum_insert (by simpa using hsplit.1)]
      rw [ih hsplit.2]

/-- a Nodup list of in-range indices has Y-value sum at most Y.sum -/
lemma map_f_le (Y : List ℚ) (L : List ℕ)
    (hY : ∀ k < Y.length, 0 ≤ Y.getD k 0)
    (hnd : L.Nodup) (hbd : ∀ k ∈ L, k < Y.length) :
    (L.map (fun k => Y.getD k 0)).sum ≤ Y.sum := by
  rw [map_sum_toFinset L hnd]
  have h2 : L.toFinset ⊆ Finset.range Y.length := by
    intro k hk
    rw [Finset.mem_range]
    exact hbd k (List.mem_toFinset.mp hk)
  have h3 : ∑ k ∈ L.toFinset, Y.getD k 0 ≤ ∑ k ∈ Finset.range Y.length, Y.getD k 0 :=
    Finset.sum_le_sum_of_subset_of_nonneg h2
      (fun k hk _ => hY k (Finset.mem_range.mp hk))
  linarith [sum_getD_range Y]

private lemma map_fact (l : List (ℕ × ℚ)) (Y : List ℚ) :
    (l.map (fun kv => Y.getD kv.1 0)) = ((l.map Prod.fst).map (fun k => Y.getD k 0)) := by
  induction l with
  | nil => simp
  | cons kv t ih =>
      simp only [List.map_cons]
      rw [ih]

/-- COUNTING STEP: given the collected incidence pairs P (one (edgeIdx, value)
pair per incident edge, over the nodes of S), with distinct in-range edge
indices, values consistent with the global dual list Y and Y nonnegative, the
summed node bounds cost at most Y.sum.

The two purely combinatorial facts about P (Nodup of the edge indices, and
every index in range) are hypotheses: they are exactly what L1 independence
gives, they are plain List facts, and the instantiation discharges them by
decide/simp - which reduces fine where Finset sums did not (t240). The relation
hrel ties P's value sum to the emitted per-node sums; for concrete data both
sides are computable rationals, so the instantiation checks it by norm_num. -/
lemma listed_mass (Y : List ℚ) (P : List (ℕ × ℚ)) (nodeSum : ℕ → ℚ) (S : List ℕ)
    (hY : ∀ k < Y.length, 0 ≤ Y.getD k 0)
    (hconsP : ∀ kv ∈ P, kv.2 = Y.getD kv.1 0)
    (hPnd : (P.map Prod.fst).Nodup)
    (hPbd : ∀ k ∈ P.map Prod.fst, k < Y.length)
    (hrel : (P.map Prod.snd).sum = (S.map nodeSum).sum) :
    (S.map nodeSum).sum ≤ Y.sum := by
  calc (S.map nodeSum).sum = (P.map Prod.snd).sum := hrel.symm
    _ = (P.map (fun kv => Y.getD kv.1 0)).sum := map_sum_congr hconsP
    _ = ((P.map Prod.fst).map (fun k => Y.getD k 0)).sum := by
          rw [map_fact P Y]
    _ ≤ Y.sum := map_f_le Y (P.map Prod.fst) hY hPnd hPbd

end OMA.A254576BridgeMass


namespace OMA.A254576InstantX200
open OMA.A254576BridgeMass

/- X=200 instantiation (t245): the emitted pure-rational certificate, the per-node
certificate for ALL 43 nodes, and the greedy-set bound proved through the
structural chain (node certificate + mass bound). -/

def incL : List (List (ℕ × ℚ)) := [
  [(1, (18472906404941 / 1000000000000000 : ℚ)), (2, (55970462898303 / 500000000000000 : ℚ)), (7, (2857142857343 / 200000000000000 : ℚ)), (13, (2232142857393 / 250000000000000 : ℚ)), (14, (1984126984377 / 250000000000000 : ℚ)), (24, (5102040817327 / 1000000000000000 : ℚ))], [(0, (16469038209169 / 1000000000000000 : ℚ)), (6, (3787878788129 / 250000000000000 : ℚ)), (10, (15832235397703 / 250000000000000 : ℚ)), (25, (2525252525753 / 500000000000000 : ℚ))], [(4, (9796806967619 / 1000000000000000 : ℚ)), (8, (12820512821513 / 1000000000000000 : ℚ)), (15, (1923076923327 / 250000000000000 : ℚ)), (19, (6410256411257 / 1000000000000000 : ℚ))],
  [(11, (2450980392407 / 250000000000000 : ℚ)), (16, (7352941177471 / 1000000000000000 : ℚ))], [(23, (5263157895737 / 1000000000000000 : ℚ))], [(0, (16469038209169 / 1000000000000000 : ℚ)), (3, (21739130435783 / 1000000000000000 : ℚ)), (17, (1449275362519 / 200000000000000 : ℚ))],
  [(1, (18472906404941 / 1000000000000000 : ℚ)), (5, (3448275862269 / 200000000000000 : ℚ))], [], [(18, (6756756757757 / 1000000000000000 : ℚ))],
  [(9, (3085512783339 / 500000000000000 : ℚ))], [(2, (55970462898303 / 500000000000000 : ℚ)), (21, (5813953489373 / 1000000000000000 : ℚ))], [(3, (21739130435783 / 1000000000000000 : ℚ))],
  [(4, (9796806967619 / 1000000000000000 : ℚ)), (12, (9433962265151 / 1000000000000000 : ℚ))], [(5, (3448275862269 / 200000000000000 : ℚ))], [],
  [(6, (3787878788129 / 250000000000000 : ℚ))], [(7, (2857142857343 / 200000000000000 : ℚ))], [],
  [(8, (12820512821513 / 1000000000000000 : ℚ))], [(9, (3085512783339 / 500000000000000 : ℚ)), (20, (6024096386543 / 1000000000000000 : ℚ))], [(10, (15832235397703 / 250000000000000 : ℚ)), (22, (561797752909 / 100000000000000 : ℚ))],
  [], [], [(11, (2450980392407 / 250000000000000 : ℚ))],
  [(12, (9433962265151 / 1000000000000000 : ℚ))], [], [(13, (2232142857393 / 250000000000000 : ℚ))],
  [(14, (1984126984377 / 250000000000000 : ℚ))], [(15, (1923076923327 / 250000000000000 : ℚ))], [(16, (7352941177471 / 1000000000000000 : ℚ))],
  [(17, (1449275362519 / 200000000000000 : ℚ))], [(18, (6756756757757 / 1000000000000000 : ℚ))], [],
  [(19, (6410256411257 / 1000000000000000 : ℚ))], [], [(20, (6024096386543 / 1000000000000000 : ℚ))],
  [(21, (5813953489373 / 1000000000000000 : ℚ))], [(22, (561797752909 / 100000000000000 : ℚ))], [],
  [(23, (5263157895737 / 1000000000000000 : ℚ))], [], [(24, (5102040817327 / 1000000000000000 : ℚ))],
  [(25, (2525252525753 / 500000000000000 : ℚ))],
]
def zL : List (ℕ × ℚ) := [
  (2, (46613449444639 / 1000000000000000 : ℚ)), (3, (22671568627951 / 500000000000000 : ℚ)), (4, (50292397661819 / 1000000000000000 : ℚ)), (7, (16666666667167 / 500000000000000 : ℚ)),
  (8, (10510510511011 / 500000000000000 : ℚ)), (9, (18828974435323 / 1000000000000000 : ℚ)), (14, (16666666667667 / 1000000000000000 : ℚ)), (17, (13888888889889 / 1000000000000000 : ℚ)),
  (21, (10416666667667 / 1000000000000000 : ℚ)), (22, (10000000001001 / 1000000000000000 : ℚ)), (25, (462962963013 / 50000000000000 : ℚ)), (32, (6666666667667 / 1000000000000000 : ℚ)),
  (34, (6172839507173 / 1000000000000000 : ℚ)), (38, (1388888889139 / 250000000000000 : ℚ)), (40, (2604166667167 / 500000000000000 : ℚ)),
]
def WX : List ℚ := [
  (1 / 6 : ℚ), (1 / 10 : ℚ), (1 / 12 : ℚ), (1 / 16 : ℚ), (1 / 18 : ℚ), (1 / 22 : ℚ),
  (1 / 28 : ℚ), (1 / 30 : ℚ), (1 / 36 : ℚ), (1 / 40 : ℚ), (1 / 42 : ℚ), (1 / 46 : ℚ),
  (1 / 52 : ℚ), (1 / 58 : ℚ), (1 / 60 : ℚ), (1 / 66 : ℚ), (1 / 70 : ℚ), (1 / 72 : ℚ),
  (1 / 78 : ℚ), (1 / 82 : ℚ), (1 / 88 : ℚ), (1 / 96 : ℚ), (1 / 100 : ℚ), (1 / 102 : ℚ),
  (1 / 106 : ℚ), (1 / 108 : ℚ), (1 / 112 : ℚ), (1 / 126 : ℚ), (1 / 130 : ℚ), (1 / 136 : ℚ),
  (1 / 138 : ℚ), (1 / 148 : ℚ), (1 / 150 : ℚ), (1 / 156 : ℚ), (1 / 162 : ℚ), (1 / 166 : ℚ),
  (1 / 172 : ℚ), (1 / 178 : ℚ), (1 / 180 : ℚ), (1 / 190 : ℚ), (1 / 192 : ℚ), (1 / 196 : ℚ),
  (1 / 198 : ℚ),
]
def B200 : ℚ := (711118419473773 / 1000000000000000 : ℚ)

def incX (i : ℕ) : List (ℕ × ℚ) := incL.getD i []
def WXat (i : ℕ) : ℚ := WX.getD i 0
def zAtX (i : ℕ) : ℚ := (zL.filter (fun q => q.1 = i)).map Prod.snd |>.foldl (· + ·) 0
def nodeSumX (i : ℕ) : ℚ := ((incX i).map Prod.snd).sum + zAtX i
def greedyX : List ℕ := [0, 1, 2, 3, 4, 7, 8, 9, 11, 13, 14, 17, 21, 22, 24, 25, 30, 32, 34, 35, 36, 37, 38, 40]

/-- PER-NODE CERTIFICATE for every node of the X=200 instance. -/
lemma node_cert_X (i : ℕ) (hi : i < incL.length) : WXat i ≤ nodeSumX i := by
  have : i < 43 := by simpa [incL] using hi
  interval_cases i
  all_goals simp [nodeSumX, incX, incL, zAtX, zL, WX, WXat]
  all_goals norm_num

/-- the mass bound for the greedy set (computable rationals) -/
lemma greedy_mass : (greedyX.map nodeSumX).sum ≤ B200 := by
  simp [greedyX, nodeSumX, incX, incL, zAtX, zL, B200]
  norm_num

/-- sum-monotone step (t242's map_sum_le, local copy) -/
private lemma map_sum_le (f g : ℕ → ℚ) (S : List ℕ)
    (h : ∀ i ∈ S, f i ≤ g i) : (S.map f).sum ≤ (S.map g).sum := by
  induction S with
  | nil => simp
  | cons i S' ih =>
      simp only [List.map_cons, List.sum_cons]
      have hi : f i ≤ g i := h i List.mem_cons_self
      have hr : (S'.map f).sum ≤ (S'.map g).sum := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
      linarith

/-- THE INSTANTIATED THEOREM: the greedy independent set of the X=200 instance has
summed rational weight at most Btilde, through the structural chain. -/
theorem instant_greedy : (greedyX.map WXat).sum ≤ B200 := by
  have hbound : ∀ i ∈ greedyX, i < incL.length := by decide
  have h1 : (greedyX.map WXat).sum ≤ (greedyX.map nodeSumX).sum :=
    map_sum_le WXat nodeSumX greedyX (fun i hi => node_cert_X i (hbound i hi))
  linarith [greedy_mass, h1]

end OMA.A254576InstantX200


namespace OMA.A254576InstantX200b
open OMA.A254576BridgeMass
/- X=200 instantiation, MERGED form (t246/t247): node duals folded into the dual list
as virtual indices (edge duals 0..E-1, then node duals at E+zpos), so each node's
incidence list carries its own z-entry and listed_mass covers edge AND node mass at
once - the z-side budget lemma is not needed. t247 fixes: node_cert_M dropped (its
43-case interval_cases timed out on the enlarged lists and instant_all does not need
it), the sum-monotonicity step hoisted into a standalone lemma (the t242
induction-in-context trap), and the pair consistency moved into a hypothesis of the
theorem, where it belongs with hPnd/hPbd/hrel. -/
def D200 : List ℚ := [
  (16469038209169 / 1000000000000000 : ℚ), (18472906404941 / 1000000000000000 : ℚ), (55970462898303 / 500000000000000 : ℚ), (21739130435783 / 1000000000000000 : ℚ), (9796806967619 / 1000000000000000 : ℚ), (3448275862269 / 200000000000000 : ℚ),
  (3787878788129 / 250000000000000 : ℚ), (2857142857343 / 200000000000000 : ℚ), (12820512821513 / 1000000000000000 : ℚ), (3085512783339 / 500000000000000 : ℚ), (15832235397703 / 250000000000000 : ℚ), (2450980392407 / 250000000000000 : ℚ),
  (9433962265151 / 1000000000000000 : ℚ), (2232142857393 / 250000000000000 : ℚ), (1984126984377 / 250000000000000 : ℚ), (1923076923327 / 250000000000000 : ℚ), (7352941177471 / 1000000000000000 : ℚ), (1449275362519 / 200000000000000 : ℚ),
  (6756756757757 / 1000000000000000 : ℚ), (6410256411257 / 1000000000000000 : ℚ), (6024096386543 / 1000000000000000 : ℚ), (5813953489373 / 1000000000000000 : ℚ), (561797752909 / 100000000000000 : ℚ), (5263157895737 / 1000000000000000 : ℚ),
  (5102040817327 / 1000000000000000 : ℚ), (2525252525753 / 500000000000000 : ℚ), (46613449444639 / 1000000000000000 : ℚ), (22671568627951 / 500000000000000 : ℚ), (50292397661819 / 1000000000000000 : ℚ), (16666666667167 / 500000000000000 : ℚ),
  (10510510511011 / 500000000000000 : ℚ), (18828974435323 / 1000000000000000 : ℚ), (16666666667667 / 1000000000000000 : ℚ), (13888888889889 / 1000000000000000 : ℚ), (10416666667667 / 1000000000000000 : ℚ), (10000000001001 / 1000000000000000 : ℚ),
  (462962963013 / 50000000000000 : ℚ), (6666666667667 / 1000000000000000 : ℚ), (6172839507173 / 1000000000000000 : ℚ), (1388888889139 / 250000000000000 : ℚ), (2604166667167 / 500000000000000 : ℚ),
]
def incM : List (List (ℕ × ℚ)) := [
  [(1, (18472906404941 / 1000000000000000 : ℚ)), (2, (55970462898303 / 500000000000000 : ℚ)), (7, (2857142857343 / 200000000000000 : ℚ)), (13, (2232142857393 / 250000000000000 : ℚ)), (14, (1984126984377 / 250000000000000 : ℚ)), (24, (5102040817327 / 1000000000000000 : ℚ))], [(0, (16469038209169 / 1000000000000000 : ℚ)), (6, (3787878788129 / 250000000000000 : ℚ)), (10, (15832235397703 / 250000000000000 : ℚ)), (25, (2525252525753 / 500000000000000 : ℚ))], [(4, (9796806967619 / 1000000000000000 : ℚ)), (8, (12820512821513 / 1000000000000000 : ℚ)), (15, (1923076923327 / 250000000000000 : ℚ)), (19, (6410256411257 / 1000000000000000 : ℚ)), (26, (46613449444639 / 1000000000000000 : ℚ))],
  [(11, (2450980392407 / 250000000000000 : ℚ)), (16, (7352941177471 / 1000000000000000 : ℚ)), (27, (22671568627951 / 500000000000000 : ℚ))], [(23, (5263157895737 / 1000000000000000 : ℚ)), (28, (50292397661819 / 1000000000000000 : ℚ))], [(0, (16469038209169 / 1000000000000000 : ℚ)), (3, (21739130435783 / 1000000000000000 : ℚ)), (17, (1449275362519 / 200000000000000 : ℚ))],
  [(1, (18472906404941 / 1000000000000000 : ℚ)), (5, (3448275862269 / 200000000000000 : ℚ))], [(29, (16666666667167 / 500000000000000 : ℚ))], [(18, (6756756757757 / 1000000000000000 : ℚ)), (30, (10510510511011 / 500000000000000 : ℚ))],
  [(9, (3085512783339 / 500000000000000 : ℚ)), (31, (18828974435323 / 1000000000000000 : ℚ))], [(2, (55970462898303 / 500000000000000 : ℚ)), (21, (5813953489373 / 1000000000000000 : ℚ))], [(3, (21739130435783 / 1000000000000000 : ℚ))],
  [(4, (9796806967619 / 1000000000000000 : ℚ)), (12, (9433962265151 / 1000000000000000 : ℚ))], [(5, (3448275862269 / 200000000000000 : ℚ))], [(32, (16666666667667 / 1000000000000000 : ℚ))],
  [(6, (3787878788129 / 250000000000000 : ℚ))], [(7, (2857142857343 / 200000000000000 : ℚ))], [(33, (13888888889889 / 1000000000000000 : ℚ))],
  [(8, (12820512821513 / 1000000000000000 : ℚ))], [(9, (3085512783339 / 500000000000000 : ℚ)), (20, (6024096386543 / 1000000000000000 : ℚ))], [(10, (15832235397703 / 250000000000000 : ℚ)), (22, (561797752909 / 100000000000000 : ℚ))],
  [(34, (10416666667667 / 1000000000000000 : ℚ))], [(35, (10000000001001 / 1000000000000000 : ℚ))], [(11, (2450980392407 / 250000000000000 : ℚ))],
  [(12, (9433962265151 / 1000000000000000 : ℚ))], [(36, (462962963013 / 50000000000000 : ℚ))], [(13, (2232142857393 / 250000000000000 : ℚ))],
  [(14, (1984126984377 / 250000000000000 : ℚ))], [(15, (1923076923327 / 250000000000000 : ℚ))], [(16, (7352941177471 / 1000000000000000 : ℚ))],
  [(17, (1449275362519 / 200000000000000 : ℚ))], [(18, (6756756757757 / 1000000000000000 : ℚ))], [(37, (6666666667667 / 1000000000000000 : ℚ))],
  [(19, (6410256411257 / 1000000000000000 : ℚ))], [(38, (6172839507173 / 1000000000000000 : ℚ))], [(20, (6024096386543 / 1000000000000000 : ℚ))],
  [(21, (5813953489373 / 1000000000000000 : ℚ))], [(22, (561797752909 / 100000000000000 : ℚ))], [(39, (1388888889139 / 250000000000000 : ℚ))],
  [(23, (5263157895737 / 1000000000000000 : ℚ))], [(40, (2604166667167 / 500000000000000 : ℚ))], [(24, (5102040817327 / 1000000000000000 : ℚ))],
  [(25, (2525252525753 / 500000000000000 : ℚ))],
]
def WX2 : List ℚ := [
  (1 / 6 : ℚ), (1 / 10 : ℚ), (1 / 12 : ℚ), (1 / 16 : ℚ), (1 / 18 : ℚ), (1 / 22 : ℚ),
  (1 / 28 : ℚ), (1 / 30 : ℚ), (1 / 36 : ℚ), (1 / 40 : ℚ), (1 / 42 : ℚ), (1 / 46 : ℚ),
  (1 / 52 : ℚ), (1 / 58 : ℚ), (1 / 60 : ℚ), (1 / 66 : ℚ), (1 / 70 : ℚ), (1 / 72 : ℚ),
  (1 / 78 : ℚ), (1 / 82 : ℚ), (1 / 88 : ℚ), (1 / 96 : ℚ), (1 / 100 : ℚ), (1 / 102 : ℚ),
  (1 / 106 : ℚ), (1 / 108 : ℚ), (1 / 112 : ℚ), (1 / 126 : ℚ), (1 / 130 : ℚ), (1 / 136 : ℚ),
  (1 / 138 : ℚ), (1 / 148 : ℚ), (1 / 150 : ℚ), (1 / 156 : ℚ), (1 / 162 : ℚ), (1 / 166 : ℚ),
  (1 / 172 : ℚ), (1 / 178 : ℚ), (1 / 180 : ℚ), (1 / 190 : ℚ), (1 / 192 : ℚ), (1 / 196 : ℚ),
  (1 / 198 : ℚ),
]
def B200b : ℚ := (711118419473773 / 1000000000000000 : ℚ)
def incMAt (i : ℕ) : List (ℕ × ℚ) := incM.getD i []
def WX2at (i : ℕ) : ℚ := WX2.getD i 0
def nodeSumM (i : ℕ) : ℚ := ((incMAt i).map Prod.snd).sum
lemma Dnonneg : ∀ k < D200.length, 0 ≤ D200.getD k 0 := by
  intro k hk
  have : k < 41 := by simpa [D200] using hk
  interval_cases k
  all_goals simp [D200]
  all_goals norm_num
lemma Dsum : D200.sum = B200b := by
  simp [D200, B200b]
  norm_num
/-- sum-monotonicity, hoisted standalone (t247): no hypothesis mentioning S in scope,
so the induction cannot pick one up. -/
lemma map_sum_le2 (f g : ℕ → ℚ) (S : List ℕ) (h : ∀ i ∈ S, f i ≤ g i) :
    (S.map f).sum ≤ (S.map g).sum := by
  induction S with
  | nil => simp
  | cons i S' ih =>
      simp only [List.map_cons, List.sum_cons]
      have hi : f i ≤ g i := h i List.mem_cons_self
      have hr := ih (fun j hj => h j (List.mem_cons_of_mem i hj))
      linarith
/-- THE GENERAL INSTANTIATED THEOREM at X=200. For any node list S with a collected
pair list P such that: P's pairs come from the nodes of S (hPmem), P's value sum is
the summed node bounds (hrel), P's values are the duals at their indices (hconsP),
the edge indices in P are DISTINCT (hPnd - this is exactly L1 independence over the
emitted edge list) and in range (hPbd), and every node's weight is covered by its
merged incidence sum (hnode) - the summed weights are at most Btilde. -/
theorem instant_all (S : List ℕ) (P : List (ℕ × ℚ)) (nodeSum : ℕ → ℚ)
    (hPmem : ∀ kv ∈ P, ∃ i ∈ S, kv ∈ incMAt i)
    (hrel : (P.map Prod.snd).sum = (S.map nodeSum).sum)
    (hconsP : ∀ kv ∈ P, kv.2 = D200.getD kv.1 0)
    (hPnd : (P.map Prod.fst).Nodup)
    (hPbd : ∀ k ∈ P.map Prod.fst, k < D200.length)
    (hnode : ∀ i ∈ S, WX2at i ≤ nodeSum i) :
    (S.map WX2at).sum ≤ B200b := by
  have h1 : (S.map WX2at).sum ≤ (S.map nodeSum).sum :=
    map_sum_le2 WX2at nodeSum S hnode
  have h2 : (S.map nodeSum).sum ≤ D200.sum :=
    listed_mass D200 P nodeSum S Dnonneg hconsP hPnd hPbd hrel
  linarith [Dsum, h1, h2]
end OMA.A254576InstantX200b



namespace OMA.A254576CertSoundT248
/- INSTANCE SOUNDNESS (t248): before the emitted X=200 certificate can kill a leaf,
the data itself must say what it claims. These lemmas certify it on the concrete
lists: every node index names a prime >= 7, every emitted edge is a genuine
divisibility r | s-1 between the primes it names, and there are no self-loops.
(Completeness of the edge list is NOT needed: the L1 argument only uses that an
edge implies divisibility.) t248b: norm_num rather than decide (recursion depth on
43 primality checks) and getD rather than a dependent get (free variables). -/

def PX : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199]
def E200 : List (ℕ × ℕ) := [(1, 5), (0, 6), (0, 10), (5, 11), (2, 12), (6, 13), (1, 15), (0, 16), (2, 18), (9, 19), (1, 20), (3, 23), (12, 24), (0, 26), (0, 27), (2, 28), (3, 29), (5, 30), (8, 31), (2, 33), (19, 35), (10, 36), (20, 37), (4, 39), (0, 41), (1, 42)]

set_option maxRecDepth 4000 in
lemma node_prime (i : ℕ) (hi : i < PX.length) : Nat.Prime (PX.getD i 0) := by
  have : i < 43 := by simpa [PX] using hi
  interval_cases i
  all_goals simp [PX]
  all_goals norm_num

set_option maxRecDepth 4000 in
lemma node_ge7 (i : ℕ) (hi : i < PX.length) : 7 ≤ PX.getD i 0 := by
  have : i < 43 := by simpa [PX] using hi
  interval_cases i
  all_goals simp [PX]
  all_goals norm_num

set_option maxRecDepth 4000 in
/-- every emitted edge is a genuine divisibility between the primes it names -/
lemma edge_dvd (k : ℕ) (hk : k < E200.length) :
    PX.getD ((E200.getD k (0, 0))).1 0 ∣ PX.getD ((E200.getD k (0, 0))).2 0 - 1 := by
  have : k < 26 := by simpa [E200] using hk
  interval_cases k
  all_goals simp [E200, PX]
  all_goals norm_num

/-- no self-loops in the conflict graph -/
lemma edge_ne (k : ℕ) (hk : k < E200.length) :
    (E200.getD k (0, 0)).1 ≠ (E200.getD k (0, 0)).2 := by
  have : k < 26 := by simpa [E200] using hk
  interval_cases k
  all_goals simp [E200]
  all_goals norm_num

end OMA.A254576CertSoundT248


namespace OMA.A254576ApplyT249
open OMA.A254576InstantX200b
/- APPLICATION-SITE ASSEMBLY (t249): instant_all wants hPnd, the Nodup of the
collected edge indices. This file is the assembly step from the combinatorial fact
L1 independence gives - no edge is shared by two distinct nodes of S - to that
Nodup, over an arbitrary node list S. (List.bind/List.join do not exist in this
toolchain, so the collector is a foldr with append.) -/

def collectM (S : List ℕ) : List (ℕ × ℚ) := S.foldr (fun i acc => incMAt i ++ acc) []

lemma collectM_cons (i : ℕ) (S : List ℕ) : collectM (i :: S) = incMAt i ++ collectM S := by
  simp [collectM]

/-- membership in the collected index list -/
lemma mem_collectM {k : ℕ} {S : List ℕ} :
    k ∈ (collectM S).map Prod.fst ↔ ∃ i ∈ S, k ∈ (incMAt i).map Prod.fst := by
  induction S with
  | nil => simp [collectM]
  | cons i S' ih =>
      rw [collectM_cons, List.map_append, List.mem_append, ih]
      constructor
      · rintro (h | h)
        · exact ⟨i, List.mem_cons_self, h⟩
        · obtain ⟨j, hj, hj'⟩ := h
          exact ⟨j, List.mem_cons_of_mem i hj, hj'⟩
      · rintro ⟨j, hj, hj'⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Or.inl hj'
        · exact Or.inr ⟨j, hj, hj'⟩

/-- THE ASSEMBLY: per-node Nodup plus no shared edge between distinct nodes gives
Nodup of the whole collected index list - which is exactly instant_all's hPnd. -/
lemma collect_nodup (S : List ℕ) (hSn : S.Nodup)
    (hnd : ∀ i ∈ S, ((incMAt i).map Prod.fst).Nodup)
    (hshared : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ k₁ ∈ (incMAt i).map Prod.fst, ∀ k₂ ∈ (incMAt j).map Prod.fst, k₁ ≠ k₂) :
    ((collectM S).map Prod.fst).Nodup := by
  induction S with
  | nil => simp [collectM]
  | cons i S' ih =>
    have hSn' : S'.Nodup := by
      have := List.nodup_cons.mp hSn
      exact this.2
    have hin : i ∉ S' := (List.nodup_cons.mp hSn).1
    have hih : ((collectM S').map Prod.fst).Nodup :=
      ih hSn' (fun j hj => hnd j (List.mem_cons_of_mem i hj))
        (fun j hj k hk hne k₁ hk₁ k₂ hk₂ =>
          hshared j (List.mem_cons_of_mem i hj) k (List.mem_cons_of_mem i hk) hne k₁ hk₁ k₂ hk₂)
    rw [collectM_cons, List.map_append, List.nodup_append]
    refine ⟨hnd i List.mem_cons_self, hih, ?_⟩
    intro a ha b hb
    rw [mem_collectM] at hb
    obtain ⟨j, hj, hj'⟩ := hb
    have hij : i ≠ j := fun he => hin (he ▸ hj)
    exact hshared i List.mem_cons_self j (List.mem_cons_of_mem i hj) hij a ha b hj'

end OMA.A254576ApplyT249


namespace OMA.A254576CharT250
open OMA.A254576CertSoundT248 OMA.A254576InstantX200b
/- INCIDENCE-MEMBERSHIP CHARACTERISATION (t250): the last link between the emitted
certificate data and L1 independence. 'node i lists edge k' must mean 'the emitted
edge k names i as an endpoint' - with that, pairwise_no_dvd_pred at the leaf gives
hshared, collect_nodup (t249) gives hPnd, and instant_all applies. -/

/-- THE CHARACTERISATION, as a bounded statement over the concrete lists -/
lemma incMem_char :
    ∀ i ∈ List.range 43, ∀ k ∈ List.range 26,
      (k ∈ (incMAt i).map Prod.fst ↔
        (E200.getD k (0, 0)).1 = i ∨ (E200.getD k (0, 0)).2 = i) := by
  decide

end OMA.A254576CharT250


namespace OMA.A254576SharedT251
open OMA.A254576CertSoundT248 OMA.A254576InstantX200b OMA.A254576CharT250
/- SHARED-EDGE ELIMINATION (t251): the derivation that closes the bridge. With the
incidence characterisation (t250), the edge soundness fact (t248) and the leaf's L1
hypothesis, two distinct nodes of S cannot list the same edge - an edge listed by
both names both as endpoints, hence is a divisibility between their primes,
contradicting L1. collect_nodup (t249) then yields instant_all's hPnd. -/

/-- Two DISTINCT nodes sharing an index forces a REAL edge index: the virtual
node-dual indices (26 + zpos) are node-specific, so a shared index must be an
edge. Bounded, by decide (t251: the naive "every incidence index < 26" is FALSE -
the merged lists carry virtual indices up to 40). -/
lemma sharedImpliesEdge :
    ∀ i ∈ List.range 43, ∀ j ∈ List.range 43, i ≠ j →
      ∀ k₁ ∈ (incMAt i).map Prod.fst, ∀ k₂ ∈ (incMAt j).map Prod.fst,
        k₁ = k₂ → k₁ < 26 := by
  decide

/-- convert the bounded characterisation to the implication form -/
lemma incMem_char' (i k : ℕ) (hi : i < 43) (hk : k < 26) :
    (k ∈ (incMAt i).map Prod.fst ↔
      (E200.getD k (0, 0)).1 = i ∨ (E200.getD k (0, 0)).2 = i) :=
  (incMem_char i (List.mem_range.mpr hi) k (List.mem_range.mpr hk))

/-- THE DERIVATION: L1 independence => no edge shared by two distinct nodes. -/
lemma shared_of_L1 (S : List ℕ) (hS : ∀ i ∈ S, i < 43)
    (hL1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ PX.getD i 0 ∣ PX.getD j 0 - 1)
    (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j)
    (k₁ : ℕ) (hk₁ : k₁ ∈ (incMAt i).map Prod.fst)
    (k₂ : ℕ) (hk₂ : k₂ ∈ (incMAt j).map Prod.fst) (heq : k₁ = k₂) : False := by
  rw [← heq] at hk₂
  have hk26 : k₁ < 26 :=
    sharedImpliesEdge i (List.mem_range.mpr (hS i hi)) j (List.mem_range.mpr (hS j hj))
      hne k₁ hk₁ k₁ hk₂ rfl
  have hi' : i < 43 := hS i hi
  have hj' : j < 43 := hS j hj
  have hci := (incMem_char' i k₁ hi' hk26).mp hk₁
  have hcj := (incMem_char' j k₁ hj' hk26).mp hk₂
  have hElen : E200.length = 26 := by rfl
  have hdvd : PX.getD ((E200.getD k₁ (0, 0)).1) 0 ∣ PX.getD ((E200.getD k₁ (0, 0)).2) 0 - 1 :=
    edge_dvd k₁ (by omega)
  rcases hci with h1 | h1 <;> rcases hcj with h2 | h2
  · exact absurd (h1.symm.trans h2) hne
  · exact hL1 i hi j hj hne (by rw [← h1, ← h2]; exact hdvd)
  · exact hL1 j hj i hi (Ne.symm hne) (by rw [← h2, ← h1]; exact hdvd)
  · exact absurd (h1.symm.trans h2) hne

/-- hshared, the hypothesis collect_nodup needs, assembled from L1. -/
lemma hshared_of_L1 (S : List ℕ) (hS : ∀ i ∈ S, i < 43)
    (hL1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ PX.getD i 0 ∣ PX.getD j 0 - 1) :
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ k₁ ∈ (incMAt i).map Prod.fst, ∀ k₂ ∈ (incMAt j).map Prod.fst, k₁ ≠ k₂ := by
  intro i hi j hj hne k₁ hk₁ k₂ hk₂ heq
  exact shared_of_L1 S hS hL1 i j hi hj hne k₁ hk₁ k₂ hk₂ heq

end OMA.A254576SharedT251


namespace OMA.A254576BoundT252
open OMA.A254576BridgeMass OMA.A254576InstantX200b OMA.A254576CertSoundT248
     OMA.A254576ApplyT249 OMA.A254576CharT250 OMA.A254576SharedT251
/- APPLICATION-SITE PLUMBING (t252) and THE THEOREM IT DELIVERS:

    bound_at_X200 : every L1-independent set of node indices of the X=200 instance
                    has summed rational weight at most Btilde = 0.711118419473773.

L1-independent means: no two distinct nodes of S name primes r, s with r | s - 1,
which is exactly what pairwise_no_dvd_pred gives for the prime factors of a putative
solution. The bounded data facts are discharged by decide; the assembly is
collect_nodup + listed_mass + instant_all's chain. -/

/-- data fact: each node's incidence index list is Nodup -/
lemma nodeNodup : ∀ i ∈ List.range 43, ((incMAt i).map Prod.fst).Nodup := by
  decide

/-- data fact: every incidence index is a valid position in the merged dual list -/
lemma idxBoundAll : ∀ i ∈ List.range 43, ∀ k ∈ (incMAt i).map Prod.fst, k < 41 := by
  decide

lemma mem_collectM_pair {kv : ℕ × ℚ} {S : List ℕ} :
    kv ∈ collectM S ↔ ∃ i ∈ S, kv ∈ incMAt i := by
  induction S with
  | nil => simp [collectM]
  | cons i S' ih =>
      simp only [collectM_cons, List.mem_append, ih]
      constructor
      · rintro (h | h)
        · exact ⟨i, List.mem_cons_self, h⟩
        · obtain ⟨j, hj, hj'⟩ := h
          exact ⟨j, List.mem_cons_of_mem i hj, hj'⟩
      · rintro ⟨j, hj, hj'⟩
        rcases List.mem_cons.mp hj with rfl | hj
        · exact Or.inl hj'
        · exact Or.inr ⟨j, hj, hj'⟩

/-- data fact (t253): each node's incidence index list is Nodup -/
lemma nodeNodup2 : ∀ i ∈ List.range 43, ((incMAt i).map Prod.fst).Nodup := by
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- data fact (t253): every incidence pair's value is the merged dual at its index.
Per node by interval_cases; the membership disjunction is consumed by
List.forall-type reasoning through simp + norm_num on the concrete pairs. -/
lemma consM : ∀ i ∈ List.range 43, ∀ kv ∈ incMAt i, kv.2 = D200.getD kv.1 0 := by
  intro i hi kv hkv
  have : i < 43 := List.mem_range.mp hi
  interval_cases i
  all_goals simp [incMAt, incM] at hkv
  all_goals rcases hkv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [D200] <;> norm_num

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- data fact (t253): the per-node certificate on the merged data. -/
lemma nodeCert2 : ∀ i ∈ List.range 43, WX2at i ≤ nodeSumM i := by
  intro i hi
  have : i < 43 := List.mem_range.mp hi
  interval_cases i
  all_goals simp [WX2at, WX2, nodeSumM, incMAt, incM, D200]
  all_goals norm_num

/-- the collected value sum equals the summed node bounds -/
lemma collectM_sum (S : List ℕ) :
    ((collectM S).map Prod.snd).sum = (S.map (fun i => ((incMAt i).map Prod.snd).sum)).sum := by
  induction S with
  | nil => simp [collectM]
  | cons i S' ih =>
      simp only [collectM_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons]
      linarith [ih]

/-- THE THEOREM: every L1-independent set of node indices is bounded by Btilde. -/
theorem bound_at_X200 (S : List ℕ) (hSn : S.Nodup) (hS : ∀ i ∈ S, i < 43)
    (hL1 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ PX.getD i 0 ∣ PX.getD j 0 - 1)
:
    (S.map WX2at).sum ≤ B200b := by
  have h1 : (S.map WX2at).sum ≤ (S.map nodeSumM).sum :=
    map_sum_le2 WX2at nodeSumM S (fun i hi => nodeCert2 i (List.mem_range.mpr (hS i hi)))
  have hnd : ∀ i ∈ S, ((incMAt i).map Prod.fst).Nodup :=
    fun i hi => nodeNodup i (List.mem_range.mpr (hS i hi))
  have hsh : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ k₁ ∈ (incMAt i).map Prod.fst, ∀ k₂ ∈ (incMAt j).map Prod.fst, k₁ ≠ k₂ :=
    fun i hi j hj hne k₁ hk₁ k₂ hk₂ heq =>
      shared_of_L1 S hS hL1 i j hi hj hne k₁ hk₁ k₂ hk₂ heq
  have hpnd : ((collectM S).map Prod.fst).Nodup := collect_nodup S hSn hnd hsh
  have hpbd : ∀ k ∈ (collectM S).map Prod.fst, k < D200.length := by
    intro k hk
    have hdl : D200.length = 41 := by rfl
    obtain ⟨i, hi, hki⟩ := (mem_collectM.mp hk)
    have := idxBoundAll i (List.mem_range.mpr (hS i hi)) k hki
    omega
  have hconsP : ∀ kv ∈ collectM S, kv.2 = D200.getD kv.1 0 := by
    intro kv hkv
    obtain ⟨i, hi, hki⟩ := (mem_collectM_pair.mp hkv)
    exact consM i (List.mem_range.mpr (hS i hi)) kv hki
  have h2 : (S.map nodeSumM).sum ≤ D200.sum :=
    listed_mass D200 (collectM S) nodeSumM S Dnonneg hconsP hpnd hpbd (collectM_sum S)
  linarith [Dsum, h1, h2]

end OMA.A254576BoundT252


/-!
# t254/t255: the APPLICATION SITE - the X=200 large-factor gate, in the kernel.

`bound_at_X200` (t253) bounds the summed node weight of every L1-independent set of
node indices of the X=200 instance by Btilde = 0.711118419473773. This file maps a
putative solution's prime factors to those indices and derives the contradiction:

  * every prime factor q of n lies in [7, 199]  ->  q = PX[i] for a unique i < 43,
  * the index set S = { i < 43 : PX[i] | n } is L1-independent (pairwise_no_dvd_pred),
  * so  sum_{q | n} 1/(q-1) = sum_{i in S} WX2at i <= Btilde,
  * but the equation n+1 = 3*phi(n) forces
        sum_{q | n} log(q/(q-1)) = log(3n/(n+1)) >= log 3 - 1/n >= log 3 - 1/16807,
    while log(q/(q-1)) <= 1/(q-1) gives  log(3n/(n+1)) <= Btilde,
  * and log 3 - 1/16807 > 1.09855 > 0.71112 = Btilde  (Real.log_three_gt_d9).

Hence no solution has all prime factors < 200: every candidate n has a prime factor
q >= 200. (The external t229 artifact pushed this to 3e6; the kernel gate here is the
X=200 instance of the same bridge, and the application machinery is X-agnostic.)
-/

namespace OMA.A254576ApplyT254
open OMA.A254576BridgeMass OMA.A254576InstantX200b OMA.A254576CertSoundT248
     OMA.A254576BoundT252
open Finset

private lemma PX_length : PX.length = 43 := rfl

/-- the node weight of the X=200 instance is 1/(prime - 1) -/
lemma WX2at_eq (i : ℕ) (hi : i < 43) :
    WX2at i = (1 : ℚ) / ((PX.getD i 0 : ℚ) - 1) := by
  set_option maxRecDepth 20000 in
  set_option maxHeartbeats 4000000 in
  interval_cases i
  all_goals simp [WX2at, WX2, PX]
  all_goals norm_num

/-- PX names distinct primes, so the index map is injective -/
lemma PX_inj : ∀ i ∈ List.range 43, ∀ j ∈ List.range 43,
    PX.getD i 0 = PX.getD j 0 → i = j := by decide

/-- every prime in [7, 199] is named by PX -/
lemma mem_PX (q : ℕ) (h7 : 7 ≤ q) (hlt : q < 200) (hq : Nat.Prime q) : q ∈ PX := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 8000000 in
  have : ∀ q ∈ Finset.Ico 7 200, Nat.Prime q → q ∈ PX := by decide
  exact this q (Finset.mem_Ico.mpr ⟨h7, hlt⟩) hq

/-- totient = product of (p - 1) over the prime factors, for squarefree n -/
lemma totient_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

/-- the node indices of a set of primes below 200 -/
def idxSet (PF : Finset ℕ) : Finset ℕ :=
  Finset.filter (fun i => PX.getD i 0 ∈ PF) (Finset.range 43)

/-- THE BRIDGE APPLICATION: the summed 1/(q-1) over any L1-independent set of primes
    in [7, 199] is at most Btilde. -/
lemma sum_le_Btilde (PF : Finset ℕ) (hPF : ∀ q ∈ PF, 7 ≤ q ∧ q < 200)
    (hprime : ∀ q ∈ PF, Nat.Prime q)
    (hL1 : ∀ p ∈ PF, ∀ q ∈ PF, p ≠ q → ¬ p ∣ q - 1) :
    ∑ q ∈ PF, (1 / ((q : ℚ) - 1)) ≤ B200b := by
  have hSn : (idxSet PF).toList.Nodup := Finset.nodup_toList _
  have hSrange : ∀ i ∈ (idxSet PF).toList, i < 43 := by
    intro i hi
    exact Finset.mem_range.mp ((Finset.mem_filter.mp (Finset.mem_toList.mp hi)).1)
  have hL1' : ∀ i ∈ (idxSet PF).toList, ∀ j ∈ (idxSet PF).toList, i ≠ j →
      ¬ PX.getD i 0 ∣ PX.getD j 0 - 1 := by
    intro i hi j hj hne
    have hi' : i ∈ idxSet PF := Finset.mem_toList.mp hi
    have hj' : j ∈ idxSet PF := Finset.mem_toList.mp hj
    have hiPF : PX.getD i 0 ∈ PF := (Finset.mem_filter.mp hi').2
    have hjPF : PX.getD j 0 ∈ PF := (Finset.mem_filter.mp hj').2
    have hiNe : PX.getD i 0 ≠ PX.getD j 0 := by
      intro h
      apply hne
      exact PX_inj i (List.mem_range.mpr (Finset.mem_range.mp ((Finset.mem_filter.mp hi').1)))
        j (List.mem_range.mpr (Finset.mem_range.mp ((Finset.mem_filter.mp hj').1))) h
    exact hL1 _ hiPF _ hjPF hiNe
  have hbound := bound_at_X200 (idxSet PF).toList hSn hSrange hL1'
  have hsum : ((idxSet PF).toList.map WX2at).sum = ∑ i ∈ idxSet PF, WX2at i := by
    rw [← List.sum_toFinset WX2at (Finset.nodup_toList _), Finset.toList_toFinset]
  rw [hsum] at hbound
  have hbij : ∑ i ∈ idxSet PF, WX2at i = ∑ q ∈ PF, (1 / ((q : ℚ) - 1)) := by
    apply Finset.sum_bij (fun (i : ℕ) _ => PX.getD i 0)
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro i hi j hj h
      exact PX_inj i (List.mem_range.mpr (Finset.mem_range.mp ((Finset.mem_filter.mp hi).1)))
        j (List.mem_range.mpr (Finset.mem_range.mp ((Finset.mem_filter.mp hj).1))) h
    · intro q hq
      have hq7 : 7 ≤ q := (hPF q hq).1
      have hlt : q < 200 := (hPF q hq).2
      have hqprime : Nat.Prime q := hprime q hq
      have hqPX : q ∈ PX := mem_PX q hq7 hlt hqprime
      obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hqPX
      have hi43 : i < 43 := by rw [← PX_length]; exact hi_lt
      have hgetD : PX.getD i 0 = q := by
        rw [List.getD_eq_getElem PX 0 hi_lt, hi_eq]
      refine ⟨i, ?_, hgetD⟩
      rw [idxSet, Finset.mem_filter, Finset.mem_range]
      exact ⟨hi43, by rw [hgetD]; exact hq⟩
    · intro i hi
      exact WX2at_eq i (Finset.mem_range.mp ((Finset.mem_filter.mp hi).1))
  rw [hbij] at hbound
  exact hbound

/-- prod (q - 1) over prime factors, cast to R, equals the totient -/
lemma prod_pred_cast (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n)
    (h7 : ∀ q ∈ n.primeFactors, 7 ≤ q) :
    ∏ q ∈ n.primeFactors, ((q : ℝ) - 1) = (n.totient : ℝ) := by
  have hcast : ∀ q ∈ n.primeFactors, ((q : ℝ) - 1) = ((q - 1 : ℕ) : ℝ) := by
    intro q hq
    have h1 : 1 ≤ q := by have := h7 q hq; omega
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [Finset.prod_congr rfl hcast]
  have h2 : (n.totient : ℝ) = ∏ q ∈ n.primeFactors, ((q - 1 : ℕ) : ℝ) := by
    have := totient_eq_prod_pred n hn0 hsq
    have := congrArg (fun x : ℕ => (x : ℝ)) this
    simpa [map_prod] using this
  linarith

/-- THE KILL: no putative solution has every prime factor below 200. -/
theorem kill_all_below_200 (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n)
    (heq : n + 1 = 3 * n.totient)
    (h7 : ∀ q ∈ n.primeFactors, 7 ≤ q)
    (hlt : ∀ q ∈ n.primeFactors, q < 200)
    (hl1 : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → ¬ p ∣ q - 1)
    (hbig : 16807 ≤ n) : False := by
  -- the prime-factor sum bound (Q), from the bridge
  have hPF : ∀ q ∈ n.primeFactors, 7 ≤ q ∧ q < 200 := fun q hq => ⟨h7 q hq, hlt q hq⟩
  have hsumQ : ∑ q ∈ n.primeFactors, (1 / ((q : ℚ) - 1)) ≤ B200b :=
    sum_le_Btilde n.primeFactors hPF (fun q hq => Nat.prime_of_mem_primeFactors hq) hl1
  -- cast the bound to R
  have hsumR : ∑ q ∈ n.primeFactors, (1 / ((q : ℝ) - 1)) ≤ (B200b : ℝ) := by
    have hcast : ∑ q ∈ n.primeFactors, (1 / ((q : ℝ) - 1))
        = (Rat.cast (∑ q ∈ n.primeFactors, (1 / ((q : ℚ) - 1))) : ℝ) := by
      push_cast
      rfl
    rw [hcast]
    exact_mod_cast hsumQ
  -- per-term log inequality: log(q/(q-1)) <= 1/(q-1)
  have hlogle : ∑ q ∈ n.primeFactors, Real.log ((q : ℝ) / ((q : ℝ) - 1))
      ≤ ∑ q ∈ n.primeFactors, (1 / ((q : ℝ) - 1)) := by
    apply Finset.sum_le_sum
    intro q hq
    have hq7 : 7 ≤ q := h7 q hq
    have hpos : 0 < (q : ℝ) / ((q : ℝ) - 1) := by
      apply div_pos <;> linarith [show (7 : ℝ) ≤ q by exact_mod_cast hq7]
    calc Real.log ((q : ℝ) / ((q : ℝ) - 1))
        ≤ (q : ℝ) / ((q : ℝ) - 1) - 1 := Real.log_le_sub_one_of_pos hpos
      _ = 1 / ((q : ℝ) - 1) := by
          have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith [show (7 : ℝ) ≤ q by exact_mod_cast hq7]
          field_simp
          ring
  -- the product identity: prod q/(q-1) = 3n/(n+1)
  have hprod : ∏ q ∈ n.primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) = 3 * (n : ℝ) / ((n : ℝ) + 1) := by
    have hprodq : ∏ q ∈ n.primeFactors, (q : ℝ) = (n : ℝ) := by
      have hcast : (∏ q ∈ n.primeFactors, (q : ℝ))
          = (Nat.cast (∏ q ∈ n.primeFactors, q) : ℝ) := by
        push_cast
        rfl
      rw [hcast]
      exact_mod_cast Nat.prod_primeFactors_of_squarefree hsq
    have hprodpred : ∏ q ∈ n.primeFactors, ((q : ℝ) - 1) = (n.totient : ℝ) :=
      prod_pred_cast n hn0 hsq h7
    calc ∏ q ∈ n.primeFactors, ((q : ℝ) / ((q : ℝ) - 1))
        = (∏ q ∈ n.primeFactors, (q : ℝ)) / (∏ q ∈ n.primeFactors, ((q : ℝ) - 1)) := by
            rw [Finset.prod_div_distrib]
      _ = (n : ℝ) / (n.totient : ℝ) := by rw [hprodq, hprodpred]
      _ = 3 * (n : ℝ) / ((n : ℝ) + 1) := by
          have heqR : (n : ℝ) + 1 = 3 * (n.totient : ℝ) := by exact_mod_cast heq
          have ht : (n.totient : ℝ) ≠ 0 := by
            have : (n : ℝ) + 1 ≠ 0 := by
              have : (16807 : ℝ) ≤ n := by exact_mod_cast hbig
              linarith
            linarith
          have hn1 : (n : ℝ) + 1 ≠ 0 := by
            have : (16807 : ℝ) ≤ n := by exact_mod_cast hbig
            linarith
          field_simp
          nlinarith
  -- sum of logs = log of the product = log(3n/(n+1))
  have hlogprod : ∑ q ∈ n.primeFactors, Real.log ((q : ℝ) / ((q : ℝ) - 1))
      = Real.log (3 * (n : ℝ) / ((n : ℝ) + 1)) := by
    have hne : ∀ q ∈ n.primeFactors, (q : ℝ) / ((q : ℝ) - 1) ≠ 0 := by
      intro q hq
      have hq7 : 7 ≤ q := h7 q hq
      have : 0 < (q : ℝ) / ((q : ℝ) - 1) := by
        apply div_pos <;> linarith [show (7 : ℝ) ≤ q by exact_mod_cast hq7]
      linarith
    rw [← Real.log_prod hne, hprod]
  -- threshold: log(3n/(n+1)) >= log 3 - 1/16807
  have hthresh : Real.log 3 - 1 / (16807 : ℝ) ≤ Real.log (3 * (n : ℝ) / ((n : ℝ) + 1)) := by
    have hbigR : (16807 : ℝ) ≤ n := by exact_mod_cast hbig
    have hn0R : (n : ℝ) ≠ 0 := by linarith
    have hn1R : (n : ℝ) + 1 ≠ 0 := by linarith
    have hdecomp : Real.log (3 * (n : ℝ) / ((n : ℝ) + 1))
        = Real.log 3 - Real.log (((n : ℝ) + 1) / (n : ℝ)) := by
      have h1 : (3 : ℝ) * (n : ℝ) / ((n : ℝ) + 1) = 3 * ((n : ℝ) / ((n : ℝ) + 1)) := by ring
      rw [h1, Real.log_mul (by norm_num) (div_ne_zero_iff.mpr ⟨hn0R, hn1R⟩),
        Real.log_div hn0R hn1R]
      have h2 : Real.log (((n : ℝ) + 1) / (n : ℝ)) = Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
        Real.log_div hn1R hn0R
      rw [h2]
      ring
    rw [hdecomp]
    have hlogle : Real.log (((n : ℝ) + 1) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
      have hpos : 0 < ((n : ℝ) + 1) / (n : ℝ) := by
        apply div_pos <;> linarith
      calc Real.log (((n : ℝ) + 1) / (n : ℝ))
          ≤ ((n : ℝ) + 1) / (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hpos
        _ = 1 / (n : ℝ) := by field_simp; ring
    have hinv : 1 / (n : ℝ) ≤ 1 / (16807 : ℝ) := by
      apply one_div_le_one_div_of_le <;> linarith
    linarith
  -- numerical separation: Btilde < log 3 - 1/16807
  have hnum : (B200b : ℝ) < Real.log 3 - 1 / (16807 : ℝ) := by
    have h1 : (B200b : ℝ) < (1.0986122885 : ℝ) - 1 / (16807 : ℝ) := by
      simp only [B200b]
      norm_num
    have h2 : (1.0986122885 : ℝ) - 1 / (16807 : ℝ) ≤ Real.log 3 - 1 / (16807 : ℝ) := by
      linarith [Real.log_three_gt_d9]
    linarith
  -- chain the inequalities to Btilde < Btilde
  have hchain : (B200b : ℝ) < (B200b : ℝ) := by
    calc (B200b : ℝ)
        < Real.log 3 - 1 / (16807 : ℝ) := hnum
      _ ≤ Real.log (3 * (n : ℝ) / ((n : ℝ) + 1)) := hthresh
      _ = ∑ q ∈ n.primeFactors, Real.log ((q : ℝ) / ((q : ℝ) - 1)) := hlogprod.symm
      _ ≤ ∑ q ∈ n.primeFactors, (1 / ((q : ℝ) - 1)) := hlogle
      _ ≤ (B200b : ℝ) := hsumR
  exact lt_irrefl _ hchain

/-- THE LARGE-FACTOR GATE: every putative solution has a prime factor >= 200. -/
theorem large_factor_gate (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n)
    (heq : n + 1 = 3 * n.totient)
    (h7 : ∀ q ∈ n.primeFactors, 7 ≤ q)
    (hl1 : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → ¬ p ∣ q - 1)
    (hbig : 16807 ≤ n) :
    ∃ q ∈ n.primeFactors, 200 ≤ q := by
  by_contra! h
  exact kill_all_below_200 n hn0 hsq heq h7 h hl1 hbig

end OMA.A254576ApplyT254

namespace OMA.A254576SiblingH2

open Finset

-- ===== banked n-world lemmas (verbatim copies, credited) =====
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/oeis-a254576.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)

/-- Building block: 2^card divides any product whose factors are all even. -/
lemma two_pow_dvd_prod (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, 2 ∣ f x) :
    2 ^ s.card ∣ ∏ x ∈ s, f x := by
  classical
  revert h
  refine Finset.induction_on s ?base ?step
  · intro _; simp
  · intro a s ha ih h
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ]
    have h2 : 2 ∣ f a := h a (Finset.mem_insert_self a s)
    have hrest : 2 ^ s.card ∣ ∏ x ∈ s, f x :=
      ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    obtain ⟨j, hj⟩ := h2
    obtain ⟨k, hk⟩ := hrest
    use j * k
    rw [hj, hk]
    ring

/-- Bridge: for squarefree q != 0, phi(q) = prod over prime factors of (p - 1). -/
lemma phi_eq_prod_pred (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) :
    q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
  have h1 := Nat.totient_mul_prod_primeFactors q
  rw [Nat.prod_primeFactors_of_squarefree hsq] at h1
  have h2 : q.totient * q = (∏ p ∈ q.primeFactors, (p - 1)) * q := by
    rw [Nat.mul_comm (∏ p ∈ q.primeFactors, (p - 1)) q]; exact h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) h2

/-- padicValNat 2 is additive over finite products of nonzero factors
(Finset induction - Mathlib has no padicValNat.prod). -/
lemma padicValNat_finset_prod (s : Finset ℕ) (f : ℕ → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  have : Fact (2 : ℕ).Prime := ⟨by decide⟩
  classical
  revert hf
  refine Finset.induction_on s ?base ?step
  · intro _
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact padicValNat_one_right 2
  · intro a s ha ih hf
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr (fun x hx => hf x (Finset.mem_insert_of_mem hx))),
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

/-- L3 (per-prime Giuga system, divisibility form): under q + 1 = 3*phi(q)
    with q squarefree, every prime factor r of q satisfies
    r | 3 * prod_{p in q.primeFactors, p != r} (p - 1) + 1. -/
lemma giuga_dvd (q : ℕ) (hq0 : q ≠ 0) (hsq : Squarefree q) (heq : q + 1 = 3 * q.totient)
    (r : ℕ) (hr : r ∈ q.primeFactors) :
    r ∣ 3 * ∏ p ∈ q.primeFactors.erase r, (p - 1) + 1 := by
  have hprod : ∏ p ∈ q.primeFactors, (p - 1) = (r - 1) * ∏ p ∈ q.primeFactors.erase r, (p - 1) :=
    (Finset.mul_prod_erase q.primeFactors (fun p => p - 1) hr).symm
  have hphi : q.totient = (r - 1) * ∏ p ∈ q.primeFactors.erase r, (p - 1) := by
    rw [phi_eq_prod_pred q hq0 hsq, hprod]
  have hr2 : 2 ≤ r := (Nat.prime_of_mem_primeFactors hr).two_le
  set P := ∏ p ∈ q.primeFactors.erase r, (p - 1) with hPdef
  have heq' : q + 1 = 3 * ((r - 1) * P) := by rw [heq, hphi]
  have hdist : 3 * ((r - 1) * P) = 3 * r * P - 3 * P := by
    calc 3 * ((r - 1) * P) = (3 * (r - 1)) * P := by ring
      _ = (3 * r - 3) * P := by rw [show 3 * (r - 1) = 3 * r - 3 by omega]
      _ = 3 * r * P - 3 * P := Nat.sub_mul (3 * r) 3 P
  have hsum : q + 1 + 3 * P = 3 * r * P := by omega
  have hd1 : r ∣ q := Nat.dvd_of_mem_primeFactors hr
  obtain ⟨k, hk⟩ := hd1
  have hC : r * (3 * P) = r * k + 1 + 3 * P := by
    calc r * (3 * P) = 3 * r * P := by ring
      _ = q + 1 + 3 * P := hsum.symm
      _ = r * k + 1 + 3 * P := by rw [hk]
  have hle : k ≤ 3 * P := by
    by_contra hlt
    have hlt' : 3 * P < k := by omega
    have hrpos : 0 < r := by omega
    have h1 : r * (3 * P) < r * k := Nat.mul_lt_mul_of_pos_left hlt' hrpos
    omega
  have h2 : r * (3 * P - k) + r * k = r * (3 * P) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hle]
  have h3 : r * (3 * P - k) = 1 + 3 * P := by omega
  exact ⟨3 * P - k, by rw [h3]; omega⟩

/-- Under the step hypotheses every prime factor of n = p - 2 is >= 7. -/
lemma factors_ge_7 (n : ℕ) (hodd : n % 2 = 1) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) :
    ∀ q ∈ n.primeFactors, 7 ≤ q := by
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  by_contra hlt
  have hq7 : q < 7 := by omega
  have h2 := hqp.two_le
  interval_cases q
  · rw [Nat.dvd_iff_mod_eq_zero] at hqd
    omega
  · exact h3 hqd
  · exact absurd hqp (by norm_num)
  · exact h5 hqd
  · exact absurd hqp (by norm_num)

/-- L1 (pair-divisibility kill, n-world): for p != q in n.primeFactors with
    n + 1 = 3*phi(n), n squarefree, n != 0: ¬ p ∣ q - 1. This is exactly the
    independence condition the t229/t230 MWIS certificates are about. -/
lemma pairwise_no_dvd_pred (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n)
    (heq : n + 1 = 3 * n.totient) (p q : ℕ)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    ¬ p ∣ q - 1 := by
  intro h
  have hq' : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩
  have h1 : (q - 1) ∣ ∏ p' ∈ n.primeFactors.erase p, (p' - 1) :=
    Finset.dvd_prod_of_mem (fun p' => p' - 1) hq'
  have h2 : p ∣ ∏ p' ∈ n.primeFactors.erase p, (p' - 1) := Nat.dvd_trans h h1
  have h3 : p ∣ 3 * ∏ p' ∈ n.primeFactors.erase p, (p' - 1) :=
    Nat.dvd_trans h2 (Nat.dvd_mul_left _ _)
  have h4 := giuga_dvd n hn0 hsq heq p hp
  have h5 : p ∣ 1 := by
    obtain ⟨k, hk⟩ := h4
    obtain ⟨j, hj⟩ := h3
    have hkle : j < k := by
      by_contra hge
      push_neg at hge
      have : p * k ≤ p * j := Nat.mul_le_mul_left _ hge
      omega
    use k - j
    have : p * (k - j) = p * k - p * j := by rw [Nat.mul_sub]
    omega
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have : p ≤ 1 := Nat.le_of_dvd (by norm_num) h5
  omega

-- ===== new n-world gates (t230) =====

/-- Every prime factor of an odd n is odd. -/
lemma factor_odd (n : ℕ) (hodd : n % 2 = 1) (q : ℕ) (hq : q ∈ n.primeFactors) :
    q % 2 = 1 := by
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hd : q ∣ n := Nat.dvd_of_mem_primeFactors hq
  by_contra h
  have hq2 : q = 2 := by
    rcases hqp.eq_two_or_odd with h' | h'
    · exact h'
    · omega
  have h2n : 2 ∣ n := by rw [← hq2]; exact hd
  have : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2n
  omega

/-- 2-ADIC GATE (n-world, NEW t230): under n + 1 = 3*phi(n) with n squarefree
    and odd, v2(n+1) >= omega(n). Every q - 1 with q | n is even (factor_odd),
    so padicValNat 2 (q - 1) >= 1 termwise, and padicValNat 2 is additive over
    the product (padicValNat_finset_prod); v2(3) = 0. The n-world analogue of
    the H1 branch's v2_5m1_ge_two_add_card (t228): with omega(n) >= 5 it gives
    32 | n + 1, which is consistent with n = 95 mod 96 - so the gate documents
    the residue system instead of killing. PROVEN t230. -/
theorem v2_nplus1_ge_card (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n) (hodd : n % 2 = 1)
    (heq : n + 1 = 3 * n.totient) :
    n.primeFactors.card ≤ padicValNat 2 (n + 1) := by
  have hphi : n.totient = ∏ q ∈ n.primeFactors, (q - 1) := phi_eq_prod_pred n hn0 hsq
  have hq0 : ∀ q ∈ n.primeFactors, q - 1 ≠ 0 := by
    intro q hq
    have h1q : 1 < q := (Nat.prime_of_mem_primeFactors hq).one_lt
    omega
  have hne : ∏ q ∈ n.primeFactors, (q - 1) ≠ 0 := Finset.prod_ne_zero_iff.mpr hq0
  have hphi0 : n.totient ≠ 0 := by rw [hphi]; exact hne
  have h3v : padicValNat 2 3 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
  calc n.primeFactors.card
      = ∑ q ∈ n.primeFactors, 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    _ ≤ ∑ q ∈ n.primeFactors, padicValNat 2 (q - 1) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq1 : q % 2 = 1 := factor_odd n hodd q hq
          have h2 : 2 ∣ q - 1 := by omega
          have h1q : 1 < q := (Nat.prime_of_mem_primeFactors hq).one_lt
          have hq10 : q - 1 ≠ 0 := by omega
          obtain ⟨k, hk⟩ := h2
          have hk0 : k ≠ 0 := by
            intro hz; rw [hz] at hk; omega
          have : Fact (2 : ℕ).Prime := ⟨by decide⟩
          have hmul : padicValNat 2 (2 * k) = 1 + padicValNat 2 k := by
            rw [padicValNat.mul (by norm_num) hk0, padicValNat_self]
          have hq1' : padicValNat 2 (q - 1) = padicValNat 2 (2 * k) := by rw [hk]
          omega
    _ = padicValNat 2 (∏ q ∈ n.primeFactors, (q - 1)) :=
        (padicValNat_finset_prod _ _ hq0).symm
    _ = padicValNat 2 (n.totient) := by rw [← hphi]
    _ = padicValNat 2 (n.totient) + padicValNat 2 3 := by omega
    _ = padicValNat 2 (3 * n.totient) := by
          rw [padicValNat.mul (show (3 : ℕ) ≠ 0 by decide) hphi0]
          omega
    _ = padicValNat 2 (n + 1) := by rw [heq]

/-- 2-ADIC GATE, divisibility form (NEW t231): 2^omega(n) divides n + 1. Direct
from the gate above in elementary form: every q - 1 with q | n is even
(factor_odd), so two_pow_dvd_prod gives 2^omega(n) | phi(n) = prod (q-1), and
n + 1 = 3 * phi(n). With omega(n) >= 5 this is 32 | n + 1, consistent with
n = 95 mod 96. PROVEN t231. -/
theorem pow_two_card_dvd_nplus1 (n : ℕ) (hn0 : n ≠ 0) (hsq : Squarefree n)
    (hodd : n % 2 = 1) (heq : n + 1 = 3 * n.totient) :
    2 ^ n.primeFactors.card ∣ n + 1 := by
  have h2 : ∀ q ∈ n.primeFactors, 2 ∣ q - 1 := by
    intro q hq
    have hq1 : q % 2 = 1 := factor_odd n hodd q hq
    omega
  have hpow : 2 ^ n.primeFactors.card ∣ ∏ q ∈ n.primeFactors, (q - 1) :=
    two_pow_dvd_prod _ _ h2
  have hphi : n.totient = ∏ q ∈ n.primeFactors, (q - 1) := phi_eq_prod_pred n hn0 hsq
  obtain ⟨k, hk⟩ := hpow
  rw [heq, hphi]
  use 3 * k
  rw [hk]
  ring

/-- 96 divides n + 1 (NEW t231): from n = 95 mod 96 (the p-world hypothesis
p % 96 = 1). Combines with the 2-adic gate: the residue system is consistent,
so no gate contradiction exists - the wall is the equation itself. -/
theorem dvd_96_nplus1 (n : ℕ) (h95 : n % 96 = 95) : 96 ∣ n + 1 := by
  have h1 : (n + 1) % 96 = 0 := by omega
  exact Nat.dvd_of_mod_eq_zero h1

/-- SIZE BOUND (NEW t231): omega(n) >= 5 with every prime factor >= 7 forces
n >= 7^5 = 16807. (The leaf's sharper 7*11*13*17*19 = 323323 needs an ordering
of the distinct factors; 7^5 already exceeds every threshold used by the
external exact certificates, whose margins are >= 0.06.) PROVEN t231. -/
theorem n_ge_seven_pow_five (n : ℕ) (hsq : Squarefree n) (hcard : 5 ≤ n.primeFactors.card)
    (hodd : n % 2 = 1) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n) : 7 ^ 5 ≤ n := by
  have hge7 := factors_ge_7 n hodd h3 h5
  have hle : ∏ q ∈ n.primeFactors, (7 : ℕ) ≤ ∏ q ∈ n.primeFactors, q := by
    apply Finset.prod_le_prod
    · intro q hq; omega
    · intro q hq; exact hge7 q hq
  have hconst : ∏ q ∈ n.primeFactors, (7 : ℕ) = 7 ^ n.primeFactors.card := by
    rw [Finset.prod_const]
  have hpow : 7 ^ 5 ≤ 7 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hcard
  have hnm : ∏ q ∈ n.primeFactors, q = n := Nat.prod_primeFactors_of_squarefree hsq
  omega

/-- RIGIDITY (t257, weak form, rearrangement-free): any solution of
    x + 1 = 3*phi(x) with x odd, squarefree, 3, 5 !| x and x >= 7 has at
    least 7 distinct prime factors. Proof: phi(x)/x = (x+1)/(3x) <= 8/21,
    while every factor (r-1)/r >= 6/7 (r >= 7), so (6/7)^6 <= (6/7)^card
    <= 8/21 - false by norm_num ((6/7)^6 = 46656/117649 > 8/21). The TRUE
    bound is omega >= 49 (the product over the 49 smallest primes >= 7,
    7..239, is the first to drop below 8/21: 0.37940 <= 0.38095); that form
    ordering is now available: see card_ge_forty_nine_of_eq_three below
    (t258), proved via the hardcoded first-49-primes list, a max-peeling
    induction and decide-based gap certificates - no order-statistics
    library needed. -/
lemma card_ge_seven_of_eq_three (x : ℕ) (heq : x + 1 = 3 * x.totient) (hsq : Squarefree x)
    (hodd : x % 2 = 1) (h3 : ¬ 3 ∣ x) (h5 : ¬ 5 ∣ x) (hx7 : 7 ≤ x) :
    7 ≤ x.primeFactors.card := by
  by_contra hcon
  have hle : x.primeFactors.card ≤ 6 := by omega
  have hx0 : x ≠ 0 := by omega
  have hge7 := factors_ge_7 x hodd h3 h5
  have hphi : (x.totient : ℚ) = ∏ r ∈ x.primeFactors, ((r - 1 : ℕ) : ℚ) := by
    exact_mod_cast phi_eq_prod_pred x hx0 hsq
  have hprod : (x : ℚ) = ∏ r ∈ x.primeFactors, (r : ℚ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  have hdiv : (x.totient : ℚ) / (x : ℚ)
      = ∏ r ∈ x.primeFactors, (((r - 1 : ℕ) : ℚ) / (r : ℚ)) := by
    rw [hphi, hprod]
    exact (Finset.prod_div_distrib _ _).symm
  have hupper : (x.totient : ℚ) / (x : ℚ) ≤ 8 / 21 := by
    have hφ : (x.totient : ℚ) = ((x : ℚ) + 1) / 3 := by
      have h1 : (x : ℚ) + 1 = 3 * (x.totient : ℚ) := by exact_mod_cast heq
      have h3' : (3 : ℚ) ≠ 0 := by norm_num
      rw [eq_div_iff h3']
      linarith
    have h1 : (x.totient : ℚ) / (x : ℚ) = ((x : ℚ) + 1) / (3 * (x : ℚ)) := by
      rw [hφ, div_div]
    rw [h1]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hx7' : (7 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx7
    linarith
  have hlower : (6 / 7 : ℚ) ^ 6
      ≤ ∏ r ∈ x.primeFactors, (((r - 1 : ℕ) : ℚ) / (r : ℚ)) := by
    have h1 : (6 / 7 : ℚ) ^ x.primeFactors.card
        = ∏ r ∈ x.primeFactors, (6 / 7 : ℚ) := (Finset.prod_const _).symm
    have h2 : ∏ r ∈ x.primeFactors, (6 / 7 : ℚ)
        ≤ ∏ r ∈ x.primeFactors, (((r - 1 : ℕ) : ℚ) / (r : ℚ)) :=
      Finset.prod_le_prod (fun r _ => by norm_num) (fun r hr => by
        have hr7 : 7 ≤ r := hge7 r hr
        rw [div_le_div_iff₀ (by positivity) (by positivity),
            Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        have hr7' : (7 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr7
        linarith)
    calc (6 / 7 : ℚ) ^ 6 ≤ (6 / 7 : ℚ) ^ x.primeFactors.card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
      _ = ∏ r ∈ x.primeFactors, (6 / 7 : ℚ) := h1
      _ ≤ ∏ r ∈ x.primeFactors, (((r - 1 : ℕ) : ℚ) / (r : ℚ)) := h2
  have hchain : (6 / 7 : ℚ) ^ 6 ≤ 8 / 21 := by
    calc (6 / 7 : ℚ) ^ 6
        ≤ ∏ r ∈ x.primeFactors, (((r - 1 : ℕ) : ℚ) / (r : ℚ)) := hlower
      _ = (x.totient : ℚ) / (x : ℚ) := hdiv.symm
      _ ≤ 8 / 21 := hupper
  have hnum : ¬ ((6 / 7 : ℚ) ^ 6 ≤ (8 : ℚ) / 21) := by norm_num
  exact hnum hchain


/-! # t258 rigidity toolkit: omega(x) >= 49 for solutions of x+1 = 3*phi(x).
Hardcoded first-100-primes list (t265: extended from 49 to reach the G 93
threshold of the q >= 239 world), greedy product G (structural recursion so
the kernel can compute it), gap certificates, minimality/order lemmas, master
bound prod_ge_G, exact numeric comparison G 48 > 8/21. -/


/-- The first 100 primes >= 7 (7 .. 563). t265: extended from the first 49
(7 .. 239) so the greedy table G and the product bounds prod_ge_G /
prod_ge_P reach k <= 100 - the G 93 threshold of the q >= 239 world. -/
def primeList100 : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
   43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
   139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277, 281, 283, 293, 307,
   311, 313, 317, 331, 337, 347, 349, 353, 359, 367,
   373, 379, 383, 389, 397, 401, 409, 419, 421, 431,
   433, 439, 443, 449, 457, 461, 463, 467, 479, 487,
   491, 499, 503, 509, 521, 523, 541, 547, 557, 563]

@[simp] lemma primeList100_length : primeList100.length = 100 := by rfl

lemma primeList100_pairwise : primeList100.Pairwise (· < ·) := by decide

lemma primeList100_ge7 : ∀ q ∈ primeList100, 7 ≤ q := by decide

/-! ## Order facts (getElem level) -/

lemma pairwise_getElem_lt : ∀ (l : List ℕ), l.Pairwise (· < ·) → ∀ (i j : ℕ)
    (hi : i < l.length) (hj : j < l.length), i < j → l[i]'hi < l[j]'hj := by
  intro l
  induction l with
  | nil =>
      intro hp i j hi hj hij
      exact absurd hi (by simp)
  | cons a l ih =>
      intro hp i j hi hj hij
      simp only [List.length_cons] at hi hj
      have hhead : ∀ b ∈ l, a < b := (List.pairwise_cons.mp hp).1
      have hptail : l.Pairwise (· < ·) := (List.pairwise_cons.mp hp).2
      rcases i with _ | i'
      · rcases j with _ | j'
        · omega
        · have hget : (a :: l)[j' + 1] = l[j']'(by omega) :=
            List.getElem_cons_succ a l j' (by simp only [List.length_cons]; omega)
          rw [hget]
          exact hhead (l[j']'(by omega)) (List.getElem_mem (by omega))
      · rcases j with _ | j''
        · omega
        · have h1 : (a :: l)[i' + 1] = l[i']'(by omega) :=
            List.getElem_cons_succ a l i' (by simp only [List.length_cons]; omega)
          have h2 : (a :: l)[j'' + 1] = l[j'']'(by omega) :=
            List.getElem_cons_succ a l j'' (by simp only [List.length_cons]; omega)
          rw [h1, h2]
          exact ih hptail i' j'' (by omega) (by omega) (by omega)

lemma primeList100_lt (i j : ℕ) (hi : i < 100) (hj : j < 100) (hij : i < j) :
    primeList100[i]'(by simp only [primeList100_length]; omega)
      < primeList100[j]'(by simp only [primeList100_length]; omega) :=
  pairwise_getElem_lt primeList100 primeList100_pairwise i j
    (by rw [primeList100_length]; exact hi)
    (by rw [primeList100_length]; exact hj) hij

lemma primeList100_getD_lt (i j : ℕ) (hi : i < 100) (hj : j < 100) (hij : i < j) :
    primeList100.getD i 0 < primeList100.getD j 0 := by
  have hb1 : primeList100.getD i 0
      = primeList100[i]'(by simp only [primeList100_length]; omega) :=
    List.getD_eq_getElem primeList100 0 (by simp only [primeList100_length]; omega)
  have hb2 : primeList100.getD j 0
      = primeList100[j]'(by simp only [primeList100_length]; omega) :=
    List.getD_eq_getElem primeList100 0 (by simp only [primeList100_length]; omega)
  rw [hb1, hb2]
  exact primeList100_lt i j hi hj hij

lemma getD_ge7 (i : ℕ) (hi : i < 100) : 7 ≤ primeList100.getD i 0 := by
  rcases i with _ | i'
  · exact le_rfl
  · have h0 : (7 : ℕ) = primeList100.getD 0 0 := by rfl
    rw [h0]
    exact le_of_lt (primeList100_getD_lt 0 (i' + 1) (by omega) (by omega) (by omega))

/-! ## take recursion -/

lemma take_succ' (l : List ℕ) (k : ℕ) (hk : k < l.length) :
    l.take (k + 1) = l.take k ++ [l[k]'hk] := by
  induction l generalizing k with
  | nil => exact absurd hk (by simp)
  | cons a l ih =>
      match k with
      | 0 => simp
      | j + 1 =>
          have hj : j < l.length := by simpa using hk
          have h1 : (a :: l).take (j + 2) = a :: l.take (j + 1) := by simp
          have h2 : (a :: l).take (j + 1) = a :: l.take j := by simp
          have h3 : (a :: l)[j + 1] = l[j]'(by omega) :=
            List.getElem_cons_succ a l j (by simpa using hk)
          rw [h1, h2, h3, ih j hj, ← List.cons_append]

lemma take_succ'_getD (k : ℕ) (hk : k < 100) :
    primeList100.take (k + 1) = primeList100.take k ++ [primeList100.getD k 0] := by
  rw [take_succ' primeList100 k (by rw [primeList100_length]; exact hk),
    ← List.getD_eq_getElem primeList100 0 (by rw [primeList100_length]; exact hk)]

/-! ## The greedy product G (structural recursion: kernel-computable) -/

/-- The Euler factor at a prime q >= 7. -/
def f7 (q : ℕ) : ℚ := 1 - 1 / (q : ℚ)

/-- G k = prod over the first k primes >= 7 of (1 - 1/q), as an exact rational.
Defined by structural recursion so that the kernel can evaluate G at literals. -/
def G : ℕ → ℚ
  | 0 => 1
  | k + 1 => G k * f7 (primeList100.getD k 0)

lemma G_zero : G 0 = 1 := rfl

lemma G_succ (k : ℕ) : G (k + 1) = G k * f7 (primeList100.getD k 0) := rfl

lemma f7_mono (x y : ℕ) (hx : 7 ≤ x) (hxy : x ≤ y) : f7 x ≤ f7 y := by
  have hx' : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
  have hy' : (0 : ℚ) < y := by exact_mod_cast (by omega : 0 < y)
  have h : 1 / (y : ℚ) ≤ 1 / (x : ℚ) := one_div_le_one_div_of_le hx' (by exact_mod_cast hxy)
  simp only [f7]
  linarith

lemma f7_le_one_total (x : ℕ) : f7 x ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp [f7]
  · have hdiv : 1 / (x : ℚ) ≥ 0 := by
      have : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
      positivity
    simp only [f7]
    linarith

lemma f7_nonneg_total (x : ℕ) : 0 ≤ f7 x := by
  by_cases hx : x = 0
  · subst hx; simp [f7]
  · have h1x : (1 : ℚ) ≤ x := by exact_mod_cast (by omega : 1 ≤ x)
    have hpos : (0 : ℚ) < x := by exact_mod_cast (by omega : 0 < x)
    have hdiv : 1 / (x : ℚ) ≤ 1 := by
      rw [div_le_one hpos]
      exact h1x
    simp only [f7]
    linarith

lemma G_nonneg (k : ℕ) : 0 ≤ G k := by
  induction k with
  | zero => show 0 ≤ (1 : ℚ); norm_num
  | succ k ih =>
      rw [G_succ]
      exact mul_nonneg ih (f7_nonneg_total _)

lemma G_mono_step (k : ℕ) : G (k + 1) ≤ G k := by
  rw [G_succ]
  calc G k * f7 (primeList100.getD k 0)
      ≤ G k * 1 := mul_le_mul_of_nonneg_left (f7_le_one_total _) (G_nonneg k)
    _ = G k := by ring

lemma G_anti_le : ∀ (j : ℕ), j ≤ 100 → ∀ (i : ℕ), i ≤ j → G j ≤ G i := by
  intro j
  induction j with
  | zero =>
      intro hj i hi
      have : i = 0 := by omega
      subst this
      exact le_rfl
  | succ j ih =>
      intro hj i hi
      by_cases hij : i = j + 1
      · subst hij
        exact le_rfl
      · have hij' : i ≤ j := by omega
        calc G (j + 1) ≤ G j := G_mono_step j
          _ ≤ G i := ih (by omega) i hij'

/-! ## Gap certificates: no prime strictly between consecutive list entries. -/

set_option maxRecDepth 200000 in
lemma gap_not_prime (i : ℕ) (hi : i < 99) (q : ℕ)
    (h1 : primeList100.getD i 0 < q)
    (h2 : q < primeList100.getD (i + 1) 0) : ¬ Nat.Prime q := by
  have hc : ∀ x ∈ Finset.Ico (primeList100.getD i 0 + 1)
      (primeList100.getD (i + 1) 0), ¬ Nat.Prime x := by
    interval_cases i <;> decide
  exact hc q (Finset.mem_Ico.mpr ⟨Nat.succ_le_of_lt h1, h2⟩)

/-! ## Minimality: every prime q with 7 <= q < list[i] is among the first i. -/

lemma list_minimal : ∀ (i : ℕ), i < 100 → ∀ (q : ℕ), 7 ≤ q → Nat.Prime q →
    q < primeList100.getD i 0 → q ∈ primeList100.take i := by
  intro i
  induction i with
  | zero =>
      intro hi q hq7 hq h
      have h7 : primeList100.getD 0 0 = (7 : ℕ) := by rfl
      rw [h7] at h
      omega
  | succ i ih =>
      intro hi q hq7 hq h
      have hi' : i < 100 := by omega
      have ht : primeList100.take (i + 1)
          = primeList100.take i ++ [primeList100.getD i 0] :=
        take_succ'_getD i (by omega)
      rcases Nat.lt_trichotomy q (primeList100.getD i 0) with hlt | heq | hgt
      · have := ih hi' q hq7 hq hlt
        rw [ht]
        exact List.mem_append.mpr (Or.inl this)
      · rw [ht, List.mem_append, List.mem_singleton]
        exact Or.inr heq
      · rw [ht, List.mem_append, List.mem_singleton]
        exact absurd hq (gap_not_prime i (by omega) q hgt h)

/-! ## Membership in take, and the cardinality of (take k).toFinset. -/

lemma mem_take_iff : ∀ (k : ℕ), k ≤ 100 → ∀ (q : ℕ),
    q ∈ primeList100.take k ↔ ∃ j ∈ Finset.range k, primeList100.getD j 0 = q := by
  intro k
  induction k with
  | zero =>
      intro hk q
      simp
  | succ k ih =>
      intro hk q
      have ht : primeList100.take (k + 1)
          = primeList100.take k ++ [primeList100.getD k 0] :=
        take_succ'_getD k (by omega)
      rw [ht, List.mem_append, List.mem_singleton, ih (by omega) q]
      constructor
      · intro h
        rcases h with h | h
        · obtain ⟨j, hj, hjq⟩ := h
          exact ⟨j, Finset.mem_range.mpr (by
            have : j < k := Finset.mem_range.mp hj
            omega), hjq⟩
        · exact ⟨k, Finset.mem_range.mpr (by omega), h.symm⟩
      · intro h
        obtain ⟨j, hj, hjq⟩ := h
        have hjk : j < k ∨ j = k := by
          have : j < k + 1 := Finset.mem_range.mp hj
          omega
        rcases hjk with h | h
        · exact Or.inl ⟨j, Finset.mem_range.mpr (by omega), hjq⟩
        · exact Or.inr (by rw [h] at hjq; exact hjq.symm)

lemma notMem_take_self (k : ℕ) (hk : k < 100) :
    primeList100.getD k 0 ∉ primeList100.take k := by
  intro h
  rw [mem_take_iff k (by omega)] at h
  obtain ⟨j, hj, hjq⟩ := h
  have hjk : j < k := Finset.mem_range.mp hj
  have hlt : primeList100.getD j 0 < primeList100.getD k 0 :=
    primeList100_getD_lt j k (by omega) (by omega) hjk
  rw [hjq] at hlt
  exact lt_irrefl _ hlt

lemma card_take_toFinset : ∀ (k : ℕ), k ≤ 100 → (primeList100.take k).toFinset.card = k := by
  intro k
  induction k with
  | zero => intro hk; simp
  | succ k ih =>
      intro hk
      have ht : primeList100.take (k + 1)
          = primeList100.take k ++ [primeList100.getD k 0] :=
        take_succ'_getD k (by omega)
      have hext : (primeList100.take k ++ [primeList100.getD k 0]).toFinset
          = insert (primeList100.getD k 0) (primeList100.take k).toFinset := by
        ext y
        simp [List.mem_toFinset]
      rw [ht, hext, Finset.card_insert_of_notMem, ih (by omega)]
      intro h
      exact notMem_take_self k (by omega) (List.mem_toFinset.mp h)

/-! ## The master bound. -/

lemma prod_ge_G : ∀ (k : ℕ), k ≤ 100 → ∀ (S : Finset ℕ),
    (∀ q ∈ S, Nat.Prime q ∧ 7 ≤ q) → S.card = k →
    (G k : ℚ) ≤ ∏ q ∈ S, f7 q := by
  intro k
  induction k with
  | zero =>
      intro hk S hS hcard
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS0
      simp [G_zero]
  | succ k ih =>
      intro hk S hS hcard
      have hk49 : k < 100 := by omega
      have hne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
      set M := S.max' hne with hMdef
      have hM : M ∈ S := Finset.max'_mem S hne
      obtain ⟨hMpr, hM7⟩ := hS M hM
      have hcardE : (S.erase M).card = k := by
        rw [Finset.card_erase_of_mem hM]; omega
      have hSe : ∀ q ∈ S.erase M, Nat.Prime q ∧ 7 ≤ q :=
        fun q hq => hS q (Finset.mem_of_mem_erase hq)
      have ihE : (G k : ℚ) ≤ ∏ q ∈ S.erase M, f7 q :=
        ih (by omega) (S.erase M) hSe hcardE
      -- M >= list[k]
      have hMk : primeList100.getD k 0 ≤ M := by
        by_contra hcon
        push_neg at hcon
        have hleM : ∀ q ∈ S, q ≤ M := fun q hq => Finset.le_max' S q hq
        have hsub : S ⊆ (primeList100.take k).toFinset := by
          intro q hq
          have hq' := hS q hq
          rw [List.mem_toFinset]
          exact list_minimal k (by omega) q hq'.2 hq'.1
            (Nat.lt_of_le_of_lt (hleM q hq) hcon)
        have hle := Finset.card_le_card hsub
        rw [card_take_toFinset k (by omega)] at hle
        omega
      -- the factors
      have hfac : f7 (primeList100.getD k 0) ≤ f7 M :=
        f7_mono _ _ (getD_ge7 k (by omega)) hMk
      calc (G (k + 1) : ℚ)
          = G k * f7 (primeList100.getD k 0) := G_succ k
        _ ≤ G k * f7 M :=
            mul_le_mul_of_nonneg_left hfac (G_nonneg k)
        _ ≤ (∏ q ∈ S.erase M, f7 q) * f7 M :=
            mul_le_mul_of_nonneg_right ihE (f7_nonneg_total M)
        _ = f7 M * ∏ q ∈ S.erase M, f7 q := by ring
        _ = ∏ q ∈ insert M (S.erase M), f7 q := by
            rw [Finset.prod_insert (fun h => (Finset.mem_erase.mp h).1 rfl)]
        _ = ∏ q ∈ S, f7 q := by rw [Finset.insert_erase hM]

/-! ## The key numeric fact: G 48 as an exact reduced fraction, G 48 > 8/21. -/

set_option maxRecDepth 100000 in
lemma G48_val : G 48
    = (90710606662875895239486508176842806164154764725638901268480000000000000 : ℚ)
      / 238086463450250188245834006273489738076956097821295506137951559171078953 := by
  norm_num [G, f7, primeList100]

lemma G48_gt : (8 : ℚ) / 21 < G 48 := by
  rw [G48_val]
  norm_num


/-- RIGIDITY (t258, FULL form): any solution of x + 1 = 3*phi(x) with x odd,
    squarefree, 3, 5 !| x and x >= 7 has at least 49 distinct prime factors.
    Proof: phi(x)/x = (x+1)/(3x) <= 8/21 (x >= 7), while the master bound
    prod_ge_G gives phi(x)/x >= G (card) >= G 48 > 8/21 by the exact rational
    computation G48_val/G48_gt (G 48 = 0.380998... > 0.380952... = 8/21,
    margin +4.6e-5). Sharp: G 49 (primes 7..239) is the first greedy product
    below 8/21, so 49 factors is the true threshold of this argument. -/
lemma card_ge_forty_nine_of_eq_three (x : ℕ) (heq : x + 1 = 3 * x.totient)
    (hsq : Squarefree x) (hodd : x % 2 = 1) (h3 : ¬ 3 ∣ x) (h5 : ¬ 5 ∣ x)
    (hx7 : 7 ≤ x) : 49 ≤ x.primeFactors.card := by
  by_contra hcon
  have hle : x.primeFactors.card ≤ 48 := by omega
  have hx0 : x ≠ 0 := by omega
  have hge7 := factors_ge_7 x hodd h3 h5
  have hphi : (x.totient : ℚ) = ∏ r ∈ x.primeFactors, ((r - 1 : ℕ) : ℚ) := by
    exact_mod_cast phi_eq_prod_pred x hx0 hsq
  have hprod : (x : ℚ) = ∏ r ∈ x.primeFactors, (r : ℚ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  have hdiv : (x.totient : ℚ) / (x : ℚ) = ∏ r ∈ x.primeFactors, f7 (r : ℕ) := by
    rw [hphi, hprod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have hr7 : 7 ≤ r := hge7 r hr
    have hcast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hcast]
    show ((r : ℚ) - 1) / (r : ℚ) = f7 r
    simp only [f7]
    have hr0 : (r : ℚ) ≠ 0 := by positivity
    field_simp
  have hupper : (x.totient : ℚ) / (x : ℚ) ≤ 8 / 21 := by
    have hφ : (x.totient : ℚ) = ((x : ℚ) + 1) / 3 := by
      have h1 : (x : ℚ) + 1 = 3 * (x.totient : ℚ) := by exact_mod_cast heq
      have h3' : (3 : ℚ) ≠ 0 := by norm_num
      rw [eq_div_iff h3']
      linarith
    have h1 : (x.totient : ℚ) / (x : ℚ) = ((x : ℚ) + 1) / (3 * (x : ℚ)) := by
      rw [hφ, div_div]
    rw [h1]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hx7' : (7 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hx7
    linarith
  have hlower : (G x.primeFactors.card : ℚ) ≤ ∏ r ∈ x.primeFactors, f7 (r : ℕ) :=
    prod_ge_G x.primeFactors.card (by omega) x.primeFactors
      (fun r hr => ⟨Nat.prime_of_mem_primeFactors hr, hge7 r hr⟩) rfl
  have hG48 : (G 48 : ℚ) ≤ G x.primeFactors.card :=
    G_anti_le 48 (by omega) x.primeFactors.card (by omega)
  have hnum : (8 : ℚ) / 21 < G 48 := G48_gt
  have hcontra : (8 : ℚ) / 21 < (8 : ℚ) / 21 := by
    calc (8:ℚ)/21 < G 48 := hnum
      _ ≤ G x.primeFactors.card := hG48
      _ ≤ ∏ r ∈ x.primeFactors, f7 (r : ℕ) := hlower
      _ = (x.totient:ℚ)/(x:ℚ) := hdiv.symm
      _ ≤ 8/21 := hupper
  exact lt_irrefl _ hcontra

/-! ## The sibling rigidity for the d >= 3 descent core (t259): exact
threshold G 39 > 25/63 >= G 40, and the core-form rigidity theorem. -/

set_option maxRecDepth 100000 in
lemma G39_val : G 39
    = (246837127851966458553770335387852576338739200000000000 : ℚ)
      / 620657761502001576826198640368281620691914805329187157 := by
  norm_num [G, f7, primeList100]

/-- The rigidity threshold for the d >= 3 core: 25/63 = 0.396825... sits
    STRICTLY BELOW G 39 = 0.397702... (exact margin +8.77e-4). -/
lemma G39_gt : (25 : ℚ) / 63 < G 39 := by
  rw [G39_val]
  norm_num

-- Sharpness record: G 40 (primes 7..191) = 0.395620... is already BELOW
-- 25/63, so the identity phi(m)/m <= 25/63 forces omega(m) >= 40 and
-- nothing more. (Plain comment: a docstring before `set_option ... in`
-- breaks the parser in this toolchain.)
set_option maxRecDepth 100000 in
lemma G40_val : G 40
    = (2468371278519664585537703353878525763387392000000000000 : ℚ)
      / 6239243812993805324937049490017988923797669885151302473 := by
  norm_num [G, f7, primeList100]

set_option maxRecDepth 100000 in
lemma G40_le : G 40 ≤ (25 : ℚ) / 63 := by
  rw [G40_val]
  norm_num

/-- RIGIDITY (t259, CORE form - the d >= 3 sibling of
    card_ge_forty_nine_of_eq_three): a descent pair (m, q) - cofactor m and
    largest prime factor q of a putative solution n = q*m - satisfies
        3 * phi(m) * (q - 1) = q * m + 1
    (derived from q*d = 3*phi(m)+1 and d*(q-1) = m+1 in sibling_kill_n).
    With q >= 7 this gives phi(m)/m = (q*m+1)/(3*m*(q-1)) <= 25/63
    (tight at q = m = 7), and product rigidity over primes >= 7 then forces
        omega(m) >= 40.
    Sharp: G39_gt/G40_le place 25/63 strictly between G 39 and G 40. -/
lemma card_ge_forty_of_core (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq7 : 7 ≤ q) (hmsq : Squarefree m) (hmodd : m % 2 = 1)
    (hm3 : ¬ 3 ∣ m) (hm5 : ¬ 5 ∣ m) : 40 ≤ m.primeFactors.card := by
  by_contra hcon
  have hle : m.primeFactors.card ≤ 39 := by omega
  -- m >= 7: m = 0 forces 0 = 1; m = 1 forces q = 2; odd m <= 6 are 1, 3, 5.
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, Nat.totient_zero] at heq
    omega
  have hm_ne1 : m ≠ 1 := by
    intro h
    rw [h, Nat.totient_one] at heq
    omega
  have hm7 : 7 ≤ m := by
    by_contra hlt
    have hle6 : m ≤ 6 := by omega
    interval_cases m <;> omega
  have hge7 := factors_ge_7 m hmodd hm3 hm5
  have hphi : (m.totient : ℚ) = ∏ r ∈ m.primeFactors, ((r - 1 : ℕ) : ℚ) := by
    exact_mod_cast phi_eq_prod_pred m hm0 hmsq
  have hprod : (m : ℚ) = ∏ r ∈ m.primeFactors, (r : ℚ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hmsq]
  have hdiv : (m.totient : ℚ) / (m : ℚ) = ∏ r ∈ m.primeFactors, f7 (r : ℕ) := by
    rw [hphi, hprod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have hr7 : 7 ≤ r := hge7 r hr
    have hcast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hcast]
    show ((r : ℚ) - 1) / (r : ℚ) = f7 r
    simp only [f7]
    have hr0 : (r : ℚ) ≠ 0 := by positivity
    field_simp
  -- the mass bound phi(m)/m <= 25/63, from the descent identity
  have hupper : (m.totient : ℚ) / (m : ℚ) ≤ 25 / 63 := by
    have hq7' : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq7
    have hm7' : (7 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm7
    have hq1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have e1 : ((3 * m.totient * (q - 1) : ℕ) : ℚ)
        = 3 * (m.totient : ℚ) * ((q : ℚ) - 1) := by
      push_cast
      simp only [hq1]
    have e2 : ((q * m + 1 : ℕ) : ℚ) = (q : ℚ) * (m : ℚ) + 1 := by
      push_cast
      ring
    have h1 : ((3 * m.totient * (q - 1) : ℕ) : ℚ) = ((q * m + 1 : ℕ) : ℚ) := by
      exact_mod_cast heq
    rw [e1, e2] at h1
    -- h1 : 3 * phi(m) * (q - 1) = q * m + 1 in Q
    have hq1' : (0 : ℚ) < (q : ℚ) - 1 := by linarith
    have hmposQ : (0 : ℚ) < (m : ℚ) := by linarith
    have h3q1 : (0 : ℚ) < 3 * ((q : ℚ) - 1) := by linarith
    have hden : (0 : ℚ) < 3 * ((q : ℚ) - 1) * (m : ℚ) :=
      mul_pos h3q1 hmposQ
    have hphi_eq : (m.totient : ℚ)
        = ((q : ℚ) * (m : ℚ) + 1) / (3 * ((q : ℚ) - 1)) := by
      rw [eq_div_iff (mul_ne_zero (by norm_num) (ne_of_gt hq1'))]
      linarith [h1]
    have hdiv2 : (m.totient : ℚ) / (m : ℚ)
        = ((q : ℚ) * (m : ℚ) + 1) / (3 * ((q : ℚ) - 1) * (m : ℚ)) := by
      rw [hphi_eq, div_div]
    rw [hdiv2, div_le_div_iff₀ hden (by norm_num : (0 : ℚ) < 63)]
    -- goal: (q*m + 1) * 63 <= 25 * (3 * (q - 1) * m), i.e. 75m + 63 <= 12qm
    have hqm : (7 : ℚ) * (m : ℚ) ≤ (q : ℚ) * (m : ℚ) :=
      mul_le_mul_of_nonneg_right hq7' (by linarith)
    linarith [hqm]
  have hlower : (G m.primeFactors.card : ℚ) ≤ ∏ r ∈ m.primeFactors, f7 (r : ℕ) :=
    prod_ge_G m.primeFactors.card (by omega) m.primeFactors
      (fun r hr => ⟨Nat.prime_of_mem_primeFactors hr, hge7 r hr⟩) rfl
  have hG39 : (G 39 : ℚ) ≤ G m.primeFactors.card :=
    G_anti_le 39 (by omega) m.primeFactors.card (by omega)
  have hcontra : (25:ℚ)/63 < (25:ℚ)/63 := by
    calc (25:ℚ)/63 < G 39 := G39_gt
      _ ≤ G m.primeFactors.card := hG39
      _ ≤ ∏ r ∈ m.primeFactors, f7 (r : ℕ) := hlower
      _ = (m.totient:ℚ)/(m:ℚ) := hdiv.symm
      _ ≤ 25/63 := hupper
  exact lt_irrefl _ hcontra

/-- P k = product of the first k primes >= 7 (primeList100.take k). Structural
recursion - List.prod does not reduce in this toolchain (t258 lesson).
P 40 = 34363...4313 (74 digits) is the SHARP lower bound for m with
omega(m) >= 40 and all factors >= 7: the product of the 40 smallest such
primes, 7..191 (t260); t263 adds P 44 (7..211) and P 49 (7..239) for the
per-case q-split size bounds; t265 adds P 94 (7..509) for the q >= 239
world. -/
def P : ℕ → ℕ
  | 0 => 1
  | k + 1 => P k * primeList100.getD k 0

lemma P_zero : P 0 = 1 := by rfl
lemma P_succ (k : ℕ) : P (k + 1) = P k * primeList100.getD k 0 := by rfl

set_option maxRecDepth 200000 in
lemma P40_val : P 40 =
    34363104730862000283318696294522479033287461609986365839758890517342644313 := by
  norm_num [P, primeList100]

-- t263: P 44 = product of the 44 smallest primes >= 7 (7..211), 83 digits,
-- ~ 5.5e82 - the sharp size bound for omega(m) >= 44.
set_option maxRecDepth 200000 in
lemma P44_val : P 44 =
    54859451693173679591186033714519690932705577422321641647154328406575197804358395697 := by
  norm_num [P, primeList100]

-- t263: P 49 = product of the 49 smallest primes >= 7 (7..239), 95 digits,
-- ~ 3.5e94 - the sharp size bound for omega(m) >= 49.
set_option maxRecDepth 200000 in
lemma P49_val : P 49 =
    35413714942668410657414951661187456707543373720393231011910729795009808824387486376775168065351 := by
  norm_num [P, primeList100]

/-- MAX-PEELING product bound (DUAL of prod_ge_G, t260; generalized to
k <= 100 in t265 - the body only needed j < the list length): any Finset S
of primes >= 7 with card k <= 100 has prod S >= P k. Peels the MAX M: if
M < getD j then S fits inside take j (cardinality contradiction via
list_minimal + card_take_toFinset); else getD j <= M and the IH on
S.erase M closes by Nat.mul_le_mul. -/
lemma prod_ge_P : ∀ (k : ℕ), k ≤ 100 → ∀ (S : Finset ℕ),
    (∀ q ∈ S, Nat.Prime q ∧ 7 ≤ q) → S.card = k →
    P k ≤ ∏ q ∈ S, q := by
  intro k
  induction k with
  | zero =>
      intro _ S _ hcard
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
      subst hS0
      simp [P_zero]
  | succ j ih =>
      intro hj S hS hcard
      have hj49 : j < 100 := by omega
      have hne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
      set M := S.max' hne with hMdef
      have hM : M ∈ S := Finset.max'_mem S hne
      obtain ⟨hMpr, hM7⟩ := hS M hM
      have hcardE : (S.erase M).card = j := by
        rw [Finset.card_erase_of_mem hM]; omega
      have hSe : ∀ q ∈ S.erase M, Nat.Prime q ∧ 7 ≤ q :=
        fun q hq => hS q (Finset.mem_of_mem_erase hq)
      have ihE : P j ≤ ∏ q ∈ S.erase M, q := ih (by omega) (S.erase M) hSe hcardE
      -- M >= primeList100.getD j 0
      have hMk : primeList100.getD j 0 ≤ M := by
        by_contra hcon
        push_neg at hcon
        have hleM : ∀ q ∈ S, q ≤ M := fun q hq => Finset.le_max' S q hq
        have hsub : S ⊆ (primeList100.take j).toFinset := by
          intro q hq
          have hq' := hS q hq
          rw [List.mem_toFinset]
          exact list_minimal j hj49 q hq'.2 hq'.1
            (Nat.lt_of_le_of_lt (hleM q hq) hcon)
        have hle := Finset.card_le_card hsub
        rw [card_take_toFinset j (by omega)] at hle
        omega
      calc P (j + 1) = P j * primeList100.getD j 0 := P_succ j
        _ ≤ P j * M := Nat.mul_le_mul (Nat.le_refl _) hMk
        _ ≤ (∏ q ∈ S.erase M, q) * M := Nat.mul_le_mul ihE (Nat.le_refl M)
        _ = M * ∏ q ∈ S.erase M, q := by ring
        _ = ∏ q ∈ insert M (S.erase M), q := by
            rw [Finset.prod_insert (fun h => (Finset.mem_erase.mp h).1 rfl)]
        _ = ∏ q ∈ S, q := by rw [Finset.insert_erase hM]

/-- omega >= 40 version: any set of primes >= 7 with card >= 40 has
prod >= P 40 (take a 40-subset via exists_subset_card_eq, prod_ge_P, then
prod_le_prod_of_subset_of_one_le'). -/
lemma prod_ge_P40_of_card_ge (S : Finset ℕ)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ 7 ≤ q) (hcard : 40 ≤ S.card) :
    P 40 ≤ ∏ q ∈ S, q := by
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hT : ∀ q ∈ T, Nat.Prime q ∧ 7 ≤ q := fun q hq => hS q (hTsub hq)
  have hP : P 40 ≤ ∏ q ∈ T, q :=
    prod_ge_P 40 (by omega) T hT (by omega)
  have hle : ∏ q ∈ T, q ≤ ∏ q ∈ S, q :=
    Finset.prod_le_prod_of_subset_of_one_le' hTsub
      (fun i hi _ => by have h7 := (hS i hi).2; omega)
  omega

/-- omega >= 44 version (t263): any set of primes >= 7 with card >= 44 has
prod >= P 44 = the product of the 44 smallest such primes, 7..211. -/
lemma prod_ge_P44_of_card_ge (S : Finset ℕ)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ 7 ≤ q) (hcard : 44 ≤ S.card) :
    P 44 ≤ ∏ q ∈ S, q := by
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hT : ∀ q ∈ T, Nat.Prime q ∧ 7 ≤ q := fun q hq => hS q (hTsub hq)
  have hP : P 44 ≤ ∏ q ∈ T, q :=
    prod_ge_P 44 (by omega) T hT (by omega)
  have hle : ∏ q ∈ T, q ≤ ∏ q ∈ S, q :=
    Finset.prod_le_prod_of_subset_of_one_le' hTsub
      (fun i hi _ => by have h7 := (hS i hi).2; omega)
  omega

/-- omega >= 49 version (t263): any set of primes >= 7 with card >= 49 has
prod >= P 49 = the product of the 49 smallest such primes, 7..239. -/
lemma prod_ge_P49_of_card_ge (S : Finset ℕ)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ 7 ≤ q) (hcard : 49 ≤ S.card) :
    P 49 ≤ ∏ q ∈ S, q := by
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hT : ∀ q ∈ T, Nat.Prime q ∧ 7 ≤ q := fun q hq => hS q (hTsub hq)
  have hP : P 49 ≤ ∏ q ∈ T, q :=
    prod_ge_P 49 (by omega) T hT (by omega)
  have hle : ∏ q ∈ T, q ≤ ∏ q ∈ S, q :=
    Finset.prod_le_prod_of_subset_of_one_le' hTsub
      (fun i hi _ => by have h7 := (hS i hi).2; omega)
  omega

/-! ## t265: THE q >= 239 WORLD - SHARP CARDINALITY JUMP TO omega(m) >= 94.

    In the q >= 8 world the m-gate gives a prime factor of m >= 234, hence
    q >= 239 (t264). Now feed that back: phi(m)/m = (qm+1)/(3m(q-1)) is
    decreasing in q, so q >= 239 gives
        phi(m)/m <= (239*m+1)/(714*m) = 239/714 + 1/(714*m),
    the exact ring difference 3(q-1)(239m+1) - 714(qm+1) = 3(q-239)(m+1)
    >= 0. The greedy product first drops below 239/714 at G 94 (primes
    7..509, exact margin -2.43e-5), while G 93 = 0.335368... exceeds
    239/714 by +6.35e-4 - still above after the 1/(714*P 49) ~ 4e-98
    correction at m >= P 49. So omega(m) >= 94 is FORCED
    (core_q239_card94), and the size bound sharpens to m >= P 94 =
    1.0654...e211 (prod_ge_P94_of_card_ge). SHARP for this method: G 94 <
    239/714 already, and the correction 1/(714m) SHRINKS as m grows, so no
    prod_ge_G argument can pass 94 - the next rigidity must come from the
    Diophantine identity itself. First step of that kind (core_two_adic_95):
    omega(m) >= 94 makes every factor p-1 of phi(m) even, so 2^94 | phi(m),
    and q odd gives v2(q-1) >= 1, hence 2^95 | q*m + 1 - the surviving
    cofactor lives in a single residue class mod 2^95. t267: the same
    argument at the sharpened gate q >= 241 gives 720*phi <= 241*m+1 with
    G93_gt241 (margin +6.46e-4) - and G94_lt241 confirms the greedy
    threshold stays EXACTLY 94. -/

set_option maxRecDepth 400000 in
lemma G93_val : G 93
    = (31267221709195237442081384820853354793623367080394666218834440329295056892500483587946416148656426133677707772068357163054056603648000000000000000000000000000 : ℚ)
      / 93232448845804396240009088833090128117459636357126119788651973902306022179528527764105970283517271353294780338248314095174060749080659809018117332049919329227 := by
  norm_num [G, f7, primeList100]

-- The exact threshold of the q >= 239 world: 239/714 + 1/(714 * P 49) <
-- G 93 (margin +6.3e-4; the correction term is ~4e-98 at m >= P 49).
set_option maxRecDepth 400000 in
lemma G93_gt : (239 : ℚ) / 714 + 1 / (714 * (P 49 : ℚ)) < G 93 := by
  rw [G93_val, P49_val]
  norm_num

-- t267: THE SHARPENED WALL. The t266 re-entry gate q >= 241 sharpens the
-- phi/m bound to 241/720 + 1/(720m) (exact ring difference
-- 3*(q-241)*(m+1) >= 0; core_upper_general at Q = 241), and G 93 still
-- exceeds it - margin +6.46e-4, slightly LARGER than the 239/714
-- version's +6.35e-4 since 241/720 < 239/714. Integer cross-multiplication
-- only (Python Fraction pre-checked).
set_option maxRecDepth 400000 in
lemma G93_gt241 : (241 : ℚ) / 720 + 1 / (720 * (P 49 : ℚ)) < G 93 := by
  rw [G93_val, P49_val]
  norm_num

-- t267: SATURATION AT THE SHARPENED WALL, as kernel theorems. 509 is the
-- 94th prime >= 7 (primeList100.getD 93 0), so G 94 = G 93 * f7 509 =
-- G 93 * 508/509, and G 94 = 0.334709... < 241/720 = 0.334722... (margin
-- -1.27e-5, tighter than t265's -2.43e-5 against 239/714 but still
-- negative): the q >= 241 gate sharpens the CONSTANT but not the
-- THRESHOLD - omega >= 94 remains the exact limit of prod_ge_G.
lemma G94_getD : primeList100.getD 93 0 = 509 := by
  rfl

lemma f7_509 : f7 (509 : ℕ) = (508 : ℚ) / 509 := by
  simp only [f7]
  norm_num

lemma G94_eq : G 94 = G 93 * (508 : ℚ) / 509 := by
  have h : G 94 = G 93 * f7 (primeList100.getD 93 0) := G_succ 93
  rw [h, G94_getD, f7_509]
  ring

set_option maxRecDepth 400000 in
lemma G94_lt241 : G 94 < (241 : ℚ) / 720 := by
  rw [G94_eq, G93_val]
  norm_num

-- t265: P 94 = product of the 94 smallest primes >= 7 (7..509), 211 digits,
-- ~ 1.065e211 - the sharp size bound for omega(m) >= 94.
set_option maxRecDepth 200000 in
lemma P94_val : P 94 =
    1065469376239896285154691417675798323760186639648045766984054539414355599427602591426295100993597726606903562857276446751395378991953056647069689258639588897670183048990845023964702457431166168069738473510704801 := by
  norm_num [P, primeList100]

-- t267: post-hoc sharpening - once omega >= 94 is known, m >= P 94 kills
-- the correction even harder (1/(720*P 94) ~ 1.3e-213), and G 93 still
-- exceeds 241/720 + 1/(720*P 94) (same +6.46e-4 margin to 15 digits).
set_option maxRecDepth 800000 in
lemma G93_gt241_P94 : (241 : ℚ) / 720 + 1 / (720 * (P 94 : ℚ)) < G 93 := by
  rw [G93_val, P94_val]
  norm_num

/-- omega >= 94 version (t265): any set of primes >= 7 with card >= 94 has
prod >= P 94 = the product of the 94 smallest such primes, 7..509. -/
lemma prod_ge_P94_of_card_ge (S : Finset ℕ)
    (hS : ∀ q ∈ S, Nat.Prime q ∧ 7 ≤ q) (hcard : 94 ≤ S.card) :
    P 94 ≤ ∏ q ∈ S, q := by
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  have hT : ∀ q ∈ T, Nat.Prime q ∧ 7 ≤ q := fun q hq => hS q (hTsub hq)
  have hP : P 94 ≤ ∏ q ∈ T, q :=
    prod_ge_P 94 (by omega) T hT (by omega)
  have hle : ∏ q ∈ T, q ≤ ∏ q ∈ S, q :=
    Finset.prod_le_prod_of_subset_of_one_le' hTsub
      (fun i hi _ => by have h7 := (hS i hi).2; omega)
  omega

/-- t265: THE SHARP CARDINALITY JUMP of the q >= 239 world. The descent
identity 3*phi(m)*(q-1) = q*m+1 with q >= 239 gives
    phi(m)/m = (qm+1)/(3m(q-1)) <= (239m+1)/(714m) = 239/714 + 1/(714m),
the exact difference being 3(q-239)(m+1) >= 0, and m >= P 49 kills the
correction: 1/(714m) <= 1/(714*P 49) ~ 4e-98. The greedy product G 93
exceeds 239/714 + 1/(714*P 49) by +6.3e-4 (G93_gt), while G is antitone
and prod_ge_G bounds phi/m below by G omega(m): omega(m) <= 93 would give
G 93 <= phi/m <= 239/714 + 1/(714*P 49) < G 93. Sharp: G 94 (primes
7..509) is the FIRST greedy product below 239/714 (0.334709... <
0.334733..., margin -2.4e-5), so 94 is the true threshold of this method. -/
lemma core_q239_card94 (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq239 : 239 ≤ q) (hmsq : Squarefree m) (hmodd : m % 2 = 1)
    (hm3 : ¬ 3 ∣ m) (hm5 : ¬ 5 ∣ m) (hmP49 : P 49 ≤ m) :
    94 ≤ m.primeFactors.card := by
  by_contra hcon
  push_neg at hcon
  have hle : m.primeFactors.card ≤ 93 := by omega
  have hm0 : m ≠ 0 := by omega
  have hge7 := factors_ge_7 m hmodd hm3 hm5
  have hphi : (m.totient : ℚ) = ∏ r ∈ m.primeFactors, ((r - 1 : ℕ) : ℚ) := by
    exact_mod_cast phi_eq_prod_pred m hm0 hmsq
  have hprod : (m : ℚ) = ∏ r ∈ m.primeFactors, (r : ℚ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hmsq]
  have hdiv : (m.totient : ℚ) / (m : ℚ) = ∏ r ∈ m.primeFactors, f7 (r : ℕ) := by
    rw [hphi, hprod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have hr7 : 7 ≤ r := hge7 r hr
    have hcast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hcast]
    show ((r : ℚ) - 1) / (r : ℚ) = f7 r
    simp only [f7]
    have hr0 : (r : ℚ) ≠ 0 := by positivity
    field_simp
  -- the upper bound: the exact difference is 3*(q-239)*(m+1) >= 0
  have hq239' : (239 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq239
  have hφQ : (3 : ℚ) * (m.totient : ℚ) * ((q : ℚ) - 1) = (q : ℚ) * (m : ℚ) + 1 := by
    have hcast := congrArg (Nat.cast (R := ℚ)) heq
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 1 ≤ q)] at hcast
    exact hcast
  have h2 : (714 : ℚ) * (m.totient : ℚ) ≤ 239 * (m : ℚ) + 1 := by
    have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
    have h3 : (714 : ℚ) * (m.totient : ℚ) * ((q : ℚ) - 1)
        = 238 * ((q : ℚ) * (m : ℚ) + 1) := by
      calc (714 : ℚ) * (m.totient : ℚ) * ((q : ℚ) - 1)
          = 238 * ((3 : ℚ) * (m.totient : ℚ) * ((q : ℚ) - 1)) := by ring
        _ = 238 * ((q : ℚ) * (m : ℚ) + 1) := by rw [hφQ]
    have h4 : 238 * ((q : ℚ) * (m : ℚ) + 1) ≤ (239 * (m : ℚ) + 1) * ((q : ℚ) - 1) := by
      have hid : (239 * (m : ℚ) + 1) * ((q : ℚ) - 1) - 238 * ((q : ℚ) * (m : ℚ) + 1)
          = ((m : ℚ) + 1) * ((q : ℚ) - 239) := by ring
      have hnn : (0 : ℚ) ≤ ((m : ℚ) + 1) * ((q : ℚ) - 239) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    by_contra hcon2
    push_neg at hcon2
    have hlt : (239 * (m : ℚ) + 1) * ((q : ℚ) - 1)
        < (714 : ℚ) * (m.totient : ℚ) * ((q : ℚ) - 1) :=
      mul_lt_mul_of_pos_right hcon2 hq1
    linarith
  have hm0' : (0 : ℚ) < (m : ℚ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hupper : (m.totient : ℚ) / (m : ℚ) ≤ (239 * (m : ℚ) + 1) / (714 * (m : ℚ)) := by
    rw [div_le_div_iff₀ hm0' (mul_pos (by norm_num) hm0')]
    have hrw : (m.totient : ℚ) * (714 * (m : ℚ)) = (714 * (m.totient : ℚ)) * (m : ℚ) := by ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hlower : (G 93 : ℚ) ≤ ∏ r ∈ m.primeFactors, f7 (r : ℕ) := by
    have h1 : (G m.primeFactors.card : ℚ) ≤ ∏ r ∈ m.primeFactors, f7 (r : ℕ) :=
      prod_ge_G m.primeFactors.card (by omega) m.primeFactors
        (fun r hr => ⟨Nat.prime_of_mem_primeFactors hr, hge7 r hr⟩) rfl
    have hG : (G 93 : ℚ) ≤ G m.primeFactors.card :=
      G_anti_le 93 (by omega) m.primeFactors.card (by omega)
    linarith
  have hchain : (G 93 : ℚ) ≤ (239 * (m : ℚ) + 1) / (714 * (m : ℚ)) := by
    calc (G 93 : ℚ) ≤ ∏ r ∈ m.primeFactors, f7 (r : ℕ) := hlower
      _ = (m.totient : ℚ) / (m : ℚ) := hdiv.symm
      _ ≤ (239 * (m : ℚ) + 1) / (714 * (m : ℚ)) := hupper
  have hsplit : (239 * (m : ℚ) + 1) / (714 * (m : ℚ))
      = 239 / 714 + 1 / (714 * (m : ℚ)) := by
    have hm0'' : (m : ℚ) ≠ 0 := ne_of_gt hm0'
    field_simp
  rw [hsplit] at hchain
  have hP49pos : (0 : ℚ) < (P 49 : ℚ) := by
    have h : 0 < P 49 := by rw [P49_val]; omega
    exact_mod_cast h
  have hsmall : (1 : ℚ) / (714 * (m : ℚ)) ≤ 1 / (714 * (P 49 : ℚ)) := by
    apply one_div_le_one_div_of_le
    · exact mul_pos (by norm_num) hP49pos
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmP49) (by norm_num)
  have hfin : (G 93 : ℚ) ≤ 239 / 714 + 1 / (714 * (P 49 : ℚ)) := by linarith
  exact absurd hfin (not_le.mpr G93_gt)

/-- t267: THE SHARPENED-GATE cardinality jump. Identical argument to
core_q239_card94 at the t266 re-entry gate q >= 241: the descent identity
with q >= 241 gives    phi(m)/m <= (241m+1)/(720m) = 241/720 + 1/(720m),
the exact difference 3*(q-241)*(m+1) >= 0, and m >= P 49 bounds the
correction by ~4e-98. G 93 exceeds 241/720 + 1/(720*P 49) by +6.46e-4
(G93_gt241), G is antitone and prod_ge_G bounds phi/m below by G omega(m):
omega(m) <= 93 would give G 93 <= phi/m <= 241/720 + 1/(720*P 49) < G 93.
The threshold is UNCHANGED (94) - only the constant sharpens, 241/720 <
239/714 - and G 94 < 241/720 (G94_lt241) confirms the greedy method is
still exhausted at 94. -/
lemma core_q241_card94 (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq241 : 241 ≤ q) (hmsq : Squarefree m) (hmodd : m % 2 = 1)
    (hm3 : ¬ 3 ∣ m) (hm5 : ¬ 5 ∣ m) (hmP49 : P 49 ≤ m) :
    94 ≤ m.primeFactors.card := by
  by_contra hcon
  push_neg at hcon
  have hle : m.primeFactors.card ≤ 93 := by omega
  have hm0 : m ≠ 0 := by omega
  have hge7 := factors_ge_7 m hmodd hm3 hm5
  have hphi : (m.totient : ℚ) = ∏ r ∈ m.primeFactors, ((r - 1 : ℕ) : ℚ) := by
    exact_mod_cast phi_eq_prod_pred m hm0 hmsq
  have hprod : (m : ℚ) = ∏ r ∈ m.primeFactors, (r : ℚ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hmsq]
  have hdiv : (m.totient : ℚ) / (m : ℚ) = ∏ r ∈ m.primeFactors, f7 (r : ℕ) := by
    rw [hphi, hprod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have hr7 : 7 ≤ r := hge7 r hr
    have hcast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hcast]
    show ((r : ℚ) - 1) / (r : ℚ) = f7 r
    simp only [f7]
    have hr0 : (r : ℚ) ≠ 0 := by positivity
    field_simp
  -- the upper bound: the exact difference is 3*(q-241)*(m+1) >= 0
  have hq241' : (241 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq241
  have hφQ : (3 : ℚ) * (m.totient : ℚ) * ((q : ℚ) - 1) = (q : ℚ) * (m : ℚ) + 1 := by
    have hcast := congrArg (Nat.cast (R := ℚ)) heq
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_sub (by omega : 1 ≤ q)] at hcast
    exact hcast
  have h2 : (720 : ℚ) * (m.totient : ℚ) ≤ 241 * (m : ℚ) + 1 := by
    have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
    have h3 : (720 : ℚ) * (m.totient : ℚ) * ((q : ℚ) - 1)
        = 240 * ((q : ℚ) * (m : ℚ) + 1) := by
      calc (720 : ℚ) * (m.totient : ℚ) * ((q : ℚ) - 1)
          = 240 * ((3 : ℚ) * (m.totient : ℚ) * ((q : ℚ) - 1)) := by ring
        _ = 240 * ((q : ℚ) * (m : ℚ) + 1) := by rw [hφQ]
    have h4 : 240 * ((q : ℚ) * (m : ℚ) + 1) ≤ (241 * (m : ℚ) + 1) * ((q : ℚ) - 1) := by
      have hid : (241 * (m : ℚ) + 1) * ((q : ℚ) - 1) - 240 * ((q : ℚ) * (m : ℚ) + 1)
          = ((m : ℚ) + 1) * ((q : ℚ) - 241) := by ring
      have hnn : (0 : ℚ) ≤ ((m : ℚ) + 1) * ((q : ℚ) - 241) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    by_contra hcon2
    push_neg at hcon2
    have hlt : (241 * (m : ℚ) + 1) * ((q : ℚ) - 1)
        < (720 : ℚ) * (m.totient : ℚ) * ((q : ℚ) - 1) :=
      mul_lt_mul_of_pos_right hcon2 hq1
    linarith
  have hm0' : (0 : ℚ) < (m : ℚ) := by
    have : 0 < m := by omega
    exact_mod_cast this
  have hupper : (m.totient : ℚ) / (m : ℚ) ≤ (241 * (m : ℚ) + 1) / (720 * (m : ℚ)) := by
    rw [div_le_div_iff₀ hm0' (mul_pos (by norm_num) hm0')]
    have hrw : (m.totient : ℚ) * (720 * (m : ℚ)) = (720 * (m.totient : ℚ)) * (m : ℚ) := by ring
    rw [hrw]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hlower : (G 93 : ℚ) ≤ ∏ r ∈ m.primeFactors, f7 (r : ℕ) := by
    have h1 : (G m.primeFactors.card : ℚ) ≤ ∏ r ∈ m.primeFactors, f7 (r : ℕ) :=
      prod_ge_G m.primeFactors.card (by omega) m.primeFactors
        (fun r hr => ⟨Nat.prime_of_mem_primeFactors hr, hge7 r hr⟩) rfl
    have hG : (G 93 : ℚ) ≤ G m.primeFactors.card :=
      G_anti_le 93 (by omega) m.primeFactors.card (by omega)
    linarith
  have hchain : (G 93 : ℚ) ≤ (241 * (m : ℚ) + 1) / (720 * (m : ℚ)) := by
    calc (G 93 : ℚ) ≤ ∏ r ∈ m.primeFactors, f7 (r : ℕ) := hlower
      _ = (m.totient : ℚ) / (m : ℚ) := hdiv.symm
      _ ≤ (241 * (m : ℚ) + 1) / (720 * (m : ℚ)) := hupper
  have hsplit : (241 * (m : ℚ) + 1) / (720 * (m : ℚ))
      = 241 / 720 + 1 / (720 * (m : ℚ)) := by
    have hm0'' : (m : ℚ) ≠ 0 := ne_of_gt hm0'
    field_simp
  rw [hsplit] at hchain
  have hP49pos : (0 : ℚ) < (P 49 : ℚ) := by
    have h : 0 < P 49 := by rw [P49_val]; omega
    exact_mod_cast h
  have hsmall : (1 : ℚ) / (720 * (m : ℚ)) ≤ 1 / (720 * (P 49 : ℚ)) := by
    apply one_div_le_one_div_of_le
    · exact mul_pos (by norm_num) hP49pos
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmP49) (by norm_num)
  have hfin : (G 93 : ℚ) ≤ 241 / 720 + 1 / (720 * (P 49 : ℚ)) := by linarith
  exact absurd hfin (not_le.mpr G93_gt241)

/-- t265: 2-ADIC GATE of the q >= 239 world (the analogue of the now-vacuous
q = 7 gate q7_two_adic_gate). omega(m) >= 94 makes every factor p - 1 of
phi(m) = prod (p-1) even, so 2^94 | phi(m); q odd (q >= 239 prime) gives
2 | q - 1. Hence 2^95 | 3*phi(m)*(q-1) = q*m + 1: the surviving cofactor
lives in a single residue class mod 2^95. -/
lemma core_two_adic_95 (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hmsq : Squarefree m) (hmodd : m % 2 = 1) (hcard : 94 ≤ m.primeFactors.card)
    (hqodd : q % 2 = 1) : 2 ^ 95 ∣ q * m + 1 := by
  have hm0 : m ≠ 0 := by omega
  have hphi : m.totient = ∏ p ∈ m.primeFactors, (p - 1) :=
    phi_eq_prod_pred m hm0 hmsq
  have h2 : ∀ p ∈ m.primeFactors, 2 ∣ p - 1 := by
    intro p hp
    have hro : p % 2 = 1 := by
      by_contra h'
      have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      have h2m : 2 ∣ m := Nat.dvd_trans h2p (Nat.dvd_of_mem_primeFactors hp)
      have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2m
      omega
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hpow : 2 ^ m.primeFactors.card ∣ ∏ p ∈ m.primeFactors, (p - 1) :=
    two_pow_dvd_prod _ _ h2
  have h94 : 2 ^ 94 ∣ m.totient := by
    rw [hphi]
    exact Nat.dvd_trans (pow_dvd_pow 2 hcard) hpow
  obtain ⟨t, ht⟩ := h94
  have h2q : 2 ∣ q - 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨s, hs⟩ := h2q
  rw [← heq, ht, hs]
  exact ⟨3 * t * s, by ring⟩

/-! ## t261: the SMALL-FACTOR case of the open core is DEAD (the m-gate).

    G 43 = prod (1 - 1/p) over ALL 43 primes 7..199 is the minimum of
    phi(m)/m over squarefree odd m with 3,5 !| m and every prime factor
    < 200 (factors >= 7 come from hodd/3/5; the FULL set minimizes since
    each f7 p < 1, so any proper subset has a larger product). With the
    descent identities q*d = 3*phi(m)+1 and d*(q-1) = m+1, 3 <= d, 7 <= q,
    the bound phi/m >= G 43 forces:
      * q <= 7:  if q >= 8 then d*(q - 3*G43*(q-1)) >= 1 - 3*G43 with
        d >= 3 collapses the chain to G 43 <= 23/60, false (G 43 > 23/60,
        margin +6.3e-3);
      * q = 7:  m = 6d - 1, and d >= 14 collapses to G 43 <= 97/249,
        false (G 43 > 97/249, margin +4.7e-5 - the thin one);
      * d <= 13, so m = 6d - 1 <= 77 - contradicting m >= P 40 = 3.4e73.
    Every surviving descent pair in the d >= 3 branch therefore has a
    prime factor of m >= 200: the m-gate, kernel-proved. -/

set_option maxRecDepth 100000 in
lemma G43_val : G 43
    = (18392170094743899501225060817405022942503278477312000000000000 : ℚ)
      / 47207235513753656979626880173334817417470530133964196593860667 := by
  norm_num [G, f7, primeList100]

-- The five exact thresholds that kill the small-factor case, in order of
-- use. Margins (exact rational, norm_num-verified):
--   G 43 - 1/3   = +5.63e-2   (sign of 1 - 3*G43)
--   G 43 - 7/18  = +7.16e-4   (q = 7, d <= 13 step)
--   G 43 - 97/249 = +4.67e-5  (the thin one)
--   G 43 - 8/21  = +8.65e-3   (q >= 8 collapse)
--   G 43 - 23/60 = +6.27e-3   (q >= 8 collapse, final)
lemma G43_gt_third : (1 : ℚ) / 3 < G 43 := by
  rw [G43_val]; norm_num

lemma G43_gt_7_18 : (7 : ℚ) / 18 < G 43 := by
  rw [G43_val]; norm_num

lemma G43_gt_97_249 : (97 : ℚ) / 249 < G 43 := by
  rw [G43_val]; norm_num

lemma G43_gt_8_21 : (8 : ℚ) / 21 < G 43 := by
  rw [G43_val]; norm_num

lemma G43_gt_23_60 : (23 : ℚ) / 60 < G 43 := by
  rw [G43_val]; norm_num

set_option maxRecDepth 200000 in
lemma getD43_prime (j : ℕ) (hj : j < 43) : Nat.Prime (primeList100.getD j 0) := by
  interval_cases j <;> decide

-- Antitone of the f7-product under set inclusion (each f7 p <= 1): the
-- LARGER set has the SMALLER product.
lemma f7_prod_anti {S T : Finset ℕ} (h : S ⊆ T) :
    ∏ r ∈ T, f7 r ≤ ∏ r ∈ S, f7 r := by
  have h1 : ∏ r ∈ T, f7 r = (∏ r ∈ S, f7 r) * (∏ r ∈ T \ S, f7 r) :=
    (Finset.prod_sdiff h).symm.trans (mul_comm _ _)
  have h2 : ∏ r ∈ T \ S, f7 r ≤ 1 :=
    Finset.prod_le_one (fun r _ => f7_nonneg_total r) (fun r _ => f7_le_one_total r)
  have h3 : (0 : ℚ) ≤ ∏ r ∈ S, f7 r :=
    Finset.prod_nonneg (fun r _ => f7_nonneg_total r)
  calc ∏ r ∈ T, f7 r = (∏ r ∈ S, f7 r) * (∏ r ∈ T \ S, f7 r) := h1
    _ ≤ (∏ r ∈ S, f7 r) * 1 := mul_le_mul_of_nonneg_left h2 h3
    _ = ∏ r ∈ S, f7 r := by ring

/-- THE SMALL-FACTOR CASE OF THE CORE IS DEAD. If a descent pair
    (m, q, d) - q*d = 3*phi(m)+1, d*(q-1) = m+1, 3 <= d, 7 <= q - had every
    prime factor of m below 200, then phi(m)/m >= G 43 (the minimum over
    squarefree odd m, 3,5 !| m, with factors in the 43 primes 7..199) would
    force q = 7 and d <= 13, hence m = 6d - 1 <= 77, contradicting
    m >= P 40 = 3.4e73. So m has a prime factor >= 200 (m_gate_of_core).
    The remaining open core is confined to m with a LARGE prime factor. -/
lemma core_small_factors_dead (m q d : ℕ)
    (hid1 : q * d = 3 * m.totient + 1) (hid2 : d * (q - 1) = m + 1)
    (hd3 : 3 ≤ d) (hq7 : 7 ≤ q) (hm0 : 0 < m)
    (hmsq : Squarefree m) (hmodd : m % 2 = 1) (hm3 : ¬ 3 ∣ m) (hm5 : ¬ 5 ∣ m)
    (hbig : P 40 ≤ m) (hsmall : ∀ p ∈ m.primeFactors, p < 200) : False := by
  have hge7 := factors_ge_7 m hmodd hm3 hm5
  -- phi(m)/m = prod f7 over the prime factors (t259 pattern)
  have hm0' : m ≠ 0 := Nat.ne_of_gt hm0
  have hphi : (m.totient : ℚ) = ∏ r ∈ m.primeFactors, ((r - 1 : ℕ) : ℚ) := by
    exact_mod_cast phi_eq_prod_pred m hm0' hmsq
  have hprod : (m : ℚ) = ∏ r ∈ m.primeFactors, (r : ℚ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hmsq]
  have hdiv : (m.totient : ℚ) / (m : ℚ) = ∏ r ∈ m.primeFactors, f7 (r : ℕ) := by
    rw [hphi, hprod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have hr7 : 7 ≤ r := hge7 r hr
    have hcast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hcast]
    show ((r : ℚ) - 1) / (r : ℚ) = f7 r
    simp only [f7]
    have hr0 : (r : ℚ) ≠ 0 := by positivity
    field_simp
  -- G 43 <= phi(m)/m: primeFactors sits inside the 43 primes 7..199, and
  -- the full-set product is the minimum.
  have hlower : G 43 ≤ (m.totient : ℚ) / (m : ℚ) := by
    have hT43card : ((primeList100.take 43).toFinset).card = 43 :=
      card_take_toFinset 43 (by omega)
    have hT43 : ∀ r ∈ (primeList100.take 43).toFinset, Nat.Prime r ∧ 7 ≤ r := by
      intro r hr
      rw [List.mem_toFinset, mem_take_iff 43 (by omega)] at hr
      obtain ⟨j, hj, hjr⟩ := hr
      have hj43 : j < 43 := Finset.mem_range.mp hj
      exact ⟨by rw [← hjr]; exact getD43_prime j hj43,
        by rw [← hjr]; exact getD_ge7 j (by omega)⟩
    have hsub : m.primeFactors ⊆ (primeList100.take 43).toFinset := by
      intro p hp
      have hplt : p < primeList100.getD 43 0 := by
        have h211 : primeList100.getD 43 0 = 211 := by rfl
        have := hsmall p hp
        rw [h211]; omega
      rw [List.mem_toFinset]
      exact list_minimal 43 (by omega) p (hge7 p hp)
        (Nat.prime_of_mem_primeFactors hp) hplt
    calc G 43
        ≤ ∏ r ∈ (primeList100.take 43).toFinset, f7 r :=
          prod_ge_G 43 (by omega) _ hT43 hT43card
      _ ≤ ∏ r ∈ m.primeFactors, f7 r := f7_prod_anti hsub
      _ = (m.totient : ℚ) / (m : ℚ) := hdiv.symm
  -- phi/m = (q*d - 1)/(3*m) from hid1; hence 3*G43*m <= q*d - 1
  have hid1Q : (q : ℚ) * (d : ℚ) = 3 * (m.totient : ℚ) + 1 := by
    exact_mod_cast hid1
  have hid2Q : (d : ℚ) * ((q : ℚ) - 1) = (m : ℚ) + 1 := by
    have hq1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    have hcast : ((d * (q - 1) : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) := by
      exact_mod_cast hid2
    rw [Nat.cast_mul, hq1, Nat.cast_add, Nat.cast_one] at hcast
    exact hcast
  have hmQ : (m : ℚ) = (d : ℚ) * ((q : ℚ) - 1) - 1 := by linarith [hid2Q]
  have hmposQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm0
  have h3m : (0 : ℚ) < 3 * (m : ℚ) := by linarith
  have h6 : 3 * G 43 * (m : ℚ) ≤ (q : ℚ) * (d : ℚ) - 1 := by
    have hphi_eq : (m.totient : ℚ) = ((q : ℚ) * (d : ℚ) - 1) / 3 := by
      linarith [hid1Q]
    have hdiv2 : (m.totient : ℚ) / (m : ℚ)
        = ((q : ℚ) * (d : ℚ) - 1) / (3 * (m : ℚ)) := by
      rw [hphi_eq, div_div]
    rw [hdiv2] at hlower
    rw [le_div_iff₀ h3m] at hlower
    linarith [hlower]
  -- q >= 8 is impossible: the chain collapses to G 43 <= 23/60
  have hqle7 : q ≤ 7 := by
    by_contra hq8
    push_neg at hq8
    have hq8' : (8 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (by omega : 8 ≤ q)
    have hX : (q : ℚ) - 3 * G 43 * ((q : ℚ) - 1) ≤ 8 - 21 * G 43 := by
      have hid : (q : ℚ) - 3 * G 43 * ((q : ℚ) - 1)
          = (q : ℚ) * (1 - 3 * G 43) + 3 * G 43 := by ring
      rw [hid]
      have hmul : (q : ℚ) * (1 - 3 * G 43) ≤ 8 * (1 - 3 * G 43) :=
        mul_le_mul_of_nonpos_right hq8'
          (by linarith [G43_gt_third] : (1 : ℚ) - 3 * G 43 ≤ 0)
      linarith
    have hXneg : (q : ℚ) - 3 * G 43 * ((q : ℚ) - 1) < 0 := by
      linarith [G43_gt_8_21]
    have hdX : (d : ℚ) * ((q : ℚ) - 3 * G 43 * ((q : ℚ) - 1))
        ≤ 3 * ((q : ℚ) - 3 * G 43 * ((q : ℚ) - 1)) := by
      have hdm : ((d : ℚ) - 3)
          * ((q : ℚ) - 3 * G 43 * ((q : ℚ) - 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (by exact_mod_cast hd3) : 0 ≤ (d : ℚ) - 3)
          (by linarith [hXneg])
      linarith
    have h6' : (d : ℚ) * ((q : ℚ) - 3 * G 43 * ((q : ℚ) - 1)) ≥ 1 - 3 * G 43 := by
      have h6m : 3 * G 43 * (m : ℚ)
          = 3 * G 43 * ((d : ℚ) * ((q : ℚ) - 1)) - 3 * G 43 := by
        rw [hmQ]; ring
      rw [h6m] at h6
      linarith [h6]
    have hstep : (1 : ℚ) - 3 * G 43 ≤ 3 * (8 - 21 * G 43) := by
      linarith [hdX, h6', hX]
    have hfin : G 43 ≤ 23 / 60 := by linarith [hstep]
    linarith [G43_gt_23_60]
  -- so q = 7, m = 6d - 1, and d >= 14 collapses to G 43 <= 97/249
  have hq7' : q = 7 := by omega
  subst hq7'
  norm_num at hid1 hid2 h6 hmQ ⊢
  have hm6 : m = 6 * d - 1 := by omega
  have hd13 : d ≤ 13 := by
    by_contra hd14
    push_neg at hd14
    have hd14' : (14 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd14
    have hX7 : (7 : ℚ) - 18 * G 43 < 0 := by linarith [G43_gt_7_18]
    have h6' : (d : ℚ) * (7 - 18 * G 43) ≥ 1 - 3 * G 43 := by
      have h6m : 3 * G 43 * (m : ℚ) = 18 * G 43 * (d : ℚ) - 3 * G 43 := by
        rw [hmQ]; ring
      rw [h6m] at h6
      linarith [h6]
    have hdX : (d : ℚ) * (7 - 18 * G 43) ≤ 14 * (7 - 18 * G 43) :=
      mul_le_mul_of_nonpos_right hd14' (by linarith [hX7])
    have hfin : G 43 ≤ 97 / 249 := by linarith [h6', hdX]
    linarith [G43_gt_97_249]
  have hm77 : m ≤ 77 := by
    rw [hm6]; omega
  have hPbig :
      (34363104730862000283318696294522479033287461609986365839758890517342644313 : ℕ) ≤ m := by
    rw [← P40_val]; exact hbig
  have hcontra :
      (34363104730862000283318696294522479033287461609986365839758890517342644313 : ℕ) ≤ 77 :=
    Nat.le_trans hPbig hm77
  norm_num at hcontra

/-- THE m-GATE (t261): every surviving descent pair of the d >= 3 branch
    has a prime factor of m >= 200. This is the gate the inlined bridge
    wanted for m (t259 re-scoped it as needing real-log plumbing; the G 43
    minimum-product route makes it exact-rational instead). -/
lemma m_gate_of_core (m q d : ℕ)
    (hid1 : q * d = 3 * m.totient + 1) (hid2 : d * (q - 1) = m + 1)
    (hd3 : 3 ≤ d) (hq7 : 7 ≤ q) (hm0 : 0 < m)
    (hmsq : Squarefree m) (hmodd : m % 2 = 1) (hm3 : ¬ 3 ∣ m) (hm5 : ¬ 5 ∣ m)
    (hbig : P 40 ≤ m) : ∃ p ∈ m.primeFactors, 200 ≤ p := by
  by_contra hcon
  push_neg at hcon
  exact core_small_factors_dead m q d hid1 hid2 hd3 hq7 hm0 hmsq hmodd
    hm3 hm5 hbig hcon

/-! ## t262: q-split cardinality rigidity for the open core.

    The descent identity 3*phi(m)*(q-1) = q*m+1 pins phi(m)/m to a
    q-dependent value, and the greedy-product thresholds pin it from below:
      * q = 7 (core_q7_card44): 18*phi(m) = 7*m+1 EXACTLY, so
        phi/m = (7m+1)/(18m) > 7/18. But phi/m >= G omega >= G 43 > 7/18
        (G43_gt_7_18) whenever omega <= 43 - and the exact cross-multiplication
        with G 43 > 97/249 (97/249*18 = 582/83, 582/83 - 7 = 1/83) forces
        m < 83 < P 40. So q = 7 => omega(m) >= 44. SHARP for this method:
        G 44 = G 43 * 210/211 = 0.387758... < 7/18 = 0.388888... is the
        first greedy product below 7/18.
      * q >= 8 (core_q8_card49): phi/m = (qm+1)/(3m(q-1)) <= (8m+1)/(21m),
        the difference being exactly 3m(q-8)(m+1) >= 0 (ring identity).
        With G 48 > 8/21 (G48_gt) and 21*G 48 - 8 > 1/1100 (exact rational,
        norm_num on G48_val; the true gap is 9.70e-4, the exact route gives
        m <= 1030), omega <= 48 forces m < 1100 < P 40. So q >= 8 =>
        omega(m) >= 49. SHARP: G 49 = 0.379404... < 8/21 is the first
        greedy product below 8/21 (t258).
    MERGED (core_card_upgrade): the open core carries omega(m) >= 44,
    strictly stronger than card_ge_forty_of_core's 40. -/

lemma core_q7_card44 (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq7 : q = 7) (hmsq : Squarefree m) (hmodd : m % 2 = 1)
    (hm3 : ¬ 3 ∣ m) (hm5 : ¬ 5 ∣ m) (hmP40 : P 40 ≤ m) :
    44 ≤ m.primeFactors.card := by
  by_contra hcon
  have hle : m.primeFactors.card ≤ 43 := by omega
  -- m >= 7 (same preamble as card_ge_forty_of_core)
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, Nat.totient_zero] at heq
    omega
  have hm_ne1 : m ≠ 1 := by
    intro h
    rw [h, Nat.totient_one] at heq
    omega
  have hm7 : 7 ≤ m := by
    by_contra hlt
    have hle6 : m ≤ 6 := by omega
    interval_cases m <;> omega
  have hge7 := factors_ge_7 m hmodd hm3 hm5
  -- phi/m = prod f7 over the prime factors (t259 pattern)
  have hphi : (m.totient : ℚ) = ∏ r ∈ m.primeFactors, ((r - 1 : ℕ) : ℚ) := by
    exact_mod_cast phi_eq_prod_pred m hm0 hmsq
  have hprod : (m : ℚ) = ∏ r ∈ m.primeFactors, (r : ℚ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hmsq]
  have hdiv : (m.totient : ℚ) / (m : ℚ) = ∏ r ∈ m.primeFactors, f7 (r : ℕ) := by
    rw [hphi, hprod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have hr7 : 7 ≤ r := hge7 r hr
    have hcast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hcast]
    show ((r : ℚ) - 1) / (r : ℚ) = f7 r
    simp only [f7]
    have hr0 : (r : ℚ) ≠ 0 := by positivity
    field_simp
  -- the q = 7 identity: 18 * phi(m) = 7 * m + 1, so phi/m = (7m+1)/(18m)
  have heq7 : 18 * m.totient = 7 * m + 1 := by
    rw [hq7] at heq
    omega
  have h18 : (18 : ℚ) * (m.totient : ℚ) = 7 * (m:ℚ) + 1 := by
    exact_mod_cast heq7
  have hphiQ : (m.totient : ℚ) = (7 * (m:ℚ) + 1) / 18 := by
    rw [eq_div_iff (by norm_num : (18:ℚ) ≠ 0)]
    linarith
  -- G 43 <= phi/m = (7m+1)/(18m), cross-multiplied
  have hlower : (G m.primeFactors.card : ℚ) ≤ ∏ r ∈ m.primeFactors, f7 (r : ℕ) :=
    prod_ge_G m.primeFactors.card (by omega) m.primeFactors
      (fun r hr => ⟨Nat.prime_of_mem_primeFactors hr, hge7 r hr⟩) rfl
  have hG43 : (G 43 : ℚ) ≤ G m.primeFactors.card :=
    G_anti_le 43 (by omega) m.primeFactors.card (by omega)
  have hmposQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hchain : (G 43 : ℚ) ≤ (7 * (m:ℚ) + 1) / (18 * (m:ℚ)) := by
    calc (G 43 : ℚ) ≤ G m.primeFactors.card := hG43
      _ ≤ ∏ r ∈ m.primeFactors, f7 (r : ℕ) := hlower
      _ = (m.totient:ℚ)/(m:ℚ) := hdiv.symm
      _ = (7 * (m:ℚ) + 1) / (18 * (m:ℚ)) := by rw [hphiQ, div_div]
  have hden : (0 : ℚ) < 18 * (m : ℚ) := by positivity
  have hchain' : (G 43 : ℚ) * (18 * (m:ℚ)) ≤ 7 * (m:ℚ) + 1 := by
    rwa [le_div_iff₀ hden] at hchain
  -- 97/249 < G 43 and 97/249 * 18 = 582/83, 582/83 - 7 = 1/83: m < 83
  have h1 : (97/249 : ℚ) * (18 * (m:ℚ)) < (G 43 : ℚ) * (18 * (m:ℚ)) :=
    mul_lt_mul_of_pos_right G43_gt_97_249 hden
  have hlt : (97/249 : ℚ) * (18 * (m:ℚ)) < 7 * (m:ℚ) + 1 :=
    lt_of_lt_of_le h1 hchain'
  have e : (97/249 : ℚ) * (18 * (m:ℚ)) = (582/83 : ℚ) * (m:ℚ) := by ring
  rw [e] at hlt
  have hm83 : m < 83 := by
    have h2 : (m:ℚ) < 83 := by linarith
    exact_mod_cast h2
  have hbig : ¬ (P 40 ≤ 82) := by rw [P40_val]; norm_num
  exact hbig (Nat.le_trans hmP40 (by omega))

lemma core_q8_card49 (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq8 : 8 ≤ q) (hmsq : Squarefree m) (hmodd : m % 2 = 1)
    (hm3 : ¬ 3 ∣ m) (hm5 : ¬ 5 ∣ m) (hmP40 : P 40 ≤ m) :
    49 ≤ m.primeFactors.card := by
  by_contra hcon
  have hle : m.primeFactors.card ≤ 48 := by omega
  -- m >= 7 (same preamble)
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, Nat.totient_zero] at heq
    omega
  have hm_ne1 : m ≠ 1 := by
    intro h
    rw [h, Nat.totient_one] at heq
    omega
  have hm7 : 7 ≤ m := by
    by_contra hlt
    have hle6 : m ≤ 6 := by omega
    interval_cases m <;> omega
  have hge7 := factors_ge_7 m hmodd hm3 hm5
  have hphi : (m.totient : ℚ) = ∏ r ∈ m.primeFactors, ((r - 1 : ℕ) : ℚ) := by
    exact_mod_cast phi_eq_prod_pred m hm0 hmsq
  have hprod : (m : ℚ) = ∏ r ∈ m.primeFactors, (r : ℚ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hmsq]
  have hdiv : (m.totient : ℚ) / (m : ℚ) = ∏ r ∈ m.primeFactors, f7 (r : ℕ) := by
    rw [hphi, hprod, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun r hr => ?_)
    have hr7 : 7 ≤ r := hge7 r hr
    have hcast : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hcast]
    show ((r : ℚ) - 1) / (r : ℚ) = f7 r
    simp only [f7]
    have hr0 : (r : ℚ) ≠ 0 := by positivity
    field_simp
  -- phi/m = (qm+1)/(3m(q-1)) from the descent identity (t259 pattern)
  have hq8' : (8 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq8
  have hm7' : (7 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm7
  have hq1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have e1 : ((3 * m.totient * (q - 1) : ℕ) : ℚ)
      = 3 * (m.totient : ℚ) * ((q : ℚ) - 1) := by
    push_cast
    simp only [hq1]
  have e2 : ((q * m + 1 : ℕ) : ℚ) = (q : ℚ) * (m : ℚ) + 1 := by
    push_cast
    ring
  have h1 : ((3 * m.totient * (q - 1) : ℕ) : ℚ) = ((q * m + 1 : ℕ) : ℚ) := by
    exact_mod_cast heq
  rw [e1, e2] at h1
  -- h1 : 3 * phi(m) * (q - 1) = q * m + 1 in Q
  have hq1' : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have hmposQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have h3q1 : (0 : ℚ) < 3 * ((q : ℚ) - 1) := by linarith
  have hden : (0 : ℚ) < 3 * ((q : ℚ) - 1) * (m : ℚ) :=
    mul_pos h3q1 hmposQ
  have hphi_eq : (m.totient : ℚ)
      = ((q : ℚ) * (m : ℚ) + 1) / (3 * ((q : ℚ) - 1)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) (ne_of_gt hq1'))]
    linarith [h1]
  -- the q >= 8 upper bound: phi/m <= (8m+1)/(21m), difference 3m(q-8)(m+1)
  have hup : (m.totient : ℚ) / (m : ℚ) ≤ (8 * (m:ℚ) + 1) / (21 * (m:ℚ)) := by
    rw [hphi_eq, div_div]
    rw [div_le_div_iff₀ hden (by positivity : (0:ℚ) < 21 * (m:ℚ))]
    have hfac : (0 : ℚ) ≤ ((q : ℚ) - 8) * ((m:ℚ) + 1) := by
      apply mul_nonneg <;> linarith
    calc ((q:ℚ) * (m:ℚ) + 1) * (21 * (m:ℚ))
        ≤ ((q:ℚ) * (m:ℚ) + 1) * (21 * (m:ℚ))
            + 3 * (m:ℚ) * (((q:ℚ) - 8) * ((m:ℚ) + 1)) :=
          le_add_of_nonneg_right (mul_nonneg (by positivity) hfac)
      _ = (8 * (m:ℚ) + 1) * (3 * ((q:ℚ) - 1) * (m:ℚ)) := by ring
  -- G 48 <= phi/m <= (8m+1)/(21m), cross-multiplied
  have hlower : (G m.primeFactors.card : ℚ) ≤ ∏ r ∈ m.primeFactors, f7 (r : ℕ) :=
    prod_ge_G m.primeFactors.card (by omega) m.primeFactors
      (fun r hr => ⟨Nat.prime_of_mem_primeFactors hr, hge7 r hr⟩) rfl
  have hG48 : (G 48 : ℚ) ≤ G m.primeFactors.card :=
    G_anti_le 48 (by omega) m.primeFactors.card (by omega)
  have hchain : (G 48 : ℚ) ≤ (8 * (m:ℚ) + 1) / (21 * (m:ℚ)) := by
    calc (G 48 : ℚ) ≤ G m.primeFactors.card := hG48
      _ ≤ ∏ r ∈ m.primeFactors, f7 (r : ℕ) := hlower
      _ = (m.totient:ℚ)/(m:ℚ) := hdiv.symm
      _ ≤ (8 * (m:ℚ) + 1) / (21 * (m:ℚ)) := hup
  have h2 : (G 48 : ℚ) * (21 * (m:ℚ)) ≤ 8 * (m:ℚ) + 1 := by
    rwa [le_div_iff₀ (by positivity : (0:ℚ) < 21 * (m:ℚ))] at hchain
  -- 21*G 48 - 8 > 1/1100 (exact rational): m < 1100 < P 40
  have hc : (1:ℚ)/1100 < 21 * G 48 - 8 := by
    rw [G48_val]; norm_num
  have h3 : (1/1100 : ℚ) * (m:ℚ) < 1 := by
    have h4 : (1/1100 : ℚ) * (m:ℚ) < (21 * G 48 - 8) * (m:ℚ) :=
      mul_lt_mul_of_pos_right hc hmposQ
    have h5 : (21 * G 48 - 8) * (m:ℚ) ≤ 1 := by
      have e : (21 * (G 48:ℚ) - 8) * (m:ℚ)
          = (G 48:ℚ) * (21 * (m:ℚ)) - 8 * (m:ℚ) := by ring
      rw [e]; linarith
    linarith
  have hm1100 : m < 1100 := by
    have h2' : (m:ℚ) < 1100 := by linarith
    exact_mod_cast h2'
  have hbig : ¬ (P 40 ≤ 1099) := by rw [P40_val]; norm_num
  exact hbig (Nat.le_trans hmP40 (by omega))

/-- t263: PER-CASE SHARP SIZE, q = 7: core_q7_card44 gives omega(m) >= 44,
so m >= P 44 = the product of the 44 smallest primes >= 7 (7..211)
= 54859...95697 ~ 5.5e82 - strictly sharper than the generic P 40. -/
lemma core_q7_mP44 (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq7 : q = 7) (hmsq : Squarefree m) (hmodd : m % 2 = 1)
    (hm3 : ¬ 3 ∣ m) (hm5 : ¬ 5 ∣ m) (hmP40 : P 40 ≤ m) :
    P 44 ≤ m := by
  have hcard : 44 ≤ m.primeFactors.card :=
    core_q7_card44 m q heq hq7 hmsq hmodd hm3 hm5 hmP40
  have hfac : ∀ p ∈ m.primeFactors, Nat.Prime p ∧ 7 ≤ p := by
    intro p hp
    exact ⟨Nat.prime_of_mem_primeFactors hp, factors_ge_7 m hmodd hm3 hm5 p hp⟩
  have hP : P 44 ≤ ∏ p ∈ m.primeFactors, p :=
    prod_ge_P44_of_card_ge m.primeFactors hfac hcard
  rwa [Nat.prod_primeFactors_of_squarefree hmsq] at hP

/-- t263: PER-CASE SHARP SIZE, q >= 8: core_q8_card49 gives omega(m) >= 49,
so m >= P 49 = the product of the 49 smallest primes >= 7 (7..239)
= 35413...65351 ~ 3.5e94 - the maximal sharpening of this method. -/
lemma core_q8_mP49 (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq8 : 8 ≤ q) (hmsq : Squarefree m) (hmodd : m % 2 = 1)
    (hm3 : ¬ 3 ∣ m) (hm5 : ¬ 5 ∣ m) (hmP40 : P 40 ≤ m) :
    P 49 ≤ m := by
  have hcard : 49 ≤ m.primeFactors.card :=
    core_q8_card49 m q heq hq8 hmsq hmodd hm3 hm5 hmP40
  have hfac : ∀ p ∈ m.primeFactors, Nat.Prime p ∧ 7 ≤ p := by
    intro p hp
    exact ⟨Nat.prime_of_mem_primeFactors hp, factors_ge_7 m hmodd hm3 hm5 p hp⟩
  have hP : P 49 ≤ ∏ p ∈ m.primeFactors, p :=
    prod_ge_P49_of_card_ge m.primeFactors hfac hcard
  rwa [Nat.prod_primeFactors_of_squarefree hmsq] at hP

/-- t263: CONGRUENCE PACKAGE of the q = 7 world. With q = 7 the descent
identities read 7*d = 3*phi(m)+1 and 6*d = m+1 (d >= 3). Pure linear
arithmetic then forces (all omega): d = 1 [MOD 3], hence d >= 4;
m = 6d - 1 = 5 [MOD 18]; and the combined equation 18*phi(m) = 7*m + 1. -/
lemma q7_congruences (m d : ℕ) (hd3 : 3 ≤ d)
    (h1 : 7 * d = 3 * m.totient + 1) (h2 : d * 6 = m + 1) :
    d % 3 = 1 ∧ 4 ≤ d ∧ m % 18 = 5 ∧ 18 * m.totient = 7 * m + 1 := by
  have hd1 : d % 3 = 1 := by omega
  refine ⟨hd1, ?_, ?_, ?_⟩ <;> omega

/-- t263: 2-ADIC GATE of the q = 7 world. phi(m) = prod (p-1) over the
omega(m) prime factors (phi_eq_prod_pred), every factor even since m is
odd, so 2^omega(m) | phi(m) (two_pow_dvd_prod). With omega(m) >= 44 and
18*phi(m) = 7*m+1 this gives 2^45 | 7*m + 1: the q = 7 cofactor lives in
a single residue class mod 2^45. -/
lemma q7_two_adic_gate (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (hodd : m % 2 = 1) (hcard : 44 ≤ m.primeFactors.card)
    (heq : 18 * m.totient = 7 * m + 1) : 2 ^ 45 ∣ 7 * m + 1 := by
  have hphi : m.totient = ∏ p ∈ m.primeFactors, (p - 1) :=
    phi_eq_prod_pred m hm0 hsq
  have h2 : ∀ p ∈ m.primeFactors, 2 ∣ p - 1 := by
    intro p hp
    have hro : p % 2 = 1 := by
      by_contra h'
      have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      have h2m : 2 ∣ m := Nat.dvd_trans h2p (Nat.dvd_of_mem_primeFactors hp)
      have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2m
      omega
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hpow : 2 ^ m.primeFactors.card ∣ ∏ p ∈ m.primeFactors, (p - 1) :=
    two_pow_dvd_prod _ _ h2
  have h44 : 2 ^ 44 ∣ m.totient := by
    rw [hphi]
    exact Nat.dvd_trans (pow_dvd_pow 2 hcard) hpow
  have h1 : 2 ^ 45 ∣ 18 * m.totient := by
    obtain ⟨t, ht⟩ := h44
    rw [ht]
    exact ⟨9 * t, by ring⟩
  rw [← heq]
  exact h1

-- =====================================================================
-- t264: THE q = 7 WORLD IS DEAD, AND THE q >= 8 GATE STRENGTHENS TO 234.
-- In the descent q := max' of k.primeFactors - the LARGEST prime factor -
-- and that maximality was never fed into the q-split. q = 7 forces every
-- prime factor of m = k/q to satisfy 7 <= p <= 7, hence equal 7; m
-- squarefree then has omega(m) <= 1, contradicting core_q7_card44's
-- omega(m) >= 44 (core_q7_dead). The t263 congruence / 2-adic package for
-- q = 7 is now VACUOUS on the core. Symmetrically, the primes of [7, 233]
-- are exactly the first 48 of primeList100, so in the q >= 8 world all
-- factors <= 233 would force omega(m) <= 48 - dead by core_q8_card49
-- (core_q8_gate239) - and by maximality q >= 234, q prime gives q >= 239
-- (234..238 are composite, not_prime_234_238).
-- =====================================================================

-- Every integer in [234, 238] is composite: the first prime >= 234 is 239.
set_option maxRecDepth 200000 in
private lemma not_prime_234_238 {q : ℕ} (hqpr : Nat.Prime q) (h1 : 234 ≤ q)
    (h2 : q ≤ 238) : False := by
  interval_cases q <;> revert hqpr <;> decide

/-- t264: THE q = 7 WORLD IS DEAD. In the descent q is the LARGEST prime
factor of k, carried here as `hle`. q = 7 then forces every prime factor p
of m (m | k, so p | k, so p <= q = 7, and p >= 7) to equal 7 - and m
squarefree with primeFactors subset of {7} has omega(m) <= 1, contradicting
the kernel theorem core_q7_card44 (omega(m) >= 44 under the descent
identity). Pure composition of maximality + squarefreeness + t262: no new
analysis. -/
lemma core_q7_dead (k q m : ℕ) (hk0 : k ≠ 0) (hmk : m ∣ k)
    (hle : ∀ p ∈ k.primeFactors, p ≤ q) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq7 : q = 7) (hmsq : Squarefree m) (hmodd : m % 2 = 1)
    (hm3 : ¬ 3 ∣ m) (hm5 : ¬ 5 ∣ m) (hmP40 : P 40 ≤ m) : False := by
  have hge7 := factors_ge_7 m hmodd hm3 hm5
  have hsub : m.primeFactors ⊆ {7} := by
    intro p hp
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hpk : p ∣ k := Nat.dvd_trans hpm hmk
    have hkle : p ≤ q := hle p (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp, hpk, hk0⟩)
    have hp7 : 7 ≤ p := hge7 p hp
    rw [hq7] at hkle
    exact Finset.mem_singleton.mpr (by omega)
  have hcard1 : m.primeFactors.card ≤ 1 := by
    calc m.primeFactors.card ≤ ({7} : Finset ℕ).card := Finset.card_mono hsub
      _ = 1 := Finset.card_singleton 7
  have h44 : 44 ≤ m.primeFactors.card :=
    core_q7_card44 m q heq hq7 hmsq hmodd hm3 hm5 hmP40
  omega

/-- t264: STRENGTHENED m-GATE, q >= 8 world. The primes of [7, 233] are
exactly the first 48 of primeList100 (list_minimal + card_take_toFinset), so
all prime factors <= 233 would force omega(m) <= 48 - dead by core_q8_card49
(omega >= 49, sharp threshold G 48 > 8/21). Hence m carries a prime factor
>= 234. (The t261 gate stopped at 200 only because its q >= 8 collapse used
the weaker threshold G 43 > 23/60; the sharp G 48 > 8/21 threshold of t262
reaches all the way to 233.) -/
lemma core_q8_gate239 (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq8 : 8 ≤ q) (hmsq : Squarefree m) (hmodd : m % 2 = 1)
    (hm3 : ¬ 3 ∣ m) (hm5 : ¬ 5 ∣ m) (hmP40 : P 40 ≤ m) :
    ∃ p ∈ m.primeFactors, 234 ≤ p := by
  by_contra hcon
  push_neg at hcon
  have h239 : primeList100.getD 48 0 = 239 := by decide
  have hsub : m.primeFactors ⊆ (primeList100.take 48).toFinset := by
    intro p hp
    have hp7 : 7 ≤ p := factors_ge_7 m hmodd hm3 hm5 p hp
    have hppr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp234 : p < 234 := hcon p hp
    have hlt : p < primeList100.getD 48 0 := by rw [h239]; omega
    exact List.mem_toFinset.mpr (list_minimal 48 (by omega) p hp7 hppr hlt)
  have hcard : m.primeFactors.card ≤ 48 := by
    calc m.primeFactors.card ≤ ((primeList100.take 48).toFinset).card :=
        Finset.card_le_card hsub
      _ = 48 := card_take_toFinset 48 (by omega)
  have h49 : 49 ≤ m.primeFactors.card :=
    core_q8_card49 m q heq hq8 hmsq hmodd hm3 hm5 hmP40
  omega

/-- MERGED (t262): the open core carries omega(m) >= 44, strictly stronger
than card_ge_forty_of_core's 40. The q-split is sharp for the greedy-product
method: q = 7 gives >= 44 (G 44 is the first greedy product below 7/18),
q >= 8 gives >= 49 (G 49 is the first below 8/21, t258). -/
lemma core_card_upgrade (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq7 : 7 ≤ q) (hmsq : Squarefree m) (hmodd : m % 2 = 1)
    (hm3 : ¬ 3 ∣ m) (hm5 : ¬ 5 ∣ m) (hmP40 : P 40 ≤ m) :
    44 ≤ m.primeFactors.card := by
  by_cases hq8 : 8 ≤ q
  · have h49 : 49 ≤ m.primeFactors.card :=
      core_q8_card49 m q heq hq8 hmsq hmodd hm3 hm5 hmP40
    omega
  · have hq7' : q = 7 := by omega
    exact core_q7_card44 m q heq hq7' hmsq hmodd hm3 hm5 hmP40

/-! =====================================================================
    t266: THE DIOPHANTINE RIGIDITY PACKAGE for the d >= 3 core. The two
    descent equations q*d = 3*phi(m)+1 and d*(q-1) = m+1 eliminate q
    completely: the master identity 3*phi(m) = m + d carries everything.
    ===================================================================== -/

/-- t266: THE MASTER IDENTITY. Eliminating q from the descent pair
    q*d = 3*phi(m)+1 and d*(q-1) = m+1 gives 3*phi(m) = m + d: the single
    equation that carries the d >= 3 core. -/
lemma core_master_identity (d m q : ℕ) (hid1 : q * d = 3 * m.totient + 1)
    (hid2 : d * (q - 1) = m + 1) (hq1 : 1 ≤ q) : 3 * m.totient = m + d := by
  have hsplit : d * q = m + 1 + d := by
    have hpred : q - 1 + 1 = q := by omega
    have e1 : d * q = d * (q - 1 + 1) := by rw [hpred]
    have e2 : d * (q - 1 + 1) = d * (q - 1) + d := by
      rw [mul_add, mul_one]
    omega
  have hcomm : d * q = q * d := Nat.mul_comm d q
  omega

/-- t266: d's rigidity in the d >= 3 core: d >= 4 (d = 3 would force 3 | m
    via the master identity), 3 !| d, d | m+1, and q is recovered as
    q = (m+1)/d + 1. (Also gcd(d, m) = 1 - a common divisor divides m+1
    and m, hence 1 - recorded as a comment to avoid truncated-subtraction
    plumbing.) -/
lemma core_d_rigidity (d m q : ℕ) (hid1 : q * d = 3 * m.totient + 1)
    (hid2 : d * (q - 1) = m + 1) (hd3 : 3 ≤ d) (hm3 : ¬ 3 ∣ m) :
    4 ≤ d ∧ ¬ 3 ∣ d ∧ d ∣ m + 1 ∧ q = (m + 1) / d + 1 := by
  have hq1 : 1 ≤ q := by
    by_contra h
    push_neg at h
    have hq0 : q = 0 := by omega
    rw [hq0] at hid1
    omega
  have hmaster : 3 * m.totient = m + d := core_master_identity d m q hid1 hid2 hq1
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra h
    push_neg at h
    have hd3' : d = 3 := by omega
    have h3m : 3 ∣ m := by
      rw [hd3'] at hmaster
      have hdvd3 : 3 ∣ m + 3 := ⟨m.totient, hmaster.symm⟩
      obtain ⟨t, ht⟩ := hdvd3
      exact ⟨t - 1, by omega⟩
    exact hm3 h3m
  · intro h3d
    have h3md : 3 ∣ m + d := ⟨m.totient, hmaster.symm⟩
    obtain ⟨a, ha⟩ := h3md
    obtain ⟨b, hb⟩ := h3d
    have h3m : 3 ∣ m := ⟨a - b, by omega⟩
    exact hm3 h3m
  · exact ⟨q - 1, hid2.symm⟩
  · have hd0 : 0 < d := by omega
    have hdiv : (m + 1) / d = q - 1 := by
      rw [← hid2]
      exact Nat.mul_div_cancel_left (q - 1) hd0
    omega

/-- t266: THE q-MAXIMALITY RE-ENTRY. q is the largest prime factor of k,
    m * q = k with k squarefree, so q !| m. The largest prime factor r of
    the cofactor m then satisfies 239 <= r < q: r >= 239 because m carries
    a prime factor >= 234 (t264's gate) and 234..238 are composite; r < q
    because r <= q by maximality, and r = q would give q*q | k against
    squarefreeness. The descent therefore re-enters strictly below q. -/
lemma core_max_reentry (k q m : ℕ) (hqpr : Nat.Prime q) (hmq : m * q = k)
    (hsq : Squarefree k) (hle : ∀ p ∈ k.primeFactors, p ≤ q)
    (hmgate : ∃ p ∈ m.primeFactors, 234 ≤ p) (hne : m.primeFactors.Nonempty) :
    239 ≤ m.primeFactors.max' hne ∧ m.primeFactors.max' hne < q := by
  have hk0 : k ≠ 0 := by
    intro h
    rw [h] at hsq
    have hu := hsq 2 (Nat.dvd_zero _)
    rw [Nat.isUnit_iff] at hu
    omega
  obtain ⟨p, hp, hp234⟩ := hmgate
  have hp239 : 239 ≤ p := by
    by_contra hcon
    push_neg at hcon
    exact not_prime_234_238 (Nat.prime_of_mem_primeFactors hp) hp234 (by omega)
  have hr239 : 239 ≤ m.primeFactors.max' hne := by
    have h1 : p ≤ m.primeFactors.max' hne := Finset.le_max' m.primeFactors p hp
    omega
  have hrmem : m.primeFactors.max' hne ∈ m.primeFactors := Finset.max'_mem _ hne
  have hrm : m.primeFactors.max' hne ∣ m := Nat.dvd_of_mem_primeFactors hrmem
  have hmk : m ∣ k := ⟨q, hmq.symm⟩
  have hrk : m.primeFactors.max' hne ∣ k := Nat.dvd_trans hrm hmk
  have hleq : m.primeFactors.max' hne ≤ q :=
    hle _ (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hrmem, hrk, hk0⟩)
  have hrq : m.primeFactors.max' hne ≠ q := by
    intro heq
    have hqm : q ∣ m := by
      have h1 : m.primeFactors.max' hne ∣ m := hrm
      rw [heq] at h1
      exact h1
    obtain ⟨b, hb⟩ := hqm
    have hqq : q * q ∣ k := ⟨b, by rw [← hmq, hb]; ring⟩
    have hu := hsq q hqq
    rw [Nat.isUnit_iff] at hu
    have hq1' : 1 < q := hqpr.one_lt
    omega
  omega

/-- t266: the re-entry sharpens the gate: q >= 241. The largest prime
    factor r of m satisfies 239 <= r < q (core_max_reentry), and 240 is
    composite. -/
lemma core_q_ge_241 (k q m : ℕ) (hqpr : Nat.Prime q) (hmq : m * q = k)
    (hsq : Squarefree k) (hle : ∀ p ∈ k.primeFactors, p ≤ q)
    (hmgate : ∃ p ∈ m.primeFactors, 234 ≤ p) (hne : m.primeFactors.Nonempty) :
    241 ≤ q := by
  obtain ⟨h1, h2⟩ := core_max_reentry k q m hqpr hmq hsq hle hmgate hne
  by_contra hcon
  push_neg at hcon
  have hq240 : q = 240 := by omega
  have h240 : ¬ Nat.Prime 240 := by norm_num
  rw [hq240] at hqpr
  exact h240 hqpr

/-- t266: THE GENERALIZED phi/m UPPER BOUND. For every Q with 7 <= Q <= q:
    3*(Q-1)*phi(m) <= Q*m + 1. One line: 3*(Q-1)*phi(m) = (Q-1)*(m+d)
    (master identity) = (Q-1)*m + (Q-1)*d <= (Q-1)*m + (q-1)*d = (Q-1)*m
    + m + 1 = Q*m + 1. Q = 239 recovers t265's 714*phi(m) <= 239*m+1;
    Q = 241 gives the strictly sharper 720*phi(m) <= 241*m+1. -/
lemma core_upper_general (d m q Q : ℕ) (hid2 : d * (q - 1) = m + 1)
    (hmaster : 3 * m.totient = m + d) (hQ7 : 7 ≤ Q) (hQq : Q ≤ q) :
    3 * (Q - 1) * m.totient ≤ Q * m + 1 := by
  have hA : 3 * (Q - 1) * m.totient = (Q - 1) * (m + d) := by
    calc 3 * (Q - 1) * m.totient = (Q - 1) * 3 * m.totient := by
          rw [Nat.mul_comm 3 (Q - 1)]
      _ = (Q - 1) * (3 * m.totient) := by rw [← Nat.mul_assoc]
      _ = (Q - 1) * (m + d) := by rw [hmaster]
  have hB : (Q - 1) * (m + d) = (Q - 1) * m + (Q - 1) * d := mul_add _ _ _
  have hC : (Q - 1) * d ≤ m + 1 := by
    have h1 : (Q - 1) * d ≤ (q - 1) * d :=
      Nat.mul_le_mul (by omega : Q - 1 ≤ q - 1) (Nat.le_refl d)
    have h2 : (q - 1) * d = m + 1 := by
      rw [Nat.mul_comm (q - 1) d]
      exact hid2
    omega
  have hD : (Q - 1) * m + (m + 1) = Q * m + 1 := by
    have hQ1 : Q - 1 + 1 = Q := by omega
    have hd : (Q - 1) * m + m = (Q - 1 + 1) * m := by
      rw [add_mul, one_mul]
    rw [hQ1] at hd
    omega
  omega

/-- t266: THE MOD-3 TRICHOTOMY of the core. q*m + 1 = 3*phi(m)*(q-1) forces
    3 | q*m+1, and q, m are both nonzero mod 3 (q >= 239 is prime; 3 !| m),
    so q*m = 2 [MOD 3] pins exactly one of:
      (a) q = 1 [MOD 3], m = 2 [MOD 3], and then 9 | q*m+1 (3 | q-1);
      (b) q = 2 [MOD 3], m = 1 [MOD 3].
    (In case (b), t268: 9 | q*m+1 iff 3 | phi(m) iff some prime factor of
    m is 1 [MOD 3], and if no prime factor is 1 [MOD 3] then omega(m) is
    EVEN - kernel theorems core_caseb_rigidity / core_nine_or_even.) -/
lemma core_mod3_cases (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq3 : q % 3 ≠ 0) (hm3 : m % 3 ≠ 0) :
    (q % 3 = 1 ∧ m % 3 = 2 ∧ 9 ∣ q * m + 1) ∨ (q % 3 = 2 ∧ m % 3 = 1) := by
  have h3 : q * m % 3 = 2 := by
    have hdvd : 3 ∣ q * m + 1 := ⟨m.totient * (q - 1), by
      rw [← heq]
      ring⟩
    obtain ⟨t, ht⟩ := hdvd
    have hmod : (3 * t) % 3 = 0 := Nat.mod_eq_zero_of_dvd ⟨t, rfl⟩
    omega
  have hq1 : q % 3 = 1 ∨ q % 3 = 2 := by omega
  have hm1 : m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hmul : (q % 3) * (m % 3) % 3 = 2 := by
    rw [← Nat.mul_mod]
    exact h3
  rcases hq1 with hqa | hqa <;> rcases hm1 with hma | hma
  · exfalso
    rw [hqa, hma] at hmul
    omega
  · left
    refine ⟨hqa, hma, ?_⟩
    have hq1' : 3 ∣ q - 1 := by
      have hmod : (q - 1) % 3 = 0 := by omega
      exact Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨s, hs⟩ := hq1'
    refine ⟨m.totient * s, ?_⟩
    rw [← heq, hs]
    ring
  · right
    exact ⟨hqa, hma⟩
  · exfalso
    rw [hqa, hma] at hmul
    omega

/-- t266: THE BOOSTED 2-ADIC GATE. omega(m) >= 94 gives 2^94 | phi(m)
    (every p-1 is even); combined with 2^t | q-1 this gives
    2^(94+t) | q*m+1. Instantiating t := padicValNat 2 (q-1) (>= 1 for
    odd q) strictly strengthens core_two_adic_95's 2^95 | q*m+1. -/
lemma core_two_adic_boost (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hmsq : Squarefree m) (hmodd : m % 2 = 1) (hcard : 94 ≤ m.primeFactors.card)
    (t : ℕ) (ht : 2 ^ t ∣ q - 1) : 2 ^ (94 + t) ∣ q * m + 1 := by
  have hm0 : m ≠ 0 := by omega
  have hphi : m.totient = ∏ p ∈ m.primeFactors, (p - 1) :=
    phi_eq_prod_pred m hm0 hmsq
  have h2 : ∀ p ∈ m.primeFactors, 2 ∣ p - 1 := by
    intro p hp
    have hro : p % 2 = 1 := by
      by_contra h'
      have h2p : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
      have h2m : 2 ∣ m := Nat.dvd_trans h2p (Nat.dvd_of_mem_primeFactors hp)
      have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2m
      omega
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hpow : 2 ^ m.primeFactors.card ∣ ∏ p ∈ m.primeFactors, (p - 1) :=
    two_pow_dvd_prod _ _ h2
  have h94 : 2 ^ 94 ∣ m.totient := by
    rw [hphi]
    exact Nat.dvd_trans (pow_dvd_pow 2 hcard) hpow
  have hprod : 2 ^ 94 * 2 ^ t ∣ m.totient * (q - 1) := Nat.mul_dvd_mul h94 ht
  have hpow2 : 2 ^ 94 * 2 ^ t = 2 ^ (94 + t) := by rw [← pow_add]
  rw [hpow2] at hprod
  obtain ⟨u, hu⟩ := hprod
  exact ⟨3 * u, by rw [← heq, mul_assoc, hu]; ring⟩

/-- t268: CASE-(b) PARITY RIGIDITY. In the q = 2 [MOD 3], m = 1 [MOD 3]
    world of core_mod3_cases: (1) 9 | q*m+1 iff 3 | phi(m) - since
    q*m+1 = 3*phi(m)*(q-1) with 3 !| q-1, v_3(q*m+1) = 1 + v_3(phi(m));
    (2) 3 | phi(m) iff some prime factor of m is 1 [MOD 3] (phi = prod
    (p-1); p = 2 [MOD 3] gives p-1 = 1 [MOD 3], so an all-2 world has
    phi = 1 [MOD 3]); (3) if no prime factor of m is 1 [MOD 3] then every
    p | m is 2 [MOD 3], so m = prod p = 2^omega(m) = 1 [MOD 3] forces
    omega(m) EVEN. -/
lemma core_caseb_rigidity (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq2 : q % 3 = 2) (hm1 : m % 3 = 1) (hm0 : m ≠ 0) (hmsq : Squarefree m) :
    (9 ∣ q * m + 1 ↔ 3 ∣ m.totient)
    ∧ (3 ∣ m.totient ↔ ∃ p ∈ m.primeFactors, p % 3 = 1)
    ∧ (¬ 3 ∣ m.totient → m.primeFactors.card % 2 = 0) := by
  have hq1 : ¬ 3 ∣ q - 1 := by
    intro h
    have hmod : (q - 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
    have hdiv := Nat.mod_add_div q 3
    omega
  have hnorm : 3 * m.totient * (q - 1) = 3 * (m.totient * (q - 1)) := by ring
  rw [hnorm] at heq
  have hphi : m.totient = ∏ p ∈ m.primeFactors, (p - 1) := phi_eq_prod_pred m hm0 hmsq
  have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hmsq
  have hp0 : ∀ p ∈ m.primeFactors, p % 3 ≠ 0 := by
    intro p hp hz
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
    have h3m : 3 ∣ m := Nat.dvd_trans h3p (Nat.dvd_of_mem_primeFactors hp)
    have : m % 3 = 0 := Nat.mod_eq_zero_of_dvd h3m
    omega
  have h3sub : ∀ p ∈ m.primeFactors, p % 3 = 1 → 3 ∣ p - 1 := by
    intro p hp hp1
    have hmod : (p - 1) % 3 = 0 := by
      have hdiv := Nat.mod_add_div p 3
      omega
    exact Nat.dvd_of_mod_eq_zero hmod
  constructor
  · constructor
    · intro h9
      obtain ⟨t, ht⟩ := h9
      rw [← heq] at ht
      have hcancel : m.totient * (q - 1) = 3 * t := by omega
      have hdiv : 3 ∣ m.totient * (q - 1) := ⟨t, hcancel⟩
      rcases (Nat.prime_three.dvd_mul.mp hdiv) with h3φ | h3q1
      · exact h3φ
      · exact absurd h3q1 hq1
    · intro h3φ
      obtain ⟨t, ht⟩ := h3φ
      refine ⟨t * (q - 1), ?_⟩
      rw [← heq, ht]
      ring
  · constructor
    · constructor
      · intro h3φ
        by_contra hcon
        have hne1 : ∀ p ∈ m.primeFactors, p % 3 ≠ 1 :=
          fun p hp h1 => hcon ⟨p, hp, h1⟩
        have h2 : ∀ p ∈ m.primeFactors, p % 3 = 2 := by
          intro p hp
          have hne0 := hp0 p hp
          have hne1' := hne1 p hp
          omega
        have hφ3 : m.totient % 3 = 1 := by
          rw [hphi, Finset.prod_nat_mod]
          rw [Finset.prod_congr rfl (fun p hp => show (p - 1) % 3 = 1 from by
            have := h2 p hp
            have hdiv := Nat.mod_add_div p 3
            omega)]
          rw [Finset.prod_const_one]
          norm_num
        have hnd : ¬ 3 ∣ m.totient := by
          intro h
          have : m.totient % 3 = 0 := Nat.mod_eq_zero_of_dvd h
          omega
        exact hnd h3φ
      · intro hex
        obtain ⟨p, hp, hp1⟩ := hex
        have h3p1 : 3 ∣ p - 1 := h3sub p hp hp1
        rw [hphi]
        exact Nat.dvd_trans h3p1 (Finset.dvd_prod_of_mem _ hp)
    · intro h3φ
      by_contra hodd
      have hcard1 : m.primeFactors.card % 2 = 1 := by omega
      have h2 : ∀ p ∈ m.primeFactors, p % 3 = 2 := by
        intro p hp
        have hne0 := hp0 p hp
        have hne1 : p % 3 ≠ 1 := by
          intro h1
          have h3p1 : 3 ∣ p - 1 := h3sub p hp h1
          have : 3 ∣ m.totient := by
            rw [hphi]
            exact Nat.dvd_trans h3p1 (Finset.dvd_prod_of_mem _ hp)
          exact h3φ this
        omega
      have hmpow : m % 3 = (2 : ℕ) ^ m.primeFactors.card % 3 := by
        have h1 : (∏ p ∈ m.primeFactors, p) % 3
            = (2 : ℕ) ^ m.primeFactors.card % 3 := by
          rw [Finset.prod_nat_mod,
            Finset.prod_congr rfl (fun p hp => h2 p hp), Finset.prod_const]
        rwa [hprod] at h1
      have hpow2 : (2 : ℕ) ^ m.primeFactors.card % 3 = 2 := by
        have h4 : ∀ t : ℕ, (4 : ℕ) ^ t % 3 = 1 := by
          intro t
          induction t with
          | zero => norm_num
          | succ t ih =>
              rw [pow_succ', Nat.mul_mod, ih]
        obtain ⟨t, ht⟩ : ∃ t, m.primeFactors.card = 2 * t + 1 :=
          ⟨m.primeFactors.card / 2, by
            have := Nat.mod_add_div m.primeFactors.card 2
            omega⟩
        rw [ht, pow_succ']
        have h22 : (2 : ℕ) ^ (2 * t) = 4 ^ t := by
          rw [pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num]
        rw [h22, Nat.mul_mod, h4]
      omega

/-- t268: d IS COPRIME TO phi(m). A common divisor g of d and phi(m)
    divides m+1 (as d | m+1) and m+d (as phi | m+d); m+d = (m+1)+(d-1)
    (d >= 1) gives g | d-1, then g | 1. Upgrades t266's gcd(d,m) = 1
    comment: gcd(d, phi(m)) = 1, hence d is coprime to p-1 for every
    prime p | m (p-1 | phi(m)). -/
lemma core_d_coprime (d m : ℕ) (hdpos : 0 < d) (hid1 : d ∣ m + 1)
    (hphi : m.totient ∣ m + d) : Nat.Coprime d m.totient := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hg1 : Nat.gcd d m.totient ∣ d := Nat.gcd_dvd_left d m.totient
  have hg2 : Nat.gcd d m.totient ∣ m.totient := Nat.gcd_dvd_right d m.totient
  have hm1 : Nat.gcd d m.totient ∣ m + 1 := Nat.dvd_trans hg1 hid1
  have hmd : Nat.gcd d m.totient ∣ m + d := Nat.dvd_trans hg2 hphi
  have heq : m + d = m + 1 + (d - 1) := by omega
  rw [heq] at hmd
  have hd1 : Nat.gcd d m.totient ∣ d - 1 := (Nat.dvd_add_iff_right hm1).mpr hmd
  have hg1' : Nat.gcd d m.totient ∣ d - 1 + 1 := by
    have hde : d - 1 + 1 = d := by omega
    rw [hde]
    exact hg1
  have h1 : Nat.gcd d m.totient ∣ 1 := (Nat.dvd_add_iff_right hd1).mpr hg1'
  exact Nat.dvd_one.mp h1

/-- t268: THE RE-ENTRY ITERATION - SUB-DESCENT CONGRUENCES AT A PRIME
    FACTOR OF m. For r | m (m squarefree, 3*phi(m) = m+d): r !| m/r by
    squarefreeness, phi(m) = (r-1)*phi(m/r), and
        (r-1) | (m/r + d)   and   r | (3*phi(m/r) + d),
    both with the SAME cofactor 3*phi(m/r) - m/r, which is positive in
    the core world (m + d = 3(r-1)phi(m/r) > r*(m/r)). Applied to the
    re-entry factor r = m.primeFactors.max' (239 <= r < q,
    core_max_reentry) this sharpens hpgiuga at r to the cofactor. -/
lemma core_reentry_congruences (m r d : ℕ) (hr : r ∈ m.primeFactors)
    (hmsq : Squarefree m) (heq : 3 * m.totient = m + d) :
    (r - 1) ∣ (m / r + d) ∧ r ∣ (3 * (m / r).totient + d) := by
  have hrpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrm : r ∣ m := Nat.dvd_of_mem_primeFactors hr
  have hr2 : 2 ≤ r := hrpr.two_le
  have hnd : ¬ r ∣ m / r := by
    intro h
    obtain ⟨t, ht⟩ := h
    have h1 : m = r * (m / r) := (Nat.mul_div_cancel' hrm).symm
    have hpp : r * r ∣ m := ⟨t, by rw [h1, ht]; ring⟩
    have hu := hmsq r hpp
    rw [Nat.isUnit_iff] at hu
    omega
  have hcr : Nat.Coprime r (m / r) := (hrpr.coprime_iff_not_dvd).mpr hnd
  have hphi : m.totient = (r - 1) * (m / r).totient := by
    have h1 : r * (m / r) = m := Nat.mul_div_cancel' hrm
    have h2 : (r * (m / r)).totient = m.totient := by rw [h1]
    rw [← h2, Nat.totient_mul hcr, Nat.totient_prime hrpr]
  constructor
  · have h1 : (r - 1) ∣ m + d := by
      refine ⟨3 * (m / r).totient, ?_⟩
      rw [← heq, hphi]
      ring
    have key : (r - 1) * (m / r) + (m / r) = m := by
      have h1 : r * (m / r) = m := Nat.mul_div_cancel' hrm
      have hr1 : (r - 1) + 1 = r := by omega
      have h2 : ((r - 1) + 1) * (m / r) = (r - 1) * (m / r) + (m / r) := by
        rw [add_mul, one_mul]
      rw [hr1] at h2
      omega
    have h2 : m + d = (r - 1) * (m / r) + (m / r + d) := by omega
    rw [h2] at h1
    have h3 : (r - 1) ∣ (r - 1) * (m / r) := ⟨m / r, rfl⟩
    exact (Nat.dvd_add_iff_right h3).mpr h1
  · have hphi' : 3 * (r - 1) * (m / r).totient = m + d := by
      have hrw : 3 * (r - 1) * (m / r).totient = 3 * ((r - 1) * (m / r).totient) := by ring
      rw [hrw, ← hphi]
      exact heq
    have h1 : m + (3 * (m / r).totient + d) = 3 * r * (m / r).totient := by
      have hr1 : (r - 1) + 1 = r := by omega
      have h3 : 3 * ((r - 1) + 1) * (m / r).totient
          = 3 * (r - 1) * (m / r).totient + 3 * (m / r).totient := by ring
      rw [hr1] at h3
      omega
    have h2 : r ∣ m + (3 * (m / r).totient + d) := by
      rw [h1]
      exact ⟨3 * (m / r).totient, by ring⟩
    exact (Nat.dvd_add_iff_right hrm).mpr h2

/-- t268: COROLLARY - either 9 | q*m+1 or omega(m) is even. Case (a) of
    core_mod3_cases gives 9 | q*m+1 directly; case (b) splits on
    core_caseb_rigidity: 3 | phi(m) gives 9 | q*m+1, else omega(m) is
    even. -/
lemma core_nine_or_even (m q : ℕ) (heq : 3 * m.totient * (q - 1) = q * m + 1)
    (hq3 : q % 3 ≠ 0) (hm3 : m % 3 ≠ 0) (hm0 : m ≠ 0) (hmsq : Squarefree m) :
    9 ∣ q * m + 1 ∨ m.primeFactors.card % 2 = 0 := by
  rcases core_mod3_cases m q heq hq3 hm3 with ⟨hq1, hm2, h9⟩ | ⟨hq2, hm1⟩
  · exact Or.inl h9
  · have hb := core_caseb_rigidity m q heq hq2 hm1 hm0 hmsq
    by_cases h3φ : 3 ∣ m.totient
    · exact Or.inl (hb.1.mpr h3φ)
    · exact Or.inr (hb.2.2 h3φ)

/-- t269: COFACTOR POSITIVITY + THE TWO RE-ENTRY IDENTITIES WITH EXPLICIT
COFACTOR. For squarefree m with 3*phi(m) = m+d and prime r | m, the quantity
C = 3*phi(m/r) - m/r is a GENUINE difference (m/r <= 3*phi(m/r) is forced)
and
    (I1)  (r-1) * C = m/r + d
    (I2)  r * C = 3*phi(m/r) + d
These are the t268 re-entry congruences (core_reentry_congruences) with their
common cofactor made explicit - the sub-descent shape the promotion needs. -/
lemma core_cofactor_id (m r d : ℕ) (hr : r ∈ m.primeFactors) (hmsq : Squarefree m)
    (heq : 3 * m.totient = m + d) :
    m / r ≤ 3 * (m / r).totient
      ∧ (r - 1) * (3 * (m / r).totient - m / r) = m / r + d
      ∧ r * (3 * (m / r).totient - m / r) = 3 * (m / r).totient + d := by
  have hrpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hrm : r ∣ m := Nat.dvd_of_mem_primeFactors hr
  have hr2 : 2 ≤ r := hrpr.two_le
  have hm0 : m ≠ 0 := by
    intro h
    subst h
    have hu := hmsq 2 (Nat.dvd_zero 4)
    rw [Nat.isUnit_iff] at hu
    omega
  have hrm' : r * (m / r) = m := Nat.mul_div_cancel' hrm
  have hmp : 0 < m / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrm) (by omega)
  have hnd : ¬ r ∣ m / r := by
    intro h
    obtain ⟨t, ht⟩ := h
    have h1 : m = r * (m / r) := hrm'.symm
    have hpp : r * r ∣ m := ⟨t, by rw [h1, ht]; ring⟩
    have hu := hmsq r hpp
    rw [Nat.isUnit_iff] at hu
    omega
  have hcr : Nat.Coprime r (m / r) := (hrpr.coprime_iff_not_dvd).mpr hnd
  have hphi : m.totient = (r - 1) * (m / r).totient := by
    have h2 : (r * (m / r)).totient = m.totient := by rw [hrm']
    rw [← h2, Nat.totient_mul hcr, Nat.totient_prime hrpr]
  -- positivity: if 3*phi(m/r) < m/r then (r-1)*3*phi(m/r) < (r-1)*(m/r),
  -- but (r-1)*3*phi(m/r) = 3*phi(m) = m+d = (r-1)*(m/r) + (m/r) + d
  have hpos : m / r ≤ 3 * (m / r).totient := by
    by_contra h
    have hlt : 3 * (m / r).totient < m / r := by omega
    have h1 : (r - 1) * (3 * (m / r).totient) < (r - 1) * (m / r) :=
      Nat.mul_lt_mul_of_pos_left hlt (by omega)
    have h2 : (r - 1) * (3 * (m / r).totient) = 3 * m.totient := by
      rw [hphi]; ring
    rw [h2, heq] at h1
    have e2 : r * (m / r) = (r - 1) * (m / r) + (m / r) := by
      have hr1 : (r - 1) + 1 = r := by omega
      have h4 : ((r - 1) + 1) * (m / r) = (r - 1) * (m / r) + (m / r) := by
        rw [add_mul, one_mul]
      rw [hr1] at h4
      exact h4
    omega
  -- (I1)
  have hI1 : (r - 1) * (3 * (m / r).totient - m / r) = m / r + d := by
    have e1 : (r - 1) * (3 * (m / r).totient - m / r)
        = (r - 1) * (3 * (m / r).totient) - (r - 1) * (m / r) :=
      Nat.mul_sub_left_distrib _ _ _
    have e2 : (r - 1) * (3 * (m / r).totient) = 3 * m.totient := by
      rw [hphi]; ring
    have e3 : m = (r - 1) * (m / r) + (m / r) := by
      have hr1 : (r - 1) + 1 = r := by omega
      have h4 : ((r - 1) + 1) * (m / r) = (r - 1) * (m / r) + (m / r) := by
        rw [add_mul, one_mul]
      rw [hr1] at h4
      omega
    rw [e1, e2, heq]
    omega
  -- (I2)
  have hI2 : r * (3 * (m / r).totient - m / r) = 3 * (m / r).totient + d := by
    have e1 : r * (3 * (m / r).totient - m / r)
        = r * (3 * (m / r).totient) - r * (m / r) := Nat.mul_sub_left_distrib _ _ _
    rw [e1, hrm']
    have hge : m ≤ 3 * ((r - 1) * (m / r).totient) := by
      have e : 3 * ((r - 1) * (m / r).totient) = 3 * m.totient := by
        rw [hphi]
      rw [e]
      omega
    have e3 : r * (3 * (m / r).totient)
        = 3 * (m / r).totient + 3 * ((r - 1) * (m / r).totient) := by
      have hsplit : r * (3 * (m / r).totient)
          = ((r - 1) + 1) * (3 * (m / r).totient) := by
        congr 1
        omega
      rw [hsplit, add_mul, one_mul]
      ring
    rw [e3]
    generalize hX : 3 * ((r - 1) * (m / r).totient) = X
    have hge' : m ≤ X := by rw [← hX]; exact hge
    have hXd : X = m + d := by
      rw [← hX]
      have e : 3 * ((r - 1) * (m / r).totient) = 3 * m.totient := by
        rw [hphi]
      rw [e]
      exact heq
    omega
  exact ⟨hpos, hI1, hI2⟩

/-- t269: THE PROMOTION IS CONDITIONAL - SUB-DESCENT PAIR EXISTS GIVEN (STAR).
If the re-entry cofactor C = 3*phi(m/r) - m/r divides m/r + 1 (the single
sharp condition the whole d >= 3 core reduces to), then q' := (m/r+1)/C + 1
is a genuine sub-level descent partner:
    C * (q'-1) = m/r + 1   and   q' * C = 3*phi(m/r) + 1,
exactly the descent equations (II),(I) of the top level with (C, q', m/r) in
place of (d, q, m) - the descent pair REPLICATES. -/
lemma core_subdescent_pair (m r d : ℕ) (hr : r ∈ m.primeFactors)
    (hmsq : Squarefree m) (heq : 3 * m.totient = m + d)
    (hstar : (3 * (m / r).totient - m / r) ∣ m / r + 1) :
    ∃ q', 2 ≤ q' ∧ (3 * (m / r).totient - m / r) * (q' - 1) = m / r + 1
      ∧ q' * (3 * (m / r).totient - m / r) = 3 * (m / r).totient + 1 := by
  obtain ⟨hpos, hI1, -⟩ := core_cofactor_id m r d hr hmsq heq
  set C := 3 * (m / r).totient - m / r with hCdef
  have hrpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hr2 : 2 ≤ r := hrpr.two_le
  have hrm : r ∣ m := Nat.dvd_of_mem_primeFactors hr
  have hm0 : m ≠ 0 := by
    intro h
    subst h
    have hu := hmsq 2 (Nat.dvd_zero 4)
    rw [Nat.isUnit_iff] at hu
    omega
  have hmp : 0 < m / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrm) (by omega)
  have hC1 : 1 ≤ C := by
    by_contra h
    have hC0 : C = 0 := by omega
    have e : (r - 1) * C = m / r + d := hI1
    rw [hC0] at e
    omega
  have hCle : C ≤ m / r + 1 := Nat.le_of_dvd (by omega) hstar
  have hdiv : 0 < (m / r + 1) / C := Nat.div_pos hCle hC1
  have hmul : C * ((m / r + 1) / C) = m / r + 1 := Nat.mul_div_cancel' hstar
  have hCadd : C + m / r = 3 * (m / r).totient := by
    have e := Nat.sub_add_cancel hpos
    omega
  refine ⟨(m / r + 1) / C + 1, by omega, ?_, ?_⟩
  · have e : ((m / r + 1) / C + 1 - 1) = (m / r + 1) / C := by omega
    rw [e]
    omega
  · have e1 : ((m / r + 1) / C + 1) * C = (m / r + 1) + C := by
      have e2 : ((m / r + 1) / C + 1) * C
          = ((m / r + 1) / C) * C + 1 * C := by rw [add_mul]
      rw [e2]
      have e3 : 1 * C = C := by ring
      rw [e3]
      have e4 : ((m / r + 1) / C) * C = C * ((m / r + 1) / C) := by ring
      rw [e4, hmul]
    omega

/-- t269: THE SIZE BOUND IS FREE. Any sub-level partner q' of the re-entry
cofactor satisfies q' <= r: C*(q'-1) = m/r+1 <= m/r+d = (r-1)*C and C >= 1.
So the promoted sub-solution n' = q'*(m/r) obeys n' <= r*(m/r) = m < k -
the descent is well-founded with NO extra size argument. -/
lemma core_subdescent_size (m r d : ℕ) (hr : r ∈ m.primeFactors)
    (hmsq : Squarefree m) (heq : 3 * m.totient = m + d) (hd1 : 1 ≤ d) (q' : ℕ)
    (hstar : (3 * (m / r).totient - m / r) ∣ m / r + 1)
    (hpair : (3 * (m / r).totient - m / r) * (q' - 1) = m / r + 1) :
    q' ≤ r := by
  obtain ⟨-, hI1, -⟩ := core_cofactor_id m r d hr hmsq heq
  have hrpr : Nat.Prime r := Nat.prime_of_mem_primeFactors hr
  have hr2 : 2 ≤ r := hrpr.two_le
  have hrm : r ∣ m := Nat.dvd_of_mem_primeFactors hr
  have hm0 : m ≠ 0 := by
    intro h
    subst h
    have hu := hmsq 2 (Nat.dvd_zero 4)
    rw [Nat.isUnit_iff] at hu
    omega
  have hmp : 0 < m / r := Nat.div_pos (Nat.le_of_dvd (by omega) hrm) (by omega)
  set C := 3 * (m / r).totient - m / r with hCdef
  have hC1 : 1 ≤ C := by
    by_contra h
    have hC0 : C = 0 := by omega
    have e : (r - 1) * C = m / r + d := hI1
    rw [hC0] at e
    omega
  have e1 : m / r + 1 ≤ m / r + d := by omega
  have e2 : (r - 1) * C = m / r + d := hI1
  have e3 : C * (r - 1) = (r - 1) * C := by ring
  have e4 : C * (q' - 1) ≤ C * (r - 1) := by omega
  have e5 : (q' - 1) * C ≤ (r - 1) * C := by
    have a : (q' - 1) * C = C * (q' - 1) := by ring
    have b : (r - 1) * C = C * (r - 1) := by ring
    omega
  have h6 : q' - 1 ≤ r - 1 := Nat.le_of_mul_le_mul_right e5 hC1
  omega

/-- t269: THE SUB-SOLUTION. Given the sub-level descent equation
C*(q'-1) = m/r+1 (hpair1; the companion hpair2 : q'*C = 3*phi(m/r)+1 is
derivable from it) and q' prime with q' !| m/r, the number n' = q'*(m/r) is
a genuine solution of the SAME equation: n' + 1 = 3*phi(n'). -/
lemma core_sub_solution (m r q' : ℕ) (hq : Nat.Prime q') (hnd : ¬ q' ∣ m / r)
    (hpos : m / r ≤ 3 * (m / r).totient)
    (hpair1 : (3 * (m / r).totient - m / r) * (q' - 1) = m / r + 1) :
    q' * (m / r) + 1 = 3 * (q' * (m / r)).totient := by
  have hcr : Nat.Coprime q' (m / r) := (hq.coprime_iff_not_dvd).mpr hnd
  have hphi : (q' * (m / r)).totient = (q' - 1) * (m / r).totient := by
    rw [Nat.totient_mul hcr, Nat.totient_prime hq]
  have hCadd : (3 * (m / r).totient - m / r) + m / r = 3 * (m / r).totient :=
    Nat.sub_add_cancel hpos
  have e1 : 3 * (q' * (m / r)).totient = 3 * ((q' - 1) * (m / r).totient) := by
    rw [hphi]
  have e2 : 3 * ((q' - 1) * (m / r).totient)
      = (q' - 1) * (3 * (m / r).totient) := by ring
  have e3 : (q' - 1) * (3 * (m / r).totient)
      = (q' - 1) * ((3 * (m / r).totient - m / r) + m / r) := by rw [hCadd]
  have e4 : (q' - 1) * ((3 * (m / r).totient - m / r) + m / r)
      = (q' - 1) * (3 * (m / r).totient - m / r) + (q' - 1) * (m / r) := by
    rw [Nat.mul_add]
  have e5 : (q' - 1) * (3 * (m / r).totient - m / r) = m / r + 1 := by
    have e : (3 * (m / r).totient - m / r) * (q' - 1)
        = (q' - 1) * (3 * (m / r).totient - m / r) := by ring
    omega
  have e6 : (q' - 1) * (m / r) + (m / r) = q' * (m / r) := by
    have hq1 : q' - 1 + 1 = q' := by
      by_contra h
      have h0 : q' = 0 := by omega
      subst h0
      omega
    have h4 : (q' - 1 + 1) * (m / r) = (q' - 1) * (m / r) + (m / r) := by
      rw [add_mul, one_mul]
    rw [hq1] at h4
    exact h4.symm
  omega

/-- t269: THE WALL, LOCALIZED. In the core world (d >= 1) the promotion
condition (STAR) C | m/r+1 is EQUIVALENT to C | d-1 - a single sharp
divisibility between the re-entry cofactor and d-1. This is the exact delta
between the proved re-entry congruences and a genuine sub-solution. -/
lemma core_star_equiv (m r d : ℕ) (hr : r ∈ m.primeFactors) (hmsq : Squarefree m)
    (heq : 3 * m.totient = m + d) (hd1 : 1 ≤ d) :
    (3 * (m / r).totient - m / r) ∣ m / r + 1 ↔
    (3 * (m / r).totient - m / r) ∣ d - 1 := by
  obtain ⟨-, hI1, -⟩ := core_cofactor_id m r d hr hmsq heq
  have hdiv : (3 * (m / r).totient - m / r) ∣
      (r - 1) * (3 * (m / r).totient - m / r) := ⟨r - 1, by ring⟩
  have e2a : (m / r + 1) + (d - 1)
      = (r - 1) * (3 * (m / r).totient - m / r) := by omega
  have e2b : (d - 1) + (m / r + 1)
      = (r - 1) * (3 * (m / r).totient - m / r) := by omega
  constructor
  · intro h
    have e : (3 * (m / r).totient - m / r) ∣ (m / r + 1) + (d - 1) := by
      rw [e2a]; exact hdiv
    exact (Nat.dvd_add_iff_right h).mpr e
  · intro h
    have e : (3 * (m / r).totient - m / r) ∣ (d - 1) + (m / r + 1) := by
      rw [e2b]; exact hdiv
    exact (Nat.dvd_add_iff_right h).mpr e

/-- DESCENT IDENTITY (t257) - the c = 3 analogue of the classical c = 2
    descent that classifies products of Fermat primes (m = 15, 255, 65535).
    Let q be any prime factor of a putative solution n with cofactor m = n/q
    and d = 3*phi(m) - m. Then
        q * d = 3 * phi(m) + 1,   d * (q - 1) = m + 1,   1 <= d.
    (All from n + 1 = 3*phi(n) = 3*(q-1)*phi(m), using phi(n) = phi(q)*phi(m)
    for q !| m - squarefreeness - in Z, then back to N. Consequences in
    sibling_kill_n: d = 1 makes m a SMALLER solution (strong induction kills
    it); d = 2 forces phi(m) odd, so m = 1, so q = 2, impossible (q >= 7);
    d >= 3 is the only possible source of solutions - and there
    phi(m)/m <= (7m+1)/(18m) <= 25/63 forces omega(m) >= 40, m >= 3.4e73 by
    the same product rigidity (the 40 smallest primes >= 7, 7..191, are the
    first to give prod (1-1/r) <= 7/18 + 1/126: 0.39562 vs 0.39683; the
    kernel form is card_ge_forty_of_core, t259; the sharp m-bound is
    hmsharp via prod_ge_P40_of_card_ge, t260; the q-split sharpening
    omega(m) >= 44, resp. >= 49 when q >= 8, is core_q7_card44 /
    core_q8_card49 / core_card_upgrade, t262; t263 upgrades SIZE per case
    too - q = 7 gives m >= P 44, q >= 8 gives m >= P 49 (core_q7_mP44 /
    core_q8_mP49) - and pins the q = 7 world congruence- and 2-adically
    rigid: d = 1 [MOD 3], m = 5 [MOD 18], 2^45 | 7*m+1 (q7_congruences /
    q7_two_adic_gate). t264: but q = 7 is now DEAD on the core - q is the
    LARGEST prime factor of k, so q = 7 forces every prime factor of m to be
    7, omega(m) <= 1, against core_q7_card44's omega(m) >= 44 (core_q7_dead)
    - and the q >= 8 world carries a prime factor of m >= 234, hence
    q >= 239 (core_q8_gate239 / not_prime_234_238). t265: the q >= 239
    world sharpens further - omega(m) >= 94 (SHARP: G 94 is the first
    greedy product below 239/714, so the greedy method saturates at 94),
    m >= P 94 ~ 1.07e211, and 2^95 | q*m+1 (core_q239_card94 /
    P94_val / core_two_adic_95). t266: the two descent equations eliminate
    q completely - the MASTER IDENTITY 3*phi(m) = m + d carries the core
    (core_master_identity); d is rigid (d >= 4, 3 !| d, d | m+1,
    q = (m+1)/d + 1, core_d_rigidity); the largest prime factor of m sits
    in [239, q), so q >= 241 (core_max_reentry / core_q_ge_241); the phi/m
    bound generalizes to 3*(Q-1)*phi(m) <= Q*m+1 for 7 <= Q <= q (Q = 241
    sharpens 714*phi <= 239m+1 to 720*phi <= 241m+1, core_upper_general);
    the mod-3 trichotomy and the boosted 2-adic gate
    2^(94+v_2(q-1)) | q*m+1 are kernel theorems (core_mod3_cases /
    core_two_adic_boost), and (p-1) | m+d for every prime p | m. t267:
    the sharpened wall is kernel-proved on BOTH sides - G 93 > 241/720 +
    1/(720*P 49) (G93_gt241, margin +6.46e-4; also with the P 94
    correction, G93_gt241_P94) and G 94 = G 93 * 508/509 < 241/720
    (G94_eq / G94_lt241, margin -1.27e-5) - so omega(m) >= 94 re-derives
    at the sharpened gate (core_q241_card94, now wired as hcard94; the
    t264 hq239 block retired) and the greedy threshold stays EXACTLY 94. t268: the case-(b) world is parity-rigid (9 | q*m+1 iff 3 | phi(m) iff some prime factor of m is 1 [MOD 3]; else omega(m) even - core_caseb_rigidity / core_nine_or_even, h9even), d is coprime to phi(m) (core_d_coprime, hcoprime), and the re-entry factor carries the sub-descent congruences (r-1) | (m/r+d), r | (3*phi(m/r)+d) with common cofactor 3*phi(m/r) - m/r (core_reentry_congruences, hre). -/
lemma descent_id (n q m d : ℕ) (hq7 : 7 ≤ q) (hnq : q ∈ n.primeFactors)
    (heq : n + 1 = 3 * n.totient) (hsq : Squarefree n)
    (hodd : n % 2 = 1) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (hm : m = n / q) (hd : d = 3 * m.totient - m) :
    q * d = 3 * m.totient + 1 ∧ d * (q - 1) = m + 1 ∧ 1 ≤ d := by
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hnq
  have hqdvd : q ∣ n := Nat.dvd_of_mem_primeFactors hnq
  have hmq : m * q = n := by rw [hm]; exact Nat.div_mul_cancel hqdvd
  have hqm : ¬ q ∣ m := by
    intro h
    have h2 : q * q ∣ n := by
      have h3' : q * q ∣ q * m := Nat.mul_dvd_mul (Nat.dvd_refl q) h
      have h4 : q * m = n := by rw [Nat.mul_comm]; exact hmq
      rwa [h4] at h3'
    have hu := hsq q h2
    rw [Nat.isUnit_iff] at hu
    omega
  have hcop : Nat.Coprime q m := (Nat.Prime.coprime_iff_not_dvd hqprime).mpr hqm
  have hphik : n.totient = (q - 1) * m.totient := by
    have hnm : n = q * m := Eq.trans hmq.symm (Nat.mul_comm m q)
    have h1 : n.totient = (q * m).totient := congrArg Nat.totient hnm
    rw [h1, Nat.totient_mul hcop, Nat.totient_prime hqprime]
  have hZ : (q : ℤ) * (3 * (m.totient : ℤ) - (m : ℤ)) = 3 * (m.totient : ℤ) + 1 := by
    have h3 : n + 1 = 3 * ((q - 1) * m.totient) := by rw [← hphik]; exact heq
    have h1 : (n : ℤ) + 1 = 3 * (((q - 1) * m.totient : ℕ) : ℤ) := by exact_mod_cast h3
    have h2 : (n : ℤ) = (q : ℤ) * (m : ℤ) := by
      have hnm : n = q * m := Eq.trans hmq.symm (Nat.mul_comm m q)
      exact_mod_cast hnm
    rw [h2] at h1
    have h4 : (((q - 1) * m.totient : ℕ) : ℤ) = ((q : ℤ) - 1) * (m.totient : ℤ) := by
      simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [h4] at h1
    ring_nf at h1 ⊢
    linarith
  have hpos : (0 : ℤ) < 3 * (m.totient : ℤ) - (m : ℤ) := by
    by_contra h
    push_neg at h
    have hφ0 : (0 : ℤ) ≤ (m.totient : ℤ) := by positivity
    have hle' : (q : ℤ) * (3 * (m.totient : ℤ) - (m : ℤ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have hle_nat : m ≤ 3 * m.totient := by
    by_contra h
    push_neg at h
    have hz : (m : ℤ) > 3 * (m.totient : ℤ) := by exact_mod_cast h
    linarith
  have hdcast : (d : ℤ) = 3 * (m.totient : ℤ) - (m : ℤ) := by
    have h2 : (d : ℤ) = ((3 * m.totient : ℕ) : ℤ) - (m : ℤ) := by
      rw [hd, Int.ofNat_sub hle_nat]
    have h3 : ((3 * m.totient : ℕ) : ℤ) = 3 * (m.totient : ℤ) := by
      rw [Nat.cast_mul]
      norm_num
    rw [h2, h3]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (q : ℤ) * (d : ℤ) = 3 * (m.totient : ℤ) + 1 := by
      rw [hdcast]
      exact hZ
    exact_mod_cast h1
  · have h2 : (d : ℤ) * (q : ℤ) = 3 * (m.totient : ℤ) + 1 := by
      rw [hdcast, mul_comm]
      exact hZ
    have hq1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
      rw [Int.ofNat_sub (by omega : 1 ≤ q), Int.natCast_one]
    have h3 : (d : ℤ) * ((q : ℤ) - 1) = (d : ℤ) * (q : ℤ) - (d : ℤ) := by ring
    have h1 : (d : ℤ) * ((q - 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by
      rw [hq1, h3, h2, hdcast]
      linarith
    exact_mod_cast h1
  · have h1 : (0 : ℤ) < (d : ℤ) := by rw [hdcast]; exact hpos
    exact_mod_cast h1

/-- THE ISOLATED OPEN CORE of the sibling leaf: the single remaining gap,
    stripped of every kernel-proven gate above. Everything derivable from
    (heq, hsq, hodd, h3, h5) is derived inside and deliberately NOT a
    hypothesis: n != 0, factors >= 7, the Giuga system, the L1 pair-kill and
    the 2-adic gate. Status: OPEN - the same Mertens-scale wall as the H1
    branch's rigid_kill_m. The external exact-rational MWIS certificate
    (t229, lts/sibling_cert3m_t229.json) proves every candidate n has a prime
    factor >= 3e6; certifying that finite statement in Lean is the bridge.
    (t256: the X=200 analogue of that gate - factor >= 200 - is now proved
    in-kernel via the inlined bridge; see hgate below.)
    (t257: STRONG INDUCTION + the descent identity. The d = 1 branch of
    d = 3*phi(m) - m recurses on the smaller solution m and dies; d = 2
    forces q = 2 and dies. The ONLY remaining source of solutions is
    d >= 3, where rigidity forces omega(m) >= 40 (KERNEL-PROVEN, t259:
    card_ge_forty_of_core applied to the descent identity 3*phi(m)*(q-1) =
    q*m+1, carried as hcardm in the branch below) and m >= 3.4e73 - and no
    such (m, q) pair is known: numerical scans (m <= 10^6, vacuous by
    rigidity) and the t229 certificate (no prime factors < 3e6) find none.
    Also: the uniform L1-mass bound route is DEAD - the greedy L1-independent
    set's mass log(7/6)+log(11/10)+... grows past log 3 around X ~ 1e8-1e9
    (measured: 1.0601 at 1e7, 1.0843 at 4e7, ~0.3/decade), so no finite-X
    certificate can ever close the core; the d >= 3 Diophantine analysis is
    the only route. (t264: within d >= 3, q = 7 is DEAD - q is the largest
    prime factor of k, so q = 7 forces omega(m) <= 1 against core_q7_card44's
    omega(m) >= 44 (core_q7_dead) - and the q >= 8 case now carries q >= 239,
    omega(m) >= 49, m >= P 49 and a prime factor of m >= 234. t265: q >= 239
    forces omega(m) >= 94 - SHARP for greedy products, which saturate here -
    m >= P 94 ~ 1.07e211 and 2^95 | q*m+1. t266: the DIOPHANTINE RIGIDITY
    PACKAGE - master identity 3*phi(m) = m+d, d-rigidity (d >= 4, 3 !| d,
    d | m+1, q = (m+1)/d+1), the q-maximality re-entry (largest factor of
    m in [239, q), q >= 241), the generalized bound 3*(Q-1)*phi(m) <=
    Q*m+1 (Q = 241: 720*phi <= 241m+1), the mod-3 trichotomy, the boosted
    2-adic gate 2^(94+v_2(q-1)) | q*m+1, and (p-1) | m+d for every prime
    p | m - all kernel theorems; the wall remains the identity itself.
    t269: THE PROMOTION REDUCTION - the re-entry cofactor C = 3*phi(m/r) -
    m/r carries the sub-descent shape exactly under (STAR) C | m/r+1
    (core_cofactor_id: the explicit identities (r-1)*C = m/r+d,
    r*C = 3*phi(m/r)+d; core_star_equiv: (STAR) <-> C | d-1; the
    conditional package core_subdescent_pair / core_subdescent_size
    (q' <= r, needs 1 <= d) / core_sub_solution: n' = q'*(m/r) a genuine
    solution with n' <= m < k). Python census: (STAR) fails on every
    constructible instance (0/142254) - the wall is exactly this
    divisibility.) -/
theorem sibling_kill_n (n : ℕ) (heq : n + 1 = 3 * n.totient) (hsq : Squarefree n)
    (hodd : n % 2 = 1) (h3 : ¬ 3 ∣ n) (h5 : ¬ 5 ∣ n)
    (hcard : 5 ≤ n.primeFactors.card) (h95 : n % 96 = 95) : False := by
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, Nat.totient_zero] at heq
    omega
  have hge7 := factors_ge_7 n hodd h3 h5
  have hgiuga : ∀ r ∈ n.primeFactors,
      r ∣ 3 * ∏ p ∈ n.primeFactors.erase r, (p - 1) + 1 :=
    fun r hr => giuga_dvd n hn0 hsq heq r hr
  have hl1 : ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p ≠ q → ¬ p ∣ q - 1 :=
    fun p hp q hq hne => pairwise_no_dvd_pred n hn0 hsq heq p q hp hq hne
  have hv2 : n.primeFactors.card ≤ padicValNat 2 (n + 1) :=
    v2_nplus1_ge_card n hn0 hsq hodd heq
  -- NEW (t256): the large-factor gate is a KERNEL THEOREM now (X=200 bridge:
  -- bound_at_X200 + kill_all_below_200). Every putative solution has a prime
  -- factor >= 200; the Mertens-wall core below is what remains open.
  have hbig : 16807 ≤ n := n_ge_seven_pow_five n hsq hcard hodd h3 h5
  have hgate : ∃ q ∈ n.primeFactors, 200 ≤ q :=
    OMA.A254576ApplyT254.large_factor_gate n hn0 hsq heq hge7 hl1 hbig
  -- t257: strong induction + the descent identity. q := largest prime
  -- factor, m := n / q, d := 3*phi(m) - m. d = 1: m is a smaller solution
  -- (recurse). d = 2: q = 2, impossible. d >= 3: the open core.
  refine Nat.strong_induction_on (p := fun k => k + 1 = 3 * k.totient → Squarefree k →
      k % 2 = 1 → ¬ 3 ∣ k → ¬ 5 ∣ k → 5 ≤ k.primeFactors.card → k % 96 = 95 → False)
    n ?_ heq hsq hodd h3 h5 hcard h95
  intro k IH heq hsq hodd h3 h5 hcard h95
  have hn0 : k ≠ 0 := by
    intro h
    rw [h, Nat.totient_zero] at heq
    omega
  have hge7 := factors_ge_7 k hodd h3 h5
  have hgiuga : ∀ r ∈ k.primeFactors,
      r ∣ 3 * ∏ p ∈ k.primeFactors.erase r, (p - 1) + 1 :=
    fun r hr => giuga_dvd k hn0 hsq heq r hr
  have hl1 : ∀ p ∈ k.primeFactors, ∀ q ∈ k.primeFactors, p ≠ q → ¬ p ∣ q - 1 :=
    fun p hp q hq hne => pairwise_no_dvd_pred k hn0 hsq heq p q hp hq hne
  have hv2 : k.primeFactors.card ≤ padicValNat 2 (k + 1) :=
    v2_nplus1_ge_card k hn0 hsq hodd heq
  have hbig : 16807 ≤ k := n_ge_seven_pow_five k hsq hcard hodd h3 h5
  have hgate : ∃ q ∈ k.primeFactors, 200 ≤ q :=
    OMA.A254576ApplyT254.large_factor_gate k hn0 hsq heq hge7 hl1 hbig
  have hne : k.primeFactors.Nonempty :=
    Finset.card_pos.mp (by omega : 0 < k.primeFactors.card)
  set q := k.primeFactors.max' hne with hqdef
  have hqmem : q ∈ k.primeFactors := Finset.max'_mem _ hne
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hqdvd : q ∣ k := Nat.dvd_of_mem_primeFactors hqmem
  have hq7 : 7 ≤ q := hge7 q hqmem
  set m := k / q with hmdef
  have hmq : m * q = k := by rw [hmdef]; exact Nat.div_mul_cancel hqdvd
  have hdvd : m ∣ k := ⟨q, hmq.symm⟩
  have hmsq : Squarefree m := fun a ha => hsq a (Nat.dvd_trans ha hdvd)
  have hmodd : m % 2 = 1 := by
    by_contra h
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2k : 2 ∣ k := Nat.dvd_trans h2m hdvd
    have : k % 2 = 0 := Nat.mod_eq_zero_of_dvd h2k
    omega
  have hm3 : ¬ 3 ∣ m := fun h => h3 (Nat.dvd_trans h hdvd)
  have hm5 : ¬ 5 ∣ m := fun h => h5 (Nat.dvd_trans h hdvd)
  have hmpos : 0 < m := by
    rw [hmdef]
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hqdvd) (by omega)
  have hmlt : m < k := by
    have h1 : m * 1 < m * q := Nat.mul_lt_mul_of_pos_left (by omega : 1 < q) hmpos
    rw [Nat.mul_one, hmq] at h1
    exact h1
  set d := 3 * m.totient - m with hddef
  obtain ⟨hid1, hid2, hid3⟩ :=
    descent_id k q m d hq7 hqmem heq hsq hodd h3 h5 hmdef hddef
  have hdtrich : d = 1 ∨ d = 2 ∨ 3 ≤ d := by omega
  rcases hdtrich with hd1 | hd2 | hd3
  · -- d = 1: m + 1 = 3*phi(m) and m < k: a SMALLER solution - recurse.
    have hm1 : m + 1 = 3 * m.totient := by
      have e1 : q = 3 * m.totient + 1 := by rw [hd1] at hid1; omega
      have e2 : q - 1 = m + 1 := by rw [hd1] at hid2; omega
      omega
    have hmne1 : m ≠ 1 := by
      intro h
      rw [h, Nat.totient_one] at hddef
      omega
    have hm7 : 7 ≤ m := by
      by_contra h
      omega
    have hcardm : 49 ≤ m.primeFactors.card :=
      card_ge_forty_nine_of_eq_three m hm1 hmsq hmodd hm3 hm5 hm7
    have h95m : m % 96 = 95 := by
      have h3d : 3 ∣ m + 1 := ⟨m.totient, hm1⟩
      have h2d : 32 ∣ m + 1 := by
        have hpow : 2 ^ m.primeFactors.card ∣ m + 1 :=
          pow_two_card_dvd_nplus1 m (by omega) hmsq hmodd hm1
        have h5 : 2 ^ 5 ∣ 2 ^ m.primeFactors.card :=
          pow_dvd_pow 2 (by omega : 5 ≤ m.primeFactors.card)
        exact Nat.dvd_trans h5 hpow
      have h96 : 96 ∣ m + 1 := by
        have hc : Nat.Coprime 32 3 := by decide
        have h := hc.mul_dvd_of_dvd_of_dvd h2d h3d
        rwa [show (32 : ℕ) * 3 = 96 by norm_num] at h
      have hmod : (m + 1) % 96 = 0 := Nat.mod_eq_zero_of_dvd h96
      omega
    exact IH m hmlt hm1 hmsq hmodd hm3 hm5 (by omega : 5 ≤ m.primeFactors.card) h95m
  · -- d = 2: q*2 = 3*phi(m)+1 forces phi(m) odd, hence m <= 2, hence m = 1,
    -- hence q = 2 - impossible since q >= 7.
    have h3phi : 3 * m.totient = 2 * q - 1 := by rw [hd2] at hid1; omega
    have hphi_odd : m.totient % 2 = 1 := by omega
    have hmlt2 : m ≤ 2 := by
      by_contra h
      have h3m : 3 ≤ m := by omega
      have h2dvd : 2 ∣ m.totient := by
        have hphi : m.totient = ∏ r ∈ m.primeFactors, (r - 1) :=
          phi_eq_prod_pred m (by omega) hmsq
        have h2 : ∀ r ∈ m.primeFactors, 2 ∣ r - 1 := by
          intro r hr
          have hrmdvd : r ∣ m := Nat.dvd_of_mem_primeFactors hr
          have hro : r % 2 = 1 := by
            by_contra h'
            have h2r : 2 ∣ r := Nat.dvd_of_mod_eq_zero (by omega)
            have h2m : 2 ∣ m := Nat.dvd_trans h2r hrmdvd
            have : m % 2 = 0 := Nat.mod_eq_zero_of_dvd h2m
            omega
          omega
        have hne' : m.primeFactors.Nonempty := by
          have hp := Nat.minFac_prime (by omega : m ≠ 1)
          have hd2 := Nat.minFac_dvd m
          exact ⟨Nat.minFac m, Nat.mem_primeFactors.mpr ⟨hp, hd2, by omega⟩⟩
        have hpow : 2 ^ m.primeFactors.card ∣ ∏ r ∈ m.primeFactors, (r - 1) :=
          two_pow_dvd_prod _ _ h2
        have h0 : 0 < m.primeFactors.card := Finset.card_pos.mpr hne'
        have h1 : 1 ≤ m.primeFactors.card := by omega
        have h2c : 2 ^ 1 ∣ 2 ^ m.primeFactors.card := pow_dvd_pow 2 h1
        rw [hphi]
        exact Nat.dvd_trans (by simpa using h2c) hpow
      omega
    have hm1 : m = 1 := by omega
    have hq2 : q = 2 := by
      rw [hm1, Nat.totient_one, hd2] at hid1
      omega
    omega
  · -- d >= 3: THE OPEN CORE. phi(m)/m = (m+d)/(3m) <= (7m+1)/(18m) <= 25/63
    -- (d <= (m+1)/(q-1) <= (m+1)/6, m >= 7), so product rigidity forces
    -- omega(m) >= 40 - NOW A KERNEL THEOREM (t259: card_ge_forty_of_core
    -- applied to the descent identity 3*phi(m)*(q-1) = q*m+1 derived
    -- below) - and m >= 3.4e73 (40 smallest primes >= 7, 7..191). The
    -- X=200 kernel bridge further forces a prime factor of m >= 200.
    -- Uniform L1-mass bounds are dead (greedy mass diverges past log 3);
    -- this Diophantine core is the only remaining route.
    -- t262: q-split rigidity (core_q7_card44/core_q8_card49/core_card_upgrade):
    -- q = 7 pins 18*phi(m) = 7*m+1, so phi/m = (7m+1)/(18m) > 7/18, and
    -- G 43 > 7/18 (sharp: G 44 is the first greedy product below 7/18)
    -- force omega(m) >= 44 - otherwise the exact cross-multiplication with
    -- G 43 > 97/249 collapses m < 83 < P 40. q >= 8 pins phi/m <= (8m+1)/(21m)
    -- (difference 3m(q-8)(m+1) >= 0), and G 48 > 8/21 (sharp: G 49 is the
    -- first below 8/21) force omega(m) >= 49 - otherwise 21*G 48 - 8 > 1/1100
    -- collapses m < 1100 < P 40. Either way the core carries omega(m) >= 44.
    have hd3 : 3 ≤ d := by omega
    -- t259: the rigidity identity, from the descent equations:
    -- (3*phi(m)+1)*(q-1) = q*d*(q-1) = q*(m+1) = q*m+q,
    -- hence 3*phi(m)*(q-1) = q*m + 1.
    have hid3q : 3 * m.totient * (q - 1) = q * m + 1 := by
      have key : (3 * m.totient + 1) * (q - 1) = q * m + q := by
        calc (3 * m.totient + 1) * (q - 1)
            = (q * d) * (q - 1) := by rw [← hid1]
          _ = q * (d * (q - 1)) := mul_assoc q d (q - 1)
          _ = q * (m + 1) := by rw [hid2]
          _ = q * m + q := by rw [mul_add, mul_one]
      have h1 : (3 * m.totient + 1) * (q - 1)
          = 3 * m.totient * (q - 1) + (q - 1) := by
        rw [add_mul, one_mul]
      rw [h1] at key
      omega
    have hcardm : 40 ≤ m.primeFactors.card :=
      card_ge_forty_of_core m q hid3q hq7 hmsq hmodd hm3 hm5
    -- t259: m >= 7^40, the plumbing-free weak form of the m >= 3.4e73
    -- bound; t260 upgrades to the SHARP constant (hmsharp below: m >=
    -- P 40 = product of the 40 smallest primes >= 7 = 3.4363...e73).
    have hge7m := factors_ge_7 m hmodd hm3 hm5
    have hpow : 7 ^ 40 ≤ 7 ^ m.primeFactors.card := by
      gcongr
      omega
    have hle : 7 ^ m.primeFactors.card ≤ m := by
      have h2 : ∏ _r ∈ m.primeFactors, (7 : ℕ) ≤ ∏ r ∈ m.primeFactors, r :=
        Finset.prod_le_prod' (fun r hr => hge7m r hr)
      have h1 : ∏ _r ∈ m.primeFactors, (7 : ℕ) = 7 ^ m.primeFactors.card := by
        rw [Finset.prod_const]
      rw [h1] at h2
      rwa [Nat.prod_primeFactors_of_squarefree hmsq] at h2
    have hm740 : 7 ^ 40 ≤ m := Nat.le_trans hpow hle
    -- t260: SHARP size bound: m >= P 40 = the product of the 40 smallest
    -- primes >= 7 (7..191) = 34363...4313 ~ 3.4e73. prod_ge_P40_of_card_ge
    -- (max-peeling, dual of prod_ge_G) + hcardm + the squarefree product
    -- identity.
    have hfac7 : ∀ p ∈ m.primeFactors, Nat.Prime p ∧ 7 ≤ p :=
      fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hge7m p hp⟩
    have hP40le : P 40 ≤ ∏ p ∈ m.primeFactors, p :=
      prod_ge_P40_of_card_ge m.primeFactors hfac7 hcardm
    have hmsharp :
        34363104730862000283318696294522479033287461609986365839758890517342644313 ≤ m := by
      have h1 : P 40 ≤ ∏ p ∈ m.primeFactors, p := hP40le
      rw [P40_val, Nat.prod_primeFactors_of_squarefree hmsq] at h1
      exact h1
    -- t261: THE m-GATE - the small-factor case is dead
    -- (core_small_factors_dead): phi/m >= G 43 + the descent identities
    -- force q = 7, d <= 13, m = 6d-1 <= 77 < P 40. Any surviving descent
    -- pair has a prime factor of m >= 200.
    have hbigP : P 40 ≤ m := by
      rw [P40_val]; exact hmsharp
    have hmgate : ∃ p ∈ m.primeFactors, 200 ≤ p :=
      m_gate_of_core m q d hid1 hid2 hd3 hq7 hmpos hmsq hmodd hm3 hm5 hbigP
    -- t264: THE q = 7 WORLD IS DEAD. q is the LARGEST prime factor of k, so
    -- q = 7 forces every prime factor p of m = k/q to satisfy 7 <= p <= 7,
    -- hence p = 7; m squarefree then has omega(m) <= 1, contradicting the
    -- kernel theorem core_q7_card44 (omega(m) >= 44 under hid3q). The t263
    -- congruence / 2-adic package (q7_congruences, q7_two_adic_gate) stays
    -- true but is now VACUOUS on the core: no q = 7 core is left to
    -- constrain. The d >= 3 core is therefore entirely a q >= 8 phenomenon.
    have hq7dead : q = 7 → False := by
      intro hq7
      exact core_q7_dead k q m hn0 hdvd
        (fun p hp => Finset.le_max' k.primeFactors p hp) hid3q hq7
        hmsq hmodd hm3 hm5 hbigP
    by_cases hq8 : 8 ≤ q
    · -- q >= 8 world: omega(m) >= 49 (core_q8_card49, SHARP), m >= P 49
      -- (core_q8_mP49), and the STRENGTHENED gate: m carries a prime factor
      -- >= 234 (core_q8_gate239 - the primes of [7, 233] are exactly the
      -- first 48 of primeList100, so all factors <= 233 force omega <= 48).
      have hmgate234 : ∃ p ∈ m.primeFactors, 234 ≤ p :=
        core_q8_gate239 m q hid3q hq8 hmsq hmodd hm3 hm5 hbigP
      -- t267 REWIRE: the t266 q-maximality re-entry (the largest prime
      -- factor r of m satisfies 239 <= r < q, hence q >= 241) is hoisted
      -- AHEAD of the cardinality jump, which is now re-derived at the
      -- sharpened gate by core_q241_card94. The t264 hq239 block (239 <= q
      -- via maximality + not_prime_234_238) is retired - strictly subsumed.
      have hqle : ∀ p ∈ k.primeFactors, p ≤ q :=
        fun p hp => Finset.le_max' k.primeFactors p hp
      have hmne : m.primeFactors.Nonempty :=
        Finset.card_pos.mp (by omega : 0 < m.primeFactors.card)
      obtain ⟨hr239, hrltq⟩ :=
        core_max_reentry k q m hqprime hmq hsq hqle hmgate234 hmne
      have hq241 : 241 ≤ q :=
        core_q_ge_241 k q m hqprime hmq hsq hqle hmgate234 hmne
      -- t267: THE SHARP CARDINALITY JUMP AT THE SHARPENED GATE. q >= 241
      -- gives 720*phi(m) <= 241*m+1 (exact ring difference 3(q-241)(m+1)
      -- >= 0), and G 93 exceeds 241/720 + 1/(720*P 49) by +6.46e-4
      -- (G93_gt241), so omega(m) >= 94 - strictly sharper input than
      -- t265's 239/714 wall, same threshold. SATURATION holds at the
      -- sharpened constant too: G 94 = G 93 * 508/509 < 241/720
      -- (G94_lt241, margin -1.27e-5), and the 1/(720m) correction shrinks
      -- as m grows, so no prod_ge_G argument can pass 94.
      have hmP49le : P 49 ≤ m :=
        core_q8_mP49 m q hid3q hq8 hmsq hmodd hm3 hm5 hbigP
      have hcard94 : 94 ≤ m.primeFactors.card :=
        core_q241_card94 m q hid3q hq241 hmsq hmodd hm3 hm5 hmP49le
      -- and the size bound sharpens: m >= P 94 = 1.065e211 (7..509).
      have hmP94 : P 94 ≤ m := by
        have h1 : P 94 ≤ ∏ p ∈ m.primeFactors, p :=
          prod_ge_P94_of_card_ge m.primeFactors hfac7 hcard94
        rw [P94_val, Nat.prod_primeFactors_of_squarefree hmsq] at h1
        exact h1
      -- t265: the 2-adic gate of this world: 2^95 | q*m + 1 (omega(m) >= 94
      -- makes 2^94 | phi(m); q >= 239 prime is odd, so 2 | q - 1).
      have hqodd : q % 2 = 1 := by
        rcases hqprime.eq_two_or_odd with h2 | hodd
        · omega
        · exact hodd
      have htwo95 : 2 ^ 95 ∣ q * m + 1 :=
        core_two_adic_95 m q hid3q hmsq hmodd hcard94 hqodd
      -- t266: THE DIOPHANTINE RIGIDITY PACKAGE. The master identity
      -- 3*phi(m) = m + d (q eliminated), d's rigidity (d >= 4, 3 !| d,
      -- d | m+1, q = (m+1)/d + 1), the generalized phi/m upper bound
      -- (3*(Q-1)*phi(m) <= Q*m+1 for 7 <= Q <= q; Q = 241 gives the
      -- sharpened 720*phi(m) <= 241*m+1, strictly better than
      -- 714*phi(m) <= 239*m+1), the mod-3 trichotomy (q = 1 [MOD 3]
      -- forces 9 | q*m+1), the boosted 2-adic gate 2^(94+v_2(q-1)) |
      -- q*m+1, and the Giuga-type divisibility (p-1) | m+d for every
      -- prime p | m. (The q-maximality re-entry - hqle, hmne, hr239 /
      -- hrltq, hq241 - is hoisted above the cardinality jump in t267.)
      have hmaster : 3 * m.totient = m + d :=
        core_master_identity d m q hid1 hid2 (by omega)
      have hdrig : 4 ≤ d ∧ ¬ 3 ∣ d ∧ d ∣ m + 1 ∧ q = (m + 1) / d + 1 :=
        core_d_rigidity d m q hid1 hid2 hd3 hm3
      have hup241 : 720 * m.totient ≤ 241 * m + 1 := by
        have h := core_upper_general d m q 241 hid2 hmaster (by omega) (by omega)
        norm_num at h
        exact h
      have hq3 : q % 3 ≠ 0 := by
        intro h
        have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h
        have := (Nat.dvd_prime hqprime).mp h3q
        omega
      have hm3' : m % 3 ≠ 0 := fun h => hm3 (Nat.dvd_of_mod_eq_zero h)
      have hmod3 : (q % 3 = 1 ∧ m % 3 = 2 ∧ 9 ∣ q * m + 1)
          ∨ (q % 3 = 2 ∧ m % 3 = 1) :=
        core_mod3_cases m q hid3q hq3 hm3'
      have hboost : 2 ^ (94 + padicValNat 2 (q - 1)) ∣ q * m + 1 :=
        core_two_adic_boost m q hid3q hmsq hmodd hcard94 (padicValNat 2 (q - 1))
          (pow_padicValNat_dvd (p := 2) (n := q - 1))
      have hphi_dvd : m.totient ∣ m + d := ⟨3, by omega⟩
      have hpgiuga : ∀ p ∈ m.primeFactors, (p - 1) ∣ (m + d) := by
        intro p hp
        have h1 : (p - 1) ∣ m.totient := by
          rw [phi_eq_prod_pred m (by omega) hmsq]
          exact Finset.dvd_prod_of_mem _ hp
        exact Nat.dvd_trans h1 hphi_dvd
      -- t268: THE CASE-(b) PARITY CONSEQUENCE (core_nine_or_even): either
      -- 9 | q*m+1 or omega(m) is even. In the q = 2 [MOD 3] world,
      -- v_3(q*m+1) = 1 + v_3(phi(m)) (3 !| q-1), and 3 !| phi(m) forces
      -- every prime factor 2 [MOD 3], so m = 2^omega(m) = 1 [MOD 3] forces
      -- even omega (core_caseb_rigidity).
      have h9even : 9 ∣ q * m + 1 ∨ m.primeFactors.card % 2 = 0 :=
        core_nine_or_even m q hid3q hq3 hm3' (by omega) hmsq
      -- t268: d IS COPRIME TO phi(m) (core_d_coprime): a common divisor
      -- divides m+1 (d | m+1) and m+d (phi | m+d); m+d = (m+1)+(d-1)
      -- gives d-1, then 1. Upgrades t266's gcd(d,m) = 1 comment to phi(m)
      -- (hence to p-1 for every prime p | m).
      have hcoprime : Nat.Coprime d m.totient :=
        core_d_coprime d m (by omega) hdrig.2.2.1 hphi_dvd
      -- t268: THE RE-ENTRY ITERATION at the largest prime factor
      -- r = m.primeFactors.max' hmne (239 <= r < q): the sub-descent
      -- congruences (core_reentry_congruences), both with cofactor
      -- 3*phi(m/r) - m/r > 0 - hpgiuga at r, sharpened to the cofactor.
      have hre : (m.primeFactors.max' hmne - 1) ∣
          (m / m.primeFactors.max' hmne + d)
          ∧ m.primeFactors.max' hmne ∣ (3 * (m / m.primeFactors.max' hmne).totient + d) :=
        core_reentry_congruences m (m.primeFactors.max' hmne) d
          (Finset.max'_mem _ hmne) hmsq hmaster
      -- t269: THE PROMOTION REDUCTION. The re-entry cofactor carries the
      -- sub-descent shape EXACTLY when (STAR) C | m/r+1 holds (C =
      -- 3*phi(m/r) - m/r): core_cofactor_id gives the explicit cofactor
      -- identities (r-1)*C = m/r+d and r*C = 3*phi(m/r)+d; core_star_equiv
      -- localizes the wall: (STAR) <-> C | d-1. Given (STAR),
      -- core_subdescent_pair produces the sub-level descent pair,
      -- core_subdescent_size bounds its partner q' <= r (needs 1 <= d -
      -- the d = 0 world m = 6, r = 3, q' = 4 is the counterexample), and
      -- core_sub_solution makes n' = q'*(m/r) a genuine solution with
      -- n' <= m < k - the induction would close IF (STAR) were proved.
      -- Python census: (STAR) fails on every constructible instance
      -- (0/142254 random class-like pairs; the only descent instances
      -- below 2e6 are m = 1, 2 - the dead branches; zero core-shape).
      have hcof := core_cofactor_id m (m.primeFactors.max' hmne) d
        (Finset.max'_mem _ hmne) hmsq hmaster
      have hstareq : (3 * (m / m.primeFactors.max' hmne).totient
            - m / m.primeFactors.max' hmne) ∣ (m / m.primeFactors.max' hmne) + 1 ↔
          (3 * (m / m.primeFactors.max' hmne).totient
            - m / m.primeFactors.max' hmne) ∣ d - 1 :=
        core_star_equiv m (m.primeFactors.max' hmne) d
          (Finset.max'_mem _ hmne) hmsq hmaster (by omega)
      -- The core itself: OPEN. Confinement now: q >= 241, omega(m) >= 94
      -- (SHARP for greedy products - the method is SATURATED: G 94 =
      -- G 93 * 508/509 < 241/720, kernel theorem G94_lt241), m >= P 94
      -- ~ 1.07e211, the master identity 3*phi(m) = m+d with
      -- d >= 4, 3 !| d, d | m+1, q = (m+1)/d + 1, the largest prime factor
      -- r of m in [239, q), 720*phi(m) <= 241*m+1 (strictly sharper than
      -- 714*phi <= 239m+1), the mod-3 dichotomy sharpened to 9 | q*m+1
      -- or EVEN omega(m) (h9even, t268), Coprime d phi(m) (hcoprime,
      -- t268), 2^(94+v_2(q-1)) | q*m+1, (p-1) | m+d for every prime p | m
      -- (hpgiuga), and the re-entry sub-descent congruences
      -- (r-1) | (m/r+d), r | (3*phi(m/r)+d) with common cofactor
      -- 3*phi(m/r) - m/r (hre, t268), the explicit cofactor identities
      -- (r-1)*C = m/r+d, r*C = 3*phi(m/r)+d (hcof, t269), and the WALL
      -- LOCALIZATION: the promotion to a genuine sub-solution n' <= m < k
      -- holds EXACTLY under (STAR) C | m/r+1 <-> C | d-1 (hstareq;
      -- core_star_equiv / core_subdescent_pair / core_subdescent_size /
      -- core_sub_solution, t269) - and the Python census shows (STAR) is
      -- not an identity: 0/142254 constructible pairs satisfy it, zero
      -- core-shape descent instances below 2e6, so the remaining wall is
      -- exactly this one divisibility. The greedy-product method is
      -- exhausted; the remaining wall is the Diophantine identity itself -
      -- no finite certificate below the Mertens wall can close it (the
      -- L1-mass route diverges).
      sorry
    · have hq7 : q = 7 := by omega
      exact hq7dead hq7

/-- The sibling H2 target as equation => False: the p-world hypotheses of
    def H2 produce n = p - 2 with every gate above, and the open core kills. -/
theorem sibling_core_h2 (p : ℕ) (hp : p.Prime) (hsq : Squarefree (p - 2))
    (h3 : ¬ 3 ∣ p - 2) (hcard : 5 ≤ (p - 2).primeFactors.card) (h96 : p % 96 = 1)
    (h5 : ¬ 5 ∣ p - 2) (heq : p - 1 = Nat.totient (p - 2) * 3) : False := by
  set n := p - 2 with hn
  have hp2 : 2 ≤ p := hp.two_le
  have hodd : n % 2 = 1 := by omega
  have h95 : n % 96 = 95 := by omega
  have heq' : n + 1 = 3 * n.totient := by
    have h1 : n + 1 = p - 1 := by simp only [hn]; omega
    have h2 : n.totient = (p - 2).totient := by simp only [hn]
    rw [h1, h2, heq]
    omega
  exact sibling_kill_n n heq' hsq hodd h3 h5 hcard h95

end OMA.A254576SiblingH2

theorem OMA.solution : OMA.R_oeis_a254576_R1_H1_R1_H2_R1.H2 := by
  intro p hp hsq h3 hcard h96 h5 heq
  exact OMA.A254576SiblingH2.sibling_core_h2 p hp hsq h3 hcard h96 h5 heq
