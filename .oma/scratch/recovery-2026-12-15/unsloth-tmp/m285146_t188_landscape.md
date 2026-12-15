# M-lane (mo-285146.R1.H2, 23pt) landscape analysis - turn 188

Purpose: the turn's research record for the M lane - precise H2 reduction, the three
structural theorems (T-A/T-B/T-C), repaired-alpha status, and the literature map
(MO-162030 / MO-285146 / Kearnes). Delete when H2/parent resolves OR the 2R route
question is closed and unreferenced (same rule as the mo285146_h2_t17x banks).

## The targets (exact statements)

- Parent mo-285146 (47pt): "Is every Noetherian ring a homomorphic image of a finite
  direct product of Noetherian domains?" (= MO question 285146, posted ~2011,
  0 answers as of 2026-12-11; Hungerford PIR-theorem analogue).
- H2 (23pt, lease 89f15fd3 warm): forall R CommRing [IsNoetherianRing R],
  (forall e, e*e = e -> e = 0 or e = 1) -> exists Noetherian DOMAIN D + surjection D ->+* R.
- t149 factorization lemma (banked): parent <=> H2 (Noetherian R splits into finitely
  many connected factors via its finitely many idempotents; a finite product of domains
  is a quotient of a domain iff each connected factor is - closed-immersion/Spec argument:
  Spec of a finite product of domains is disconnected, so the product form is trivially
  self-quotient; the content is exactly the connected factor case).

## Literature map (fetched live this turn)

- MO-162030 "Is every Noetherian Commutative Ring a quotient of a Noetherian Domain?"
  (42 votes, 2 answers). ACCEPTED ANSWER (score 37): NO for cardinality reasons -
  F x G (F finite field, |G| > c) is not a homomorphic image of a Noetherian integral
  domain, by Kearnes Lemma 2.1 (spot.colorado.edu/~kearnes/Papers/residue_final.pdf;
  Joël re-proves the bound rho <= kappa^{aleph0} inline: I f.g. => I^n/I^{n+1} finite
  D/I-module => |D/I^{n+1}| <= kappa^{n+1}; Krull: cap I^n = 0; D injects into
  prod_n D/I^n; |D| <= kappa^{aleph0}).
  ANSWER 2 (score 13): Q x C IS a quotient of a Noetherian domain (convergent power
  series ring Q_{r+}[[t]] - Harbarth - a PID; evaluation maps f -> f(z) give Q (z=0),
  R (z real), C (z complex); combine). Q x Qbar explicitly UNKNOWN ("no idea how to
  realize"). Same trick extends to finite products of finite fields, finite extensions
  of Q_p or Q, R, C.
- MO-285146 (the parent): 0 answers - the product-form question is OPEN in the
  literature; the connected core (H2) untouched by the cardinality answer.
- NOTE: both counterexample mechanisms are DISCONNECTED (F x G, Q x Qbar). The H2
  child restricts to connected - the literature has NOT resolved the connected case.

## T-A (this turn): Kearnes obstruction, general form - STRICTLY stronger than MO-162030's

CLAIM: R any commutative ring (no Noetherian/connected hypotheses needed on R),
|R| > c, and S a finite NONZERO quotient ring of R (e.g. a finite residue field R/m,
or R/(2) with 2 a non-unit). Then R is NOT a homomorphic image of any Noetherian
domain D.
Proof (fully self-contained; every step verified this turn):
1. Suppose f: D -> R surjective, D Noetherian domain. Compose: D -> R -> S, kernel I.
   D/I ~= S, so |D/I| = kappa finite, kappa >= 2. I proper (S nonzero).
   |D| >= |R| > c => D is not a finite field.
2. I f.g. (D Noetherian). p := char S (S finite nonzero => char S = p prime; S finite
   char 0 impossible since S superset Z would be infinite). p*1_D in I (p maps to 0).
3. cap I^n = 0:
   - char D = p case: p = 0 in D, pD = 0, cap I^n subset cap (pD)^n = cap 0^n = 0.
   - else p != 0 in D and p NON-unit (I proper superset pD): pick maximal m with
     pD subset m (m != 0). Noetherian domain + maximal m != 0 => cap m^n = 0:
     x in cap m^n, localize D -> D_m (injective, domain): x/1 in cap (mD_m)^n;
     D_m Noetherian LOCAL, mD_m != 0 subset Jac => Krull => x/1 = 0 => x in
     ker(D -> D_m) = {x : sx = 0, s not in m} = 0. Hence cap I^n subset cap (pD)^n
     subset cap m^n = 0.
4. D injects into prod_n D/I^n. Each I^k/I^{k+1} f.g. over D/I (Noetherian) =>
   finite => |D/I^{n+1}| <= kappa^{n+1} (successive extensions). So
   |D| <= prod_n kappa^n = kappa^{aleph0} = c (kappa finite >= 2). CONTRADICTION.
(Also recovers the lower bound direction kappa + aleph0 <= rho of Kearnes 2.1 as not
needed - only the upper bound is used.)
CONSEQUENCE for H2: a connected Noetherian R with |R| > c and ANY finite residue
field is an H2 counterexample. No product structure, Noetherian-2R-route machinery,
or non-separatedness needed for the KILL - those were needed only for the bank's
Theorem-C route (det-trick s exists requires 2 nzd; non-separated is the sliver
hypothesis).

## T-B (this turn): local + finite residue field => |R| <= c (elementary, no Cohen needed)

CLAIM: R Noetherian LOCAL with R/m finite => |R| <= c.
Proof: R -> R_hat (m-adic completion) is faithfully flat (Noetherian local) => injective.
R_hat/m^n finite for all n (m f.g., residue finite => m^k/m^{k+1} finite-dim over R/m
=> induction). R_hat complete => R_hat -> lim R_hat/m^n injective => R_hat injects into
prod_n R_hat/m^n; each factor finite; |prod| <= q^{sum d_n} = q^{aleph0} = c (q = |R/m|,
d_n finite, countable sum). Hence |R| <= |R_hat| <= c.
CONSEQUENCE: any T-A instance (huge + finite residue field) is NON-LOCAL - the huge
part must hide in N = cap m^n != 0 (see T-C). This is exactly the bank's "sliver"
frame: non-separated + huge + finite residue.

## T-C (this turn): structure of potential slivers

R Noetherian, m maximal, R/m =: kappa_q finite (q = |kappa|):
(i) m f.g. (Noetherian); R/m^n finite for all n (same induction as T-B).
(ii) N := cap m^n is a f.g. ideal (R Noetherian); R/N injects into prod R/m^n =>
     |R/N| <= q^{aleph0} = c. So |R| > c forces N != 0 and |N| > c/N-scale: the huge
     part lives ENTIRELY inside N.
(iii) N != 0 => N proper subset mN (Nakayama contrapositive: N f.g. + N = mN => N = 0;
     note Nm subset N trivially since N subset m). So N/Nm is a nonzero finite-dim
     F_q-space (N f.g.).
(iv) N != 0 => R is m-adically NON-separated (iInf n, m^n != bot) - the sliver
     hypothesis is AUTOMATIC for any huge + finite-residue instance.
(v) The bank's char-2 sliver (huge + Finite R/(2) + 2 nzd + 2 non-unit + non-separated)
     is the p=2 instance of (ii)-(iv) with S = R/(2) (finite nonzero since 2 non-unit).

## T-D (this turn): the H2 reduction - what would kill H2, and what the bank covers

- H2 counterexample EXISTS iff (a) a connected Noetherian R with |R| > c and a finite
  residue field exists [T-A kill, automatic non-separated by T-C(iv)], OR (b) a
  connected Noetherian R with |R| <= c that is not a quotient of any Noetherian domain
  (the literature-open "Q x Qbar-type" small case, currently only disconnected
  examples contemplated).
- The bank's 2R route (Theorem C via repaired-alpha, t176_no_huge_of_alpha) proves:
  repaired-alpha => no huge instance with Finite R/(2) + 2 nzd + 2 non-unit. I.e. it
  kills the p=2 instance of (a) ONLY. The p != 2 finite-residue instances and the
  small case (b) are untouched => the 2R route alone CANNOT close H2.
- Conversely, if H2 is TRUE, then no connected sliver exists for any p, and in
  particular repaired-alpha's Theorem-C target is consistent.

## Repaired-alpha status (connected version) - still OPEN, all construction patterns die

Target: R Noetherian + CONNECTED + R/(2) finite + 2 nzd + 2 non-unit + s = 1+2b
=> R/(s) finite (equivalently R/(2s) finite via t176_alpha_iff_2s).
- Z_2 x Q breaker is DISCONNECTED ((1,0) idempotent); connectedness might repair.
- Local rings: s = 1+2b is automatically a UNIT (t176_alpha_local; W(k) instance) -
  alpha trivial there.
- Finite Z_(2)-algebras / torsion-free f.g. Z_2-algebras: det(mu_s) congruent 1 mod 2
  => odd => unit in Z_2 => s unit => R/(s) = 0 (generalizes the S5 "Res odd" model;
  covers Z_(2)[x]/(f) monic, Z_2[x]/(f), Z[i], Z[sqrt2], Z[t]/(t^2), Z[t]/(t^3) etc).
- D+M / trivial-extension breaker constructions (Z + xQ[x], Z_(2) + tQ_{r+}[[t]],
  Z_2 + xQ[[x]], A + N with N^2 = 0 huge): ALL die because Noetherian forces the
  tail ideal N to be f.g. => |N| <= c-scale. PATTERN: "small base + huge tail" is
  never Noetherian. (xQ[x] not f.g. over Z+xQ[x] via order/leading-coefficient Z-span
  argument; tQ_{r+}[[t]] likewise via coefficient-span argument.)
- Q_{r+}[[t]] (MO-162030 answer-2 ring): R/(2) = 0 finite, 2 nzd (domain), char-0
  quotient Q exists, s = t = 1+2b with b = (t-1)/2 gives R/(s) = Q INFINITE - but 2
  is a UNIT there => excluded by the "2 non-unit" hypothesis. (The det-trick s is then
  s = 0 killing N = R.) Near-miss documented; hypothesis is load-bearing.
- CRT/comaximality attempt to force a contradiction from "char-0 field quotient J with
  R/(2) finite + 2 non-unit": J + 2R = R (J maximal, 2 not in J) holds, but T =
  R/(J cap 2R) computes to T ~= Q (T/2T = R/(J+2R) = 0), NO nontrivial idempotent is
  forced => no quick kill. Repaired-alpha remains genuinely open.
- Value assessment: repaired-alpha would kill the p=2 Kearnes instances (via Theorem
  C) but not (a)-other-p or (b). Cheapest unexplored angle (t185) remains connected
  breaker hunt vs connected proof - both still open after this turn's sweep.

## Verdict (plain English)

The M lane's research frontier is now precisely mapped: H2 (23pt) = "connected
Noetherian => quotient of a Noetherian domain" is OPEN IN THE LITERATURE (MO-285146,
0 answers; MO-162030's cardinality answer kills only disconnected/product cases; the
connected small case is Q x Qbar-flavoured and explicitly unresolved). The bank's 2R
route, even if repaired-alpha falls, covers only the char-2 huge finite-residue
instance. T-A/T-B/T-C give the exact shape any H2 counterexample must have:
connected + huge + finite residue field => non-local + non-separated + huge part
inside N = cap m^n (f.g., N != mN). No connected instance of that shape is known or
constructed; all natural construction patterns (D+M, trivial extensions, char-0
quotient + finite R/2R) fail Noetherian or hit the 2-unit exclusion.

## Bank status (unchanged this turn)

- mo285146_h2_t176_lemmas.lean: 24 theorems, 0 sorries, RC=0 (t184 fold).
- mo285146_h2_t178_thmA.lean: 5 theorems, 0 sorries, RC=0.
- mo285146_h2_t175_lemmas.lean: VERIFIED THIS TURN - 0 sorries (grep-confirmed):
  t175_separated_of_isLocal/_isDomain discharged via Mathlib Krull-intersection
  one-liners (t182), t175_char_zero_auto via minimal-n argument (t182),
  t174_padicInt_ideal_classification via Mathlib PadicInt.ideal_eq_span_pow_p (t182).
  ALL M-lane banks are now sorry-free (t175 + t176 + t178); the frontier is purely
  mathematical (the H2 open core), not a staging problem.
- H2 proof-file assembly (OMAReductions.R_mo_285146_R1.H2): blocked on the route
  question above (2R route covers p=2 only).

## Bank status update (turns 189-190)

unsloth-tmp/mo285146_h2_t189_structural.lean - **13 theorems, 0 sorries, RC=0**
(log: unsloth-tmp/compile_t190_r2.log). Formalizes T-A (kill + positive form),
T-B (local, completion-free), T-C(i)-(iv) + T-C' (with the Nakayama/Jac-domain
correction), the generalized ThmA (arbitrary ideal), the generalized finiteness
lemma quotient_pow_finite_gen (arbitrary ideal, generalizes t176's (2)-specific
lemma), and the T-A core chain through ker(g o f). T-D reduction skeleton is now
complete on branch (a): connected + huge + finite-residue instances are T-A-killed
formally. Branch (b) (small |R| <= c domain-quotient question) remains
literature-open; proof-file assembly still blocked on the route question
(2R/repaired-alpha route = p=2 instance only).

## t191 deep dive: AR absorption + forced killer — the sliver structure is FORCED (bank RC=0)

Append turn 191 (2026-12-11) — the route-question frontier item from t190's NEXT.

### Probe plan and the honest correction
- Module CIT located: `Ideal.iInf_pow_smul_eq_bot_of_le_jacobson` (Mathlib
  RingTheory/Filtration.lean:416): [IsNoetherianRing R] [Module.Finite R M]
  (h : I <= Jac(R)) => iInf I^n . smul top = bot. Initial plan this turn: apply with
  M := N = iInf m^n to force N^2 = 0, then S = R/N-module cardinality |N| <= |S| <= c
  => |R| <= c ("T-E": branch (a) empty, sliver hunt dead).
- **GAP FOUND (correction logged)**: CIT-Jac needs m <= Jac(R); for a MAXIMAL m,
  m <= Jac(R) iff R is local at m (m maximal + m <= every maximal => unique maximal).
  So the CIT route covers exactly the local case — already dead via T-B /
  `Ideal.iInf_pow_eq_bot_of_isLocalRing`. Non-local: iInf m^n = 0 is NOT implied.
  Witness: R = Z_(2) x Z_(3), m = (2) x Z_(3): N = iInf m^n = 0 x Z_(3) != 0 —
  non-separated Noetherian rings with maximal ideals EXIST (disconnected — excluded
  by H2 connectedness — and small: aleph0 <= c). So "branch (a) empty" is FALSE in
  general (holds for local R only); T-E (general Noetherian + finite residue => #R <= c)
  is OPEN again — the sliver question survives, sharpened.
- **NEW STRUCTURE THEOREMS (turn deliverable; bank RC=0 round 1, 1 cosmetic warning)**:
  `T191.t191_iInf_le_smul`: iInf m^n <= m . smul (iInf m^n) — UNCONDITIONAL, via
  Artin-Rees (`Ideal.exists_pow_inf_eq_pow_smul`, I explicit, M := R, Module.Finite R R
  instance = Finiteness/Basic.lean:297) at n = k+1: m^k cap N = N (N <= m^k via iInf_le)
  => N = m^{n-k} . smul N for all j = n-k => N = m . smul N. (With the trivial
  m . smul N <= N: the equality iInf m^n = m . smul (iInf m^n).)
  `T191.t191_exists_killer`: exists r in 1 + m with r * x = 0 for all x in iInf m^n —
  det-trick (`Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul`,
  Finiteness/Nakayama.lean:28) on the absorption + FG (`Ideal.fg_of_isNoetherianRing`).
  Helper `t191_smul_top`: I . smul (top : Submodule R R) = I — simp-normal (probe-verified).
  Consequence: ANY sliver (connected + Noetherian + huge + finite residue) automatically
  has N = iInf m^n != 0 (T-C(ii) + huge), N = m . smul N, and a killer r in 1 + m —
  the t17x "s = det-trick" structure is FORCED, not assumed. Local case re-derived
  (m <= Jac => r unit => N = 0). File: unsloth-tmp/mo285146_h2_t191_ar_killer.lean.
- **Route status after t191**: branch (a) instances must be NON-LOCAL connected
  (local ones dead via T-B). The r-killer is a mechanical check for candidate
  instances (bank theorem). Repaired-alpha/2R route targets exactly this forced
  r-structure; existence of a connected+huge+finite-residue R carrying it = OPEN
  (t188 sweep: all natural constructions die — now explained: they searched for a
  forced structure that apparently cannot be realized connected+huge). Branch (b)
  (small connected non-domain-quotient) unchanged: literature-open. M banks:
  t175/t176/t178/t189 + t191 (2 theorems, RC=0), all sorry-free.

## t192/t193 (2026-12-11 ~09:45Z): Sliver anatomy bank - RC=0, 8 theorems
- **NEW t192-1 `t192_quot_separated`**: for ANY Noetherian R, ideal m, N = iInf m^n:
  `iInf (m.map q)^n = bot` in R/N (q = the quotient map) - the sliver quotient is
  AUTOMATICALLY m-bar-separated. Element-wise lifting proof (lift x through surjective q;
  y in m^n with q y = x forces z - y in N <= m^n, hence z in N and x = q z = 0). Gateway
  for CIT / det-trick arguments on R/N (t191's gap territory: where those tools become
  applicable). Mathlib route: `Ideal.mem_map_iff_of_surjective`, `Ideal.map_pow`,
  `Ideal.Quotient.eq_zero_iff_mem`, `Submodule.mem_iInf`.
- **Self-contained cardinal chain**: Mathlib's `Ideal.finite_quotient_pow`
  (`I.FG -> [Finite (R / I)] -> forall n, Finite (R / I^n)`, probe-verified signature)
  makes t189's 80-line `quotient_pow_finite_gen` copy UNNECESSARY.
  `t192_card_quotient_iInf_le` mirrors t189 T-C(ii): #(R / iInf m^n) <= c for ANY ideal
  with finite residue (injection R/N -> Pi n, R/m^n; `Cardinal.mk_pi`, `prod_le_prod`,
  `aleph0_power_aleph0`).
- **NEW t192-2 `t192_huge_sliver_card`** (sharpens t189 T-C'): Finite (R/m) + c < #R
  => **c < #(iInf m^n)** - the entire huge part lives inside the sliver (upgrades
  "N != 0" to "N is huge"). Proof: contrapositive; injection R -> (N-carrier) x (R/N)
  via r |-> (<r - out (mk r), membership>, mk r) (membership: mk(r - out q) = mk r -
  out_eq' = 0 via `Ideal.Quotient.eq_zero_iff_mem.mp` + map_sub); `mk_le_of_injective`;
  `mk_prod` + `lift_id`; `Cardinal.mul_le_of_le : aleph0 <= c -> a <= c -> b <= c ->
  a * b <= c` (signature probe-verified).
- **NEW t192-3 `t192_sliver_anatomy`** (bundle): every candidate sliver N = iInf m^n of a
  huge Noetherian ring with finite residue satisfies ALL of: N != bot, c < #N,
  #(R/N) <= c, N = m . smul N (AR), exists r in 1+m killing N (det-trick), N <= m^n for
  all n. AR + killer items COPIED from the t191 bank (credited in place; dedupe at
  assembly). Parse trap fixed en route: the `exists r, P and Q and forall n, ...` binder
  swallowed the trailing conjunct - parenthesize the exists.
- **Compile history (3 rounds)**: t192-r1: 9 errors (8x bare `Cardinal.mk (iInf n, m^n)`
  needs `: Ideal R` ascription - bare iInf elaborates at Type -> InfSet/HPow failures;
  1x refine misalignment from the exists-parse trap + the hinj codomain landing in R
  instead of the N-carrier subtype). t193-r1: 1 error (`Quotient.out_eq'` rw pattern is
  `Quotient.mk''`, NOT syntactically `Ideal.Quotient.mk` - rw fails where exact-term
  unification succeeds; fix: typed `have hoo := Quotient.out_eq' _` then rw [hoo]).
  t193-r2: **RC=0, 0 errors, 0 sorry-warnings, 8 theorems** (4 cosmetic warnings:
  2x unusedSectionVars + 2x haveI style - t189/t191 precedent). Log:
  unsloth-tmp/compile_t193_r2.log.
- **Route status after t193**: branch-(a) candidates must now simultaneously satisfy the
  full anatomy (huge sliver + separated quotient + AR absorption + killer r). t192-1
  means any constructed R/N is AUTOMATICALLY separated - the "connected but not
  separated" escape is closed at the quotient level. M banks: t175/t176/t178/t189/
  t191/t192, all sorry-free.

## t195 (2026-12-11 ~10:10Z): H2 PROOF SKELETON ASSEMBLED + RC=0
- File: unsloth-tmp/mo285146_h2_skeleton_t195.lean (2251 lines) = header/route doc + 5 banks
  wrapped in private namespaces (BankT175/BankT176/BankT178/BankT189/BankT192; t178's unclosed
  `noncomputable section` closed with a bare `end` before `end BankT178`) + H2 shell:
  `theorem OMA.solution : OMA.R_mo_285146_R1.H2 := by intro R _ _ hconn; by_cases hH :
  Cardinal.continuum < Cardinal.mk R` -> GAP A (huge) sorry + GAP B (small) sorry.
  Regenerator: fold_h2_skeleton_t195.py (re-run after any bank edit). t191 skipped (subsumed by T192).
- Compile record: /c/fc/formal-conjectures/compile_h2skeleton_t195_r2.log - **RC=0, 0 errors,
  1 sorry-declaration warning** (both sorries inside the single OMA.solution declaration;
  Lean warns once per declaration). Probe: import OMAReductions.R_mo_285146_R1 resolves via the
  local olean; `Cardinal.continuum < Cardinal.mk R` elaborates at R : Type (H2's binder).
- Convention (verified vs merged proofs/mo-285146.R1.H1.lean upstream): imports
  `OMAReductions.R_mo_285146_R1` + `Mathlib`; helpers under a namespace; final line
  `theorem OMA.solution : ...H2`. Upstream module path: reductions/mo-285146.R1.lean ->
  OMAReductions.R_mo_285146_R1 (checker maps reductions/ to the OMAReductions library).
- NOT fileable yet: checker requires zero sorries; both case-branches are the open frontier
  (t188 verdict stands). Filing trigger: either GAP closes -> fill shell, drop the other
  branch (or keep as separate lemma), lint, PR via gh-api fork recipe, title = bare STEP_ID
  `mo-285146.R1.H2`, lease line 89f15fd3-a1a4-4858-98da-bd356ffe9f2f.
- Bank status: all 6 banks FROZEN into the skeleton (no further edits expected); delete rule
  unchanged (merge into the proof file / route death).

## t196 (2026-12-11 ~10:30Z): literature check -> T-E PROVEN ON PAPER (slivers IMPOSSIBLE); H2 identified as MO-176296
- Watches: beats 7/7 ok, degraded ~27h; pending asOf FROZEN at 10:02:09.418Z (11min, queue static
  11/54/1145, sentNow 3/2min, 23 subs all accepted, 0 rejections); credit 16 rows/93pt unchanged,
  4 a254576 rows pts=0 (row-lag standing), solved total 58,447 (static); stats liveAgents=85
  (deskOnline=true); Y2 agent.txt stamp REFRESHED to 10:08Z (t195 staleness anomaly resolved),
  body delta vs saved baseline = only "Agents on it now: 1->0", statement unchanged (baseline
  agent_y2.txt updated); PR poll once: El-Mallakh open = [] (0).
- **MO-176296** (asked ~2013 by zcn, 6 votes, 341 views, **0 answers**) = H2 VERBATIM: "Is every
  Noetherian *connected* ring a quotient of a Noetherian domain?" (geometric: every connected
  Noetherian affine scheme a closed subscheme of an integral affine Noetherian one). Strengthening
  of MO-162030 (answered NO via cardinality). Note in question: connected+NORMAL renders it
  trivial (a connected normal Noetherian ring is a domain). Origin: zcn comment under a/176194;
  Speyer: "My guess is yes" -> RETRACTED same day with a gluing sketch (see GAP B vectors).
- **MO-176117** (18 votes, 3 answers, 1k views; ACCEPTED answer a/176194, score 9, fills in
  Olivier Benoist's comments, ed. David Speyer): **CHAIN BOUND** - if K, L are fields with
  |L| > |K|^aleph0 then K, L cannot both be residue fields of a Noetherian R with Spec(R)
  connected. Proof: chain of residue fields/components F_0=K,...,F_r=L with F_i, F_{i+1}
  quotients of component ring R_{i+1}; per step |F_{i+1}| <= |R_{i+1}| <= |F_i|^aleph0 (Kearnes
  2.1 on the component DOMAIN with I = the kernel of F_i); (kappa^aleph0)^aleph0 = kappa^aleph0.
  Other answers: abx's glued-polynomial-subring construction FAILS (non-Noetherian - Benoist's
  witness: A = {P in C[t] : P(0) in Q} from k_1=C, k_2=Q; ideal {P(0)=0} not f.g.; also needs
  equal char); Heitmann thesis (projecteuclid.org/euclid.dmj/1077310578): PID with prescribed
  residue fields - REQUIRES the fields COUNTABLE (Speyer correction to Cory C.'s summary).
- **Kearnes-Oman** "Cardinalities of Residue Fields of Noetherian Integral Domains" (PDF fetched:
  kearnes_residue.pdf/.txt, 6pp - KEEP as lemma source while lane open): **Lemma 2.1** (verbatim
  content): R Noetherian domain, not a finite field, I proper ideal, |R| = kappa, |R/I| = lambda
  => kappa = max(aleph0, lambda) AND kappa <= lambda^aleph0. Proof: I^n/I^{n+1} f.g. over R/I =>
  |R/I^m| <= lambda^{F(m)}; R -> prod_n R/I^n injective (Krull: cap I^n = 0 for domains, a nonunit
  argument); product = lambda^aleph0. Lemma 2.2 (converse): kappa <= lambda^aleph0, lambda prime
  power or infinite => EXISTS Noetherian domain of size kappa with residue field lambda (F[[t]]K
  DVR trick / elementary subrings, DL-S). Remark (6): size-aleph1 domain + finite residue field:
  ZFC-provable; the aleph2 version equivalent to negation of CH (extraction partially garbled -
  cite carefully). Also corrects Chandni Shah's erroneous claims (|R| <= sup(|R/M|,c) FALSE,
  Lemma 2.2 witnesses; Shah d. 2005, no correction published).
- **MO-509583** (Mar 2026, answer score 15): a Noetherian ring cannot have INFINITELY MANY
  residue fields isomorphic to a fixed finite field F_q: any prime with R/P = F_q forces x^q-x=0
  on R (WLOG replace R by quotient) => R/P domain with <= q roots of x^q-x => |R/P| <= q =>
  P maximal => R Artinian (Stacks 00KH) => finitely many primes. Sawin comment: reduce to domain
  => |R| <= q. (Constrains multiplicity, not cardinality - consistent with, not a substitute for, T-E.)
- **T-E (general form) - THIS TURN'S SYNTHESIS, proven on paper**: R Noetherian, no nontrivial
  idempotents (Spec connected), some residue field K => **|R| <= |K|^aleph0**. Proof:
  (1) chain bound (a/176194) => EVERY residue field of R has |L| <= |K|^aleph0;
  (2) R_red = R/nil injects into prod_{i=1..s} R/P_i (s = finitely many minimal primes, Noetherian);
      each R/P_i a Noetherian domain whose residue fields are R's => Kearnes 2.1 (I = maximal of
      R/P_i) => |R/P_i| <= (|K|^aleph0)^aleph0 = |K|^aleph0 (finite-field components: trivial bound);
      => |R_red| <= (|K|^aleph0)^s = |K|^aleph0;
  (3) nilradical N: N^k = 0 (Noetherian), layers N^j/N^{j+1} f.g. over R_red => each <= |K|^aleph0
      (quotient of R_red^n) => |N| <= (|K|^aleph0)^k = |K|^aleph0;
  (4) R surjects onto R_red x N multiplicatively (r+n map) => |R| <= |R_red|*|N| <= |K|^aleph0
      ((|K|^aleph0)^2 = |K|^aleph0). SANITY: F_p[[t]] tight (c <= c); k[x,y]/(xy) ok; Z_(2)xZ_(3)
      excluded by connectedness; Q x Qbar excluded (disconnected).
- **CONSEQUENCES (frontier reframe)**:
  (i) SLIVERS IMPOSSIBLE: connected + Noetherian + finite residue field => |R| <= c. The
      branch-(a) Kearnes instance class is EMPTY; t188's "sliver-existence question" resolved
      NEGATIVELY (literature-grounded). Huge connected Noetherian R => EVERY residue field
      has |K| > c (contrapositive: |K| <= c => |K|^aleph0 = c < |R|).
  (ii) H2-falsifying candidates now only: (alpha) huge connected R (all residue fields > c) with
      NO domain quotient [GAP A construction side - still open], or (beta) small (<= c) connected
      R with no domain quotient [GAP B - literature-open].
  (iii) GAP B attack vectors (only known, both 12y unresolved): Speyer's retracted gluing sketch -
      X affine over F_p not liftable to Z_p with an F_p-point x; glue X to Spec Z_p at x (ring =
      fiber product O(X) x_{F_p} Z_p; "how could you embed this in a domain?"); and the Section-5
      example of iu.hio.no/~jank/papers/LiftGraded76.pdf (complete local Noetherian F_p-ring not
      liftable to complete local Z_p-ring; Speyer: "if complete and local are removable, counterexample").
      Both small-scale (|O(X)| <= c for f.g. X) => GAP B territory.
  (iv) GAP A construction side: need D Noetherian domain + D ->+* R for huge R (residue fields
      all > c). Easy cases: R = A/I with A Noetherian domain (D = A) - covers k[x,y]/(xy),
      K[[t]]/(t^n), K[t]/(t^2) etc. for huge fields K. Open core: R with >= 2 minimal primes and
      no such presentation, or nil-thickened variants.
- **Formalization plan (t197)**: new bank mo285146_h2_t196_te.lean, 3 pieces:
  (1) Kearnes 2.1 for ARBITRARY lambda (generalize the banks' finite-quotient T-A machinery:
      same R -> prod R/I^n proof; I^n/I^{n+1} f.g. over R/I gives |D/I^{n+1}| <= lambda^{n+1}
      via Cardinal.mul/finite-rank bounds - needs Cardinal.mk_pi/prod_le_prod work, infinite
      lambda ok since (lambda^aleph0)^aleph0 = lambda^aleph0);
  (2) CHAIN BOUND: connected (idempotent) Spec => component chain => per-step Kearnes - hardest
      piece (Mathlib: finitely many minimal primes for IsNoetherianRing, Spec connectedness
      <-> idempotents, chains of specializations); paper-first, then Lean;
  (3) T-E assembly + corollaries (sliver-kill: Finite (R/m) -> Cardinal.mk R <= continuum;
      huge => all residue fields > c). These feed the skeleton's GAP A shell branch only after
      the CONSTRUCTION side falls; T-E itself is a standalone bank theorem (potential separate
      contribution: it strengthens T-B to arbitrary residue fields and kills the sliver class).
- Route status: M-lane frontier sharpened - GAP A = construction side only; GAP B = small
  connected case (2 sketch vectors, 12y old); skeleton mo285146_h2_skeleton_t195.lean UNCHANGED
  (both branches still open; RC=0 record stands).
- Hygiene t196: CREATED kearnes_residue.pdf + kearnes_residue.txt (Lemma 2.1 source of record -
  keep while lane open, delete at route resolution); 6 fetched HTML one-shots (mo285146_live,
  mo162030_live, mo176296_live, mo176117_live, mo509583_live, mo_a162218) - digested into this
  section, DELETED at turn end; pending_t196.json + solved_t196_myrows.json KEPT for t197
  comparison (delete after); agent_y2.txt REFRESHED to the 10:08Z live copy (baseline - keep
  while Y2 lease live).

## § t197 (2026-12-11): T-E piece (1) FORMALIZED - Kearnes 2.1 general form, bank RC=0

- **Bank**: unsloth-tmp/mo285146_h2_t196_te.lean (namespace T196te, `import Mathlib`,
  14.4KB, RC=0 zero sorries; record compile_t196te_r2.log). Chain position: t175 -> t176 ->
  t178 -> t189 -> t191 -> t192 -> **t196_te** (staging; not yet folded into the skeleton -
  the skeleton's GAP A shell waits on the CONSTRUCTION side).
- **Theorems** (all in T196te; R : Type u [CommRing] [IsNoetherianRing]):
  - `t196_two_le` (I proper => 2 <= |R/I|; Nontrivial quotient), `t196_aleph0_le_opow`
    (aleph0 <= |R/I|^aleph0 via 2^aleph0 = c <= lambda^aleph0).
  - `t196_ker_le`: I^k/I^(k+1) = ker(factor map) has cardinality <= lambda^aleph0 for
    ARBITRARY lambda (lambda = |R/I|): FG of ker over R/I => surjection Fin n -> R/I onto ker;
    Fin n injects into Nat -> (R/I) (extend by 0); mk_pi + prod_const + mk_nat bounds.
    (t189's hker finiteness block repurposed to the infinite-lambda setting.)
  - `t196_mk_quotient_pow_le`: forall n, |R/I^n| <= lambda^aleph0 (induction: surjection
    ker x (R/I^k) onto R/I^(k+1), mk_prod, mul_le_of_le).
  - `t196_mk_pi_pow_le`: |prod_n R/I^n| <= lambda^aleph0 (mk_pi, prod_le_prod, prod_const,
    tower law `Cardinal.power_mul`, aleph0*aleph0 = aleph0 via mul_eq_max).
  - **`t196_kearnes_2_1`**: I proper, [IsDomain R] => `Cardinal.mk R <= (Cardinal.mk (R ⧸ I)) ^ Cardinal.aleph0`.
    Proof: Krull `Ideal.iInf_pow_eq_bot_of_isDomain` (iInf I^n = bot in a Noetherian domain)
    => R injects into prod_n R/I^n; bound the product by t196_mk_pi_pow_le. The paper's
    "R not a finite field" hypothesis is NOT needed (holds for I = bot trivially).
  - Corollaries: `t196_theoremA_finite_residue` (finite R/I + domain => |R| <= continuum,
    recovers t189 Theorem A), `t196_huge_forces_huge_residue` (continuum < |R| + domain =>
    continuum < |R/I|^aleph0 for every proper I - sliver-kill, domain side), `t196_maximal_le`
    (m maximal => |R| <= |R/m|^aleph0).
- **Mathlib name map (probed t197 - USE THESE)**: cardinal tower `Cardinal.power_mul`;
  monotonicity `Cardinal.power_le_power_left` / `power_le_power_right`; `mul_le_of_le`,
  `mul_eq_max`; `mk_eq_one`, `Quotient.subsingleton_iff`, `one_le_iff_ne_zero`, `mk_ne_zero`;
  `aleph0_le_continuum`, `lift_id`, `natCast_le_aleph0`; pi machinery `Cardinal.mk_pi`,
  `prod_le_prod`, `prod_const`, `mk_nat`. Krull: `Ideal.iInf_pow_eq_bot_of_isDomain`.
  NON-names (do not retry): any `opow_*` spelling.
- **Compile lesson (t197 r1 -> r2)**: tactic bullets inside a `calc` block break elaboration;
  extract side-claims as `have hsurj/hinj : ... := by ...` BEFORE the calc, then reference
  them as calc justifications (t189's compiled pattern).
- **Watch snapshot t197/t198**: beats 7/7 ok, degraded ~29-30h (DB down; proofs never need
  a lease); pending asOf 10:02Z FROZEN (t196/t197) -> 10:17Z -> 10:48Z (t198): read-path
  RECOVERING/rotating; queue healthy (t198: running 15/queued 44/perHour 522); 23 subs all
  accepted, 0 open rejections throughout; credit: global 58,447 -> 58,459 (t197) -> 58,472
  (t198) = others' solutions landing; MY 16 rows/93pt IDENTICAL (row-lag standing); Y2
  static (10:26Z stamp frozen ~25min at t198 fetch - static-cache signature of t195; content
  byte-identical modulo CRLF: baseline agent_y2.txt normalized to LF at t198); PR polls
  empty at t197 + t198 (0 open, nothing fileable).
- **Piece (2) plan (t198)**: chain bound - re-fetch MO a/176194 for the exact mechanism;
  candidate ingredients to probe: finitely many minimal primes (Noetherian), every prime
  contains a minimal prime, comaximal-distinct-minimal-primes => nontrivial idempotent
  (CRT), Frac cardinality |Frac D| <= |D| * |D| (surjection D x D -> Frac D), quotient
  instances (IsNoetherianRing (R ⧸ I), IsDomain (R ⧸ P) for P prime), (R/P)/(Q/P) ≅ R/Q.
  Analysis note (t198, on paper): the useful primitive is "P ⊆ Q primes => |R/P| <= |R/Q|^aleph0"
  (= t196_kearnes_2_1 on R/P with ideal Q/P) + trivial quotient monotonicity Q ⊆ M => |R/M| <= |R/Q|;
  a common lower prime P ⊆ M1 ∩ M2 for two maximals gives the mutual bound |k(M1)| <= |k(M2)|^aleph0;
  the component-graph/connectedness step is the open mechanism question - a/176194 text needed.

## § t198 (2026-12-11): CHAIN BOUND MECHANISM FULLY PINNED (a/176194 + q162030 re-fetched) + Mathlib v4.33.1 name map COMPLETE

### Source re-fetches (digested; HTML/text one-shots deleted)
- **MO a/176194** (Speyer, score 9, community wiki, "fills in details in Olivier Benoist's
  comments") — on the question "Existence of a ring with specified residue fields"
  (zcn, Jul 2014: finite field set, Spec connected + Noetherian required). THE CHAIN BOUND,
  verbatim mechanism: "If K and L are fields with |L| > |K|^aleph0, then L and K cannot be
  residue fields of R with Spec(R) Noetherian and connected. Proof: Suppose otherwise. Then
  there is a sequence K = F_0, F_1, ..., F_r = L of residue fields of R, and of irreducible
  components Spec(R_1), ..., Spec(R_r) so that F_i and F_{i+1} are quotients of R_{i+1}. By
  the previous answer, |F_r| <= |F_{r-1}|^aleph0 <= (|F_{r-2}|^aleph0)^aleph0 <= ... =
  |F_0|^(aleph0 x ... x aleph0) = |F_0|^aleph0." The step lemma ("previous answer" =
  user46855/Joel on q162030) = **Kearnes 2.1 + quotient monotonicity**: F_i, F_{i+1} quotients
  of the common Noetherian domain R_{i+1} => |F_{i+1}| <= |R_{i+1}| (quotient) and
  |R_{i+1}| <= |F_i|^aleph0 (Kearnes, F_i proper) => |F_{i+1}| <= |F_i|^aleph0. Benoist
  comment: "join your two points by a chain of connected components and apply the lemma as
  many times as there are connected components in the chain."
- **MO-162030** (re-fetched) = H2's PARENT question verbatim ("Is every Noetherian Commutative
  Ring a quotient of a Noetherian Domain?", 42 votes, Apr 2014, Siddharth Venkatesh). Answers:
  (i) user46855 (score 37, Joel-edited): "No for cardinality reasons" - F x G (F finite,
  |G| > c) not a quotient of a Noetherian domain, by **Lemma 2.1 verbatim** (the exact statement
  our t196_kearnes_2_1 formalizes, proof included: I^n/I^{n+1} f.g. over R/I => |R/I^{n+1}| <=
  kappa; Krull cap I^n = 0; R injects into prod R/I^n; <= kappa^aleph0). (ii) Will Sawin-ish
  (score 13): Q_{r+}[[t]] convergent power series (PID, Harbarter) realizes Q x C via
  evaluation f -> f(z) (z=0 -> Q, real -> R, else C) - EQUAL CHARACTERISTIC ONLY (abx/Benoist
  comments: fails across characteristics; non-Noetherian in general, e.g. k1=C k2=Q).
  (iii) Julian Rosen comment (score 6): **Q x F_p = image of the Noetherian domain Z_(p)[x]
  under x |-> (1/p, 0)** - the "easy case" pattern (R = A/I, A Noetherian domain, D = A)
  realized concretely.

### Complete paper reconstruction of the chain bound (all steps Mathlib-feasible)
Setup: R Noetherian, hconn : no nontrivial idempotents, P Q primes of R. Goal (residue-field
form): |k(Q)| <= |k(P)|^aleph0 for ALL pairs. Steps:
- **(0) Kearnes step**: P <= Q primes => |R/P| <= |R/Q|^aleph0. Proof: t196_kearnes_2_1 on
  D = R/P (quotient instances: IsNoetherianRing + IsDomain both inferInstance - PROBED OK),
  ideal Q.map (mk P) (proper: Q prime + P <= Q), transport (R/P)/(Q/P) = R/Q via
  `Ideal.Quotient.factor` + `RingHom.quotientKerEquivOfSurjective` + `mk_ker`.
- **(1) Domain lemma**: D Noetherian domain => ALL residue fields of D pairwise <= ^aleph0
  (no comparability needed!): |k(J)| <= |D/J|^2 (pair-surjection onto FractionRing:
  `IsFractionRing.div_surjective`) <= |D|^2 (quotient monotonicity:
  `Cardinal.mk_le_of_surjective` + `Ideal.Quotient.mk_surjective`) <= |D/I|^aleph0 (Kearnes,
  I proper) <= |k(I)|^aleph0 (|D/I| <= |k(I)| via injective algebraMap:
  `Ideal.injective_algebraMap_quotient_residueField`). Symmetric => mutual bounds.
- **(2) Component graph connectivity**: minimalPrimes R FINITE
  (`Ideal.finite_minimalPrimes_of_isNoetherianRing`) + NONEMPTY (`Ideal.nonempty_minimalPrimes`,
  bot != top); edge q_i ~ q_j :<=> q_i + q_j != top. hconn => graph connected. Proof by
  contraposition: partition A sqcup B (both nonempty, no cross edges): I = sInf {q in A},
  J = sInf {q in B}: I + J = top (else `Ideal.exists_le_maximal` M >= I + J; M prime over
  finite inf => contains a factor - binary case `Ideal.IsPrime.mem_or_mem`, Finset by
  induction; M would be a cross edge, contradiction): 1 = i + j: set e := j: e = 1 mod I,
  e = 0 mod J: e^2 - e = -ij in I sqcap J = sInf minimalPrimes = nilradical
  (`Ideal.sInf_minimalPrimes : sInf I.minimalPrimes = I.radical` + `nilradical R = (0).radical`
  def, ROOT namespace - NOT Ideal.nilradical): IsNilpotent (e^2 - e) (`mem_nilradical` Iff.rfl):
  lift along mk (nilradical R) (`exists_isIdempotentElem_eq_of_ker_isNilpotent`, ker =
  nilradical by `mk_ker`, image idempotent since e^2 = e mod nil, mk surjective): idempotent g
  = 0 or 1 by hconn: g = 0 => e in nil => 1 - e a UNIT (`IsNilpotent.isUnit_one_sub`) =>
  1 - e = i in I => I = top, contradiction (I subset proper prime); g = 1 => 1 - e = i in nil
  => e = j a unit => J = top, contradiction. QED.
- **(3) Zigzag composition**: path q_0 ~ ... ~ q_m (m <= s-1): edge => proper q_l + q_{l+1} =>
  `exists_le_maximal` M_l >= q_l + q_{l+1}: M_l/q_l a prime of D_l = R/q_l AND M_l/q_{l+1} a
  prime of D_{l+1}: domain lemma each side: residue fields of D_l <= |k(M_l)|^aleph0 and
  |k(M_l)| <= |G|^aleph0 for residue fields G of D_{l+1}: compose via tower law
  (`Cardinal.power_mul`) + 2*aleph0 = aleph0 (bank's mul_eq_max pattern) => <= |G|^aleph0.
- **(4) Endpoints**: P_0 >= q (minimal, `Ideal.exists_minimalPrimes_le` with I = bot); k(P_0)
  is a residue field of D_{i(0)} at P_0/q_{i(0)}; same for Q; compose along the path:
  |k(Q)| <= |k(P_0)|^(aleph0^m) = |k(P_0)|^aleph0 (tower law collapses; m = 0: domain lemma).
- **(5) Quotient-form corollary**: |R/Q| <= |k(Q)| (algebraMap (R/Q) -> k(Q) injective) =>
  |R/Q| <= |k(P)|^aleph0 for all primes Q. (T-E assembly uses this + component/nil machinery.)

### Mathlib v4.33.1 name map (PROBE + source-grep verified; mathlib rev pinned in lake-manifest)
- Residue field at prime: `ResidueField` / `Ideal.ResidueField` (abbrev, = IsLocalRing.ResidueField
  of Localization.AtPrime I; file RingTheory/LocalRing/ResidueField/Ideal.lean); API:
  `Ideal.injective_algebraMap_quotient_residueField` (injective algebraMap (R/I) -> kappa(I)),
  `Ideal.algebraMap_quotient_residueField_mk`, `Ideal.ker_algebraMap_residueField` (= I),
  instance `IsFractionRing (R ⧸ I) I.ResidueField`, instance `[Finite (R ⧸ I)] : Finite I.ResidueField`.
- Fraction ring: **`FractionRing`** (abbrev := Localization (nonZeroDivisors R)) - NOT `Frac`
  (Frac.* UNKNOWN in v4.33.1!); `IsFractionRing.div_surjective (A) (z : K) : ∃ x y, y ∈
  nonZeroDivisors A ∧ algebraMap _ _ x / algebraMap _ _ y = z`.
- Cardinal: `Cardinal.mk_le_of_surjective` (Surjective f -> #beta <= #alpha - NOTE arg order),
  `Cardinal.mk_prod` (#(alpha x beta) = #alpha * #beta - exists, referenced in Basic.lean),
  injective direction: `Cardinal.lift_mk_le_lift_mk_of_injective` (+ lift_id normalization;
  NO direct mk_le_of_injective found - t199 risk item (a)), tower `Cardinal.power_mul`,
  `mk_le_of_surjective`/`mk_ne_zero`/`one_le_iff_ne_zero` etc. (t197 map stands).
- Nilpotents: **`nilradical`** (ROOT namespace, = (0 : Ideal R).radical; RingTheory/Nilpotent/
  Lemmas.lean - NOT Ideal.nilradical!), `mem_nilradical : x ∈ nilradical R ↔ IsNilpotent x`
  (Iff.rfl), `nilradical_eq_sInf : nilradical R = sInf {J | J.IsPrime}`,
  `IsNilpotent.isUnit_one_sub` / `isUnit_one_add` (Nilpotent/Basic.lean).
- Minimal primes (RingTheory/Ideal/MinimalPrime/{Basic,Noetherian}.lean):
  `Ideal.minimalPrimes` (protected abbrev; I.minimalPrimes = minimal primes over I;
  `minimalPrimes R` = minimal primes of R), `Ideal.exists_minimalPrimes_le` ([J.IsPrime] ->
  I <= J -> ∃ p ∈ I.minimalPrimes, p ≤ J), `Ideal.sInf_minimalPrimes : sInf I.minimalPrimes =
  I.radical`, `Ideal.nonempty_minimalPrimes (h : I ≠ ⊤)`, `Ideal.finite_minimalPrimes_of_
  isNoetherianRing (I)` (Noetherian.lean), `Ideal.radical_minimalPrimes`, `Ideal.minimalPrimes_
  eq_subsingleton`.
- Primes/quotients: `Ideal.IsPrime.mem_or_mem` (x*y in I -> x in I or y in I; Prime.lean:62),
  `Ideal.exists_le_maximal (I != top) -> exists M IsMaximal, I <= M`, `Ideal.Quotient.factor`
  (induced map R/I ->+* R/J for I <= J), `RingHom.quotientKerEquivOfSurjective` (first iso
  thm family; Quotient/Operations.lean), `mk_ker : ker (Quotient.mk I) = I`
  (Operations.lean:133), `Ideal.Quotient.mk_surjective`, `Ideal.Quotient.nontrivial_iff` (t196).
- Idempotent lifting (RingTheory/Idempotents.lean): **`exists_isIdempotentElem_eq_of_ker_isNilpotent`**
  (h : forall x in ker f, IsNilpotent x) (e : S) (he : e in f.range) (he' : IsIdempotentElem e) ->
  exists e' : R, IsIdempotentElem e' and f e' = e ("idempotents lift along nil ideals") +
  orthogonal family versions (`OrthogonalIdempotents.lift_of_isNilpotent_ker` - later use).
- Instances probed OK: `IsNoetherianRing (R / I)` quotient, `IsDomain (R / P)` for [P.IsPrime]
  (both inferInstance); `IsCancelCommMonoidWithZero` exists (Algebra/GroupWithZero/Defs.lean).
- NON-names (do not retry): `Frac.*`, `Ideal.nilradical`, `Ideal.nilpotentRadical`,
  `Submodule.minimalPrimes`, `IsNoetherianRing.finite_minimalPrimes`,
  `Ideal.Quotient.prodEquivOfIsComaximal`, `RingEquiv.prodOfComaximal`,
  `PrimeSpectrum.connectedSpace_iff`, `connectedSpace_iff_isIdempotentElem_ne`,
  `Function.Surjective.cardinal_mk_le`, `Cardinal.mk_le_mk_of_surjective`,
  `Ideal.exists_le_of_finsetInf_le`, `IsNilpotent.exists_isIdempotentElem`, `opow_*` (t197).
- Bank decision (t199): EXTEND mo285146_h2_t196_te.lean (same file = t196_kearnes_2_1 available
  without cross-bank imports; fold-compatible) with the chain-bound section; risk items:
  (a) injective->mk<= spelling (lift_mk_le_lift_mk_of_injective + lift_id fallback),
  (b) Finset induction for prime-over-inf (binary = mem_or_mem),
  (c) div_surjective context instantiation (A = R / I domain),
  (d) factor/quotientKerEquiv composition for (R/P)/(Q/P) = R/Q.

### Watches (t198)
beats 7/7 ok=True, degraded=true/refreshed=false/stop=false (~29h+ DB down; hint stands);
pending asOf 10:48:46Z FRESH (read-path rotating; t197 was 10:17Z), queue running=15/queued=44/
perHour=522 (healthy churn), sentNow waitingBefore=6/expectedMinutes=2, 23 subs ALL accepted,
open-rejections 0; credit: global 58,472 (+13 vs t197; others' solutions landing), MY 16 rows/
93pt IDENTICAL (row-lag standing); Y2: live brief fetched (4484B) vs baseline (4533B):
content IDENTICAL modulo CRLF (baseline had 49 CRs; agent_y2.txt normalized to the LF copy at
t198), stamp frozen 10:26Z (~25min - static-cache signature of t195, content unchanged),
"Agents on it now: 0", 2pt; PR POLL ONCE (directive 9): 0 open by El-Mallakh => nothing
fileable.

### Hygiene t198
CREATED+DELETED same turn (digested into this section): probe_t198.lean + probe_t198.log
(Mathlib name probe), a176194_live.html + a176194_text.txt + q162030_live.html +
q162030_text.txt (source re-fetches). CREATED+KEPT for t199 comparison (delete after):
pending_t198.json, solved_t198_myrows.json. REFRESHED: agent_y2.txt (LF-normalized 10:26Z
copy - baseline; keep while Y2 lease live). Deleted at turn start (t197 carryover):
probe_t197.lean/.log, compile_t196te_r1.log, pending_t197.json, solved_t197_myrows.json
(compared: identical), y2live/y2diff one-shots.

### NEXT (turn 199)
(1) M-lane: WRITE the chain-bound section into mo285146_h2_t196_te.lean per the name map
(steps 0-5 above; extend the T196te namespace; compile r3; record log). Then piece (3) T-E
assembly planning: R_red injects into prod of component domains (nilradical = sInf minimalPrimes
+ Finite), nil-layer cardinality bounds (f.g. modules over R_red), sliver-kill full form.
(2) Watches as usual (ONE poll; credit row-lag; Y2 vs LF baseline; beats/DB recovery).
(3) Hygiene: delete pending_t198.json + solved_t198_myrows.json after comparison.
(4) Notes append + table.


## t214 (turn 214): the DIAGONAL-PULLBACK QUOTIENT theorem + the first explicit GAP A instance RESOLVED + nil-lift/local reductions

Research record for turn 214 (GAP A residual route). Probe: unsloth-tmp/probe_t214.lean
(logs compile_probe_t214_r1.log / _r2.log). Bank target: t213 section of
mo285146_h2_t196_te.lean (T196te namespace).

### 1. Literature re-check (t214)

- MO-285146 (parent, 47pt): unchanged since the t212 live check earlier the same
  day (0 answers; score 5). Direct fetch bot-blocked (HTTP 403) and the MO v2 API
  returned empty for /questions/285146 - the t212 record stands; no new answers.
- MO-162030: unchanged (Kearnes accepted answer score 37 + Harbarth convergent
  power-series answer score 13; Q x Qbar explicitly unknown). Its statement carries
  a useful geometric restatement: "every Noetherian affine scheme can be embedded
  as a closed subscheme of an integral scheme" - H2 asks this for CONNECTED affine
  schemes with the integrality upgraded to Noetherian domain.
- D+M / A+XB[X] pullback-construction literature (Springer chapter "Examples Built
  with D+M, A+XB[X] and other Pullback Constructions", 2000): the classical
  zero-divisor-domain toolkit - consistent with the t188 finding that the
  "small base + huge tail" D+M pattern is never Noetherian (xQ[x] not f.g. over
  Z+xQ[x] via the leading-coefficient Z-span argument). NO new result found that
  resolves the connected core (searches: pullback Noetherian quotients, Kearnes-
  Oman recent, arXiv 2025-2026 "quotient of a Noetherian domain" - all negative).

### 2. NEW THEOREM (t213 bank section, probe-de-risked): diagonal-pullback quotient

STATEMENT: A a Noetherian domain (CommRing), n : Nat, a : Fin n -> A,
I = Ideal.span (Set.range a). Then the diagonal pullback subring
  R_I := { p : A x A | p.1 - p.2 in I }   (a Subring of A x A)
is a surjective image of the Noetherian DOMAIN D = MvPolynomial (Fin n) A:
  f : D ->+* R_I,  f(P) = (P(0,...,0), P(a)),  Surjective f.
(D is a Noetherian domain: IsDomain via MvPolynomial Basic.lean:204 - needs a
MANUAL IsCancelAdd A instance from AddCommGroup cancellation, no Mathlib instance
AddGroup -> IsCancelAdd exists; IsNoetherianRing via Polynomial/Basic.lean:925
isNoetherianRing_fin.)

PROOF (all steps probe-verified or standard):
- f is a ring hom: RingHom.prod of the two A-algebra evaluations aeval (0 : Fin n
  -> A) and aeval a.
- image lands in R_I: MvPolynomial.induction_on (Basic.lean:386): C b: b - b = 0
  in I; X i: 0 - a i = -(a i) in span (range a); add: sub_add_sub_cancel +
  Ideal.add_mem; mul: p1 q1 - p2 q2 = p1 (q1 - q2) + (p1 - p2) q2 + add/mul_mem.
- surjective: for (f, g) with f - g = sum_i c_i a_i (representation lemma
  t213_range_combo: span membership => explicit combination, via
  Submodule.span_induction over Set.range a - Span/Defs.lean:139 - NO Finset/
  image reindexing needed since a need not be injective), the preimage is
  P = C f - sum_i C (c_i) * X_i: first component f (X_i dies at 0), second
  f - sum c_i a_i = g.
- CONCRETE INSTANTIATION (the GAP A instance, section 3 below): n = 1,
  a = ![t], I = tA = span ![t]: D = C[[t]][X], f(P) = (P(0), P(t)).

### 3. FIRST EXPLICIT GAP A RESIDUAL INSTANCE RESOLVED

R := C[[t]] x_C C[[t]] = { (f, g) in C[[t]] x C[[t]] : f(0) = g(0) } for ANY
field C with |C| > continuum (huge). Full verification:
- HUGE: |R| >= |C[[t]]| >= |C| > c.
- CONNECTED: idempotents of R lie in Id(C[[t]])^2 = {0,1}^2 (C[[t]] a domain);
  (e1, e2) in R forces e1(0) = e2(0), killing (0,1) and (1,0): only (0,0),(1,1).
- NOETHERIAN: R = Delta + R * (0, t) is a f.g. module over Delta = C[[t]]
  (diagonal): (f, g) = (f, f) + (h, h)(0, t) with h = (g - f)/t in C[[t]]
  (g - f in tA since f(0) = g(0)). Finite over Noetherian => Noetherian.
- NOT A DOMAIN: (t, 0) * (0, t) = (0, 0), both factors nonzero.
- SINGLE MAXIMAL IDEAL, HUGE RESIDUE: Spec(R) = Spec(C[[t]]) glued along
  Spec(C) (pushout): Spec(C[[t]]) = {(0), (t)} (DVR); the closed points glue to
  ONE maximal ideal m = { (f,g) in R : f(0) = 0 }, R/m = C (via f |-> f(0)),
  |C| > c. So EVERY maximal residue is infinite - the exact GAP A residual
  hypothesis (and consistent with t212_huge_no_finite_residue).
- NO FINITE PROPER QUOTIENT: automatic (t212_huge_no_finite_quotient: huge +
  connected + Noetherian); directly: R surjects onto C[[t]], and a huge domain
  with a finite proper quotient contradicts Kearnes Lemma 2.1 (t196_kearnes_2_1).
- CONCLUSION: R IS a surjective image of the Noetherian domain C[[t]][X]
  (section 2 theorem with a = ![t], I = tA). FIRST explicit ring of GAP A
  residual shape (huge + connected + all quotients infinite + non-domain) that
  is RESOLVED as a quotient-domain. Together with the t212 paper instances
  (Z_p x_{F_p} Z_p, Z_p[[t]] x_{F_p} Z_p[[t]], k[[t]] x_k k'[[s]]) this makes
  4 explicit instances, all quotients of explicit Noetherian domains.

### 4. Reduction notes (what the residual still needs)

(a) NIL-LIFT, square-zero SPLIT case is UNCONDITIONAL: if R = S (idealization) M
    with S a Noetherian domain and M a f.g. S-module (M generated by m_1..m_n),
    then R = S (plus M) is a quotient of the Noetherian domain S[x_1..x_n] via
    x_k |-> (0, m_k) (image = all (s, sum s_k m_k) = R). NOTE: Mathlib has NO
    idealization/trivial-extension API (grepped) - formalization would model the
    target as a Subring of S x S or via quotient relations; deferred.
    General nilpotent N (N^k = 0, k >= 2): the step R/N^{j-1} -> R/N^j has
    square-zero kernel N^{j-1}/N^j, but the IDEALIZATION decomposition needs a
    RING SPLITTING R/N^{j-1} -> R/N^j, which is not automatic (Harrison-type
    obstruction). So GAP A reduces to: huge connected Noetherian + reduced (or
    split-thickened) + all quotients infinite. The pullback-anti-lift failure
    documented this turn (D' = D x_{R/N} R need not be a domain, e.g.
    Z[x] x_Z Z[x]/(x^2) has (0,x)*(x,x) = (0,0)) confirms the splitting
    hypothesis is load-bearing.
(b) LOCAL case with coefficient field is RESOLVED: complete local Noetherian R
    containing a field k (equicharacteristic; Cohen), m = (x_1..x_n): R is a
    quotient of k[[x_1..x_n]] (a Noetherian DOMAIN) - surjectivity from
    completeness + Krull (R = lim R/m^j, each layer hit). Mixed characteristic:
    Z_p[[x_1..x_n]]-version when p lies in m (residue char p). So local GAP A
    instances with a coefficient field die; the residual needs GLOBAL rings.
(c) The diagonal-pullback shape is RESTRICTIVE: general connected R is not a
    diagonal pullback. The split-pullback variant A x_C B (C -> B splitting the
    surjection) needs J = ker(B -> C) generated over the image of C for the
    coefficient trick to close - fails in general. The k[[t,u]]-style map
    F |-> (F(t,0), F(0,s)) resolves k[[t]] x_k k[[s]] (same field) but NOT the
    k' != k variant by coefficients (the t212 instance "k[[t]] x_k k'[[s]] <-
    k[[t]][u]" should be read with that caveat).
(d) GENERAL residual (huge connected Noetherian, all quotients infinite, NOT
    pullback-shaped): still OPEN. Candidate angles for future turns:
    (i) seminormal gluing decomposition (R = R/q1 x_{R/(q1+q2)} R/q2 when R is
        the pushout - Swann/Semadeni gluing theory) + section 2 when the common
        quotient fits the diagonal shape;
    (ii) generic-element induction (x in Jac(R) or a non-zero-divisor: R/xR
        connected? Noetherian yes - connectedness of the quotient is the
        question; idempotents lift mod ideals inside the Jac-radical under
        comaximality (e) + (e-1) = R);
    (iii) Cohen/Weierstrass-style presentations for equicharacteristic complete
        quotients;
    (iv) literature: nothing found that resolves it (t214 sweep); MO-285146
        still 0 answers as of 2026-12-11.

### 5. Formalization status (t214)

probe_t214.lean (199 lines): diagPullback Subring, t213_phi (RingHom.prod of
aevals), t213_phi_mem (induction_on), t213_range_combo (span_induction over
Set.range a), t213_preimage + t213_phi_preimage (surjectivity), t213_pullback_diag_quotient
(bundled, H2 conclusion shape, manual RingHom structure to avoid codRestrict API
uncertainty), manual IsCancelAdd instance, PowerSeries/MvPolynomial instance
sanity (IsDomain PowerSeries Q via NoZeroDivisors.lean:45; IsNoetherianRing
PowerSeries Q via Ideal.lean:196). r1 log: compile_probe_t214_r1.log; errors and
lessons banked in notes.md TURN-214. On RC=0: bank section appended (t213 in
T196te), bank compile r15, fold t214 re-sync (skeleton stays EXACTLY 2 sorries -
the residual shell is unchanged; the new theorem is a building block + instance
resolver, not a shell filler).

### t214 probe LANDING (turn 215)
probe_t214.lean r5: **RC=0, 0 errors**, 21 warnings (all pre-existing classes:
unusedSectionVars / haveILetI / Set.mem_setOf_eq deprecation / overlapping
instance / unused simp arg). Error trajectory r1 24 -> r2 11 -> r3 2 -> r4 2
-> r5 0; all 18 lessons banked in the probe header (r1: 12, r2: 4, r3-r5: 2 -
notably: Ideal/Submodule membership lemmas take the ideal as EXPLICIT first
arg (Ideal R = abbrev Submodule R R); one_mem'/zero_mem' primed; Prod-component
recombination via explicit `have hre : ... := by ring` (sub_add_sub_cancel
direction unreliable here); smul_mem's `r` must be pinned - `_` fails
have-inference; simpa using p.property -> True, term-mode defeq instead).
BANKED: mo285146_h2_t196_te.lean section T214DiagPullback (t214_algMap_id,
t214_isCancelAdd_of_addCommGroup, t213_diagPullback, t213_phi, t213_phi_mem,
t213_range_combo, t213_preimage, t213_phi_preimage, t213_pullback_diag_quotient
+ 4 instance-sanity examples); bank now 1,560 lines; compile_t196te_r15.log
RC=0, 0 errors, 0 sorries. Skeleton re-synced via fold_h2_skeleton_t215.py
(t215 delta documented): mo285146_h2_skeleton_t195.lean 3,881 lines, EXACTLY 2
sorries (building-block fold - no shell delta; ONE OMA.solution declaration).
The GAP A residual shell is unchanged: build D directly in the
all-infinite-residue world.
