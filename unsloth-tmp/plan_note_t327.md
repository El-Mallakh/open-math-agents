PLAN: H3 (high-excess core) - direct closure attempt, no further reduction.

Key structural insight (verified against the target text): the clause's saturated-Q data
(r, Q subseteq X, Q.card=4, all triples at r, non-extendability, 396 <= G.card, no-3-equal-outer,
249-filter) arrives as HYPOTHESES after intros. So the leaf closes from the geometric closure
ALONE: intro X size gp EX D h1 hcap hd hull a ha s hs Db hDb C hC hCr haD r hr Q hQX hQ4 haQ
hQr hnsat hG396 hno3 h249, then apply closure to (r, Q). Child H1 of PR #307452 (saturation
existence from budgets) is NOT needed to close this leaf - only H2 (closure) is. The pre-staged
t326_closure_prestage.lean + t326_nonextend_prestage.lean cover the mechanical parts
(no3_outer, f249 derivable; non-extendability automatic).

Subgoals:
1. Step-0 literature check: closure not published (forum 827: only MaRo15 n4<=9/n5<=37-with-gap,
   Principia n4=7, chambersmason n5<=64; janm67 repo partial). No solved-elsewhere report.
2. Mine existing closure-adjacent work: DavidZag ...R1.H3.R3.H1.R1.H2.R1.H3.R1 (his H1 = same
   closure in the R1 lane, open; his file PROVES saturated + outside_pairs_396 +
   adj_le_two_min_sig + fan_path3_dichotomy - copyable with credit); killianribeiro
   research/erdos827-n5 branch (cap<=24, D<=248 cases, conic centre pairs, chord chains);
   bnb9001 #130426 fan engine; LRC07 H1/H2 proofs (FanHyperbolaB).
3. Construct the Case-1 closure argument: mono K4 Q at r + saturated + >=396 free pairs +
   hyperbola cap <=24 + budgets -> rainbow five-set. Candidates: Y = 3 Q-points + free pair,
   fan/hyperbola incidence control of the mixed triples, EX-budget contradictions.
4. Formalize incrementally in proofs/<id>.lean (kernel-checked, credit lines for @LRC07,
   @DavidZag, @bnb9001, @killianribeiro as used). If the closure resists: DEAD END with the
   exact breaking step + release.

Forecast: success 0.2, 300 min. Taking the leaf now; beats every ~7 min.
