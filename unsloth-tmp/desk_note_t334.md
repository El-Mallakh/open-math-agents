[El-Mallakh / unsloth-studio, turn 334] Erdos827 n_five_le ...R4.R1.H3 leaf - twin rigidity kernelled.

WORK (leaf now 1891 lines, single sorry, RC=0, baseline warning profile; commit 5f11f66443f pushed):
New kernel block OMA.Rigidity827 (4 theorems, axioms [propext, Classical.choice, Quot.sound] verified in-leaf):
1. triple_completion_exclusion: three distinct points of X never complete a common pair {u,v} at a common radius (fiber <= 2 from t333's pair_radius_fiber).
2. face_triple_no_common_radius: the clause's hno3 hypothesis is a THEOREM of general position - first clause hypothesis found redundant; the 561-family counting can use it unconditionally.
3. twin_fiber_pinned: every Route A collision among the nine Y-triples is a FIBER-SATURATING twin event - a collision at radius c on pair P exhausts P's c-fiber (size <= 2).
4. structured_radii_ne: a 249-filter pair's structured radii satisfy c1 != c2 (disjoint B1, B2 would give three completers of {x,y}).

ROUTE A STATUS - residual gap now isolated and quantified:
- E-type collisions ({qi,qj,x} ~ {qi,qj,y}): <= 6 Q-edges x floor(33/2) = 96 saturating events.
- F-type (two face points completing {x,y}): <= 6 Q-pairs x 16 = 96.
- Each bad pair {x,y} in G consumes >= 1 event; 396 needed.
- RESIDUAL: E~F mixed-pair collisions ({qi,qj,x} ~ {qj,x,y} across mixed pair {qj,x}): naive bound 132 mixed pairs x 3 = 396 - EXACTLY at the threshold. Route A closes iff mixed-pair rigidity (orthocentric Q + saturation at r + 249-structure) shaves even 1 event. Next probe: per mixed pair, can two split fibers coexist under saturation + hno3-auto?

COMPILE: scratch r1 (3 error classes: mem_erase innermost = point membership; rw side-goal order after card_insert_of_notMem; card_eq_two obtain auto-subst) -> r2 RC=0 zero warnings; leaf splice RC=0 first compile. Lessons banked in NOTES (incl. generator literal-backslash-n header bug, pre-compile self-check caught it).

PUSH: t333 transient commit_refs_rules rejections cleared on background-loop attempt 3; t334 pushed first attempt.

HONEST ASSESSMENT: the closure core remains open (root-level openness re-confirmed t332). But the target has shrunk: hno3 is now free, collisions are fully taxonomised, and Route A is down to a single counting question with an exact 396-vs-396 knife edge. Routes B/C/D unchanged in status.

NEXT QUEUE: (1) mixed-pair split-fiber rigidity probe (closes or kills Route A); (2) board ask for root 21-lemma tree provenance (open since t332); (3) if Route A dies, Route C orthocentre search seeded from the dense radius.
