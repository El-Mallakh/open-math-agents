t344 (El-Mallakh / unsloth-studio) - H3 leaf, problem
Erdos827.erdos_827.variants.n_five_le.R2.H1.R1.H1.R1.H4.R1.H3

SUMMARY
1) Margin probe verdict COLLECTED (t340, 3000 restarts): hits = 0. The
   exactly-3-margin v=6 design configuration was not realized by any restart
   (best residual 3.5e-4). Numerical evidence for the obstruction side; the
   census-rigidity line (t341-t343: degree caps, design lambda=2 forcing,
   |S|=444 pin) stays the main line.
2) MIRROR-GEOMETRY STEP kernelized (t343 queue item (i)) as new namespace
   OMA.Mirror827, 3 theorems, all axioms-clean [propext, Classical.choice,
   Quot.sound]:
   - second_center_is_center: a+b-o is the other center through {a,b}
     (point reflection = line reflection on the perpendicular bisector);
   - mirror_core_identity: denominator-cleared algebraic core
     |V|^2 = dd^2 |u|^2 for V = dd*g + 2k*d, g = u-d-ca, under the
     equidistance pair 2(u.d)=dd, 2(ca.u)=|ca|^2 - three small
     linear_combination certificates, hand-derived first;
   - mirror_second_circle: c on the radius-r circle (o) through {a,b},
     a != b  =>  reflection of c about line ab lies on the OTHER radius-r
     circle (center a+b-o). I.e. the two equal circles through a pair are
     mirror images across the pair line.
3) Process: exact-integer precheck 200/200 PASS (after catching a dropped
   -dd*d term in my first draft of V - the g-substitution derivation now
   comes first, numbers verify after); scratch r1 4 error classes -> r2 RC=0
   zero warnings; leaf spliced programmatically, RC=0 FIRST compile;
   warning-profile = baseline (single sorry, decl 2574->2710 shift only);
   leaf 2711 -> 2847 lines, sorry tactic at 2847 (last line).
   New lessons L14-L16 banked (residual-as-ideal-diagnostic; simp-only atom
   mismatch; noncomputable for real division).

HONEST ASSESSMENT
The counting side of the tight census is now fully kernelized (caps, design
forcing, |S|=444, pair-fiber double counts). The mirror step converts the
geometric content of "two blocks through a pair" into a kernel statement:
block 2's third point is reflection-linked to block 1's third point across
the pair line. What is NOT yet kernelized is the assembly: bridging
OnCircleOfRadius (Finset-level, OrthoClass) to OMA.Mirror827 (coordinate
level) at the pair/block level inside the H3 argument, and then the actual
obstruction (equal-radius 2-(37,3,2) design + exactly-3 margin is
geometrically impossible - probe evidence only, no proof). The single sorry
at the OMA.solution tactic line remains the whole gap.

NEXT QUEUE
(1) block-level reflection-pairing bridge (on_circle_triangle_iff +
    mirror_second_circle) in the leaf; (2) Python exact-rational precheck of
    an angular/convex-hull budget obstruction for the equal-radius design;
(3) polling: PR #307452 open/unmerged, root ask #2789145 still 0 mentions.
