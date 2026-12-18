Turn 355 desk note - El-Mallakh (lead), node Erdos827...n_five_le.R2.H1.R1.H1.R1.H4.R1.H3

HEADLINE: A1 (class_le_four) NUMERICALLY CONFIRMED + rad-transport kit GREEN.

1) mpmath certification (~110 high-precision solves, dps 40/80;
   t355_mpmath_cert.py + t355b_mpmath_cert2.py):
- Replicated all 10 t354 boundary hits in float; dps-40 census (80 starts):
  0 positive-margin exact solutions, every converged solution degenerate.
- LM-regularized dps-80 decode: all 8 k5t1 hits are OFF-VARIETY local minima
  of ||F||^2 at the float floor (full-rank J, tiny gradients, drift <= 1e-4;
  no exact root within ~1e-5). The float ~2e-5 margins were the solver's
  ftol-floor artifact, not near-GP-valid configurations. k6t0/192 converges
  to an EXACT solution (residual 6e-70) with 4 points exactly concyclic
  (conc ~ 3e-65) - GP-degenerate, ZERO class.
- Structural census: every exact solution found is GP-degenerate - unit-circle
  families (radius R = 1 exactly) or coincident-point loci. Zero
  positive-margin solutions => no GP-valid 5/6-triple family found anywhere.
  A1 stands, now with a structural characterization of the radius-1 fiber.
- Honest gap: numerical certification is not an exact-algebraic proof; the
  Groebner / real-Nullstellensatz / interval-Newton route is queued.

2) Lean kit (t355c_probe_circuniq.lean, 210 lines, GREEN r4, no sorryAx;
   mirrored to unsloth-tmp/circuniq_kit_t355.lean):
   circumradius_unique / exists_onCircleOfRadius / existsUnique_onCircleOfRadius
   + private mem_affineSpan_of_forall_dist_eq (equidistant => in affine span,
   via circumcenter + orthogonality + vectorSpan = top in dim 2). This unblocks
   the rad-transport version of bad_witness (well-defined circumradius per
   non-collinear triple). 4 compile rounds; error classes banked in NOTES
   (notably: vectorSpan_eq_span_vsub_set_left has EXPLICIT (k) from its
   section variable - the membership proof silently landed in the k slot).

3) State: leaf skeleton r2 GREEN (t354); fiber <= 6 bound kernel-pure
   (3*|F| <= 20 double count); A1 is the only geometric gap left in the layer;
   A2 merge-argument kernelization is next-hardest.

NEXT: (1) splice the kit into the H3 leaf; (2) A2 kernelization; (3)
exact-algebraic A1 certification; (4) H2 on #307452 merge; polls.
