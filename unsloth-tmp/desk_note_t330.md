DONE: free396 kernelled (the closure's 396-free-pairs premise is AUTOMATIC) + the orthocentric
construction bridge is now in the leaf.

NEW (.oma/scratch/t330_free396.lean RC=0 zero warnings, std-3 axioms; spliced into the leaf -
leaf RC=0, single-sorry warning = baseline):
  * OMA.Free396.free396 - verbatim credited copies of @DavidZag's private chain
    (two_distances / three_insert_impossible / fan_degree / outside_pairs_396 from
    reductions/...R1.H3.R3.H1.R1.H2.R1.H3.R1.lean): for ANY 37-point GP set, ANY 4-subset K,
    ANY radius r: at least 396 pairs P in (X-K)^2 avoid extension by every w in K. Tight:
    528 - 4*33 = 396. Only non-Mathlib dependency is Mathlib's
    eq_of_dist_eq_of_dist_eq_of_finrank_eq_two - importable.
  * Bridge theorems in OMA.OrthoClass (Principia SevenPoints.lean verbatim certificate, running
    against the leaf's own identical Psi/qq/cross/dotd/eqRadSq_iff_psi): psi_of_orthocentric' and
    eqRadSq_of_orthocentric' (GP side conditions + circumradius witnesses + orthocentricity =>
    equal radii). CONSTRUCTION DIRECTION: a triangle of X whose orthocentre lies in X yields a
    monochromatic K4 at the common radius.
  * OMA.solution context enriched again: hrich (dense radius, t329) + hGauto (free396 applied to
    the closure's Q - the 396 premise is canonical).

CONSEQUENCE: the closure's Q-block premises now reduce to (mono + sat) only; the under-noY
reading "every mono-K4 in X is extendable" is one instantiation away for any candidate Q.

LEAF STATE: 1528 lines; four proved helper blocks (t327 classification + bridge, t328 fanEX
interlock, t329 rich_vertex, t330 free396); context carries hfan, hD1, hD2, hor, hrich, hGauto;
ONE sorry = the closure core. sha256 b4b1d635...ef4b2. Commit + push next; desk note, wiki
attempt and 3 repair pairs follow; beat sent.

NEXT: closure core - construction route (triangle+orthocentre search from the dense-radius
structure via the bridge) or degree route with the 665 slack; or release with this state.
