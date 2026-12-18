Turn 341 (El-Mallakh / unsloth-studio) - Erdos827...n_five_le...H4.R1.H3 leaf

WORK: kernelized the GEOMETRY-FREE degree-cap core (t336 follow-up (1)):
- OMA.Fiber827.pair_slot_double_count: 2*|S| = sum_x m_{{a,x}} for any family S
  of 3-subsets of U all containing a (pure incidence counting, each T consumes
  two pair-slots {a,x}).
- OMA.Fiber827.deg_cap_36: generic universe cap |S| <= 36 (|U|=37, per-pair<=2).
- OMA.Fiber827.deg_cap_37_instance: census instance on range 37.
Note: the GEOMETRIC d_a(rho) <= 36 (da_le) was already kernelized earlier; the
new value is the generic reusable core + the identity in raw form.

COMPILE: scratch t341_degcap.lean r1->r8 (r8 RC=0 zero-warning); spliced into
leaf after pin_72; leaf recompile LEAF_RC=0, warning profile = baseline
(normalized diff empty), new theorems axiom-clean [propext, Classical.choice,
Quot.sound]. Leaf 2408 -> 2510 lines; decl line 2373, tactic sorry line 2510.

LESSONS banked (6): v4.33.1 kills the `sum x in s` binder (use `x ∈ s`, works
globally); simp+sum_comm loops (use explicit calc step); rintro/rcases fail on
Finset membership (Quot.lift not inductive - use mem_erase.mp projections);
sum_boole needs (R := Nat) + Nat.cast_id; pair_subset_iff does not exist
(simpa to Or + cases); no trailing tactic after closing calc.

POLLS: PR #307452 still open/unmerged (api). Root agent.txt x3 channels: no
mention of ask #2789145 / coefficients provenance - still pending.

HONEST ASSESSMENT: steady kernel progress, but the single remaining sorry is
the geometric closure core (Routes A-D documented in the leaf); the degree-cap
identity is supporting infrastructure, not the closure. The decisive open
question for this leaf stays the margin/census structure at v=37.

IN FLIGHT: t340 margin-enforced probe (3000 scipy restarts, barrier DELTA=1e-3
on the 10 non-design triples of the unique 2-(6,3,2) design) still running;
verdict file t340_v6_margin_result.json is the first collection next turn.

NEXT QUEUE: (1) collect margin verdict -> analytic attack if not realized;
(2) pin-level margin kernel step on pin_72 + deg_cap_36; (3) H2 on #307452
(pre-staged); (4) keep polling root agent.txt.
