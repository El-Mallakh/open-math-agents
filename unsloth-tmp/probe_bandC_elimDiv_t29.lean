import bandC_k2_dfs_core
import bandCRecDiv_stage

set_option maxHeartbeats 4000000

/-
bandC_elimDiv_probe_t29.lean (t29) - the WIRING BRIDGE for the leaf closure of
oeis-a215486.R1.H2.R1.H2 (NOTES t16 queue item 4 / t27 queue item 3).

`bandC_elim` (core, t13) consumes `hrun : (bandC_rootRun m C D).1 = true`, i.e. the
UNCLAMPED DFS. The two big skeletons (7, 3380195, 1824768) = 136,133 nodes and
(6, 125067215, 65691648) = 406,107 nodes have a leaf window over [5.2e9, 1.04e10]
that OOMs the unclamped scan. `bandCRecDiv_sound` (t27, staged olean, 0 sorries)
is the soundness spine of the CLAMPED DFS `bandCRecDiv` / `bandC_rootRunDiv`, whose
leaf branch additionally carries the gapCheckDiv certificate conjunct (shipped
factorization table, fail-closed). This file is the exact analogue of `bandC_elim`
with the same argument shape, so the leaf's `bandC_elim ... (by native_decide)`
sites swap to `bandC_elimDiv ... (by native_decide)` verbatim.

SMOKE section: the clamped root run must reproduce the SHIPPED unclamped node
counts on small cap-effective skeletons (no clamp bites there: caps <= 69), which
pins that bandCRecDiv is byte-faithful to bandCRec off the clamp branch.
-/

/-- Wiring bridge: the clamped (leaf-clamped + gapCheckDiv-certified) DFS discharges
`BandCSol` exactly where `bandC_elim` does. Proof term = `bandCRecDiv_sound` applied
at the root entry, identical shape to core's `bandC_elim`. -/
theorem bandC_elimDiv (m C D : ℕ) (hm : 2 ≤ m) (hG : m - 1 ≤ bandCG.length) (hC : 1 ≤ C)
    (hD : 1 ≤ D) (hrun : (bandC_rootRunDiv m C D).1 = true) : ¬ BandCSol m C D :=
  bandCRecDiv_sound m C D (m - 1) 0 39 1 1 (by omega) (by omega) (by omega) hrun

-- ---------- SMOKE: clamped root run == shipped unclamped counts (no clamp bites) ----------
example : (bandC_rootRunDiv 4 3380195 1824768).2 = 10 := by native_decide
example : (bandC_rootRunDiv 4 5437705 2985984).2 = 2 := by native_decide
example : (bandC_rootRunDiv 6 146965 82944).2 = 10 := by native_decide
example : (bandC_rootRunDiv 9 7735 4608).2 = 11 := by native_decide
example : (bandC_rootRunDiv 5 7356895 4105728).2 = 5 := by native_decide
