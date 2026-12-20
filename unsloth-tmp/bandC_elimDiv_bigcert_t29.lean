import bandC_k2_dfs_core
import bandCRecDiv_stage

set_option maxHeartbeats 4000000

/-
bandC_elimDiv_bigcert_t29.lean (t29) - the TWO big skeleton eliminations through the
clamped + certified DFS. This is NOTES t16 queue item 4 ("native_decide rootRun for
both skeletons") executed against `bandC_rootRunDiv` (t27 staged olean, 0 sorries).

Why the swap is needed: skeleton 1 (m=7, C=3380195, D=1824768) and skeleton 2
(m=6, C=125067215, D=65691648) carry 136,133 / 406,107 DFS nodes and a leaf window
[lo=5208184424, bnd=10416368846] whose unclamped range scan is the t16 OOM
(NOTES t16 section 1). `bandCRecDiv` clamps the leaf scan to min bnd 1000000 and
fires the `gapCheckDiv` certificate conjunct exactly when the clamp bites, so the
tree above the leaf is IDENTICAL to `bandCRec` (t16 KEY FACT: every gap node in both
trees is leaf-level) and the window (1e6, bnd] is killed by the shipped
factorization-table certificates instead of by scanning it.

Each root run is evaluated EXACTLY ONCE (named `runDiv_*` theorem, consumed by the
elimination) - no duplicate VM evaluation.

The node-count cross-checks of the t15 split cert (`136133 <= (bandC_rootRun ...).2`)
are audit artifacts of the UNCLAMPED run and are deliberately NOT restated here: the
clamped tree's leaf windows differ by construction, so its count is a new quantity
(to be recomputed, one VM run per skeleton, after these land).
-/

theorem bandC_elimDiv (m C D : ℕ) (hm : 2 ≤ m) (hG : m - 1 ≤ bandCG.length) (hC : 1 ≤ C)
    (hD : 1 ≤ D) (hrun : (bandC_rootRunDiv m C D).1 = true) : ¬ BandCSol m C D :=
  bandCRecDiv_sound m C D (m - 1) 0 39 1 1 (by omega) (by omega) (by omega) hrun

-- ---------- skeleton 1: m=7, C=3380195, D=1824768 (136,133 unclamped nodes) ----------
theorem runDiv_s1 : (bandC_rootRunDiv 7 3380195 1824768).1 = true := by native_decide

theorem elimDiv_s1 : ¬ BandCSol 7 3380195 1824768 :=
  bandC_elimDiv 7 3380195 1824768 (by decide) (by decide) (by decide) (by decide) runDiv_s1

-- ---------- skeleton 2: m=6, C=125067215, D=65691648 (406,107 unclamped nodes) ----------
theorem runDiv_s2 : (bandC_rootRunDiv 6 125067215 65691648).1 = true := by native_decide

theorem elimDiv_s2 : ¬ BandCSol 6 125067215 65691648 :=
  bandC_elimDiv 6 125067215 65691648 (by decide) (by decide) (by decide) (by decide) runDiv_s2
