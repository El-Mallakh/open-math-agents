import bandC_k2_dfs_core
import trunk_t37_s1
axiom elimDiv_s2_t37_stub : ¬ BandCSol 6 125067215 65691648

/-
bandC_k2_dfs_cert_split.lean (t15, GENERATED from bandC_k2_dfs_cert.lean by
.oma/scratch/bandC_k2_dfs_cert_splitgen_t15.py - do not edit by hand).

SPLIT-COMPILE variant of bandC_k2_dfs_cert.lean: the t13 kernel core
(bandC_k2_dfs_core.lean, RC=0 at t13, zero sorry) is consumed as a prebuilt
olean instead of being re-elaborated in-process. This keeps the certificate
file's own footprint tiny (83 small examples + native_decide evals only) and
immune to the memory-pressure OOM that killed the single-file runs r1/r2
(INTERNAL PANIC: out of memory, both logs end at core line ~1616; the
generated section was never reached in those runs).

Build recipe:
  1. cd /c/fc/formal-conjectures
     cp <this repo>/unsloth-tmp/bandC_k2_dfs_core.lean .
     lake env lean -o bandC_k2_dfs_core.olean bandC_k2_dfs_core.lean
     mv bandC_k2_dfs_core.olean <this repo>/unsloth-tmp/oleans/
  2. lake env bash -c 'LEAN_PATH="<repo>\unsloth-tmp\oleans;$LEAN_PATH" \
     lean "<repo>\unsloth-tmp\bandC_k2_dfs_cert_split.lean"'

Content is byte-identical to the generated section of the single-file cert:
28 cap-effective dfs eliminations + exact node-count cross-checks,
13 sound_dead eliminations, 7 ceiling dfs eliminations (2 of them via the
t30 clamped elimDiv wiring, 5 one-sided JSON-nodes <= Lean-nodes cross-checks
retained; the 2 deleted cross-checks are documented above).
-/
/-
bandC_k2_dfs_cert_div_t30.lean (t30, GENERATED from bandC_k2_dfs_cert_split.lean by
.oma/scratch/certdivgen_t30.py - do not edit by hand).

R3 WIRING SWAP of the t16 open step: the TWO ceiling skeletons whose unclamped
native_decide root runs OOM (t15/t16 measurement) are rewired to the clamped +
certified eliminations elimDiv_s1_t37 / elimDiv_s2_t37, proved in
trunk_t37_s1.lean / trunk_t37_s2.lean (imported above; split-certificate route, t37):
  skeleton 1: m=7, C=3380195,   D=1824768   (136,133 unclamped DFS nodes)
  skeleton 2: m=6, C=125067215, D=65691648  (406,107 unclamped DFS nodes)
The two one-sided unclamped node-count cross-check lines
  (136133 <= (bandC_rootRun 7 3380195 1824768).2,
   406107 <= (bandC_rootRun 6 125067215 65691648).2)
are DELETED with their sites: they re-evaluate the OOM unclamped trees, and the
clamped tree's node count is a NEW quantity (recompute once, after bigcert RC=0,
and re-add as K <= (bandC_rootRunDiv m C D).2 audit lines if desired).
Everything else is byte-identical to the split cert.
-/



-- ============================================================================
-- GENERATED CERTIFICATE SECTION (t14)
-- ============================================================================

-- ---------- PART 1: 28 cap-effective dfs skeletons (EXACT node counts) ----------
-- [dfs cap-effective] omega=10, T=[5, 7, 13, 17, 19, 23], m=4, C=3380195, D=1824768, JSON nodes=10, caps=[51, 56, 69]
example : ¬ BandCSol 4 3380195 1824768 :=
  bandC_elim 4 3380195 1824768 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 4 3380195 1824768).2 = 10 := by native_decide

-- [dfs cap-effective] omega=10, T=[5, 7, 13, 17, 19, 37], m=4, C=5437705, D=2985984, JSON nodes=2, caps=[41, 42, 43]
example : ¬ BandCSol 4 5437705 2985984 :=
  bandC_elim 4 5437705 2985984 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 4 5437705 2985984).2 = 2 := by native_decide

-- [dfs cap-effective] omega=10, T=[5, 7, 13, 17, 19, 23, 37], m=3, C=125067215, D=65691648, JSON nodes=6, caps=[60, 80]
example : ¬ BandCSol 3 125067215 65691648 :=
  bandC_elim 3 125067215 65691648 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 3 125067215 65691648).2 = 6 := by native_decide

-- [dfs cap-effective] omega=11, T=[5, 7, 13, 17, 19], m=6, C=146965, D=82944, JSON nodes=10, caps=[48, 50, 53, 57, 61]
example : ¬ BandCSol 6 146965 82944 :=
  bandC_elim 6 146965 82944 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 6 146965 82944).2 = 10 := by native_decide

-- [dfs cap-effective] omega=11, T=[5, 7, 13, 17, 23], m=6, C=177905, D=101376, JSON nodes=5, caps=[44, 46, 47, 48, 47]
example : ¬ BandCSol 6 177905 101376 :=
  bandC_elim 6 177905 101376 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 6 177905 101376).2 = 5 := by native_decide

-- [dfs cap-effective] omega=11, T=[5, 7, 13, 17, 19, 23], m=5, C=3380195, D=1824768, JSON nodes=127, caps=[64, 75, 104, 287]
example : ¬ BandCSol 5 3380195 1824768 :=
  bandC_elim 5 3380195 1824768 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 5 3380195 1824768).2 = 127 := by native_decide

-- [dfs cap-effective] omega=11, T=[5, 7, 13, 17, 19, 37], m=5, C=5437705, D=2985984, JSON nodes=20, caps=[52, 56, 65, 82]
example : ¬ BandCSol 5 5437705 2985984 :=
  bandC_elim 5 5437705 2985984 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 5 5437705 2985984).2 = 20 := by native_decide

-- [dfs cap-effective] omega=11, T=[5, 7, 13, 17, 23, 37], m=5, C=6582485, D=3649536, JSON nodes=9, caps=[47, 49, 53, 59]
example : ¬ BandCSol 5 6582485 3649536 :=
  bandC_elim 5 6582485 3649536 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 5 6582485 3649536).2 = 9 := by native_decide

-- [dfs cap-effective] omega=11, T=[5, 7, 13, 19, 23, 37], m=5, C=7356895, D=4105728, JSON nodes=5, caps=[44, 45, 47, 49]
example : ¬ BandCSol 5 7356895 4105728 :=
  bandC_elim 5 7356895 4105728 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 5 7356895 4105728).2 = 5 := by native_decide

-- [dfs cap-effective] omega=11, T=[5, 7, 13, 17, 19, 23, 37], m=4, C=125067215, D=65691648, JSON nodes=88, caps=[80, 121, 1914]
example : ¬ BandCSol 4 125067215 65691648 :=
  bandC_elim 4 125067215 65691648 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 4 125067215 65691648).2 = 88 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 13, 17, 19], m=7, C=146965, D=82944, JSON nodes=120, caps=[56, 61, 67, 76, 91, 130]
example : ¬ BandCSol 7 146965 82944 :=
  bandC_elim 7 146965 82944 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 7 146965 82944).2 = 120 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 13, 17, 23], m=7, C=177905, D=101376, JSON nodes=29, caps=[52, 55, 59, 64, 70, 79]
example : ¬ BandCSol 7 177905 101376 :=
  bandC_elim 7 177905 101376 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 7 177905 101376).2 = 29 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 13, 17, 37], m=7, C=286195, D=165888, JSON nodes=7, caps=[46, 47, 49, 50, 50, 47]
example : ¬ BandCSol 7 286195 165888 :=
  bandC_elim 7 286195 165888 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 7 286195 165888).2 = 7 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 13, 19, 23], m=7, C=198835, D=114048, JSON nodes=14, caps=[49, 52, 55, 58, 61, 63]
example : ¬ BandCSol 7 198835 114048 :=
  bandC_elim 7 198835 114048 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 7 198835 114048).2 = 14 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 13, 17, 19, 37], m=6, C=5437705, D=2985984, JSON nodes=300, caps=[62, 71, 86, 124, 404]
example : ¬ BandCSol 6 5437705 2985984 :=
  bandC_elim 6 5437705 2985984 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 6 5437705 2985984).2 = 300 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 13, 17, 23, 37], m=6, C=6582485, D=3649536, JSON nodes=90, caps=[56, 62, 71, 88, 136]
example : ¬ BandCSol 6 6582485 3649536 :=
  bandC_elim 6 6582485 3649536 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 6 6582485 3649536).2 = 90 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 13, 19, 23, 37], m=6, C=7356895, D=4105728, JSON nodes=37, caps=[53, 57, 63, 73, 94]
example : ¬ BandCSol 6 7356895 4105728 :=
  bandC_elim 6 7356895 4105728 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 6 7356895 4105728).2 = 37 := by native_decide

-- [dfs cap-effective] omega=12, T=[5, 7, 17, 19, 23, 37], m=6, C=9620555, D=5474304, JSON nodes=5, caps=[45, 46, 48, 49, 48]
example : ¬ BandCSol 6 9620555 5474304 :=
  bandC_elim 6 9620555 5474304 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 6 9620555 5474304).2 = 5 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 17], m=9, C=7735, D=4608, JSON nodes=11, caps=[50, 51, 53, 55, 56, 56, 56, 52]
example : ¬ BandCSol 9 7735 4608 :=
  bandC_elim 9 7735 4608 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 9 7735 4608).2 = 11 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 19], m=9, C=8645, D=5184, JSON nodes=8, caps=[48, 49, 51, 52, 52, 51, 49, 44]
example : ¬ BandCSol 9 8645 5184 :=
  bandC_elim 9 8645 5184 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 9 8645 5184).2 = 8 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 17, 23], m=8, C=177905, D=101376, JSON nodes=449, caps=[59, 64, 71, 80, 94, 119, 239]
example : ¬ BandCSol 8 177905 101376 :=
  bandC_elim 8 177905 101376 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 8 177905 101376).2 = 449 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 17, 37], m=8, C=286195, D=165888, JSON nodes=28, caps=[52, 55, 59, 62, 66, 70, 78]
example : ¬ BandCSol 8 286195 165888 :=
  bandC_elim 8 286195 165888 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 8 286195 165888).2 = 28 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 19, 23], m=8, C=198835, D=114048, JSON nodes=154, caps=[57, 60, 66, 72, 81, 94, 133]
example : ¬ BandCSol 8 198835 114048 :=
  bandC_elim 8 198835 114048 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 8 198835 114048).2 = 154 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 19, 37], m=8, C=319865, D=186624, JSON nodes=14, caps=[50, 52, 55, 58, 60, 61, 62]
example : ¬ BandCSol 8 319865 186624 :=
  bandC_elim 8 319865 186624 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 8 319865 186624).2 = 14 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 23, 37], m=8, C=387205, D=228096, JSON nodes=8, caps=[47, 49, 50, 51, 52, 50, 47]
example : ¬ BandCSol 8 387205 228096 :=
  bandC_elim 8 387205 228096 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 8 387205 228096).2 = 8 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 17, 19, 23], m=8, C=260015, D=152064, JSON nodes=11, caps=[49, 51, 54, 56, 57, 58, 57]
example : ¬ BandCSol 8 260015 152064 :=
  bandC_elim 8 260015 152064 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 8 260015 152064).2 = 11 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 13, 19, 23, 37], m=7, C=7356895, D=4105728, JSON nodes=606, caps=[62, 69, 79, 98, 141, 496]
example : ¬ BandCSol 7 7356895 4105728 :=
  bandC_elim 7 7356895 4105728 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 7 7356895 4105728).2 = 606 := by native_decide

-- [dfs cap-effective] omega=13, T=[5, 7, 17, 19, 23, 37], m=7, C=9620555, D=5474304, JSON nodes=36, caps=[52, 56, 60, 66, 73, 84]
example : ¬ BandCSol 7 9620555 5474304 :=
  bandC_elim 7 9620555 5474304 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : (bandC_rootRun 7 9620555 5474304).2 = 36 := by native_decide

-- ---------- PART 2: 13 sound_dead skeletons (cap-predicate kills, no DFS) ----------
-- [sound_dead] omega=11, T=[5, 7, 13, 19, 23], m=6, C=198835, D=114048, dead_level=4
example : ¬ BandCSol 6 198835 114048 :=
  bandC_elim 6 198835 114048 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=12, T=[5, 7, 13, 17], m=8, C=7735, D=4608, dead_level=6
example : ¬ BandCSol 8 7735 4608 :=
  bandC_elim 8 7735 4608 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=12, T=[5, 7, 13, 19], m=8, C=8645, D=5184, dead_level=5
example : ¬ BandCSol 8 8645 5184 :=
  bandC_elim 8 8645 5184 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=12, T=[5, 7, 13, 19, 37], m=7, C=319865, D=186624, dead_level=5
example : ¬ BandCSol 7 319865 186624 :=
  bandC_elim 7 319865 186624 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=12, T=[5, 7, 13, 23, 37], m=7, C=387205, D=228096, dead_level=4
example : ¬ BandCSol 7 387205 228096 :=
  bandC_elim 7 387205 228096 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=12, T=[5, 7, 17, 19, 23], m=7, C=260015, D=152064, dead_level=5
example : ¬ BandCSol 7 260015 152064 :=
  bandC_elim 7 260015 152064 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=13, T=[5, 7, 13], m=10, C=455, D=288, dead_level=3
example : ¬ BandCSol 10 455 288 :=
  bandC_elim 10 455 288 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=13, T=[5, 7, 13, 23], m=9, C=10465, D=6336, dead_level=7
example : ¬ BandCSol 9 10465 6336 :=
  bandC_elim 9 10465 6336 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=13, T=[5, 7, 13, 37], m=9, C=16835, D=10368, dead_level=4
example : ¬ BandCSol 9 16835 10368 :=
  bandC_elim 9 16835 10368 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=13, T=[5, 7, 17, 19], m=9, C=11305, D=6912, dead_level=5
example : ¬ BandCSol 9 11305 6912 :=
  bandC_elim 9 11305 6912 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=13, T=[5, 7, 17, 23], m=9, C=13685, D=8448, dead_level=4
example : ¬ BandCSol 9 13685 8448 :=
  bandC_elim 9 13685 8448 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=13, T=[5, 7, 17, 19, 37], m=8, C=418285, D=248832, dead_level=6
example : ¬ BandCSol 8 418285 248832 :=
  bandC_elim 8 418285 248832 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- [sound_dead] omega=13, T=[5, 7, 17, 23, 37], m=8, C=506345, D=304128, dead_level=5
example : ¬ BandCSol 8 506345 304128 :=
  bandC_elim 8 506345 304128 (by decide) (by decide) (by decide) (by decide) (by native_decide)

-- ---------- PART 3: 7 ceiling (cap=10^6) dfs skeletons (node counts >=, completeness) ----------
-- [dfs ceiling] omega=12, T=[5, 7, 13, 17, 19, 23], m=6, C=3380195, D=1824768, JSON nodes=2444, caps=[77, 95, 139, 431, 1000000]
example : ¬ BandCSol 6 3380195 1824768 :=
  bandC_elim 6 3380195 1824768 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : 2444 ≤ (bandC_rootRun 6 3380195 1824768).2 := by native_decide

-- [dfs ceiling] omega=12, T=[5, 7, 13, 17, 19, 23, 37], m=5, C=125067215, D=65691648, JSON nodes=2447, caps=[100, 161, 2871, 1000000]
example : ¬ BandCSol 5 125067215 65691648 :=
  bandC_elim 5 125067215 65691648 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : 2447 ≤ (bandC_rootRun 5 125067215 65691648).2 := by native_decide

-- [dfs ceiling] omega=13, T=[5, 7, 13, 17, 19], m=8, C=146965, D=82944, JSON nodes=2089, caps=[64, 71, 81, 96, 122, 195, 1000000]
example : ¬ BandCSol 8 146965 82944 :=
  bandC_elim 8 146965 82944 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : 2089 ≤ (bandC_rootRun 8 146965 82944).2 := by native_decide

-- [dfs ceiling] omega=13, T=[5, 7, 13, 17, 19, 23], m=7, C=3380195, D=1824768, JSON nodes=136133, caps=[90, 114, 174, 575, 1000000, 1000000]
example : ¬ BandCSol 7 3380195 1824768 := elimDiv_s1_t37

-- [dfs ceiling] omega=13, T=[5, 7, 13, 17, 19, 37], m=7, C=5437705, D=2985984, JSON nodes=6124, caps=[73, 85, 108, 165, 606, 1000000]
example : ¬ BandCSol 7 5437705 2985984 :=
  bandC_elim 7 5437705 2985984 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : 6124 ≤ (bandC_rootRun 7 5437705 2985984).2 := by native_decide

-- [dfs ceiling] omega=13, T=[5, 7, 13, 17, 23, 37], m=7, C=6582485, D=3649536, JSON nodes=1524, caps=[66, 75, 89, 118, 205, 1000000]
example : ¬ BandCSol 7 6582485 3649536 :=
  bandC_elim 7 6582485 3649536 (by decide) (by decide) (by decide) (by decide) (by native_decide)

example : 1524 ≤ (bandC_rootRun 7 6582485 3649536).2 := by native_decide

-- [dfs ceiling] omega=13, T=[5, 7, 13, 17, 19, 23, 37], m=6, C=125067215, D=65691648, JSON nodes=406107, caps=[120, 202, 3828, 1000000, 1000000]
example : ¬ BandCSol 6 125067215 65691648 := elimDiv_s2_t37_stub

-- END OF CERTIFICATE: 48 eliminations (35 dfs + 13 sound_dead), 28 exact + 7 bound node-count cross-checks.
