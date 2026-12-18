-- t360: LIST-LEVEL census of the orbit4 x orbit4 combinatorial kill.
-- WHY LISTS: the Finset encoding of the same census (t360_good_kill.lean, kept for
--   the record) makes decide pathological - Finset ops go through Quot.lift and the
--   kernel cannot reduce a 15x15 intersection census in reasonable time (measured:
--   >18 min, killed). List/Bool ops are structural recursion - the kernel eats them.
-- Facts certified (all closed Bool computations, decide = kernel Bool eval):
--   * all 15 orbit4 families and all 60 spreadB families are well-formed
--     (4 distinct 3-subsets each);
--   * all 15 orbit4 families have a star point (hasStar);
--   * THE KILL: every ordered pair of orbit4 families (225, incl. diagonal) shares
--     a triple - orbit4 x orbit4 disjointness is IMPOSSIBLE, with no geometry.
--     Pigeonhole reason: stars s1 != s2, 4-cycle pair graphs; the 4-cycle degree-2
--     neighborhoods N(s2), N(s1) live in the 3-point set X minus {s1,s2}, so they
--     meet; w in the intersection gives the shared triple {s1,s2,w}.
--   * residual pattern census (the two GEOMETRIC residuals of A2): disjoint-pair
--     counts orbit4 x spreadB = 60, spreadB x spreadB = 420 (ordered; the latter
--     = 210 unordered) - disjoint COMBINATORIAL partners exist, so those kills
--     need the radius side.
-- Python cross-check: t360_census2.py (exact S5 orbits, homogeneous signatures).

import Mathlib

set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

namespace OMA.T360

def Tri := List (Fin 5)
def Fam := List Tri

def triVal (t : Tri) : List Nat := t.map Fin.val
def triBEq (a b : Tri) : Bool := triVal a == triVal b
def shares (A B : Fam) : Bool := A.any fun a => B.any fun b => triBEq a b

def allPairs {α β : Type} (A : List α) (B : List β) : List (α × β) :=
  A.flatMap fun a => B.map fun b => (a, b)

def famOK (F : Fam) : Bool :=
  F.length == 4 && F.all (fun t => t.length == 3 && (t.map Fin.val).dedup.length == 3)
    && (F.map triVal).dedup.length == 4
def hasStar (F : Fam) : Bool :=
  (List.range 5).any fun k => F.all fun t => (t.map Fin.val).contains k

-- the 15 orbit4-type families (star + 4-cycle), generated from t360_census2.py
def orbit4List : List Fam := [
  [[0, 1, 2], [0, 1, 3], [0, 2, 4], [0, 3, 4]],
  [[0, 1, 2], [0, 1, 3], [1, 2, 4], [1, 3, 4]],
  [[0, 1, 2], [0, 1, 4], [0, 2, 3], [0, 3, 4]],
  [[0, 1, 2], [0, 1, 4], [1, 2, 3], [1, 3, 4]],
  [[0, 1, 2], [0, 2, 3], [1, 2, 4], [2, 3, 4]],
  [[0, 1, 2], [0, 2, 4], [1, 2, 3], [2, 3, 4]],
  [[0, 1, 3], [0, 1, 4], [0, 2, 3], [0, 2, 4]],
  [[0, 1, 3], [0, 1, 4], [1, 2, 3], [1, 2, 4]],
  [[0, 1, 3], [0, 2, 3], [1, 3, 4], [2, 3, 4]],
  [[0, 1, 3], [0, 3, 4], [1, 2, 3], [2, 3, 4]],
  [[0, 1, 4], [0, 2, 4], [1, 3, 4], [2, 3, 4]],
  [[0, 1, 4], [0, 3, 4], [1, 2, 4], [2, 3, 4]],
  [[0, 2, 3], [0, 2, 4], [1, 2, 3], [1, 2, 4]],
  [[0, 2, 3], [0, 3, 4], [1, 2, 3], [1, 3, 4]],
  [[0, 2, 4], [0, 3, 4], [1, 2, 4], [1, 3, 4]]
]

-- the 60 spreadB-type families (maxpair<=2, m2Count=3)
def spreadBList : List Fam := [
  [[0, 1, 2], [0, 1, 3], [0, 2, 4], [1, 3, 4]],
  [[0, 1, 2], [0, 1, 3], [0, 2, 4], [2, 3, 4]],
  [[0, 1, 2], [0, 1, 3], [0, 3, 4], [1, 2, 4]],
  [[0, 1, 2], [0, 1, 3], [0, 3, 4], [2, 3, 4]],
  [[0, 1, 2], [0, 1, 3], [1, 2, 4], [2, 3, 4]],
  [[0, 1, 2], [0, 1, 3], [1, 3, 4], [2, 3, 4]],
  [[0, 1, 2], [0, 1, 4], [0, 2, 3], [1, 3, 4]],
  [[0, 1, 2], [0, 1, 4], [0, 2, 3], [2, 3, 4]],
  [[0, 1, 2], [0, 1, 4], [0, 3, 4], [1, 2, 3]],
  [[0, 1, 2], [0, 1, 4], [0, 3, 4], [2, 3, 4]],
  [[0, 1, 2], [0, 1, 4], [1, 2, 3], [2, 3, 4]],
  [[0, 1, 2], [0, 1, 4], [1, 3, 4], [2, 3, 4]],
  [[0, 1, 2], [0, 2, 3], [0, 3, 4], [1, 2, 4]],
  [[0, 1, 2], [0, 2, 3], [0, 3, 4], [1, 3, 4]],
  [[0, 1, 2], [0, 2, 3], [1, 2, 4], [1, 3, 4]],
  [[0, 1, 2], [0, 2, 3], [1, 3, 4], [2, 3, 4]],
  [[0, 1, 2], [0, 2, 4], [0, 3, 4], [1, 2, 3]],
  [[0, 1, 2], [0, 2, 4], [0, 3, 4], [1, 3, 4]],
  [[0, 1, 2], [0, 2, 4], [1, 2, 3], [1, 3, 4]],
  [[0, 1, 2], [0, 2, 4], [1, 3, 4], [2, 3, 4]],
  [[0, 1, 2], [0, 3, 4], [1, 2, 3], [1, 3, 4]],
  [[0, 1, 2], [0, 3, 4], [1, 2, 3], [2, 3, 4]],
  [[0, 1, 2], [0, 3, 4], [1, 2, 4], [1, 3, 4]],
  [[0, 1, 2], [0, 3, 4], [1, 2, 4], [2, 3, 4]],
  [[0, 1, 3], [0, 1, 4], [0, 2, 3], [1, 2, 4]],
  [[0, 1, 3], [0, 1, 4], [0, 2, 3], [2, 3, 4]],
  [[0, 1, 3], [0, 1, 4], [0, 2, 4], [1, 2, 3]],
  [[0, 1, 3], [0, 1, 4], [0, 2, 4], [2, 3, 4]],
  [[0, 1, 3], [0, 1, 4], [1, 2, 3], [2, 3, 4]],
  [[0, 1, 3], [0, 1, 4], [1, 2, 4], [2, 3, 4]],
  [[0, 1, 3], [0, 2, 3], [0, 2, 4], [1, 2, 4]],
  [[0, 1, 3], [0, 2, 3], [0, 2, 4], [1, 3, 4]],
  [[0, 1, 3], [0, 2, 3], [1, 2, 4], [1, 3, 4]],
  [[0, 1, 3], [0, 2, 3], [1, 2, 4], [2, 3, 4]],
  [[0, 1, 3], [0, 2, 4], [0, 3, 4], [1, 2, 3]],
  [[0, 1, 3], [0, 2, 4], [0, 3, 4], [1, 2, 4]],
  [[0, 1, 3], [0, 2, 4], [1, 2, 3], [1, 2, 4]],
  [[0, 1, 3], [0, 2, 4], [1, 2, 3], [2, 3, 4]],
  [[0, 1, 3], [0, 2, 4], [1, 2, 4], [1, 3, 4]],
  [[0, 1, 3], [0, 2, 4], [1, 3, 4], [2, 3, 4]],
  [[0, 1, 3], [0, 3, 4], [1, 2, 3], [1, 2, 4]],
  [[0, 1, 3], [0, 3, 4], [1, 2, 4], [2, 3, 4]],
  [[0, 1, 4], [0, 2, 3], [0, 2, 4], [1, 2, 3]],
  [[0, 1, 4], [0, 2, 3], [0, 2, 4], [1, 3, 4]],
  [[0, 1, 4], [0, 2, 3], [0, 3, 4], [1, 2, 3]],
  [[0, 1, 4], [0, 2, 3], [0, 3, 4], [1, 2, 4]],
  [[0, 1, 4], [0, 2, 3], [1, 2, 3], [1, 2, 4]],
  [[0, 1, 4], [0, 2, 3], [1, 2, 3], [1, 3, 4]],
  [[0, 1, 4], [0, 2, 3], [1, 2, 4], [2, 3, 4]],
  [[0, 1, 4], [0, 2, 3], [1, 3, 4], [2, 3, 4]],
  [[0, 1, 4], [0, 2, 4], [1, 2, 3], [1, 3, 4]],
  [[0, 1, 4], [0, 2, 4], [1, 2, 3], [2, 3, 4]],
  [[0, 1, 4], [0, 3, 4], [1, 2, 3], [1, 2, 4]],
  [[0, 1, 4], [0, 3, 4], [1, 2, 3], [2, 3, 4]],
  [[0, 2, 3], [0, 2, 4], [1, 2, 3], [1, 3, 4]],
  [[0, 2, 3], [0, 2, 4], [1, 2, 4], [1, 3, 4]],
  [[0, 2, 3], [0, 3, 4], [1, 2, 3], [1, 2, 4]],
  [[0, 2, 3], [0, 3, 4], [1, 2, 4], [1, 3, 4]],
  [[0, 2, 4], [0, 3, 4], [1, 2, 3], [1, 2, 4]],
  [[0, 2, 4], [0, 3, 4], [1, 2, 3], [1, 3, 4]]
]

theorem o4_ok   : orbit4List.all famOK = true := by decide
theorem sb_ok   : spreadBList.all famOK = true := by decide
theorem o4_star : orbit4List.all hasStar = true := by decide

/-- THE KILL (combinatorial, no geometry): any two orbit4-type families share a triple. --/
theorem o4_o4_shared : (allPairs orbit4List orbit4List).all (fun p => shares p.1 p.2) = true := by decide

-- residual pattern census (ordered disjoint-pair counts; the geometric kills' targets)
def disjointCount (A B : List Fam) : Nat := ((allPairs A B).filter (fun p => !shares p.1 p.2)).length
theorem cnt_o4o4 : disjointCount orbit4List orbit4List = 0 := by decide
theorem cnt_o4sb : disjointCount orbit4List spreadBList = 60 := by decide
theorem cnt_sbsb : disjointCount spreadBList spreadBList = 420 := by decide

end OMA.T360
