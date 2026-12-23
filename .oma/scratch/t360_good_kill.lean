-- t360: combinatorial kill - the orbit4 x orbit4 residual of A2 dies with NO geometry.
-- Exact S5 census of the 210 4-families (t360_census2.py, homogeneous per orbit):
--   pairstar60 (maxpair 3, m2 2), pairstar10 (maxpair 3, m2 0),
--   orbit4 (maxpair 2, m2 4, star4) x15, spreadA (maxpair 2, m2 4, no star) x60,
--   spreadB (maxpair 2, m2 3) x60, complete (maxpair 2, m2 6, span 4) x5.
-- isGood = orbit4-type OR spreadB-type selects exactly 75 = 15 + 60 (Python-asserted).
-- Census fact: disjoint good x good pairs exist ONLY for orbit4 x spreadB (60) and
--   spreadB x spreadB (210) - those two residuals need the RADIUS conditions (later).
-- orbit4 x orbit4 has ZERO disjoint pairs - PIGEONHOLE: stars s1 != s2 with 4-cycle
--   pair graphs; N(s2), N(s1) (each size 2 by 4-cycle degree) live in the 3-point
--   set X \ {s1,s2} => a shared triple {s1,s2,w}. The decides below certify the
--   15x15 orbit4 census and the 75-family goodList enumeration; all predicates are
--   pure-Nat filters so `decide` reduces without bounded-quantifier instances.

import Mathlib

set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

namespace OMA.T360

-- triples and pairs of a 5-set
def tri : Finset (Finset (Fin 5)) :=
  (Finset.univ : Finset (Fin 5)).powersetCard 3
def pairs2 : Finset (Finset (Fin 5)) :=
  (Finset.univ : Finset (Fin 5)).powersetCard 2

-- number of members of a family containing the pair p
def pairMult (F : Finset (Finset (Fin 5))) (p : Finset (Fin 5)) : ℕ :=
  (F.filter fun T => p ⊆ T).card

-- some 2-subset occurs in >= 3 members (Nat form: filter nonempty)
def isPairstar (F : Finset (Finset (Fin 5))) : Prop :=
  (pairs2.filter (fun p => 3 ≤ pairMult F p)).card ≠ 0

-- some point lies in EVERY member (Nat form: univ-filter nonempty)
def isStar4 (F : Finset (Finset (Fin 5))) : Prop :=
  ((Finset.univ : Finset (Fin 5)).filter (fun s => (F.filter (fun T => s ∈ T)).card = F.card)).card ≠ 0

-- number of 2-subsets occurring in exactly 2 members
def m2Count (F : Finset (Finset (Fin 5))) : ℕ :=
  (pairs2.filter (fun p => pairMult F p = 2)).card

/-- good = orbit4-type (star4) OR spreadB-type (m2Count = 3). --/
def isGood (F : Finset (Finset (Fin 5))) : Prop :=
  F.card = 4 ∧ ¬ isPairstar F ∧ (isStar4 F ∨ m2Count F = 3)

instance decidableIsGood (F : Finset (Finset (Fin 5))) : Decidable (isGood F) := by
  unfold isGood; infer_instance

instance : DecidablePred (isGood : Finset (Finset (Fin 5)) → Prop) := fun _ => decidableIsGood _

-- the complete list of good families (generated from t360_census2.py data; 75 = 15 + 60)
def goodList : Finset (Finset (Finset (Fin 5))) := {
  { {0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {0, 3, 4} },
  { {0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {1, 3, 4} },
  { {0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {2, 3, 4} },
  { {0, 1, 2}, {0, 1, 3}, {0, 3, 4}, {1, 2, 4} },
  { {0, 1, 2}, {0, 1, 3}, {0, 3, 4}, {2, 3, 4} },
  { {0, 1, 2}, {0, 1, 3}, {1, 2, 4}, {1, 3, 4} },
  { {0, 1, 2}, {0, 1, 3}, {1, 2, 4}, {2, 3, 4} },
  { {0, 1, 2}, {0, 1, 3}, {1, 3, 4}, {2, 3, 4} },
  { {0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {0, 3, 4} },
  { {0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {1, 3, 4} },
  { {0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {2, 3, 4} },
  { {0, 1, 2}, {0, 1, 4}, {0, 3, 4}, {1, 2, 3} },
  { {0, 1, 2}, {0, 1, 4}, {0, 3, 4}, {2, 3, 4} },
  { {0, 1, 2}, {0, 1, 4}, {1, 2, 3}, {1, 3, 4} },
  { {0, 1, 2}, {0, 1, 4}, {1, 2, 3}, {2, 3, 4} },
  { {0, 1, 2}, {0, 1, 4}, {1, 3, 4}, {2, 3, 4} },
  { {0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {1, 2, 4} },
  { {0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {1, 3, 4} },
  { {0, 1, 2}, {0, 2, 3}, {1, 2, 4}, {1, 3, 4} },
  { {0, 1, 2}, {0, 2, 3}, {1, 2, 4}, {2, 3, 4} },
  { {0, 1, 2}, {0, 2, 3}, {1, 3, 4}, {2, 3, 4} },
  { {0, 1, 2}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3} },
  { {0, 1, 2}, {0, 2, 4}, {0, 3, 4}, {1, 3, 4} },
  { {0, 1, 2}, {0, 2, 4}, {1, 2, 3}, {1, 3, 4} },
  { {0, 1, 2}, {0, 2, 4}, {1, 2, 3}, {2, 3, 4} },
  { {0, 1, 2}, {0, 2, 4}, {1, 3, 4}, {2, 3, 4} },
  { {0, 1, 2}, {0, 3, 4}, {1, 2, 3}, {1, 3, 4} },
  { {0, 1, 2}, {0, 3, 4}, {1, 2, 3}, {2, 3, 4} },
  { {0, 1, 2}, {0, 3, 4}, {1, 2, 4}, {1, 3, 4} },
  { {0, 1, 2}, {0, 3, 4}, {1, 2, 4}, {2, 3, 4} },
  { {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4} },
  { {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {1, 2, 4} },
  { {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {2, 3, 4} },
  { {0, 1, 3}, {0, 1, 4}, {0, 2, 4}, {1, 2, 3} },
  { {0, 1, 3}, {0, 1, 4}, {0, 2, 4}, {2, 3, 4} },
  { {0, 1, 3}, {0, 1, 4}, {1, 2, 3}, {1, 2, 4} },
  { {0, 1, 3}, {0, 1, 4}, {1, 2, 3}, {2, 3, 4} },
  { {0, 1, 3}, {0, 1, 4}, {1, 2, 4}, {2, 3, 4} },
  { {0, 1, 3}, {0, 2, 3}, {0, 2, 4}, {1, 2, 4} },
  { {0, 1, 3}, {0, 2, 3}, {0, 2, 4}, {1, 3, 4} },
  { {0, 1, 3}, {0, 2, 3}, {1, 2, 4}, {1, 3, 4} },
  { {0, 1, 3}, {0, 2, 3}, {1, 2, 4}, {2, 3, 4} },
  { {0, 1, 3}, {0, 2, 3}, {1, 3, 4}, {2, 3, 4} },
  { {0, 1, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3} },
  { {0, 1, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 4} },
  { {0, 1, 3}, {0, 2, 4}, {1, 2, 3}, {1, 2, 4} },
  { {0, 1, 3}, {0, 2, 4}, {1, 2, 3}, {2, 3, 4} },
  { {0, 1, 3}, {0, 2, 4}, {1, 2, 4}, {1, 3, 4} },
  { {0, 1, 3}, {0, 2, 4}, {1, 3, 4}, {2, 3, 4} },
  { {0, 1, 3}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4} },
  { {0, 1, 3}, {0, 3, 4}, {1, 2, 3}, {2, 3, 4} },
  { {0, 1, 3}, {0, 3, 4}, {1, 2, 4}, {2, 3, 4} },
  { {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {1, 2, 3} },
  { {0, 1, 4}, {0, 2, 3}, {0, 2, 4}, {1, 3, 4} },
  { {0, 1, 4}, {0, 2, 3}, {0, 3, 4}, {1, 2, 3} },
  { {0, 1, 4}, {0, 2, 3}, {0, 3, 4}, {1, 2, 4} },
  { {0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 2, 4} },
  { {0, 1, 4}, {0, 2, 3}, {1, 2, 3}, {1, 3, 4} },
  { {0, 1, 4}, {0, 2, 3}, {1, 2, 4}, {2, 3, 4} },
  { {0, 1, 4}, {0, 2, 3}, {1, 3, 4}, {2, 3, 4} },
  { {0, 1, 4}, {0, 2, 4}, {1, 2, 3}, {1, 3, 4} },
  { {0, 1, 4}, {0, 2, 4}, {1, 2, 3}, {2, 3, 4} },
  { {0, 1, 4}, {0, 2, 4}, {1, 3, 4}, {2, 3, 4} },
  { {0, 1, 4}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4} },
  { {0, 1, 4}, {0, 3, 4}, {1, 2, 3}, {2, 3, 4} },
  { {0, 1, 4}, {0, 3, 4}, {1, 2, 4}, {2, 3, 4} },
  { {0, 2, 3}, {0, 2, 4}, {1, 2, 3}, {1, 2, 4} },
  { {0, 2, 3}, {0, 2, 4}, {1, 2, 3}, {1, 3, 4} },
  { {0, 2, 3}, {0, 2, 4}, {1, 2, 4}, {1, 3, 4} },
  { {0, 2, 3}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4} },
  { {0, 2, 3}, {0, 3, 4}, {1, 2, 3}, {1, 3, 4} },
  { {0, 2, 3}, {0, 3, 4}, {1, 2, 4}, {1, 3, 4} },
  { {0, 2, 4}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4} },
  { {0, 2, 4}, {0, 3, 4}, {1, 2, 3}, {1, 3, 4} },
  { {0, 2, 4}, {0, 3, 4}, {1, 2, 4}, {1, 3, 4} }
}

-- the 15 orbit4-type (star) families
def orbit4List : Finset (Finset (Finset (Fin 5))) := {
  { {0, 1, 2}, {0, 1, 3}, {0, 2, 4}, {0, 3, 4} },
  { {0, 1, 2}, {0, 1, 3}, {1, 2, 4}, {1, 3, 4} },
  { {0, 1, 2}, {0, 1, 4}, {0, 2, 3}, {0, 3, 4} },
  { {0, 1, 2}, {0, 1, 4}, {1, 2, 3}, {1, 3, 4} },
  { {0, 1, 2}, {0, 2, 3}, {1, 2, 4}, {2, 3, 4} },
  { {0, 1, 2}, {0, 2, 4}, {1, 2, 3}, {2, 3, 4} },
  { {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4} },
  { {0, 1, 3}, {0, 1, 4}, {1, 2, 3}, {1, 2, 4} },
  { {0, 1, 3}, {0, 2, 3}, {1, 3, 4}, {2, 3, 4} },
  { {0, 1, 3}, {0, 3, 4}, {1, 2, 3}, {2, 3, 4} },
  { {0, 1, 4}, {0, 2, 4}, {1, 3, 4}, {2, 3, 4} },
  { {0, 1, 4}, {0, 3, 4}, {1, 2, 4}, {2, 3, 4} },
  { {0, 2, 3}, {0, 2, 4}, {1, 2, 3}, {1, 2, 4} },
  { {0, 2, 3}, {0, 3, 4}, {1, 2, 3}, {1, 3, 4} },
  { {0, 2, 4}, {0, 3, 4}, {1, 2, 4}, {1, 3, 4} }
}

/-- completeness of the goodList enumeration. --/
theorem good_complete : ∀ F ∈ tri.powersetCard 4, isGood F → F ∈ goodList := by decide

/-- completeness: star-type non-pairstar 4-families are exactly orbit4List. --/
theorem orbit4_complete : ∀ F ∈ tri.powersetCard 4, F.card = 4 → isStar4 F → ¬ isPairstar F → F ∈ orbit4List := by decide

/-- THE KILL (orbit4 x orbit4): any two star-type families share a triple. --/
theorem orbit4_inter : ∀ F1 ∈ orbit4List, ∀ F2 ∈ orbit4List, (F1 ∩ F2).card ≠ 0 := by decide

/-- packaged for the no_442 splice. --/
theorem orbit4_not_disjoint {F1 F2 : Finset (Finset (Fin 5))}
    (h1 : F1 ⊆ tri) (h2 : F2 ⊆ tri)
    (hc1 : F1.card = 4) (hc2 : F2.card = 4)
    (s1 : isStar4 F1) (s2 : isStar4 F2)
    (np1 : ¬ isPairstar F1) (np2 : ¬ isPairstar F2) : (F1 ∩ F2).card ≠ 0 :=
  orbit4_inter F1 (orbit4_complete F1 (Finset.mem_powersetCard.mpr ⟨h1, hc1⟩) hc1 s1 np1)
    F2 (orbit4_complete F2 (Finset.mem_powersetCard.mpr ⟨h2, hc2⟩) hc2 s2 np2)

end OMA.T360
