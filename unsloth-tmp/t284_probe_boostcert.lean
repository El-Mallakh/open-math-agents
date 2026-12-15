import Mathlib

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

-- t284 probe: kernel feasibility of the H1 (density-kill) certificate fragments.
-- Constants GENERATED programmatically from the banked proof file (no hand
-- transcription). Pattern mirrors the banked omega98_large_cap_cert_B14 certificate
-- (List.prod defs + decide +kernel @ maxRecDepth 8000, RC=0 empty log at t281).

def smallPrimes97 : List ℕ :=
  [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,
   137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,
   263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,
   401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541]

-- clause q=7: |Wq| = 15; head certificate q*prod(w-1) >= (q-1)*prod(w)
def Wq7 : List ℕ := smallPrimes97.filter (fun w => 7 < w ∧ w % 7 = 1)
example : 7 * (Wq7.map (· - 1)).prod ≥ 6 * Wq7.prod := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- clause q=11: |Wq| = 9; head certificate q*prod(w-1) >= (q-1)*prod(w)
def Wq11 : List ℕ := smallPrimes97.filter (fun w => 11 < w ∧ w % 11 = 1)
example : 11 * (Wq11.map (· - 1)).prod ≥ 10 * Wq11.prod := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- clause q=13: |Wq| = 7; head certificate q*prod(w-1) >= (q-1)*prod(w)
def Wq13 : List ℕ := smallPrimes97.filter (fun w => 13 < w ∧ w % 13 = 1)
example : 13 * (Wq13.map (· - 1)).prod ≥ 12 * Wq13.prod := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- clause q=17: |Wq| = 6; head certificate q*prod(w-1) >= (q-1)*prod(w)
def Wq17 : List ℕ := smallPrimes97.filter (fun w => 17 < w ∧ w % 17 = 1)
example : 17 * (Wq17.map (· - 1)).prod ≥ 16 * Wq17.prod := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- clause q=19: |Wq| = 4; head certificate q*prod(w-1) >= (q-1)*prod(w)
def Wq19 : List ℕ := smallPrimes97.filter (fun w => 19 < w ∧ w % 19 = 1)
example : 19 * (Wq19.map (· - 1)).prod ≥ 18 * Wq19.prod := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- clause q=31: |Wq| = 2; head certificate q*prod(w-1) >= (q-1)*prod(w)
def Wq31 : List ℕ := smallPrimes97.filter (fun w => 31 < w ∧ w % 31 = 1)
example : 31 * (Wq31.map (· - 1)).prod ≥ 30 * Wq31.prod := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- clause q=37: |Wq| = 2; head certificate q*prod(w-1) >= (q-1)*prod(w)
def Wq37 : List ℕ := smallPrimes97.filter (fun w => 37 < w ∧ w % 37 = 1)
example : 37 * (Wq37.map (· - 1)).prod ≥ 36 * Wq37.prod := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- clause q=41: |Wq| = 1; head certificate q*prod(w-1) >= (q-1)*prod(w)
def Wq41 : List ℕ := smallPrimes97.filter (fun w => 41 < w ∧ w % 41 = 1)
example : 41 * (Wq41.map (· - 1)).prod ≥ 40 * Wq41.prod := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- clause q=47: |Wq| = 1; head certificate q*prod(w-1) >= (q-1)*prod(w)
def Wq47 : List ℕ := smallPrimes97.filter (fun w => 47 < w ∧ w % 47 = 1)
example : 47 * (Wq47.map (· - 1)).prod ≥ 46 * Wq47.prod := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- clause q=61: |Wq| = 1; head certificate q*prod(w-1) >= (q-1)*prod(w)
def Wq61 : List ℕ := smallPrimes97.filter (fun w => 61 < w ∧ w % 61 = 1)
example : 61 * (Wq61.map (· - 1)).prod ≥ 60 * Wq61.prod := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- clause q=73: |Wq| = 2; head certificate q*prod(w-1) >= (q-1)*prod(w)
def Wq73 : List ℕ := smallPrimes97.filter (fun w => 73 < w ∧ w % 73 = 1)
example : 73 * (Wq73.map (· - 1)).prod ≥ 72 * Wq73.prod := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- clause q=97: |Wq| = 1; head certificate q*prod(w-1) >= (q-1)*prod(w)
def Wq97 : List ℕ := smallPrimes97.filter (fun w => 97 < w ∧ w % 97 = 1)
example : 97 * (Wq97.map (· - 1)).prod ≥ 96 * Wq97.prod := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- clause q=173: |Wq| = 1; head certificate q*prod(w-1) >= (q-1)*prod(w)
def Wq173 : List ℕ := smallPrimes97.filter (fun w => 173 < w ∧ w % 173 = 1)
example : 173 * (Wq173.map (· - 1)).prod ≥ 172 * Wq173.prod := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- clause q=179: |Wq| = 1; head certificate q*prod(w-1) >= (q-1)*prod(w)
def Wq179 : List ℕ := smallPrimes97.filter (fun w => 179 < w ∧ w % 179 = 1)
example : 179 * (Wq179.map (· - 1)).prod ≥ 178 * Wq179.prod := by
  set_option maxRecDepth 8000 in
  decide +kernel

-- CHECK2 pattern: heads disjoint from witness sets (sample of the 14x14 grid)
example : ¬ (7 ∈ smallPrimes97.filter (fun w => 11 < w ∧ w % 11 = 1)) := by decide
example : ¬ (13 ∈ smallPrimes97.filter (fun w => 7 < w ∧ w % 7 = 1)) := by decide
example : ¬ (179 ∈ smallPrimes97.filter (fun w => 7 < w ∧ w % 7 = 1)) := by decide
example : ¬ (97 ∈ smallPrimes97.filter (fun w => 173 < w ∧ w % 173 = 1)) := by decide

-- CHECK3: boost(U) == B14N/B14D EXACTLY (U = the distinct union of all 14 Wq,
-- |U| = 49; cross-multiplied Nat equality; product digits = 228)
def B14N : ℕ := 471230813760619885453501775257965447882635054850903863301307934634387523521171074144005859847949768769601759280727
def B14D : ℕ := 333560424624207038127079647292799971598673868000007895822582186811693170844440590528580051819737288540160000000000
def UList : List ℕ :=
  [23,29,43,53,67,71,79,83,89,103,113,127,131,137,149,157,191,197,199,211,223,229,239,281,283,
   293,307,311,313,331,337,347,353,359,367,373,379,389,397,409,419,421,439,443,449,457,463,491,
   521]
example : B14D * UList.prod = B14N * (UList.map (· - 1)).prod := by
  set_option maxRecDepth 8000 in
  decide +kernel
