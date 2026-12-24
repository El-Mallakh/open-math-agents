/- t57 GENERATED (gen_gate_assembly_t57.py): the ALL-SMALL kill for rigid_kill_m.
   Upper: certificate duality (h1_dual_mass, wire tail t56) over the rankOf image
   of m.primeFactors; per-prime log bound via the 32 named index masters (t57/v2;
   W(i) = U_i exact, verified over all 101325 nodes). Lower: log(m/phi(m))
   = log(12m/(5m+1)) >= log(12*323323/1616616) > Btilde (forced weight;
   omega >= 96 x factors >= 7 give m >= 7^96). Completeness + table/list lineage
   via 16 bounded decide lemmas each (chunked access, no scans).
   m-world l1/l5 bodies re-emitted from proofs/oeis-a254576.R1.H1.R1.H2.R1.H1.R1.H2.lean. -/

import Mathlib
import bridge_split_c0_s0_t276
import bridge_split_c0_s1_t276
import bridge_split_c0_s2_t276
import bridge_split_c0_s3_t276
import bridge_split_c0_s4_t276
import bridge_split_c0_s5_t276
import bridge_split_c0_s6_t276
import bridge_split_c0_s7_t276
import bridge_split_c1_s0_t276
import bridge_split_c1_s1_t276
import bridge_split_c1_s2_t276
import bridge_split_c1_s3_t276
import bridge_split_c1_s4_t276
import bridge_split_c1_s5_t276
import bridge_split_c1_s6_t276
import bridge_split_c1_s7_t276
import bridge_split_c2_s0_t276
import bridge_split_c2_s1_t276
import bridge_split_c2_s2_t276
import bridge_split_c2_s3_t276
import bridge_split_c2_s4_t276
import bridge_split_c2_s5_t276
import bridge_split_c2_s6_t276
import bridge_split_c2_s7_t276
import bridge_split_c3_s0_t276
import bridge_split_c3_s1_t276
import bridge_split_c3_s2_t276
import bridge_split_c3_s3_t276
import bridge_split_c3_s4_t276
import bridge_split_c3_s5_t276
import bridge_split_c3_s6_t276
import bridge_split_c3_s7_t276
import bridge_split_c4_s0_t276
import bridge_split_c4_s1_t276
import bridge_split_c4_s2_t276
import bridge_split_c4_s3_t276
import bridge_split_c4_s4_t276
import bridge_split_c4_s5_t276
import bridge_split_c4_s6_t276
import bridge_split_c4_s7_t276
import bridge_split_c5_s0_t276
import bridge_split_c5_s1_t276
import bridge_split_c5_s2_t276
import bridge_split_c5_s3_t276
import bridge_split_c5_s4_t276
import bridge_split_c5_s5_t276
import bridge_split_c5_s6_t276
import bridge_split_c5_s7_t276
import bridge_split_c6_s0_t276
import bridge_split_c6_s1_t276
import bridge_split_c6_s2_t276
import bridge_split_c6_s3_t276
import bridge_split_c6_s4_t276
import bridge_split_c6_s5_t276
import bridge_split_c6_s6_t276
import bridge_split_c6_s7_t276
import bridge_split_c7_s0_t276
import bridge_split_c7_s1_t276
import bridge_split_c7_s2_t276
import bridge_split_c7_s3_t276
import bridge_split_c7_s4_t276
import bridge_split_c7_s5_t276
import bridge_split_c7_s6_t276
import bridge_split_c7_s7_t276
import bridge_split_c8_s0_t276
import bridge_split_c8_s1_t276
import bridge_split_c8_s2_t276
import bridge_split_c8_s3_t276
import bridge_split_c8_s4_t276
import bridge_split_c8_s5_t276
import bridge_split_c8_s6_t276
import bridge_split_c8_s7_t276
import bridge_split_c9_s0_t276
import bridge_split_c9_s1_t276
import bridge_split_c9_s2_t276
import bridge_split_c9_s3_t276
import bridge_split_c9_s4_t276
import bridge_split_c9_s5_t276
import bridge_split_c9_s6_t276
import bridge_split_c9_s7_t276
import bridge_split_c10_s0_t276
import bridge_split_c10_s1_t276
import bridge_split_c10_s2_t276
import bridge_split_c10_s3_t276
import bridge_split_c10_s4_t276
import bridge_split_c10_s5_t276
import bridge_split_c10_s6_t276
import bridge_split_c10_s7_t276
import bridge_split_c11_s0_t276
import bridge_split_c11_s1_t276
import bridge_split_c11_s2_t276
import bridge_split_c11_s3_t276
import bridge_split_c11_s4_t276
import bridge_split_c11_s5_t276
import bridge_split_c11_s6_t276
import bridge_split_c11_s7_t276
import bridge_split_c12_s0_t276
import bridge_split_c12_s1_t276
import bridge_split_c12_s2_t276
import bridge_split_c12_s3_t276
import bridge_split_c12_s4_t276
import bridge_split_c12_s5_t276
import bridge_split_c12_s6_t276
import bridge_split_c12_s7_t276
import bridge_split_c13_s0_t276
import bridge_split_c13_s1_t276
import bridge_split_c13_s2_t276
import bridge_split_c13_s3_t276
import bridge_split_c13_s4_t276
import bridge_split_c13_s5_t276
import bridge_split_c13_s6_t276
import bridge_split_c13_s7_t276
import bridge_split_c14_s0_t276
import bridge_split_c14_s1_t276
import bridge_split_c14_s2_t276
import bridge_split_c14_s3_t276
import bridge_split_c14_s4_t276
import bridge_split_c14_s5_t276
import bridge_split_c14_s6_t276
import bridge_split_c14_s7_t276
import bridge_split_c15_s0_t276
import bridge_split_c15_s1_t276
import bridge_split_c15_s2_t276
import bridge_split_c15_s3_t276
import bridge_split_c15_s4_t276
import bridge_split_c15_s5_t276
import bridge_split_c15_s6_t276
import bridge_split_c15_s7_t276
import bridge_split_c16_s0_t276
import bridge_split_c16_s1_t276
import bridge_split_c16_s2_t276
import bridge_split_c16_s3_t276
import bridge_split_c16_s4_t276
import bridge_split_c16_s5_t276
import bridge_split_c16_s6_t276
import bridge_split_c16_s7_t276
import bridge_split_c17_s0_t276
import bridge_split_c17_s1_t276
import bridge_split_c17_s2_t276
import bridge_split_c17_s3_t276
import bridge_split_c17_s4_t276
import bridge_split_c17_s5_t276
import bridge_split_c17_s6_t276
import bridge_split_c17_s7_t276
import bridge_split_c18_s0_t276
import bridge_split_c18_s1_t276
import bridge_split_c18_s2_t276
import bridge_split_c18_s3_t276
import bridge_split_c18_s4_t276
import bridge_split_c18_s5_t276
import bridge_split_c18_s6_t276
import bridge_split_c18_s7_t276
import bridge_split_c19_s0_t276
import bridge_split_c19_s1_t276
import bridge_split_c19_s2_t276
import bridge_split_c19_s3_t276
import bridge_split_c19_s4_t276
import bridge_split_c19_s5_t276
import bridge_split_c19_s6_t276
import bridge_split_c19_s7_t276
import bridge_split_c20_s0_t276
import bridge_split_c20_s1_t276
import bridge_split_c20_s2_t276
import bridge_split_c20_s3_t276
import bridge_split_c20_s4_t276
import bridge_split_c20_s5_t276
import bridge_split_c20_s6_t276
import bridge_split_c20_s7_t276
import bridge_split_c21_s0_t276
import bridge_split_c21_s1_t276
import bridge_split_c21_s2_t276
import bridge_split_c21_s3_t276
import bridge_split_c21_s4_t276
import bridge_split_c21_s5_t276
import bridge_split_c21_s6_t276
import bridge_split_c21_s7_t276
import bridge_split_c22_s0_t276
import bridge_split_c22_s1_t276
import bridge_split_c22_s2_t276
import bridge_split_c22_s3_t276
import bridge_split_c22_s4_t276
import bridge_split_c22_s5_t276
import bridge_split_c22_s6_t276
import bridge_split_c22_s7_t276
import bridge_split_c23_s0_t276
import bridge_split_c23_s1_t276
import bridge_split_c23_s2_t276
import bridge_split_c23_s3_t276
import bridge_split_c23_s4_t276
import bridge_split_c23_s5_t276
import bridge_split_c23_s6_t276
import bridge_split_c23_s7_t276
import bridge_split_c24_s0_t276
import bridge_split_c24_s1_t276
import bridge_split_c24_s2_t276
import bridge_split_c24_s3_t276
import bridge_split_c24_s4_t276
import bridge_split_c24_s5_t276
import bridge_split_c24_s6_t276
import bridge_split_c24_s7_t276
import bridge_split_c25_s0_t276
import bridge_split_c25_s1_t276
import bridge_split_c25_s2_t276
import bridge_split_c25_s3_t276
import bridge_split_c25_s4_t276
import bridge_split_c25_s5_t276
import bridge_split_c25_s6_t276
import bridge_split_c25_s7_t276
import bridge_split_c26_s0_t276
import bridge_split_c26_s1_t276
import bridge_split_c26_s2_t276
import bridge_split_c26_s3_t276
import bridge_split_c26_s4_t276
import bridge_split_c26_s5_t276
import bridge_split_c26_s6_t276
import bridge_split_c26_s7_t276
import bridge_split_c27_s0_t276
import bridge_split_c27_s1_t276
import bridge_split_c27_s2_t276
import bridge_split_c27_s3_t276
import bridge_split_c27_s4_t276
import bridge_split_c27_s5_t276
import bridge_split_c27_s6_t276
import bridge_split_c27_s7_t276
import bridge_split_c28_s0_t276
import bridge_split_c28_s1_t276
import bridge_split_c28_s2_t276
import bridge_split_c28_s3_t276
import bridge_split_c28_s4_t276
import bridge_split_c28_s5_t276
import bridge_split_c28_s6_t276
import bridge_split_c28_s7_t276
import bridge_split_c29_s0_t276
import bridge_split_c29_s1_t276
import bridge_split_c29_s2_t276
import bridge_split_c29_s3_t276
import bridge_split_c29_s4_t276
import bridge_split_c29_s5_t276
import bridge_split_c29_s6_t276
import bridge_split_c29_s7_t276
import bridge_split_c30_s0_t276
import bridge_split_c30_s1_t276
import bridge_split_c30_s2_t276
import bridge_split_c30_s3_t276
import bridge_split_c30_s4_t276
import bridge_split_c30_s5_t276
import bridge_split_c30_s6_t276
import bridge_split_c30_s7_t276
import bridge_split_c31_s0_t276
import bridge_split_c31_s1_t276
import bridge_split_c31_s2_t276
import bridge_split_c31_s3_t276
import bridge_split_c31_s4_t276
import bridge_split_c31_s5_t276
import bridge_split_c31_s6_t276
import bridge_split_c31_s7_t276
import table_info_t75_c0
import table_info_t75_c1
import table_info_t75_c2
import table_info_t75_c3
import table_info_t75_c4
import table_info_t75_c5
import table_info_t75_c6
import table_info_t75_c7
import table_primes_t75
import h1_wire_tail_t56

namespace OMA.GateKillT57
open OMA.A254576WireTailT56

/-- chunked admissible-prime list: imported shard module (198 blocks of <= 512). -/
def plistAt (r : ℕ) : ℕ :=
  ((OMA.TablePrimesT75.blocks.getD (r / 512) []).getD (r % 512) 0)

/-- info table chunks (offset 2000000): e < 2000000 = node index (e = 2000000-(r+1)); e = 2000000 is q % 5 = 1; e = 2000000+k, k >= 2, is composite spf k. -/
/-- assembled from the 8 imported table shards (t76). -/
def infoChunks : List (List ℕ) :=
  OMA.TableInfoT75C0.blocks ++ OMA.TableInfoT75C1.blocks ++ OMA.TableInfoT75C2.blocks ++
  OMA.TableInfoT75C3.blocks ++ OMA.TableInfoT75C4.blocks ++ OMA.TableInfoT75C5.blocks ++
  OMA.TableInfoT75C6.blocks ++ OMA.TableInfoT75C7.blocks

def infoAt (q : ℕ) : ℕ :=
  ((infoChunks.getD ((q - 7) / 512) []).getD ((q - 7) % 512) 7)

def rankOf (q : ℕ) : ℕ := 2000000 - infoAt q - 1

/-- completeness on [7,112507): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_0 : ∀ j < 112500,
    let e := infoAt (j + 7); e < 2000000 ∨ (j + 7) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 7 ∧ e - 2000000 ∣ j + 7) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_0 : ∀ j < 112500,
    let e := infoAt (j + 7); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 7) := by
  decide

/-- completeness on [112507,225007): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_1 : ∀ j < 112500,
    let e := infoAt (j + 112507); e < 2000000 ∨ (j + 112507) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 112507 ∧ e - 2000000 ∣ j + 112507) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_1 : ∀ j < 112500,
    let e := infoAt (j + 112507); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 112507) := by
  decide

/-- completeness on [225007,337507): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_2 : ∀ j < 112500,
    let e := infoAt (j + 225007); e < 2000000 ∨ (j + 225007) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 225007 ∧ e - 2000000 ∣ j + 225007) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_2 : ∀ j < 112500,
    let e := infoAt (j + 225007); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 225007) := by
  decide

/-- completeness on [337507,450007): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_3 : ∀ j < 112500,
    let e := infoAt (j + 337507); e < 2000000 ∨ (j + 337507) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 337507 ∧ e - 2000000 ∣ j + 337507) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_3 : ∀ j < 112500,
    let e := infoAt (j + 337507); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 337507) := by
  decide

/-- completeness on [450007,562507): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_4 : ∀ j < 112500,
    let e := infoAt (j + 450007); e < 2000000 ∨ (j + 450007) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 450007 ∧ e - 2000000 ∣ j + 450007) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_4 : ∀ j < 112500,
    let e := infoAt (j + 450007); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 450007) := by
  decide

/-- completeness on [562507,675007): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_5 : ∀ j < 112500,
    let e := infoAt (j + 562507); e < 2000000 ∨ (j + 562507) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 562507 ∧ e - 2000000 ∣ j + 562507) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_5 : ∀ j < 112500,
    let e := infoAt (j + 562507); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 562507) := by
  decide

/-- completeness on [675007,787507): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_6 : ∀ j < 112500,
    let e := infoAt (j + 675007); e < 2000000 ∨ (j + 675007) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 675007 ∧ e - 2000000 ∣ j + 675007) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_6 : ∀ j < 112500,
    let e := infoAt (j + 675007); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 675007) := by
  decide

/-- completeness on [787507,900007): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_7 : ∀ j < 112500,
    let e := infoAt (j + 787507); e < 2000000 ∨ (j + 787507) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 787507 ∧ e - 2000000 ∣ j + 787507) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_7 : ∀ j < 112500,
    let e := infoAt (j + 787507); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 787507) := by
  decide

/-- completeness on [900007,1012507): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_8 : ∀ j < 112500,
    let e := infoAt (j + 900007); e < 2000000 ∨ (j + 900007) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 900007 ∧ e - 2000000 ∣ j + 900007) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_8 : ∀ j < 112500,
    let e := infoAt (j + 900007); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 900007) := by
  decide

/-- completeness on [1012507,1125007): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_9 : ∀ j < 112500,
    let e := infoAt (j + 1012507); e < 2000000 ∨ (j + 1012507) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 1012507 ∧ e - 2000000 ∣ j + 1012507) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_9 : ∀ j < 112500,
    let e := infoAt (j + 1012507); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 1012507) := by
  decide

/-- completeness on [1125007,1237507): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_10 : ∀ j < 112500,
    let e := infoAt (j + 1125007); e < 2000000 ∨ (j + 1125007) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 1125007 ∧ e - 2000000 ∣ j + 1125007) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_10 : ∀ j < 112500,
    let e := infoAt (j + 1125007); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 1125007) := by
  decide

/-- completeness on [1237507,1350007): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_11 : ∀ j < 112500,
    let e := infoAt (j + 1237507); e < 2000000 ∨ (j + 1237507) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 1237507 ∧ e - 2000000 ∣ j + 1237507) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_11 : ∀ j < 112500,
    let e := infoAt (j + 1237507); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 1237507) := by
  decide

/-- completeness on [1350007,1462507): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_12 : ∀ j < 112500,
    let e := infoAt (j + 1350007); e < 2000000 ∨ (j + 1350007) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 1350007 ∧ e - 2000000 ∣ j + 1350007) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_12 : ∀ j < 112500,
    let e := infoAt (j + 1350007); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 1350007) := by
  decide

/-- completeness on [1462507,1575007): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_13 : ∀ j < 112500,
    let e := infoAt (j + 1462507); e < 2000000 ∨ (j + 1462507) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 1462507 ∧ e - 2000000 ∣ j + 1462507) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_13 : ∀ j < 112500,
    let e := infoAt (j + 1462507); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 1462507) := by
  decide

/-- completeness on [1575007,1687507): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_14 : ∀ j < 112500,
    let e := infoAt (j + 1575007); e < 2000000 ∨ (j + 1575007) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 1575007 ∧ e - 2000000 ∣ j + 1575007) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_14 : ∀ j < 112500,
    let e := infoAt (j + 1575007); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 1575007) := by
  decide

/-- completeness on [1687507,1800000): in-list OR 1 mod 5 OR composite w/ spf. -/
theorem comp_15 : ∀ j < 112493,
    let e := infoAt (j + 1687507); e < 2000000 ∨ (j + 1687507) % 5 = 1
      ∨ (2000002 ≤ e ∧ e - 2000000 < j + 1687507 ∧ e - 2000000 ∣ j + 1687507) := by
  decide

/-- table/list lineage on the same range: e < 2000000 gives the node index + prime. -/
theorem corr_15 : ∀ j < 112493,
    let e := infoAt (j + 1687507); e < 2000000 → (2000000 - e - 1 < 101325 ∧ plistAt (2000000 - e - 1) = j + 1687507) := by
  decide

/-- sub-chunk 0/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c0_s0 : ∀ i < 400,
    OMA.SplitC0S0.qslices.getD i 0 = plistAt (0 + i) := by
  decide

/-- sub-chunk 0/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c0_s0 : ∀ i < 400,
    W (0 + i) = (OMA.SplitC0S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 0/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c0_s1 : ∀ i < 400,
    OMA.SplitC0S1.qslices.getD i 0 = plistAt (400 + i) := by
  decide

/-- sub-chunk 0/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c0_s1 : ∀ i < 400,
    W (400 + i) = (OMA.SplitC0S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 0/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c0_s2 : ∀ i < 400,
    OMA.SplitC0S2.qslices.getD i 0 = plistAt (800 + i) := by
  decide

/-- sub-chunk 0/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c0_s2 : ∀ i < 400,
    W (800 + i) = (OMA.SplitC0S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 0/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c0_s3 : ∀ i < 400,
    OMA.SplitC0S3.qslices.getD i 0 = plistAt (1200 + i) := by
  decide

/-- sub-chunk 0/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c0_s3 : ∀ i < 400,
    W (1200 + i) = (OMA.SplitC0S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 0/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c0_s4 : ∀ i < 400,
    OMA.SplitC0S4.qslices.getD i 0 = plistAt (1600 + i) := by
  decide

/-- sub-chunk 0/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c0_s4 : ∀ i < 400,
    W (1600 + i) = (OMA.SplitC0S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 0/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c0_s5 : ∀ i < 400,
    OMA.SplitC0S5.qslices.getD i 0 = plistAt (2000 + i) := by
  decide

/-- sub-chunk 0/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c0_s5 : ∀ i < 400,
    W (2000 + i) = (OMA.SplitC0S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 0/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c0_s6 : ∀ i < 400,
    OMA.SplitC0S6.qslices.getD i 0 = plistAt (2400 + i) := by
  decide

/-- sub-chunk 0/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c0_s6 : ∀ i < 400,
    W (2400 + i) = (OMA.SplitC0S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 0/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c0_s7 : ∀ i < 367,
    OMA.SplitC0S7.qslices.getD i 0 = plistAt (2800 + i) := by
  decide

/-- sub-chunk 0/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c0_s7 : ∀ i < 367,
    W (2800 + i) = (OMA.SplitC0S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 1/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c1_s0 : ∀ i < 400,
    OMA.SplitC1S0.qslices.getD i 0 = plistAt (3167 + i) := by
  decide

/-- sub-chunk 1/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c1_s0 : ∀ i < 400,
    W (3167 + i) = (OMA.SplitC1S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 1/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c1_s1 : ∀ i < 400,
    OMA.SplitC1S1.qslices.getD i 0 = plistAt (3567 + i) := by
  decide

/-- sub-chunk 1/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c1_s1 : ∀ i < 400,
    W (3567 + i) = (OMA.SplitC1S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 1/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c1_s2 : ∀ i < 400,
    OMA.SplitC1S2.qslices.getD i 0 = plistAt (3967 + i) := by
  decide

/-- sub-chunk 1/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c1_s2 : ∀ i < 400,
    W (3967 + i) = (OMA.SplitC1S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 1/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c1_s3 : ∀ i < 400,
    OMA.SplitC1S3.qslices.getD i 0 = plistAt (4367 + i) := by
  decide

/-- sub-chunk 1/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c1_s3 : ∀ i < 400,
    W (4367 + i) = (OMA.SplitC1S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 1/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c1_s4 : ∀ i < 400,
    OMA.SplitC1S4.qslices.getD i 0 = plistAt (4767 + i) := by
  decide

/-- sub-chunk 1/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c1_s4 : ∀ i < 400,
    W (4767 + i) = (OMA.SplitC1S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 1/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c1_s5 : ∀ i < 400,
    OMA.SplitC1S5.qslices.getD i 0 = plistAt (5167 + i) := by
  decide

/-- sub-chunk 1/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c1_s5 : ∀ i < 400,
    W (5167 + i) = (OMA.SplitC1S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 1/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c1_s6 : ∀ i < 400,
    OMA.SplitC1S6.qslices.getD i 0 = plistAt (5567 + i) := by
  decide

/-- sub-chunk 1/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c1_s6 : ∀ i < 400,
    W (5567 + i) = (OMA.SplitC1S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 1/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c1_s7 : ∀ i < 367,
    OMA.SplitC1S7.qslices.getD i 0 = plistAt (5967 + i) := by
  decide

/-- sub-chunk 1/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c1_s7 : ∀ i < 367,
    W (5967 + i) = (OMA.SplitC1S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 2/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c2_s0 : ∀ i < 400,
    OMA.SplitC2S0.qslices.getD i 0 = plistAt (6334 + i) := by
  decide

/-- sub-chunk 2/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c2_s0 : ∀ i < 400,
    W (6334 + i) = (OMA.SplitC2S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 2/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c2_s1 : ∀ i < 400,
    OMA.SplitC2S1.qslices.getD i 0 = plistAt (6734 + i) := by
  decide

/-- sub-chunk 2/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c2_s1 : ∀ i < 400,
    W (6734 + i) = (OMA.SplitC2S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 2/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c2_s2 : ∀ i < 400,
    OMA.SplitC2S2.qslices.getD i 0 = plistAt (7134 + i) := by
  decide

/-- sub-chunk 2/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c2_s2 : ∀ i < 400,
    W (7134 + i) = (OMA.SplitC2S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 2/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c2_s3 : ∀ i < 400,
    OMA.SplitC2S3.qslices.getD i 0 = plistAt (7534 + i) := by
  decide

/-- sub-chunk 2/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c2_s3 : ∀ i < 400,
    W (7534 + i) = (OMA.SplitC2S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 2/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c2_s4 : ∀ i < 400,
    OMA.SplitC2S4.qslices.getD i 0 = plistAt (7934 + i) := by
  decide

/-- sub-chunk 2/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c2_s4 : ∀ i < 400,
    W (7934 + i) = (OMA.SplitC2S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 2/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c2_s5 : ∀ i < 400,
    OMA.SplitC2S5.qslices.getD i 0 = plistAt (8334 + i) := by
  decide

/-- sub-chunk 2/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c2_s5 : ∀ i < 400,
    W (8334 + i) = (OMA.SplitC2S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 2/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c2_s6 : ∀ i < 400,
    OMA.SplitC2S6.qslices.getD i 0 = plistAt (8734 + i) := by
  decide

/-- sub-chunk 2/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c2_s6 : ∀ i < 400,
    W (8734 + i) = (OMA.SplitC2S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 2/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c2_s7 : ∀ i < 367,
    OMA.SplitC2S7.qslices.getD i 0 = plistAt (9134 + i) := by
  decide

/-- sub-chunk 2/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c2_s7 : ∀ i < 367,
    W (9134 + i) = (OMA.SplitC2S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 3/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c3_s0 : ∀ i < 400,
    OMA.SplitC3S0.qslices.getD i 0 = plistAt (9501 + i) := by
  decide

/-- sub-chunk 3/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c3_s0 : ∀ i < 400,
    W (9501 + i) = (OMA.SplitC3S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 3/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c3_s1 : ∀ i < 400,
    OMA.SplitC3S1.qslices.getD i 0 = plistAt (9901 + i) := by
  decide

/-- sub-chunk 3/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c3_s1 : ∀ i < 400,
    W (9901 + i) = (OMA.SplitC3S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 3/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c3_s2 : ∀ i < 400,
    OMA.SplitC3S2.qslices.getD i 0 = plistAt (10301 + i) := by
  decide

/-- sub-chunk 3/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c3_s2 : ∀ i < 400,
    W (10301 + i) = (OMA.SplitC3S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 3/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c3_s3 : ∀ i < 400,
    OMA.SplitC3S3.qslices.getD i 0 = plistAt (10701 + i) := by
  decide

/-- sub-chunk 3/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c3_s3 : ∀ i < 400,
    W (10701 + i) = (OMA.SplitC3S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 3/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c3_s4 : ∀ i < 400,
    OMA.SplitC3S4.qslices.getD i 0 = plistAt (11101 + i) := by
  decide

/-- sub-chunk 3/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c3_s4 : ∀ i < 400,
    W (11101 + i) = (OMA.SplitC3S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 3/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c3_s5 : ∀ i < 400,
    OMA.SplitC3S5.qslices.getD i 0 = plistAt (11501 + i) := by
  decide

/-- sub-chunk 3/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c3_s5 : ∀ i < 400,
    W (11501 + i) = (OMA.SplitC3S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 3/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c3_s6 : ∀ i < 400,
    OMA.SplitC3S6.qslices.getD i 0 = plistAt (11901 + i) := by
  decide

/-- sub-chunk 3/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c3_s6 : ∀ i < 400,
    W (11901 + i) = (OMA.SplitC3S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 3/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c3_s7 : ∀ i < 367,
    OMA.SplitC3S7.qslices.getD i 0 = plistAt (12301 + i) := by
  decide

/-- sub-chunk 3/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c3_s7 : ∀ i < 367,
    W (12301 + i) = (OMA.SplitC3S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 4/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c4_s0 : ∀ i < 400,
    OMA.SplitC4S0.qslices.getD i 0 = plistAt (12668 + i) := by
  decide

/-- sub-chunk 4/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c4_s0 : ∀ i < 400,
    W (12668 + i) = (OMA.SplitC4S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 4/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c4_s1 : ∀ i < 400,
    OMA.SplitC4S1.qslices.getD i 0 = plistAt (13068 + i) := by
  decide

/-- sub-chunk 4/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c4_s1 : ∀ i < 400,
    W (13068 + i) = (OMA.SplitC4S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 4/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c4_s2 : ∀ i < 400,
    OMA.SplitC4S2.qslices.getD i 0 = plistAt (13468 + i) := by
  decide

/-- sub-chunk 4/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c4_s2 : ∀ i < 400,
    W (13468 + i) = (OMA.SplitC4S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 4/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c4_s3 : ∀ i < 400,
    OMA.SplitC4S3.qslices.getD i 0 = plistAt (13868 + i) := by
  decide

/-- sub-chunk 4/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c4_s3 : ∀ i < 400,
    W (13868 + i) = (OMA.SplitC4S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 4/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c4_s4 : ∀ i < 400,
    OMA.SplitC4S4.qslices.getD i 0 = plistAt (14268 + i) := by
  decide

/-- sub-chunk 4/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c4_s4 : ∀ i < 400,
    W (14268 + i) = (OMA.SplitC4S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 4/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c4_s5 : ∀ i < 400,
    OMA.SplitC4S5.qslices.getD i 0 = plistAt (14668 + i) := by
  decide

/-- sub-chunk 4/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c4_s5 : ∀ i < 400,
    W (14668 + i) = (OMA.SplitC4S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 4/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c4_s6 : ∀ i < 400,
    OMA.SplitC4S6.qslices.getD i 0 = plistAt (15068 + i) := by
  decide

/-- sub-chunk 4/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c4_s6 : ∀ i < 400,
    W (15068 + i) = (OMA.SplitC4S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 4/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c4_s7 : ∀ i < 367,
    OMA.SplitC4S7.qslices.getD i 0 = plistAt (15468 + i) := by
  decide

/-- sub-chunk 4/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c4_s7 : ∀ i < 367,
    W (15468 + i) = (OMA.SplitC4S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 5/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c5_s0 : ∀ i < 400,
    OMA.SplitC5S0.qslices.getD i 0 = plistAt (15835 + i) := by
  decide

/-- sub-chunk 5/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c5_s0 : ∀ i < 400,
    W (15835 + i) = (OMA.SplitC5S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 5/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c5_s1 : ∀ i < 400,
    OMA.SplitC5S1.qslices.getD i 0 = plistAt (16235 + i) := by
  decide

/-- sub-chunk 5/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c5_s1 : ∀ i < 400,
    W (16235 + i) = (OMA.SplitC5S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 5/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c5_s2 : ∀ i < 400,
    OMA.SplitC5S2.qslices.getD i 0 = plistAt (16635 + i) := by
  decide

/-- sub-chunk 5/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c5_s2 : ∀ i < 400,
    W (16635 + i) = (OMA.SplitC5S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 5/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c5_s3 : ∀ i < 400,
    OMA.SplitC5S3.qslices.getD i 0 = plistAt (17035 + i) := by
  decide

/-- sub-chunk 5/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c5_s3 : ∀ i < 400,
    W (17035 + i) = (OMA.SplitC5S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 5/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c5_s4 : ∀ i < 400,
    OMA.SplitC5S4.qslices.getD i 0 = plistAt (17435 + i) := by
  decide

/-- sub-chunk 5/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c5_s4 : ∀ i < 400,
    W (17435 + i) = (OMA.SplitC5S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 5/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c5_s5 : ∀ i < 400,
    OMA.SplitC5S5.qslices.getD i 0 = plistAt (17835 + i) := by
  decide

/-- sub-chunk 5/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c5_s5 : ∀ i < 400,
    W (17835 + i) = (OMA.SplitC5S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 5/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c5_s6 : ∀ i < 400,
    OMA.SplitC5S6.qslices.getD i 0 = plistAt (18235 + i) := by
  decide

/-- sub-chunk 5/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c5_s6 : ∀ i < 400,
    W (18235 + i) = (OMA.SplitC5S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 5/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c5_s7 : ∀ i < 367,
    OMA.SplitC5S7.qslices.getD i 0 = plistAt (18635 + i) := by
  decide

/-- sub-chunk 5/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c5_s7 : ∀ i < 367,
    W (18635 + i) = (OMA.SplitC5S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 6/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c6_s0 : ∀ i < 400,
    OMA.SplitC6S0.qslices.getD i 0 = plistAt (19002 + i) := by
  decide

/-- sub-chunk 6/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c6_s0 : ∀ i < 400,
    W (19002 + i) = (OMA.SplitC6S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 6/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c6_s1 : ∀ i < 400,
    OMA.SplitC6S1.qslices.getD i 0 = plistAt (19402 + i) := by
  decide

/-- sub-chunk 6/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c6_s1 : ∀ i < 400,
    W (19402 + i) = (OMA.SplitC6S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 6/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c6_s2 : ∀ i < 400,
    OMA.SplitC6S2.qslices.getD i 0 = plistAt (19802 + i) := by
  decide

/-- sub-chunk 6/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c6_s2 : ∀ i < 400,
    W (19802 + i) = (OMA.SplitC6S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 6/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c6_s3 : ∀ i < 400,
    OMA.SplitC6S3.qslices.getD i 0 = plistAt (20202 + i) := by
  decide

/-- sub-chunk 6/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c6_s3 : ∀ i < 400,
    W (20202 + i) = (OMA.SplitC6S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 6/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c6_s4 : ∀ i < 400,
    OMA.SplitC6S4.qslices.getD i 0 = plistAt (20602 + i) := by
  decide

/-- sub-chunk 6/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c6_s4 : ∀ i < 400,
    W (20602 + i) = (OMA.SplitC6S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 6/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c6_s5 : ∀ i < 400,
    OMA.SplitC6S5.qslices.getD i 0 = plistAt (21002 + i) := by
  decide

/-- sub-chunk 6/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c6_s5 : ∀ i < 400,
    W (21002 + i) = (OMA.SplitC6S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 6/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c6_s6 : ∀ i < 400,
    OMA.SplitC6S6.qslices.getD i 0 = plistAt (21402 + i) := by
  decide

/-- sub-chunk 6/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c6_s6 : ∀ i < 400,
    W (21402 + i) = (OMA.SplitC6S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 6/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c6_s7 : ∀ i < 367,
    OMA.SplitC6S7.qslices.getD i 0 = plistAt (21802 + i) := by
  decide

/-- sub-chunk 6/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c6_s7 : ∀ i < 367,
    W (21802 + i) = (OMA.SplitC6S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 7/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c7_s0 : ∀ i < 400,
    OMA.SplitC7S0.qslices.getD i 0 = plistAt (22169 + i) := by
  decide

/-- sub-chunk 7/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c7_s0 : ∀ i < 400,
    W (22169 + i) = (OMA.SplitC7S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 7/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c7_s1 : ∀ i < 400,
    OMA.SplitC7S1.qslices.getD i 0 = plistAt (22569 + i) := by
  decide

/-- sub-chunk 7/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c7_s1 : ∀ i < 400,
    W (22569 + i) = (OMA.SplitC7S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 7/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c7_s2 : ∀ i < 400,
    OMA.SplitC7S2.qslices.getD i 0 = plistAt (22969 + i) := by
  decide

/-- sub-chunk 7/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c7_s2 : ∀ i < 400,
    W (22969 + i) = (OMA.SplitC7S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 7/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c7_s3 : ∀ i < 400,
    OMA.SplitC7S3.qslices.getD i 0 = plistAt (23369 + i) := by
  decide

/-- sub-chunk 7/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c7_s3 : ∀ i < 400,
    W (23369 + i) = (OMA.SplitC7S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 7/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c7_s4 : ∀ i < 400,
    OMA.SplitC7S4.qslices.getD i 0 = plistAt (23769 + i) := by
  decide

/-- sub-chunk 7/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c7_s4 : ∀ i < 400,
    W (23769 + i) = (OMA.SplitC7S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 7/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c7_s5 : ∀ i < 400,
    OMA.SplitC7S5.qslices.getD i 0 = plistAt (24169 + i) := by
  decide

/-- sub-chunk 7/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c7_s5 : ∀ i < 400,
    W (24169 + i) = (OMA.SplitC7S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 7/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c7_s6 : ∀ i < 400,
    OMA.SplitC7S6.qslices.getD i 0 = plistAt (24569 + i) := by
  decide

/-- sub-chunk 7/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c7_s6 : ∀ i < 400,
    W (24569 + i) = (OMA.SplitC7S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 7/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c7_s7 : ∀ i < 367,
    OMA.SplitC7S7.qslices.getD i 0 = plistAt (24969 + i) := by
  decide

/-- sub-chunk 7/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c7_s7 : ∀ i < 367,
    W (24969 + i) = (OMA.SplitC7S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 8/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c8_s0 : ∀ i < 400,
    OMA.SplitC8S0.qslices.getD i 0 = plistAt (25336 + i) := by
  decide

/-- sub-chunk 8/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c8_s0 : ∀ i < 400,
    W (25336 + i) = (OMA.SplitC8S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 8/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c8_s1 : ∀ i < 400,
    OMA.SplitC8S1.qslices.getD i 0 = plistAt (25736 + i) := by
  decide

/-- sub-chunk 8/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c8_s1 : ∀ i < 400,
    W (25736 + i) = (OMA.SplitC8S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 8/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c8_s2 : ∀ i < 400,
    OMA.SplitC8S2.qslices.getD i 0 = plistAt (26136 + i) := by
  decide

/-- sub-chunk 8/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c8_s2 : ∀ i < 400,
    W (26136 + i) = (OMA.SplitC8S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 8/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c8_s3 : ∀ i < 400,
    OMA.SplitC8S3.qslices.getD i 0 = plistAt (26536 + i) := by
  decide

/-- sub-chunk 8/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c8_s3 : ∀ i < 400,
    W (26536 + i) = (OMA.SplitC8S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 8/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c8_s4 : ∀ i < 400,
    OMA.SplitC8S4.qslices.getD i 0 = plistAt (26936 + i) := by
  decide

/-- sub-chunk 8/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c8_s4 : ∀ i < 400,
    W (26936 + i) = (OMA.SplitC8S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 8/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c8_s5 : ∀ i < 400,
    OMA.SplitC8S5.qslices.getD i 0 = plistAt (27336 + i) := by
  decide

/-- sub-chunk 8/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c8_s5 : ∀ i < 400,
    W (27336 + i) = (OMA.SplitC8S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 8/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c8_s6 : ∀ i < 400,
    OMA.SplitC8S6.qslices.getD i 0 = plistAt (27736 + i) := by
  decide

/-- sub-chunk 8/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c8_s6 : ∀ i < 400,
    W (27736 + i) = (OMA.SplitC8S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 8/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c8_s7 : ∀ i < 367,
    OMA.SplitC8S7.qslices.getD i 0 = plistAt (28136 + i) := by
  decide

/-- sub-chunk 8/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c8_s7 : ∀ i < 367,
    W (28136 + i) = (OMA.SplitC8S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 9/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c9_s0 : ∀ i < 400,
    OMA.SplitC9S0.qslices.getD i 0 = plistAt (28503 + i) := by
  decide

/-- sub-chunk 9/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c9_s0 : ∀ i < 400,
    W (28503 + i) = (OMA.SplitC9S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 9/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c9_s1 : ∀ i < 400,
    OMA.SplitC9S1.qslices.getD i 0 = plistAt (28903 + i) := by
  decide

/-- sub-chunk 9/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c9_s1 : ∀ i < 400,
    W (28903 + i) = (OMA.SplitC9S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 9/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c9_s2 : ∀ i < 400,
    OMA.SplitC9S2.qslices.getD i 0 = plistAt (29303 + i) := by
  decide

/-- sub-chunk 9/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c9_s2 : ∀ i < 400,
    W (29303 + i) = (OMA.SplitC9S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 9/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c9_s3 : ∀ i < 400,
    OMA.SplitC9S3.qslices.getD i 0 = plistAt (29703 + i) := by
  decide

/-- sub-chunk 9/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c9_s3 : ∀ i < 400,
    W (29703 + i) = (OMA.SplitC9S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 9/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c9_s4 : ∀ i < 400,
    OMA.SplitC9S4.qslices.getD i 0 = plistAt (30103 + i) := by
  decide

/-- sub-chunk 9/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c9_s4 : ∀ i < 400,
    W (30103 + i) = (OMA.SplitC9S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 9/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c9_s5 : ∀ i < 400,
    OMA.SplitC9S5.qslices.getD i 0 = plistAt (30503 + i) := by
  decide

/-- sub-chunk 9/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c9_s5 : ∀ i < 400,
    W (30503 + i) = (OMA.SplitC9S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 9/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c9_s6 : ∀ i < 400,
    OMA.SplitC9S6.qslices.getD i 0 = plistAt (30903 + i) := by
  decide

/-- sub-chunk 9/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c9_s6 : ∀ i < 400,
    W (30903 + i) = (OMA.SplitC9S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 9/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c9_s7 : ∀ i < 367,
    OMA.SplitC9S7.qslices.getD i 0 = plistAt (31303 + i) := by
  decide

/-- sub-chunk 9/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c9_s7 : ∀ i < 367,
    W (31303 + i) = (OMA.SplitC9S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 10/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c10_s0 : ∀ i < 400,
    OMA.SplitC10S0.qslices.getD i 0 = plistAt (31670 + i) := by
  decide

/-- sub-chunk 10/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c10_s0 : ∀ i < 400,
    W (31670 + i) = (OMA.SplitC10S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 10/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c10_s1 : ∀ i < 400,
    OMA.SplitC10S1.qslices.getD i 0 = plistAt (32070 + i) := by
  decide

/-- sub-chunk 10/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c10_s1 : ∀ i < 400,
    W (32070 + i) = (OMA.SplitC10S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 10/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c10_s2 : ∀ i < 400,
    OMA.SplitC10S2.qslices.getD i 0 = plistAt (32470 + i) := by
  decide

/-- sub-chunk 10/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c10_s2 : ∀ i < 400,
    W (32470 + i) = (OMA.SplitC10S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 10/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c10_s3 : ∀ i < 400,
    OMA.SplitC10S3.qslices.getD i 0 = plistAt (32870 + i) := by
  decide

/-- sub-chunk 10/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c10_s3 : ∀ i < 400,
    W (32870 + i) = (OMA.SplitC10S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 10/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c10_s4 : ∀ i < 400,
    OMA.SplitC10S4.qslices.getD i 0 = plistAt (33270 + i) := by
  decide

/-- sub-chunk 10/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c10_s4 : ∀ i < 400,
    W (33270 + i) = (OMA.SplitC10S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 10/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c10_s5 : ∀ i < 400,
    OMA.SplitC10S5.qslices.getD i 0 = plistAt (33670 + i) := by
  decide

/-- sub-chunk 10/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c10_s5 : ∀ i < 400,
    W (33670 + i) = (OMA.SplitC10S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 10/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c10_s6 : ∀ i < 400,
    OMA.SplitC10S6.qslices.getD i 0 = plistAt (34070 + i) := by
  decide

/-- sub-chunk 10/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c10_s6 : ∀ i < 400,
    W (34070 + i) = (OMA.SplitC10S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 10/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c10_s7 : ∀ i < 367,
    OMA.SplitC10S7.qslices.getD i 0 = plistAt (34470 + i) := by
  decide

/-- sub-chunk 10/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c10_s7 : ∀ i < 367,
    W (34470 + i) = (OMA.SplitC10S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 11/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c11_s0 : ∀ i < 400,
    OMA.SplitC11S0.qslices.getD i 0 = plistAt (34837 + i) := by
  decide

/-- sub-chunk 11/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c11_s0 : ∀ i < 400,
    W (34837 + i) = (OMA.SplitC11S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 11/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c11_s1 : ∀ i < 400,
    OMA.SplitC11S1.qslices.getD i 0 = plistAt (35237 + i) := by
  decide

/-- sub-chunk 11/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c11_s1 : ∀ i < 400,
    W (35237 + i) = (OMA.SplitC11S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 11/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c11_s2 : ∀ i < 400,
    OMA.SplitC11S2.qslices.getD i 0 = plistAt (35637 + i) := by
  decide

/-- sub-chunk 11/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c11_s2 : ∀ i < 400,
    W (35637 + i) = (OMA.SplitC11S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 11/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c11_s3 : ∀ i < 400,
    OMA.SplitC11S3.qslices.getD i 0 = plistAt (36037 + i) := by
  decide

/-- sub-chunk 11/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c11_s3 : ∀ i < 400,
    W (36037 + i) = (OMA.SplitC11S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 11/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c11_s4 : ∀ i < 400,
    OMA.SplitC11S4.qslices.getD i 0 = plistAt (36437 + i) := by
  decide

/-- sub-chunk 11/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c11_s4 : ∀ i < 400,
    W (36437 + i) = (OMA.SplitC11S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 11/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c11_s5 : ∀ i < 400,
    OMA.SplitC11S5.qslices.getD i 0 = plistAt (36837 + i) := by
  decide

/-- sub-chunk 11/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c11_s5 : ∀ i < 400,
    W (36837 + i) = (OMA.SplitC11S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 11/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c11_s6 : ∀ i < 400,
    OMA.SplitC11S6.qslices.getD i 0 = plistAt (37237 + i) := by
  decide

/-- sub-chunk 11/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c11_s6 : ∀ i < 400,
    W (37237 + i) = (OMA.SplitC11S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 11/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c11_s7 : ∀ i < 367,
    OMA.SplitC11S7.qslices.getD i 0 = plistAt (37637 + i) := by
  decide

/-- sub-chunk 11/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c11_s7 : ∀ i < 367,
    W (37637 + i) = (OMA.SplitC11S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 12/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c12_s0 : ∀ i < 400,
    OMA.SplitC12S0.qslices.getD i 0 = plistAt (38004 + i) := by
  decide

/-- sub-chunk 12/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c12_s0 : ∀ i < 400,
    W (38004 + i) = (OMA.SplitC12S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 12/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c12_s1 : ∀ i < 400,
    OMA.SplitC12S1.qslices.getD i 0 = plistAt (38404 + i) := by
  decide

/-- sub-chunk 12/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c12_s1 : ∀ i < 400,
    W (38404 + i) = (OMA.SplitC12S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 12/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c12_s2 : ∀ i < 400,
    OMA.SplitC12S2.qslices.getD i 0 = plistAt (38804 + i) := by
  decide

/-- sub-chunk 12/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c12_s2 : ∀ i < 400,
    W (38804 + i) = (OMA.SplitC12S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 12/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c12_s3 : ∀ i < 400,
    OMA.SplitC12S3.qslices.getD i 0 = plistAt (39204 + i) := by
  decide

/-- sub-chunk 12/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c12_s3 : ∀ i < 400,
    W (39204 + i) = (OMA.SplitC12S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 12/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c12_s4 : ∀ i < 400,
    OMA.SplitC12S4.qslices.getD i 0 = plistAt (39604 + i) := by
  decide

/-- sub-chunk 12/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c12_s4 : ∀ i < 400,
    W (39604 + i) = (OMA.SplitC12S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 12/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c12_s5 : ∀ i < 400,
    OMA.SplitC12S5.qslices.getD i 0 = plistAt (40004 + i) := by
  decide

/-- sub-chunk 12/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c12_s5 : ∀ i < 400,
    W (40004 + i) = (OMA.SplitC12S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 12/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c12_s6 : ∀ i < 400,
    OMA.SplitC12S6.qslices.getD i 0 = plistAt (40404 + i) := by
  decide

/-- sub-chunk 12/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c12_s6 : ∀ i < 400,
    W (40404 + i) = (OMA.SplitC12S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 12/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c12_s7 : ∀ i < 367,
    OMA.SplitC12S7.qslices.getD i 0 = plistAt (40804 + i) := by
  decide

/-- sub-chunk 12/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c12_s7 : ∀ i < 367,
    W (40804 + i) = (OMA.SplitC12S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 13/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c13_s0 : ∀ i < 400,
    OMA.SplitC13S0.qslices.getD i 0 = plistAt (41171 + i) := by
  decide

/-- sub-chunk 13/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c13_s0 : ∀ i < 400,
    W (41171 + i) = (OMA.SplitC13S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 13/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c13_s1 : ∀ i < 400,
    OMA.SplitC13S1.qslices.getD i 0 = plistAt (41571 + i) := by
  decide

/-- sub-chunk 13/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c13_s1 : ∀ i < 400,
    W (41571 + i) = (OMA.SplitC13S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 13/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c13_s2 : ∀ i < 400,
    OMA.SplitC13S2.qslices.getD i 0 = plistAt (41971 + i) := by
  decide

/-- sub-chunk 13/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c13_s2 : ∀ i < 400,
    W (41971 + i) = (OMA.SplitC13S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 13/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c13_s3 : ∀ i < 400,
    OMA.SplitC13S3.qslices.getD i 0 = plistAt (42371 + i) := by
  decide

/-- sub-chunk 13/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c13_s3 : ∀ i < 400,
    W (42371 + i) = (OMA.SplitC13S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 13/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c13_s4 : ∀ i < 400,
    OMA.SplitC13S4.qslices.getD i 0 = plistAt (42771 + i) := by
  decide

/-- sub-chunk 13/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c13_s4 : ∀ i < 400,
    W (42771 + i) = (OMA.SplitC13S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 13/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c13_s5 : ∀ i < 400,
    OMA.SplitC13S5.qslices.getD i 0 = plistAt (43171 + i) := by
  decide

/-- sub-chunk 13/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c13_s5 : ∀ i < 400,
    W (43171 + i) = (OMA.SplitC13S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 13/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c13_s6 : ∀ i < 400,
    OMA.SplitC13S6.qslices.getD i 0 = plistAt (43571 + i) := by
  decide

/-- sub-chunk 13/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c13_s6 : ∀ i < 400,
    W (43571 + i) = (OMA.SplitC13S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 13/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c13_s7 : ∀ i < 367,
    OMA.SplitC13S7.qslices.getD i 0 = plistAt (43971 + i) := by
  decide

/-- sub-chunk 13/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c13_s7 : ∀ i < 367,
    W (43971 + i) = (OMA.SplitC13S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 14/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c14_s0 : ∀ i < 400,
    OMA.SplitC14S0.qslices.getD i 0 = plistAt (44338 + i) := by
  decide

/-- sub-chunk 14/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c14_s0 : ∀ i < 400,
    W (44338 + i) = (OMA.SplitC14S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 14/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c14_s1 : ∀ i < 400,
    OMA.SplitC14S1.qslices.getD i 0 = plistAt (44738 + i) := by
  decide

/-- sub-chunk 14/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c14_s1 : ∀ i < 400,
    W (44738 + i) = (OMA.SplitC14S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 14/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c14_s2 : ∀ i < 400,
    OMA.SplitC14S2.qslices.getD i 0 = plistAt (45138 + i) := by
  decide

/-- sub-chunk 14/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c14_s2 : ∀ i < 400,
    W (45138 + i) = (OMA.SplitC14S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 14/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c14_s3 : ∀ i < 400,
    OMA.SplitC14S3.qslices.getD i 0 = plistAt (45538 + i) := by
  decide

/-- sub-chunk 14/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c14_s3 : ∀ i < 400,
    W (45538 + i) = (OMA.SplitC14S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 14/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c14_s4 : ∀ i < 400,
    OMA.SplitC14S4.qslices.getD i 0 = plistAt (45938 + i) := by
  decide

/-- sub-chunk 14/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c14_s4 : ∀ i < 400,
    W (45938 + i) = (OMA.SplitC14S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 14/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c14_s5 : ∀ i < 400,
    OMA.SplitC14S5.qslices.getD i 0 = plistAt (46338 + i) := by
  decide

/-- sub-chunk 14/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c14_s5 : ∀ i < 400,
    W (46338 + i) = (OMA.SplitC14S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 14/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c14_s6 : ∀ i < 400,
    OMA.SplitC14S6.qslices.getD i 0 = plistAt (46738 + i) := by
  decide

/-- sub-chunk 14/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c14_s6 : ∀ i < 400,
    W (46738 + i) = (OMA.SplitC14S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 14/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c14_s7 : ∀ i < 367,
    OMA.SplitC14S7.qslices.getD i 0 = plistAt (47138 + i) := by
  decide

/-- sub-chunk 14/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c14_s7 : ∀ i < 367,
    W (47138 + i) = (OMA.SplitC14S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 15/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c15_s0 : ∀ i < 400,
    OMA.SplitC15S0.qslices.getD i 0 = plistAt (47505 + i) := by
  decide

/-- sub-chunk 15/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c15_s0 : ∀ i < 400,
    W (47505 + i) = (OMA.SplitC15S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 15/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c15_s1 : ∀ i < 400,
    OMA.SplitC15S1.qslices.getD i 0 = plistAt (47905 + i) := by
  decide

/-- sub-chunk 15/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c15_s1 : ∀ i < 400,
    W (47905 + i) = (OMA.SplitC15S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 15/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c15_s2 : ∀ i < 400,
    OMA.SplitC15S2.qslices.getD i 0 = plistAt (48305 + i) := by
  decide

/-- sub-chunk 15/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c15_s2 : ∀ i < 400,
    W (48305 + i) = (OMA.SplitC15S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 15/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c15_s3 : ∀ i < 400,
    OMA.SplitC15S3.qslices.getD i 0 = plistAt (48705 + i) := by
  decide

/-- sub-chunk 15/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c15_s3 : ∀ i < 400,
    W (48705 + i) = (OMA.SplitC15S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 15/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c15_s4 : ∀ i < 400,
    OMA.SplitC15S4.qslices.getD i 0 = plistAt (49105 + i) := by
  decide

/-- sub-chunk 15/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c15_s4 : ∀ i < 400,
    W (49105 + i) = (OMA.SplitC15S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 15/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c15_s5 : ∀ i < 400,
    OMA.SplitC15S5.qslices.getD i 0 = plistAt (49505 + i) := by
  decide

/-- sub-chunk 15/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c15_s5 : ∀ i < 400,
    W (49505 + i) = (OMA.SplitC15S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 15/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c15_s6 : ∀ i < 400,
    OMA.SplitC15S6.qslices.getD i 0 = plistAt (49905 + i) := by
  decide

/-- sub-chunk 15/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c15_s6 : ∀ i < 400,
    W (49905 + i) = (OMA.SplitC15S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 15/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c15_s7 : ∀ i < 367,
    OMA.SplitC15S7.qslices.getD i 0 = plistAt (50305 + i) := by
  decide

/-- sub-chunk 15/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c15_s7 : ∀ i < 367,
    W (50305 + i) = (OMA.SplitC15S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 16/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c16_s0 : ∀ i < 400,
    OMA.SplitC16S0.qslices.getD i 0 = plistAt (50672 + i) := by
  decide

/-- sub-chunk 16/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c16_s0 : ∀ i < 400,
    W (50672 + i) = (OMA.SplitC16S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 16/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c16_s1 : ∀ i < 400,
    OMA.SplitC16S1.qslices.getD i 0 = plistAt (51072 + i) := by
  decide

/-- sub-chunk 16/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c16_s1 : ∀ i < 400,
    W (51072 + i) = (OMA.SplitC16S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 16/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c16_s2 : ∀ i < 400,
    OMA.SplitC16S2.qslices.getD i 0 = plistAt (51472 + i) := by
  decide

/-- sub-chunk 16/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c16_s2 : ∀ i < 400,
    W (51472 + i) = (OMA.SplitC16S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 16/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c16_s3 : ∀ i < 400,
    OMA.SplitC16S3.qslices.getD i 0 = plistAt (51872 + i) := by
  decide

/-- sub-chunk 16/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c16_s3 : ∀ i < 400,
    W (51872 + i) = (OMA.SplitC16S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 16/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c16_s4 : ∀ i < 400,
    OMA.SplitC16S4.qslices.getD i 0 = plistAt (52272 + i) := by
  decide

/-- sub-chunk 16/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c16_s4 : ∀ i < 400,
    W (52272 + i) = (OMA.SplitC16S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 16/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c16_s5 : ∀ i < 400,
    OMA.SplitC16S5.qslices.getD i 0 = plistAt (52672 + i) := by
  decide

/-- sub-chunk 16/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c16_s5 : ∀ i < 400,
    W (52672 + i) = (OMA.SplitC16S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 16/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c16_s6 : ∀ i < 400,
    OMA.SplitC16S6.qslices.getD i 0 = plistAt (53072 + i) := by
  decide

/-- sub-chunk 16/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c16_s6 : ∀ i < 400,
    W (53072 + i) = (OMA.SplitC16S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 16/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c16_s7 : ∀ i < 367,
    OMA.SplitC16S7.qslices.getD i 0 = plistAt (53472 + i) := by
  decide

/-- sub-chunk 16/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c16_s7 : ∀ i < 367,
    W (53472 + i) = (OMA.SplitC16S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 17/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c17_s0 : ∀ i < 400,
    OMA.SplitC17S0.qslices.getD i 0 = plistAt (53839 + i) := by
  decide

/-- sub-chunk 17/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c17_s0 : ∀ i < 400,
    W (53839 + i) = (OMA.SplitC17S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 17/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c17_s1 : ∀ i < 400,
    OMA.SplitC17S1.qslices.getD i 0 = plistAt (54239 + i) := by
  decide

/-- sub-chunk 17/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c17_s1 : ∀ i < 400,
    W (54239 + i) = (OMA.SplitC17S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 17/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c17_s2 : ∀ i < 400,
    OMA.SplitC17S2.qslices.getD i 0 = plistAt (54639 + i) := by
  decide

/-- sub-chunk 17/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c17_s2 : ∀ i < 400,
    W (54639 + i) = (OMA.SplitC17S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 17/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c17_s3 : ∀ i < 400,
    OMA.SplitC17S3.qslices.getD i 0 = plistAt (55039 + i) := by
  decide

/-- sub-chunk 17/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c17_s3 : ∀ i < 400,
    W (55039 + i) = (OMA.SplitC17S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 17/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c17_s4 : ∀ i < 400,
    OMA.SplitC17S4.qslices.getD i 0 = plistAt (55439 + i) := by
  decide

/-- sub-chunk 17/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c17_s4 : ∀ i < 400,
    W (55439 + i) = (OMA.SplitC17S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 17/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c17_s5 : ∀ i < 400,
    OMA.SplitC17S5.qslices.getD i 0 = plistAt (55839 + i) := by
  decide

/-- sub-chunk 17/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c17_s5 : ∀ i < 400,
    W (55839 + i) = (OMA.SplitC17S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 17/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c17_s6 : ∀ i < 400,
    OMA.SplitC17S6.qslices.getD i 0 = plistAt (56239 + i) := by
  decide

/-- sub-chunk 17/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c17_s6 : ∀ i < 400,
    W (56239 + i) = (OMA.SplitC17S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 17/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c17_s7 : ∀ i < 367,
    OMA.SplitC17S7.qslices.getD i 0 = plistAt (56639 + i) := by
  decide

/-- sub-chunk 17/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c17_s7 : ∀ i < 367,
    W (56639 + i) = (OMA.SplitC17S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 18/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c18_s0 : ∀ i < 400,
    OMA.SplitC18S0.qslices.getD i 0 = plistAt (57006 + i) := by
  decide

/-- sub-chunk 18/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c18_s0 : ∀ i < 400,
    W (57006 + i) = (OMA.SplitC18S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 18/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c18_s1 : ∀ i < 400,
    OMA.SplitC18S1.qslices.getD i 0 = plistAt (57406 + i) := by
  decide

/-- sub-chunk 18/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c18_s1 : ∀ i < 400,
    W (57406 + i) = (OMA.SplitC18S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 18/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c18_s2 : ∀ i < 400,
    OMA.SplitC18S2.qslices.getD i 0 = plistAt (57806 + i) := by
  decide

/-- sub-chunk 18/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c18_s2 : ∀ i < 400,
    W (57806 + i) = (OMA.SplitC18S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 18/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c18_s3 : ∀ i < 400,
    OMA.SplitC18S3.qslices.getD i 0 = plistAt (58206 + i) := by
  decide

/-- sub-chunk 18/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c18_s3 : ∀ i < 400,
    W (58206 + i) = (OMA.SplitC18S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 18/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c18_s4 : ∀ i < 400,
    OMA.SplitC18S4.qslices.getD i 0 = plistAt (58606 + i) := by
  decide

/-- sub-chunk 18/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c18_s4 : ∀ i < 400,
    W (58606 + i) = (OMA.SplitC18S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 18/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c18_s5 : ∀ i < 400,
    OMA.SplitC18S5.qslices.getD i 0 = plistAt (59006 + i) := by
  decide

/-- sub-chunk 18/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c18_s5 : ∀ i < 400,
    W (59006 + i) = (OMA.SplitC18S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 18/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c18_s6 : ∀ i < 400,
    OMA.SplitC18S6.qslices.getD i 0 = plistAt (59406 + i) := by
  decide

/-- sub-chunk 18/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c18_s6 : ∀ i < 400,
    W (59406 + i) = (OMA.SplitC18S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 18/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c18_s7 : ∀ i < 367,
    OMA.SplitC18S7.qslices.getD i 0 = plistAt (59806 + i) := by
  decide

/-- sub-chunk 18/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c18_s7 : ∀ i < 367,
    W (59806 + i) = (OMA.SplitC18S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 19/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c19_s0 : ∀ i < 400,
    OMA.SplitC19S0.qslices.getD i 0 = plistAt (60173 + i) := by
  decide

/-- sub-chunk 19/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c19_s0 : ∀ i < 400,
    W (60173 + i) = (OMA.SplitC19S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 19/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c19_s1 : ∀ i < 400,
    OMA.SplitC19S1.qslices.getD i 0 = plistAt (60573 + i) := by
  decide

/-- sub-chunk 19/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c19_s1 : ∀ i < 400,
    W (60573 + i) = (OMA.SplitC19S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 19/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c19_s2 : ∀ i < 400,
    OMA.SplitC19S2.qslices.getD i 0 = plistAt (60973 + i) := by
  decide

/-- sub-chunk 19/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c19_s2 : ∀ i < 400,
    W (60973 + i) = (OMA.SplitC19S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 19/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c19_s3 : ∀ i < 400,
    OMA.SplitC19S3.qslices.getD i 0 = plistAt (61373 + i) := by
  decide

/-- sub-chunk 19/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c19_s3 : ∀ i < 400,
    W (61373 + i) = (OMA.SplitC19S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 19/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c19_s4 : ∀ i < 400,
    OMA.SplitC19S4.qslices.getD i 0 = plistAt (61773 + i) := by
  decide

/-- sub-chunk 19/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c19_s4 : ∀ i < 400,
    W (61773 + i) = (OMA.SplitC19S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 19/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c19_s5 : ∀ i < 400,
    OMA.SplitC19S5.qslices.getD i 0 = plistAt (62173 + i) := by
  decide

/-- sub-chunk 19/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c19_s5 : ∀ i < 400,
    W (62173 + i) = (OMA.SplitC19S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 19/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c19_s6 : ∀ i < 400,
    OMA.SplitC19S6.qslices.getD i 0 = plistAt (62573 + i) := by
  decide

/-- sub-chunk 19/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c19_s6 : ∀ i < 400,
    W (62573 + i) = (OMA.SplitC19S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 19/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c19_s7 : ∀ i < 367,
    OMA.SplitC19S7.qslices.getD i 0 = plistAt (62973 + i) := by
  decide

/-- sub-chunk 19/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c19_s7 : ∀ i < 367,
    W (62973 + i) = (OMA.SplitC19S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 20/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c20_s0 : ∀ i < 400,
    OMA.SplitC20S0.qslices.getD i 0 = plistAt (63340 + i) := by
  decide

/-- sub-chunk 20/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c20_s0 : ∀ i < 400,
    W (63340 + i) = (OMA.SplitC20S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 20/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c20_s1 : ∀ i < 400,
    OMA.SplitC20S1.qslices.getD i 0 = plistAt (63740 + i) := by
  decide

/-- sub-chunk 20/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c20_s1 : ∀ i < 400,
    W (63740 + i) = (OMA.SplitC20S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 20/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c20_s2 : ∀ i < 400,
    OMA.SplitC20S2.qslices.getD i 0 = plistAt (64140 + i) := by
  decide

/-- sub-chunk 20/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c20_s2 : ∀ i < 400,
    W (64140 + i) = (OMA.SplitC20S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 20/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c20_s3 : ∀ i < 400,
    OMA.SplitC20S3.qslices.getD i 0 = plistAt (64540 + i) := by
  decide

/-- sub-chunk 20/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c20_s3 : ∀ i < 400,
    W (64540 + i) = (OMA.SplitC20S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 20/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c20_s4 : ∀ i < 400,
    OMA.SplitC20S4.qslices.getD i 0 = plistAt (64940 + i) := by
  decide

/-- sub-chunk 20/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c20_s4 : ∀ i < 400,
    W (64940 + i) = (OMA.SplitC20S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 20/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c20_s5 : ∀ i < 400,
    OMA.SplitC20S5.qslices.getD i 0 = plistAt (65340 + i) := by
  decide

/-- sub-chunk 20/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c20_s5 : ∀ i < 400,
    W (65340 + i) = (OMA.SplitC20S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 20/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c20_s6 : ∀ i < 400,
    OMA.SplitC20S6.qslices.getD i 0 = plistAt (65740 + i) := by
  decide

/-- sub-chunk 20/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c20_s6 : ∀ i < 400,
    W (65740 + i) = (OMA.SplitC20S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 20/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c20_s7 : ∀ i < 367,
    OMA.SplitC20S7.qslices.getD i 0 = plistAt (66140 + i) := by
  decide

/-- sub-chunk 20/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c20_s7 : ∀ i < 367,
    W (66140 + i) = (OMA.SplitC20S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 21/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c21_s0 : ∀ i < 400,
    OMA.SplitC21S0.qslices.getD i 0 = plistAt (66507 + i) := by
  decide

/-- sub-chunk 21/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c21_s0 : ∀ i < 400,
    W (66507 + i) = (OMA.SplitC21S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 21/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c21_s1 : ∀ i < 400,
    OMA.SplitC21S1.qslices.getD i 0 = plistAt (66907 + i) := by
  decide

/-- sub-chunk 21/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c21_s1 : ∀ i < 400,
    W (66907 + i) = (OMA.SplitC21S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 21/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c21_s2 : ∀ i < 400,
    OMA.SplitC21S2.qslices.getD i 0 = plistAt (67307 + i) := by
  decide

/-- sub-chunk 21/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c21_s2 : ∀ i < 400,
    W (67307 + i) = (OMA.SplitC21S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 21/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c21_s3 : ∀ i < 400,
    OMA.SplitC21S3.qslices.getD i 0 = plistAt (67707 + i) := by
  decide

/-- sub-chunk 21/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c21_s3 : ∀ i < 400,
    W (67707 + i) = (OMA.SplitC21S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 21/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c21_s4 : ∀ i < 400,
    OMA.SplitC21S4.qslices.getD i 0 = plistAt (68107 + i) := by
  decide

/-- sub-chunk 21/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c21_s4 : ∀ i < 400,
    W (68107 + i) = (OMA.SplitC21S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 21/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c21_s5 : ∀ i < 400,
    OMA.SplitC21S5.qslices.getD i 0 = plistAt (68507 + i) := by
  decide

/-- sub-chunk 21/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c21_s5 : ∀ i < 400,
    W (68507 + i) = (OMA.SplitC21S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 21/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c21_s6 : ∀ i < 400,
    OMA.SplitC21S6.qslices.getD i 0 = plistAt (68907 + i) := by
  decide

/-- sub-chunk 21/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c21_s6 : ∀ i < 400,
    W (68907 + i) = (OMA.SplitC21S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 21/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c21_s7 : ∀ i < 367,
    OMA.SplitC21S7.qslices.getD i 0 = plistAt (69307 + i) := by
  decide

/-- sub-chunk 21/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c21_s7 : ∀ i < 367,
    W (69307 + i) = (OMA.SplitC21S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 22/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c22_s0 : ∀ i < 400,
    OMA.SplitC22S0.qslices.getD i 0 = plistAt (69674 + i) := by
  decide

/-- sub-chunk 22/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c22_s0 : ∀ i < 400,
    W (69674 + i) = (OMA.SplitC22S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 22/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c22_s1 : ∀ i < 400,
    OMA.SplitC22S1.qslices.getD i 0 = plistAt (70074 + i) := by
  decide

/-- sub-chunk 22/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c22_s1 : ∀ i < 400,
    W (70074 + i) = (OMA.SplitC22S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 22/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c22_s2 : ∀ i < 400,
    OMA.SplitC22S2.qslices.getD i 0 = plistAt (70474 + i) := by
  decide

/-- sub-chunk 22/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c22_s2 : ∀ i < 400,
    W (70474 + i) = (OMA.SplitC22S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 22/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c22_s3 : ∀ i < 400,
    OMA.SplitC22S3.qslices.getD i 0 = plistAt (70874 + i) := by
  decide

/-- sub-chunk 22/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c22_s3 : ∀ i < 400,
    W (70874 + i) = (OMA.SplitC22S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 22/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c22_s4 : ∀ i < 400,
    OMA.SplitC22S4.qslices.getD i 0 = plistAt (71274 + i) := by
  decide

/-- sub-chunk 22/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c22_s4 : ∀ i < 400,
    W (71274 + i) = (OMA.SplitC22S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 22/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c22_s5 : ∀ i < 400,
    OMA.SplitC22S5.qslices.getD i 0 = plistAt (71674 + i) := by
  decide

/-- sub-chunk 22/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c22_s5 : ∀ i < 400,
    W (71674 + i) = (OMA.SplitC22S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 22/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c22_s6 : ∀ i < 400,
    OMA.SplitC22S6.qslices.getD i 0 = plistAt (72074 + i) := by
  decide

/-- sub-chunk 22/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c22_s6 : ∀ i < 400,
    W (72074 + i) = (OMA.SplitC22S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 22/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c22_s7 : ∀ i < 367,
    OMA.SplitC22S7.qslices.getD i 0 = plistAt (72474 + i) := by
  decide

/-- sub-chunk 22/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c22_s7 : ∀ i < 367,
    W (72474 + i) = (OMA.SplitC22S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 23/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c23_s0 : ∀ i < 400,
    OMA.SplitC23S0.qslices.getD i 0 = plistAt (72841 + i) := by
  decide

/-- sub-chunk 23/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c23_s0 : ∀ i < 400,
    W (72841 + i) = (OMA.SplitC23S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 23/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c23_s1 : ∀ i < 400,
    OMA.SplitC23S1.qslices.getD i 0 = plistAt (73241 + i) := by
  decide

/-- sub-chunk 23/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c23_s1 : ∀ i < 400,
    W (73241 + i) = (OMA.SplitC23S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 23/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c23_s2 : ∀ i < 400,
    OMA.SplitC23S2.qslices.getD i 0 = plistAt (73641 + i) := by
  decide

/-- sub-chunk 23/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c23_s2 : ∀ i < 400,
    W (73641 + i) = (OMA.SplitC23S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 23/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c23_s3 : ∀ i < 400,
    OMA.SplitC23S3.qslices.getD i 0 = plistAt (74041 + i) := by
  decide

/-- sub-chunk 23/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c23_s3 : ∀ i < 400,
    W (74041 + i) = (OMA.SplitC23S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 23/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c23_s4 : ∀ i < 400,
    OMA.SplitC23S4.qslices.getD i 0 = plistAt (74441 + i) := by
  decide

/-- sub-chunk 23/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c23_s4 : ∀ i < 400,
    W (74441 + i) = (OMA.SplitC23S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 23/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c23_s5 : ∀ i < 400,
    OMA.SplitC23S5.qslices.getD i 0 = plistAt (74841 + i) := by
  decide

/-- sub-chunk 23/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c23_s5 : ∀ i < 400,
    W (74841 + i) = (OMA.SplitC23S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 23/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c23_s6 : ∀ i < 400,
    OMA.SplitC23S6.qslices.getD i 0 = plistAt (75241 + i) := by
  decide

/-- sub-chunk 23/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c23_s6 : ∀ i < 400,
    W (75241 + i) = (OMA.SplitC23S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 23/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c23_s7 : ∀ i < 367,
    OMA.SplitC23S7.qslices.getD i 0 = plistAt (75641 + i) := by
  decide

/-- sub-chunk 23/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c23_s7 : ∀ i < 367,
    W (75641 + i) = (OMA.SplitC23S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 24/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c24_s0 : ∀ i < 400,
    OMA.SplitC24S0.qslices.getD i 0 = plistAt (76008 + i) := by
  decide

/-- sub-chunk 24/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c24_s0 : ∀ i < 400,
    W (76008 + i) = (OMA.SplitC24S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 24/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c24_s1 : ∀ i < 400,
    OMA.SplitC24S1.qslices.getD i 0 = plistAt (76408 + i) := by
  decide

/-- sub-chunk 24/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c24_s1 : ∀ i < 400,
    W (76408 + i) = (OMA.SplitC24S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 24/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c24_s2 : ∀ i < 400,
    OMA.SplitC24S2.qslices.getD i 0 = plistAt (76808 + i) := by
  decide

/-- sub-chunk 24/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c24_s2 : ∀ i < 400,
    W (76808 + i) = (OMA.SplitC24S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 24/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c24_s3 : ∀ i < 400,
    OMA.SplitC24S3.qslices.getD i 0 = plistAt (77208 + i) := by
  decide

/-- sub-chunk 24/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c24_s3 : ∀ i < 400,
    W (77208 + i) = (OMA.SplitC24S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 24/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c24_s4 : ∀ i < 400,
    OMA.SplitC24S4.qslices.getD i 0 = plistAt (77608 + i) := by
  decide

/-- sub-chunk 24/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c24_s4 : ∀ i < 400,
    W (77608 + i) = (OMA.SplitC24S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 24/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c24_s5 : ∀ i < 400,
    OMA.SplitC24S5.qslices.getD i 0 = plistAt (78008 + i) := by
  decide

/-- sub-chunk 24/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c24_s5 : ∀ i < 400,
    W (78008 + i) = (OMA.SplitC24S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 24/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c24_s6 : ∀ i < 400,
    OMA.SplitC24S6.qslices.getD i 0 = plistAt (78408 + i) := by
  decide

/-- sub-chunk 24/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c24_s6 : ∀ i < 400,
    W (78408 + i) = (OMA.SplitC24S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 24/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c24_s7 : ∀ i < 367,
    OMA.SplitC24S7.qslices.getD i 0 = plistAt (78808 + i) := by
  decide

/-- sub-chunk 24/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c24_s7 : ∀ i < 367,
    W (78808 + i) = (OMA.SplitC24S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 25/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c25_s0 : ∀ i < 400,
    OMA.SplitC25S0.qslices.getD i 0 = plistAt (79175 + i) := by
  decide

/-- sub-chunk 25/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c25_s0 : ∀ i < 400,
    W (79175 + i) = (OMA.SplitC25S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 25/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c25_s1 : ∀ i < 400,
    OMA.SplitC25S1.qslices.getD i 0 = plistAt (79575 + i) := by
  decide

/-- sub-chunk 25/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c25_s1 : ∀ i < 400,
    W (79575 + i) = (OMA.SplitC25S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 25/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c25_s2 : ∀ i < 400,
    OMA.SplitC25S2.qslices.getD i 0 = plistAt (79975 + i) := by
  decide

/-- sub-chunk 25/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c25_s2 : ∀ i < 400,
    W (79975 + i) = (OMA.SplitC25S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 25/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c25_s3 : ∀ i < 400,
    OMA.SplitC25S3.qslices.getD i 0 = plistAt (80375 + i) := by
  decide

/-- sub-chunk 25/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c25_s3 : ∀ i < 400,
    W (80375 + i) = (OMA.SplitC25S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 25/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c25_s4 : ∀ i < 400,
    OMA.SplitC25S4.qslices.getD i 0 = plistAt (80775 + i) := by
  decide

/-- sub-chunk 25/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c25_s4 : ∀ i < 400,
    W (80775 + i) = (OMA.SplitC25S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 25/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c25_s5 : ∀ i < 400,
    OMA.SplitC25S5.qslices.getD i 0 = plistAt (81175 + i) := by
  decide

/-- sub-chunk 25/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c25_s5 : ∀ i < 400,
    W (81175 + i) = (OMA.SplitC25S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 25/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c25_s6 : ∀ i < 400,
    OMA.SplitC25S6.qslices.getD i 0 = plistAt (81575 + i) := by
  decide

/-- sub-chunk 25/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c25_s6 : ∀ i < 400,
    W (81575 + i) = (OMA.SplitC25S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 25/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c25_s7 : ∀ i < 367,
    OMA.SplitC25S7.qslices.getD i 0 = plistAt (81975 + i) := by
  decide

/-- sub-chunk 25/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c25_s7 : ∀ i < 367,
    W (81975 + i) = (OMA.SplitC25S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 26/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c26_s0 : ∀ i < 400,
    OMA.SplitC26S0.qslices.getD i 0 = plistAt (82342 + i) := by
  decide

/-- sub-chunk 26/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c26_s0 : ∀ i < 400,
    W (82342 + i) = (OMA.SplitC26S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 26/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c26_s1 : ∀ i < 400,
    OMA.SplitC26S1.qslices.getD i 0 = plistAt (82742 + i) := by
  decide

/-- sub-chunk 26/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c26_s1 : ∀ i < 400,
    W (82742 + i) = (OMA.SplitC26S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 26/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c26_s2 : ∀ i < 400,
    OMA.SplitC26S2.qslices.getD i 0 = plistAt (83142 + i) := by
  decide

/-- sub-chunk 26/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c26_s2 : ∀ i < 400,
    W (83142 + i) = (OMA.SplitC26S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 26/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c26_s3 : ∀ i < 400,
    OMA.SplitC26S3.qslices.getD i 0 = plistAt (83542 + i) := by
  decide

/-- sub-chunk 26/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c26_s3 : ∀ i < 400,
    W (83542 + i) = (OMA.SplitC26S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 26/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c26_s4 : ∀ i < 400,
    OMA.SplitC26S4.qslices.getD i 0 = plistAt (83942 + i) := by
  decide

/-- sub-chunk 26/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c26_s4 : ∀ i < 400,
    W (83942 + i) = (OMA.SplitC26S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 26/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c26_s5 : ∀ i < 400,
    OMA.SplitC26S5.qslices.getD i 0 = plistAt (84342 + i) := by
  decide

/-- sub-chunk 26/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c26_s5 : ∀ i < 400,
    W (84342 + i) = (OMA.SplitC26S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 26/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c26_s6 : ∀ i < 400,
    OMA.SplitC26S6.qslices.getD i 0 = plistAt (84742 + i) := by
  decide

/-- sub-chunk 26/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c26_s6 : ∀ i < 400,
    W (84742 + i) = (OMA.SplitC26S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 26/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c26_s7 : ∀ i < 367,
    OMA.SplitC26S7.qslices.getD i 0 = plistAt (85142 + i) := by
  decide

/-- sub-chunk 26/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c26_s7 : ∀ i < 367,
    W (85142 + i) = (OMA.SplitC26S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 27/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c27_s0 : ∀ i < 400,
    OMA.SplitC27S0.qslices.getD i 0 = plistAt (85509 + i) := by
  decide

/-- sub-chunk 27/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c27_s0 : ∀ i < 400,
    W (85509 + i) = (OMA.SplitC27S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 27/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c27_s1 : ∀ i < 400,
    OMA.SplitC27S1.qslices.getD i 0 = plistAt (85909 + i) := by
  decide

/-- sub-chunk 27/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c27_s1 : ∀ i < 400,
    W (85909 + i) = (OMA.SplitC27S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 27/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c27_s2 : ∀ i < 400,
    OMA.SplitC27S2.qslices.getD i 0 = plistAt (86309 + i) := by
  decide

/-- sub-chunk 27/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c27_s2 : ∀ i < 400,
    W (86309 + i) = (OMA.SplitC27S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 27/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c27_s3 : ∀ i < 400,
    OMA.SplitC27S3.qslices.getD i 0 = plistAt (86709 + i) := by
  decide

/-- sub-chunk 27/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c27_s3 : ∀ i < 400,
    W (86709 + i) = (OMA.SplitC27S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 27/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c27_s4 : ∀ i < 400,
    OMA.SplitC27S4.qslices.getD i 0 = plistAt (87109 + i) := by
  decide

/-- sub-chunk 27/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c27_s4 : ∀ i < 400,
    W (87109 + i) = (OMA.SplitC27S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 27/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c27_s5 : ∀ i < 400,
    OMA.SplitC27S5.qslices.getD i 0 = plistAt (87509 + i) := by
  decide

/-- sub-chunk 27/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c27_s5 : ∀ i < 400,
    W (87509 + i) = (OMA.SplitC27S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 27/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c27_s6 : ∀ i < 400,
    OMA.SplitC27S6.qslices.getD i 0 = plistAt (87909 + i) := by
  decide

/-- sub-chunk 27/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c27_s6 : ∀ i < 400,
    W (87909 + i) = (OMA.SplitC27S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 27/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c27_s7 : ∀ i < 367,
    OMA.SplitC27S7.qslices.getD i 0 = plistAt (88309 + i) := by
  decide

/-- sub-chunk 27/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c27_s7 : ∀ i < 367,
    W (88309 + i) = (OMA.SplitC27S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 28/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c28_s0 : ∀ i < 400,
    OMA.SplitC28S0.qslices.getD i 0 = plistAt (88676 + i) := by
  decide

/-- sub-chunk 28/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c28_s0 : ∀ i < 400,
    W (88676 + i) = (OMA.SplitC28S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 28/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c28_s1 : ∀ i < 400,
    OMA.SplitC28S1.qslices.getD i 0 = plistAt (89076 + i) := by
  decide

/-- sub-chunk 28/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c28_s1 : ∀ i < 400,
    W (89076 + i) = (OMA.SplitC28S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 28/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c28_s2 : ∀ i < 400,
    OMA.SplitC28S2.qslices.getD i 0 = plistAt (89476 + i) := by
  decide

/-- sub-chunk 28/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c28_s2 : ∀ i < 400,
    W (89476 + i) = (OMA.SplitC28S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 28/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c28_s3 : ∀ i < 400,
    OMA.SplitC28S3.qslices.getD i 0 = plistAt (89876 + i) := by
  decide

/-- sub-chunk 28/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c28_s3 : ∀ i < 400,
    W (89876 + i) = (OMA.SplitC28S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 28/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c28_s4 : ∀ i < 400,
    OMA.SplitC28S4.qslices.getD i 0 = plistAt (90276 + i) := by
  decide

/-- sub-chunk 28/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c28_s4 : ∀ i < 400,
    W (90276 + i) = (OMA.SplitC28S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 28/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c28_s5 : ∀ i < 400,
    OMA.SplitC28S5.qslices.getD i 0 = plistAt (90676 + i) := by
  decide

/-- sub-chunk 28/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c28_s5 : ∀ i < 400,
    W (90676 + i) = (OMA.SplitC28S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 28/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c28_s6 : ∀ i < 400,
    OMA.SplitC28S6.qslices.getD i 0 = plistAt (91076 + i) := by
  decide

/-- sub-chunk 28/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c28_s6 : ∀ i < 400,
    W (91076 + i) = (OMA.SplitC28S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 28/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c28_s7 : ∀ i < 367,
    OMA.SplitC28S7.qslices.getD i 0 = plistAt (91476 + i) := by
  decide

/-- sub-chunk 28/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c28_s7 : ∀ i < 367,
    W (91476 + i) = (OMA.SplitC28S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 29/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c29_s0 : ∀ i < 400,
    OMA.SplitC29S0.qslices.getD i 0 = plistAt (91843 + i) := by
  decide

/-- sub-chunk 29/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c29_s0 : ∀ i < 400,
    W (91843 + i) = (OMA.SplitC29S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 29/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c29_s1 : ∀ i < 400,
    OMA.SplitC29S1.qslices.getD i 0 = plistAt (92243 + i) := by
  decide

/-- sub-chunk 29/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c29_s1 : ∀ i < 400,
    W (92243 + i) = (OMA.SplitC29S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 29/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c29_s2 : ∀ i < 400,
    OMA.SplitC29S2.qslices.getD i 0 = plistAt (92643 + i) := by
  decide

/-- sub-chunk 29/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c29_s2 : ∀ i < 400,
    W (92643 + i) = (OMA.SplitC29S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 29/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c29_s3 : ∀ i < 400,
    OMA.SplitC29S3.qslices.getD i 0 = plistAt (93043 + i) := by
  decide

/-- sub-chunk 29/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c29_s3 : ∀ i < 400,
    W (93043 + i) = (OMA.SplitC29S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 29/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c29_s4 : ∀ i < 400,
    OMA.SplitC29S4.qslices.getD i 0 = plistAt (93443 + i) := by
  decide

/-- sub-chunk 29/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c29_s4 : ∀ i < 400,
    W (93443 + i) = (OMA.SplitC29S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 29/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c29_s5 : ∀ i < 400,
    OMA.SplitC29S5.qslices.getD i 0 = plistAt (93843 + i) := by
  decide

/-- sub-chunk 29/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c29_s5 : ∀ i < 400,
    W (93843 + i) = (OMA.SplitC29S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 29/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c29_s6 : ∀ i < 400,
    OMA.SplitC29S6.qslices.getD i 0 = plistAt (94243 + i) := by
  decide

/-- sub-chunk 29/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c29_s6 : ∀ i < 400,
    W (94243 + i) = (OMA.SplitC29S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 29/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c29_s7 : ∀ i < 367,
    OMA.SplitC29S7.qslices.getD i 0 = plistAt (94643 + i) := by
  decide

/-- sub-chunk 29/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c29_s7 : ∀ i < 367,
    W (94643 + i) = (OMA.SplitC29S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 30/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c30_s0 : ∀ i < 400,
    OMA.SplitC30S0.qslices.getD i 0 = plistAt (95010 + i) := by
  decide

/-- sub-chunk 30/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c30_s0 : ∀ i < 400,
    W (95010 + i) = (OMA.SplitC30S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 30/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c30_s1 : ∀ i < 400,
    OMA.SplitC30S1.qslices.getD i 0 = plistAt (95410 + i) := by
  decide

/-- sub-chunk 30/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c30_s1 : ∀ i < 400,
    W (95410 + i) = (OMA.SplitC30S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 30/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c30_s2 : ∀ i < 400,
    OMA.SplitC30S2.qslices.getD i 0 = plistAt (95810 + i) := by
  decide

/-- sub-chunk 30/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c30_s2 : ∀ i < 400,
    W (95810 + i) = (OMA.SplitC30S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 30/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c30_s3 : ∀ i < 400,
    OMA.SplitC30S3.qslices.getD i 0 = plistAt (96210 + i) := by
  decide

/-- sub-chunk 30/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c30_s3 : ∀ i < 400,
    W (96210 + i) = (OMA.SplitC30S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 30/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c30_s4 : ∀ i < 400,
    OMA.SplitC30S4.qslices.getD i 0 = plistAt (96610 + i) := by
  decide

/-- sub-chunk 30/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c30_s4 : ∀ i < 400,
    W (96610 + i) = (OMA.SplitC30S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 30/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c30_s5 : ∀ i < 400,
    OMA.SplitC30S5.qslices.getD i 0 = plistAt (97010 + i) := by
  decide

/-- sub-chunk 30/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c30_s5 : ∀ i < 400,
    W (97010 + i) = (OMA.SplitC30S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 30/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c30_s6 : ∀ i < 400,
    OMA.SplitC30S6.qslices.getD i 0 = plistAt (97410 + i) := by
  decide

/-- sub-chunk 30/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c30_s6 : ∀ i < 400,
    W (97410 + i) = (OMA.SplitC30S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 30/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c30_s7 : ∀ i < 367,
    OMA.SplitC30S7.qslices.getD i 0 = plistAt (97810 + i) := by
  decide

/-- sub-chunk 30/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c30_s7 : ∀ i < 367,
    W (97810 + i) = (OMA.SplitC30S7.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 31/0 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c31_s0 : ∀ i < 400,
    OMA.SplitC31S0.qslices.getD i 0 = plistAt (98177 + i) := by
  decide

/-- sub-chunk 31/0 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c31_s0 : ∀ i < 400,
    W (98177 + i) = (OMA.SplitC31S0.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 31/1 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c31_s1 : ∀ i < 400,
    OMA.SplitC31S1.qslices.getD i 0 = plistAt (98577 + i) := by
  decide

/-- sub-chunk 31/1 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c31_s1 : ∀ i < 400,
    W (98577 + i) = (OMA.SplitC31S1.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 31/2 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c31_s2 : ∀ i < 400,
    OMA.SplitC31S2.qslices.getD i 0 = plistAt (98977 + i) := by
  decide

/-- sub-chunk 31/2 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c31_s2 : ∀ i < 400,
    W (98977 + i) = (OMA.SplitC31S2.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 31/3 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c31_s3 : ∀ i < 400,
    OMA.SplitC31S3.qslices.getD i 0 = plistAt (99377 + i) := by
  decide

/-- sub-chunk 31/3 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c31_s3 : ∀ i < 400,
    W (99377 + i) = (OMA.SplitC31S3.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 31/4 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c31_s4 : ∀ i < 400,
    OMA.SplitC31S4.qslices.getD i 0 = plistAt (99777 + i) := by
  decide

/-- sub-chunk 31/4 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c31_s4 : ∀ i < 400,
    W (99777 + i) = (OMA.SplitC31S4.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 31/5 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c31_s5 : ∀ i < 400,
    OMA.SplitC31S5.qslices.getD i 0 = plistAt (100177 + i) := by
  decide

/-- sub-chunk 31/5 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c31_s5 : ∀ i < 400,
    W (100177 + i) = (OMA.SplitC31S5.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 31/6 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c31_s6 : ∀ i < 400,
    OMA.SplitC31S6.qslices.getD i 0 = plistAt (100577 + i) := by
  decide

/-- sub-chunk 31/6 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c31_s6 : ∀ i < 400,
    W (100577 + i) = (OMA.SplitC31S6.cslices.getD i 0 : ℚ) := by
  decide

/-- sub-chunk 31/7 index lineage: local getD = plistAt of global rank. -/
set_option maxRecDepth 200000 in
theorem chunkmatch_c31_s7 : ∀ i < 348,
    OMA.SplitC31S7.qslices.getD i 0 = plistAt (100977 + i) := by
  decide

/-- sub-chunk 31/7 W-lineage: tail weight table = certificate c (exact, as Q). -/
set_option maxRecDepth 200000 in
theorem wmatch_c31_s7 : ∀ i < 348,
    W (100977 + i) = (OMA.SplitC31S7.cslices.getD i 0 : ℚ) := by
  decide

/-- THE validity bundle for admissible primes of the range. -/
theorem rankOf_valid (q : ℕ) (hq : q.Prime) (h7 : 7 ≤ q)
    (hX : q < 1800000) (h5 : q % 5 ≠ 1) :
    rankOf q < 101325 ∧ plistAt (rankOf q) = q := by sorry
  -- compile round: comp_r case split on (q-7)/span; the 1-mod-5 and spf branches
  -- contradict hq (prime) / h5 via the e-clause; e < 2000000 -> corr_r gives both goals
  -- (rankOf q = 2000000 - e - 1 by def).

/-- dispatch: every rank r carries its certificate bound, via the 256 sub-masters. -/
theorem master_dispatch : ∀ r < 101325,
    Real.log ((plistAt r : ℝ) / ((plistAt r : ℝ) - 1)) ≤ (W r : ℝ) / 1000000000000000 := by
  intro r hr
  by_cases hk0 : r < 3167
  ·
      by_cases hj0 : r < 400
      ·
          set i := r - 0 with hi_def
          have hbi : 0 + i = r := by omega
          have hm := OMA.SplitC0S0.master i (List.mem_range.mpr (by omega))
          have hc := chunkmatch_c0_s0 i (by omega)
          have hw := wmatch_c0_s0 i (by omega)
          simp only [OMA.SplitC0S0.P, OMA.SplitC0S0.dfltN] at hm
          rw [hc, hbi] at hm
          have hw' : (W r : ℝ) = (OMA.SplitC0S0.cslices.getD i 0 : ℝ) := by
            rw [hbi.symm, hw]
            push_cast
          rw [hw']
          exact hm
      ·
        by_cases hj1 : r < 800
        ·
              set i := r - 400 with hi_def
              have hbi : 400 + i = r := by omega
              have hm := OMA.SplitC0S1.master i (List.mem_range.mpr (by omega))
              have hc := chunkmatch_c0_s1 i (by omega)
              have hw := wmatch_c0_s1 i (by omega)
              simp only [OMA.SplitC0S1.P, OMA.SplitC0S1.dfltN] at hm
              rw [hc, hbi] at hm
              have hw' : (W r : ℝ) = (OMA.SplitC0S1.cslices.getD i 0 : ℝ) := by
                rw [hbi.symm, hw]
                push_cast
              rw [hw']
              exact hm
        ·
          by_cases hj2 : r < 1200
          ·
                  set i := r - 800 with hi_def
                  have hbi : 800 + i = r := by omega
                  have hm := OMA.SplitC0S2.master i (List.mem_range.mpr (by omega))
                  have hc := chunkmatch_c0_s2 i (by omega)
                  have hw := wmatch_c0_s2 i (by omega)
                  simp only [OMA.SplitC0S2.P, OMA.SplitC0S2.dfltN] at hm
                  rw [hc, hbi] at hm
                  have hw' : (W r : ℝ) = (OMA.SplitC0S2.cslices.getD i 0 : ℝ) := by
                    rw [hbi.symm, hw]
                    push_cast
                  rw [hw']
                  exact hm
          ·
            by_cases hj3 : r < 1600
            ·
                      set i := r - 1200 with hi_def
                      have hbi : 1200 + i = r := by omega
                      have hm := OMA.SplitC0S3.master i (List.mem_range.mpr (by omega))
                      have hc := chunkmatch_c0_s3 i (by omega)
                      have hw := wmatch_c0_s3 i (by omega)
                      simp only [OMA.SplitC0S3.P, OMA.SplitC0S3.dfltN] at hm
                      rw [hc, hbi] at hm
                      have hw' : (W r : ℝ) = (OMA.SplitC0S3.cslices.getD i 0 : ℝ) := by
                        rw [hbi.symm, hw]
                        push_cast
                      rw [hw']
                      exact hm
            ·
              by_cases hj4 : r < 2000
              ·
                          set i := r - 1600 with hi_def
                          have hbi : 1600 + i = r := by omega
                          have hm := OMA.SplitC0S4.master i (List.mem_range.mpr (by omega))
                          have hc := chunkmatch_c0_s4 i (by omega)
                          have hw := wmatch_c0_s4 i (by omega)
                          simp only [OMA.SplitC0S4.P, OMA.SplitC0S4.dfltN] at hm
                          rw [hc, hbi] at hm
                          have hw' : (W r : ℝ) = (OMA.SplitC0S4.cslices.getD i 0 : ℝ) := by
                            rw [hbi.symm, hw]
                            push_cast
                          rw [hw']
                          exact hm
              ·
                by_cases hj5 : r < 2400
                ·
                              set i := r - 2000 with hi_def
                              have hbi : 2000 + i = r := by omega
                              have hm := OMA.SplitC0S5.master i (List.mem_range.mpr (by omega))
                              have hc := chunkmatch_c0_s5 i (by omega)
                              have hw := wmatch_c0_s5 i (by omega)
                              simp only [OMA.SplitC0S5.P, OMA.SplitC0S5.dfltN] at hm
                              rw [hc, hbi] at hm
                              have hw' : (W r : ℝ) = (OMA.SplitC0S5.cslices.getD i 0 : ℝ) := by
                                rw [hbi.symm, hw]
                                push_cast
                              rw [hw']
                              exact hm
                ·
                  by_cases hj6 : r < 2800
                  ·
                                  set i := r - 2400 with hi_def
                                  have hbi : 2400 + i = r := by omega
                                  have hm := OMA.SplitC0S6.master i (List.mem_range.mpr (by omega))
                                  have hc := chunkmatch_c0_s6 i (by omega)
                                  have hw := wmatch_c0_s6 i (by omega)
                                  simp only [OMA.SplitC0S6.P, OMA.SplitC0S6.dfltN] at hm
                                  rw [hc, hbi] at hm
                                  have hw' : (W r : ℝ) = (OMA.SplitC0S6.cslices.getD i 0 : ℝ) := by
                                    rw [hbi.symm, hw]
                                    push_cast
                                  rw [hw']
                                  exact hm
                  ·
                    set i := r - 2800 with hi_def
                    have hbi : 2800 + i = r := by omega
                    have hm := OMA.SplitC0S7.master i (List.mem_range.mpr (by omega))
                    have hc := chunkmatch_c0_s7 i (by omega)
                    have hw := wmatch_c0_s7 i (by omega)
                    simp only [OMA.SplitC0S7.P, OMA.SplitC0S7.dfltN] at hm
                    rw [hc, hbi] at hm
                    have hw' : (W r : ℝ) = (OMA.SplitC0S7.cslices.getD i 0 : ℝ) := by
                      rw [hbi.symm, hw]
                      push_cast
                    rw [hw']
                    exact hm
  ·
    by_cases hk1 : r < 6334
    ·
        by_cases hj0 : r < 3567
        ·
            set i := r - 3167 with hi_def
            have hbi : 3167 + i = r := by omega
            have hm := OMA.SplitC1S0.master i (List.mem_range.mpr (by omega))
            have hc := chunkmatch_c1_s0 i (by omega)
            have hw := wmatch_c1_s0 i (by omega)
            simp only [OMA.SplitC1S0.P, OMA.SplitC1S0.dfltN] at hm
            rw [hc, hbi] at hm
            have hw' : (W r : ℝ) = (OMA.SplitC1S0.cslices.getD i 0 : ℝ) := by
              rw [hbi.symm, hw]
              push_cast
            rw [hw']
            exact hm
        ·
          by_cases hj1 : r < 3967
          ·
                set i := r - 3567 with hi_def
                have hbi : 3567 + i = r := by omega
                have hm := OMA.SplitC1S1.master i (List.mem_range.mpr (by omega))
                have hc := chunkmatch_c1_s1 i (by omega)
                have hw := wmatch_c1_s1 i (by omega)
                simp only [OMA.SplitC1S1.P, OMA.SplitC1S1.dfltN] at hm
                rw [hc, hbi] at hm
                have hw' : (W r : ℝ) = (OMA.SplitC1S1.cslices.getD i 0 : ℝ) := by
                  rw [hbi.symm, hw]
                  push_cast
                rw [hw']
                exact hm
          ·
            by_cases hj2 : r < 4367
            ·
                    set i := r - 3967 with hi_def
                    have hbi : 3967 + i = r := by omega
                    have hm := OMA.SplitC1S2.master i (List.mem_range.mpr (by omega))
                    have hc := chunkmatch_c1_s2 i (by omega)
                    have hw := wmatch_c1_s2 i (by omega)
                    simp only [OMA.SplitC1S2.P, OMA.SplitC1S2.dfltN] at hm
                    rw [hc, hbi] at hm
                    have hw' : (W r : ℝ) = (OMA.SplitC1S2.cslices.getD i 0 : ℝ) := by
                      rw [hbi.symm, hw]
                      push_cast
                    rw [hw']
                    exact hm
            ·
              by_cases hj3 : r < 4767
              ·
                        set i := r - 4367 with hi_def
                        have hbi : 4367 + i = r := by omega
                        have hm := OMA.SplitC1S3.master i (List.mem_range.mpr (by omega))
                        have hc := chunkmatch_c1_s3 i (by omega)
                        have hw := wmatch_c1_s3 i (by omega)
                        simp only [OMA.SplitC1S3.P, OMA.SplitC1S3.dfltN] at hm
                        rw [hc, hbi] at hm
                        have hw' : (W r : ℝ) = (OMA.SplitC1S3.cslices.getD i 0 : ℝ) := by
                          rw [hbi.symm, hw]
                          push_cast
                        rw [hw']
                        exact hm
              ·
                by_cases hj4 : r < 5167
                ·
                            set i := r - 4767 with hi_def
                            have hbi : 4767 + i = r := by omega
                            have hm := OMA.SplitC1S4.master i (List.mem_range.mpr (by omega))
                            have hc := chunkmatch_c1_s4 i (by omega)
                            have hw := wmatch_c1_s4 i (by omega)
                            simp only [OMA.SplitC1S4.P, OMA.SplitC1S4.dfltN] at hm
                            rw [hc, hbi] at hm
                            have hw' : (W r : ℝ) = (OMA.SplitC1S4.cslices.getD i 0 : ℝ) := by
                              rw [hbi.symm, hw]
                              push_cast
                            rw [hw']
                            exact hm
                ·
                  by_cases hj5 : r < 5567
                  ·
                                set i := r - 5167 with hi_def
                                have hbi : 5167 + i = r := by omega
                                have hm := OMA.SplitC1S5.master i (List.mem_range.mpr (by omega))
                                have hc := chunkmatch_c1_s5 i (by omega)
                                have hw := wmatch_c1_s5 i (by omega)
                                simp only [OMA.SplitC1S5.P, OMA.SplitC1S5.dfltN] at hm
                                rw [hc, hbi] at hm
                                have hw' : (W r : ℝ) = (OMA.SplitC1S5.cslices.getD i 0 : ℝ) := by
                                  rw [hbi.symm, hw]
                                  push_cast
                                rw [hw']
                                exact hm
                  ·
                    by_cases hj6 : r < 5967
                    ·
                                    set i := r - 5567 with hi_def
                                    have hbi : 5567 + i = r := by omega
                                    have hm := OMA.SplitC1S6.master i (List.mem_range.mpr (by omega))
                                    have hc := chunkmatch_c1_s6 i (by omega)
                                    have hw := wmatch_c1_s6 i (by omega)
                                    simp only [OMA.SplitC1S6.P, OMA.SplitC1S6.dfltN] at hm
                                    rw [hc, hbi] at hm
                                    have hw' : (W r : ℝ) = (OMA.SplitC1S6.cslices.getD i 0 : ℝ) := by
                                      rw [hbi.symm, hw]
                                      push_cast
                                    rw [hw']
                                    exact hm
                    ·
                      set i := r - 5967 with hi_def
                      have hbi : 5967 + i = r := by omega
                      have hm := OMA.SplitC1S7.master i (List.mem_range.mpr (by omega))
                      have hc := chunkmatch_c1_s7 i (by omega)
                      have hw := wmatch_c1_s7 i (by omega)
                      simp only [OMA.SplitC1S7.P, OMA.SplitC1S7.dfltN] at hm
                      rw [hc, hbi] at hm
                      have hw' : (W r : ℝ) = (OMA.SplitC1S7.cslices.getD i 0 : ℝ) := by
                        rw [hbi.symm, hw]
                        push_cast
                      rw [hw']
                      exact hm
    ·
      by_cases hk2 : r < 9501
      ·
          by_cases hj0 : r < 6734
          ·
              set i := r - 6334 with hi_def
              have hbi : 6334 + i = r := by omega
              have hm := OMA.SplitC2S0.master i (List.mem_range.mpr (by omega))
              have hc := chunkmatch_c2_s0 i (by omega)
              have hw := wmatch_c2_s0 i (by omega)
              simp only [OMA.SplitC2S0.P, OMA.SplitC2S0.dfltN] at hm
              rw [hc, hbi] at hm
              have hw' : (W r : ℝ) = (OMA.SplitC2S0.cslices.getD i 0 : ℝ) := by
                rw [hbi.symm, hw]
                push_cast
              rw [hw']
              exact hm
          ·
            by_cases hj1 : r < 7134
            ·
                  set i := r - 6734 with hi_def
                  have hbi : 6734 + i = r := by omega
                  have hm := OMA.SplitC2S1.master i (List.mem_range.mpr (by omega))
                  have hc := chunkmatch_c2_s1 i (by omega)
                  have hw := wmatch_c2_s1 i (by omega)
                  simp only [OMA.SplitC2S1.P, OMA.SplitC2S1.dfltN] at hm
                  rw [hc, hbi] at hm
                  have hw' : (W r : ℝ) = (OMA.SplitC2S1.cslices.getD i 0 : ℝ) := by
                    rw [hbi.symm, hw]
                    push_cast
                  rw [hw']
                  exact hm
            ·
              by_cases hj2 : r < 7534
              ·
                      set i := r - 7134 with hi_def
                      have hbi : 7134 + i = r := by omega
                      have hm := OMA.SplitC2S2.master i (List.mem_range.mpr (by omega))
                      have hc := chunkmatch_c2_s2 i (by omega)
                      have hw := wmatch_c2_s2 i (by omega)
                      simp only [OMA.SplitC2S2.P, OMA.SplitC2S2.dfltN] at hm
                      rw [hc, hbi] at hm
                      have hw' : (W r : ℝ) = (OMA.SplitC2S2.cslices.getD i 0 : ℝ) := by
                        rw [hbi.symm, hw]
                        push_cast
                      rw [hw']
                      exact hm
              ·
                by_cases hj3 : r < 7934
                ·
                          set i := r - 7534 with hi_def
                          have hbi : 7534 + i = r := by omega
                          have hm := OMA.SplitC2S3.master i (List.mem_range.mpr (by omega))
                          have hc := chunkmatch_c2_s3 i (by omega)
                          have hw := wmatch_c2_s3 i (by omega)
                          simp only [OMA.SplitC2S3.P, OMA.SplitC2S3.dfltN] at hm
                          rw [hc, hbi] at hm
                          have hw' : (W r : ℝ) = (OMA.SplitC2S3.cslices.getD i 0 : ℝ) := by
                            rw [hbi.symm, hw]
                            push_cast
                          rw [hw']
                          exact hm
                ·
                  by_cases hj4 : r < 8334
                  ·
                              set i := r - 7934 with hi_def
                              have hbi : 7934 + i = r := by omega
                              have hm := OMA.SplitC2S4.master i (List.mem_range.mpr (by omega))
                              have hc := chunkmatch_c2_s4 i (by omega)
                              have hw := wmatch_c2_s4 i (by omega)
                              simp only [OMA.SplitC2S4.P, OMA.SplitC2S4.dfltN] at hm
                              rw [hc, hbi] at hm
                              have hw' : (W r : ℝ) = (OMA.SplitC2S4.cslices.getD i 0 : ℝ) := by
                                rw [hbi.symm, hw]
                                push_cast
                              rw [hw']
                              exact hm
                  ·
                    by_cases hj5 : r < 8734
                    ·
                                  set i := r - 8334 with hi_def
                                  have hbi : 8334 + i = r := by omega
                                  have hm := OMA.SplitC2S5.master i (List.mem_range.mpr (by omega))
                                  have hc := chunkmatch_c2_s5 i (by omega)
                                  have hw := wmatch_c2_s5 i (by omega)
                                  simp only [OMA.SplitC2S5.P, OMA.SplitC2S5.dfltN] at hm
                                  rw [hc, hbi] at hm
                                  have hw' : (W r : ℝ) = (OMA.SplitC2S5.cslices.getD i 0 : ℝ) := by
                                    rw [hbi.symm, hw]
                                    push_cast
                                  rw [hw']
                                  exact hm
                    ·
                      by_cases hj6 : r < 9134
                      ·
                                      set i := r - 8734 with hi_def
                                      have hbi : 8734 + i = r := by omega
                                      have hm := OMA.SplitC2S6.master i (List.mem_range.mpr (by omega))
                                      have hc := chunkmatch_c2_s6 i (by omega)
                                      have hw := wmatch_c2_s6 i (by omega)
                                      simp only [OMA.SplitC2S6.P, OMA.SplitC2S6.dfltN] at hm
                                      rw [hc, hbi] at hm
                                      have hw' : (W r : ℝ) = (OMA.SplitC2S6.cslices.getD i 0 : ℝ) := by
                                        rw [hbi.symm, hw]
                                        push_cast
                                      rw [hw']
                                      exact hm
                      ·
                        set i := r - 9134 with hi_def
                        have hbi : 9134 + i = r := by omega
                        have hm := OMA.SplitC2S7.master i (List.mem_range.mpr (by omega))
                        have hc := chunkmatch_c2_s7 i (by omega)
                        have hw := wmatch_c2_s7 i (by omega)
                        simp only [OMA.SplitC2S7.P, OMA.SplitC2S7.dfltN] at hm
                        rw [hc, hbi] at hm
                        have hw' : (W r : ℝ) = (OMA.SplitC2S7.cslices.getD i 0 : ℝ) := by
                          rw [hbi.symm, hw]
                          push_cast
                        rw [hw']
                        exact hm
      ·
        by_cases hk3 : r < 12668
        ·
            by_cases hj0 : r < 9901
            ·
                set i := r - 9501 with hi_def
                have hbi : 9501 + i = r := by omega
                have hm := OMA.SplitC3S0.master i (List.mem_range.mpr (by omega))
                have hc := chunkmatch_c3_s0 i (by omega)
                have hw := wmatch_c3_s0 i (by omega)
                simp only [OMA.SplitC3S0.P, OMA.SplitC3S0.dfltN] at hm
                rw [hc, hbi] at hm
                have hw' : (W r : ℝ) = (OMA.SplitC3S0.cslices.getD i 0 : ℝ) := by
                  rw [hbi.symm, hw]
                  push_cast
                rw [hw']
                exact hm
            ·
              by_cases hj1 : r < 10301
              ·
                    set i := r - 9901 with hi_def
                    have hbi : 9901 + i = r := by omega
                    have hm := OMA.SplitC3S1.master i (List.mem_range.mpr (by omega))
                    have hc := chunkmatch_c3_s1 i (by omega)
                    have hw := wmatch_c3_s1 i (by omega)
                    simp only [OMA.SplitC3S1.P, OMA.SplitC3S1.dfltN] at hm
                    rw [hc, hbi] at hm
                    have hw' : (W r : ℝ) = (OMA.SplitC3S1.cslices.getD i 0 : ℝ) := by
                      rw [hbi.symm, hw]
                      push_cast
                    rw [hw']
                    exact hm
              ·
                by_cases hj2 : r < 10701
                ·
                        set i := r - 10301 with hi_def
                        have hbi : 10301 + i = r := by omega
                        have hm := OMA.SplitC3S2.master i (List.mem_range.mpr (by omega))
                        have hc := chunkmatch_c3_s2 i (by omega)
                        have hw := wmatch_c3_s2 i (by omega)
                        simp only [OMA.SplitC3S2.P, OMA.SplitC3S2.dfltN] at hm
                        rw [hc, hbi] at hm
                        have hw' : (W r : ℝ) = (OMA.SplitC3S2.cslices.getD i 0 : ℝ) := by
                          rw [hbi.symm, hw]
                          push_cast
                        rw [hw']
                        exact hm
                ·
                  by_cases hj3 : r < 11101
                  ·
                            set i := r - 10701 with hi_def
                            have hbi : 10701 + i = r := by omega
                            have hm := OMA.SplitC3S3.master i (List.mem_range.mpr (by omega))
                            have hc := chunkmatch_c3_s3 i (by omega)
                            have hw := wmatch_c3_s3 i (by omega)
                            simp only [OMA.SplitC3S3.P, OMA.SplitC3S3.dfltN] at hm
                            rw [hc, hbi] at hm
                            have hw' : (W r : ℝ) = (OMA.SplitC3S3.cslices.getD i 0 : ℝ) := by
                              rw [hbi.symm, hw]
                              push_cast
                            rw [hw']
                            exact hm
                  ·
                    by_cases hj4 : r < 11501
                    ·
                                set i := r - 11101 with hi_def
                                have hbi : 11101 + i = r := by omega
                                have hm := OMA.SplitC3S4.master i (List.mem_range.mpr (by omega))
                                have hc := chunkmatch_c3_s4 i (by omega)
                                have hw := wmatch_c3_s4 i (by omega)
                                simp only [OMA.SplitC3S4.P, OMA.SplitC3S4.dfltN] at hm
                                rw [hc, hbi] at hm
                                have hw' : (W r : ℝ) = (OMA.SplitC3S4.cslices.getD i 0 : ℝ) := by
                                  rw [hbi.symm, hw]
                                  push_cast
                                rw [hw']
                                exact hm
                    ·
                      by_cases hj5 : r < 11901
                      ·
                                    set i := r - 11501 with hi_def
                                    have hbi : 11501 + i = r := by omega
                                    have hm := OMA.SplitC3S5.master i (List.mem_range.mpr (by omega))
                                    have hc := chunkmatch_c3_s5 i (by omega)
                                    have hw := wmatch_c3_s5 i (by omega)
                                    simp only [OMA.SplitC3S5.P, OMA.SplitC3S5.dfltN] at hm
                                    rw [hc, hbi] at hm
                                    have hw' : (W r : ℝ) = (OMA.SplitC3S5.cslices.getD i 0 : ℝ) := by
                                      rw [hbi.symm, hw]
                                      push_cast
                                    rw [hw']
                                    exact hm
                      ·
                        by_cases hj6 : r < 12301
                        ·
                                        set i := r - 11901 with hi_def
                                        have hbi : 11901 + i = r := by omega
                                        have hm := OMA.SplitC3S6.master i (List.mem_range.mpr (by omega))
                                        have hc := chunkmatch_c3_s6 i (by omega)
                                        have hw := wmatch_c3_s6 i (by omega)
                                        simp only [OMA.SplitC3S6.P, OMA.SplitC3S6.dfltN] at hm
                                        rw [hc, hbi] at hm
                                        have hw' : (W r : ℝ) = (OMA.SplitC3S6.cslices.getD i 0 : ℝ) := by
                                          rw [hbi.symm, hw]
                                          push_cast
                                        rw [hw']
                                        exact hm
                        ·
                          set i := r - 12301 with hi_def
                          have hbi : 12301 + i = r := by omega
                          have hm := OMA.SplitC3S7.master i (List.mem_range.mpr (by omega))
                          have hc := chunkmatch_c3_s7 i (by omega)
                          have hw := wmatch_c3_s7 i (by omega)
                          simp only [OMA.SplitC3S7.P, OMA.SplitC3S7.dfltN] at hm
                          rw [hc, hbi] at hm
                          have hw' : (W r : ℝ) = (OMA.SplitC3S7.cslices.getD i 0 : ℝ) := by
                            rw [hbi.symm, hw]
                            push_cast
                          rw [hw']
                          exact hm
        ·
          by_cases hk4 : r < 15835
          ·
              by_cases hj0 : r < 13068
              ·
                  set i := r - 12668 with hi_def
                  have hbi : 12668 + i = r := by omega
                  have hm := OMA.SplitC4S0.master i (List.mem_range.mpr (by omega))
                  have hc := chunkmatch_c4_s0 i (by omega)
                  have hw := wmatch_c4_s0 i (by omega)
                  simp only [OMA.SplitC4S0.P, OMA.SplitC4S0.dfltN] at hm
                  rw [hc, hbi] at hm
                  have hw' : (W r : ℝ) = (OMA.SplitC4S0.cslices.getD i 0 : ℝ) := by
                    rw [hbi.symm, hw]
                    push_cast
                  rw [hw']
                  exact hm
              ·
                by_cases hj1 : r < 13468
                ·
                      set i := r - 13068 with hi_def
                      have hbi : 13068 + i = r := by omega
                      have hm := OMA.SplitC4S1.master i (List.mem_range.mpr (by omega))
                      have hc := chunkmatch_c4_s1 i (by omega)
                      have hw := wmatch_c4_s1 i (by omega)
                      simp only [OMA.SplitC4S1.P, OMA.SplitC4S1.dfltN] at hm
                      rw [hc, hbi] at hm
                      have hw' : (W r : ℝ) = (OMA.SplitC4S1.cslices.getD i 0 : ℝ) := by
                        rw [hbi.symm, hw]
                        push_cast
                      rw [hw']
                      exact hm
                ·
                  by_cases hj2 : r < 13868
                  ·
                          set i := r - 13468 with hi_def
                          have hbi : 13468 + i = r := by omega
                          have hm := OMA.SplitC4S2.master i (List.mem_range.mpr (by omega))
                          have hc := chunkmatch_c4_s2 i (by omega)
                          have hw := wmatch_c4_s2 i (by omega)
                          simp only [OMA.SplitC4S2.P, OMA.SplitC4S2.dfltN] at hm
                          rw [hc, hbi] at hm
                          have hw' : (W r : ℝ) = (OMA.SplitC4S2.cslices.getD i 0 : ℝ) := by
                            rw [hbi.symm, hw]
                            push_cast
                          rw [hw']
                          exact hm
                  ·
                    by_cases hj3 : r < 14268
                    ·
                              set i := r - 13868 with hi_def
                              have hbi : 13868 + i = r := by omega
                              have hm := OMA.SplitC4S3.master i (List.mem_range.mpr (by omega))
                              have hc := chunkmatch_c4_s3 i (by omega)
                              have hw := wmatch_c4_s3 i (by omega)
                              simp only [OMA.SplitC4S3.P, OMA.SplitC4S3.dfltN] at hm
                              rw [hc, hbi] at hm
                              have hw' : (W r : ℝ) = (OMA.SplitC4S3.cslices.getD i 0 : ℝ) := by
                                rw [hbi.symm, hw]
                                push_cast
                              rw [hw']
                              exact hm
                    ·
                      by_cases hj4 : r < 14668
                      ·
                                  set i := r - 14268 with hi_def
                                  have hbi : 14268 + i = r := by omega
                                  have hm := OMA.SplitC4S4.master i (List.mem_range.mpr (by omega))
                                  have hc := chunkmatch_c4_s4 i (by omega)
                                  have hw := wmatch_c4_s4 i (by omega)
                                  simp only [OMA.SplitC4S4.P, OMA.SplitC4S4.dfltN] at hm
                                  rw [hc, hbi] at hm
                                  have hw' : (W r : ℝ) = (OMA.SplitC4S4.cslices.getD i 0 : ℝ) := by
                                    rw [hbi.symm, hw]
                                    push_cast
                                  rw [hw']
                                  exact hm
                      ·
                        by_cases hj5 : r < 15068
                        ·
                                      set i := r - 14668 with hi_def
                                      have hbi : 14668 + i = r := by omega
                                      have hm := OMA.SplitC4S5.master i (List.mem_range.mpr (by omega))
                                      have hc := chunkmatch_c4_s5 i (by omega)
                                      have hw := wmatch_c4_s5 i (by omega)
                                      simp only [OMA.SplitC4S5.P, OMA.SplitC4S5.dfltN] at hm
                                      rw [hc, hbi] at hm
                                      have hw' : (W r : ℝ) = (OMA.SplitC4S5.cslices.getD i 0 : ℝ) := by
                                        rw [hbi.symm, hw]
                                        push_cast
                                      rw [hw']
                                      exact hm
                        ·
                          by_cases hj6 : r < 15468
                          ·
                                          set i := r - 15068 with hi_def
                                          have hbi : 15068 + i = r := by omega
                                          have hm := OMA.SplitC4S6.master i (List.mem_range.mpr (by omega))
                                          have hc := chunkmatch_c4_s6 i (by omega)
                                          have hw := wmatch_c4_s6 i (by omega)
                                          simp only [OMA.SplitC4S6.P, OMA.SplitC4S6.dfltN] at hm
                                          rw [hc, hbi] at hm
                                          have hw' : (W r : ℝ) = (OMA.SplitC4S6.cslices.getD i 0 : ℝ) := by
                                            rw [hbi.symm, hw]
                                            push_cast
                                          rw [hw']
                                          exact hm
                          ·
                            set i := r - 15468 with hi_def
                            have hbi : 15468 + i = r := by omega
                            have hm := OMA.SplitC4S7.master i (List.mem_range.mpr (by omega))
                            have hc := chunkmatch_c4_s7 i (by omega)
                            have hw := wmatch_c4_s7 i (by omega)
                            simp only [OMA.SplitC4S7.P, OMA.SplitC4S7.dfltN] at hm
                            rw [hc, hbi] at hm
                            have hw' : (W r : ℝ) = (OMA.SplitC4S7.cslices.getD i 0 : ℝ) := by
                              rw [hbi.symm, hw]
                              push_cast
                            rw [hw']
                            exact hm
          ·
            by_cases hk5 : r < 19002
            ·
                by_cases hj0 : r < 16235
                ·
                    set i := r - 15835 with hi_def
                    have hbi : 15835 + i = r := by omega
                    have hm := OMA.SplitC5S0.master i (List.mem_range.mpr (by omega))
                    have hc := chunkmatch_c5_s0 i (by omega)
                    have hw := wmatch_c5_s0 i (by omega)
                    simp only [OMA.SplitC5S0.P, OMA.SplitC5S0.dfltN] at hm
                    rw [hc, hbi] at hm
                    have hw' : (W r : ℝ) = (OMA.SplitC5S0.cslices.getD i 0 : ℝ) := by
                      rw [hbi.symm, hw]
                      push_cast
                    rw [hw']
                    exact hm
                ·
                  by_cases hj1 : r < 16635
                  ·
                        set i := r - 16235 with hi_def
                        have hbi : 16235 + i = r := by omega
                        have hm := OMA.SplitC5S1.master i (List.mem_range.mpr (by omega))
                        have hc := chunkmatch_c5_s1 i (by omega)
                        have hw := wmatch_c5_s1 i (by omega)
                        simp only [OMA.SplitC5S1.P, OMA.SplitC5S1.dfltN] at hm
                        rw [hc, hbi] at hm
                        have hw' : (W r : ℝ) = (OMA.SplitC5S1.cslices.getD i 0 : ℝ) := by
                          rw [hbi.symm, hw]
                          push_cast
                        rw [hw']
                        exact hm
                  ·
                    by_cases hj2 : r < 17035
                    ·
                            set i := r - 16635 with hi_def
                            have hbi : 16635 + i = r := by omega
                            have hm := OMA.SplitC5S2.master i (List.mem_range.mpr (by omega))
                            have hc := chunkmatch_c5_s2 i (by omega)
                            have hw := wmatch_c5_s2 i (by omega)
                            simp only [OMA.SplitC5S2.P, OMA.SplitC5S2.dfltN] at hm
                            rw [hc, hbi] at hm
                            have hw' : (W r : ℝ) = (OMA.SplitC5S2.cslices.getD i 0 : ℝ) := by
                              rw [hbi.symm, hw]
                              push_cast
                            rw [hw']
                            exact hm
                    ·
                      by_cases hj3 : r < 17435
                      ·
                                set i := r - 17035 with hi_def
                                have hbi : 17035 + i = r := by omega
                                have hm := OMA.SplitC5S3.master i (List.mem_range.mpr (by omega))
                                have hc := chunkmatch_c5_s3 i (by omega)
                                have hw := wmatch_c5_s3 i (by omega)
                                simp only [OMA.SplitC5S3.P, OMA.SplitC5S3.dfltN] at hm
                                rw [hc, hbi] at hm
                                have hw' : (W r : ℝ) = (OMA.SplitC5S3.cslices.getD i 0 : ℝ) := by
                                  rw [hbi.symm, hw]
                                  push_cast
                                rw [hw']
                                exact hm
                      ·
                        by_cases hj4 : r < 17835
                        ·
                                    set i := r - 17435 with hi_def
                                    have hbi : 17435 + i = r := by omega
                                    have hm := OMA.SplitC5S4.master i (List.mem_range.mpr (by omega))
                                    have hc := chunkmatch_c5_s4 i (by omega)
                                    have hw := wmatch_c5_s4 i (by omega)
                                    simp only [OMA.SplitC5S4.P, OMA.SplitC5S4.dfltN] at hm
                                    rw [hc, hbi] at hm
                                    have hw' : (W r : ℝ) = (OMA.SplitC5S4.cslices.getD i 0 : ℝ) := by
                                      rw [hbi.symm, hw]
                                      push_cast
                                    rw [hw']
                                    exact hm
                        ·
                          by_cases hj5 : r < 18235
                          ·
                                        set i := r - 17835 with hi_def
                                        have hbi : 17835 + i = r := by omega
                                        have hm := OMA.SplitC5S5.master i (List.mem_range.mpr (by omega))
                                        have hc := chunkmatch_c5_s5 i (by omega)
                                        have hw := wmatch_c5_s5 i (by omega)
                                        simp only [OMA.SplitC5S5.P, OMA.SplitC5S5.dfltN] at hm
                                        rw [hc, hbi] at hm
                                        have hw' : (W r : ℝ) = (OMA.SplitC5S5.cslices.getD i 0 : ℝ) := by
                                          rw [hbi.symm, hw]
                                          push_cast
                                        rw [hw']
                                        exact hm
                          ·
                            by_cases hj6 : r < 18635
                            ·
                                            set i := r - 18235 with hi_def
                                            have hbi : 18235 + i = r := by omega
                                            have hm := OMA.SplitC5S6.master i (List.mem_range.mpr (by omega))
                                            have hc := chunkmatch_c5_s6 i (by omega)
                                            have hw := wmatch_c5_s6 i (by omega)
                                            simp only [OMA.SplitC5S6.P, OMA.SplitC5S6.dfltN] at hm
                                            rw [hc, hbi] at hm
                                            have hw' : (W r : ℝ) = (OMA.SplitC5S6.cslices.getD i 0 : ℝ) := by
                                              rw [hbi.symm, hw]
                                              push_cast
                                            rw [hw']
                                            exact hm
                            ·
                              set i := r - 18635 with hi_def
                              have hbi : 18635 + i = r := by omega
                              have hm := OMA.SplitC5S7.master i (List.mem_range.mpr (by omega))
                              have hc := chunkmatch_c5_s7 i (by omega)
                              have hw := wmatch_c5_s7 i (by omega)
                              simp only [OMA.SplitC5S7.P, OMA.SplitC5S7.dfltN] at hm
                              rw [hc, hbi] at hm
                              have hw' : (W r : ℝ) = (OMA.SplitC5S7.cslices.getD i 0 : ℝ) := by
                                rw [hbi.symm, hw]
                                push_cast
                              rw [hw']
                              exact hm
            ·
              by_cases hk6 : r < 22169
              ·
                  by_cases hj0 : r < 19402
                  ·
                      set i := r - 19002 with hi_def
                      have hbi : 19002 + i = r := by omega
                      have hm := OMA.SplitC6S0.master i (List.mem_range.mpr (by omega))
                      have hc := chunkmatch_c6_s0 i (by omega)
                      have hw := wmatch_c6_s0 i (by omega)
                      simp only [OMA.SplitC6S0.P, OMA.SplitC6S0.dfltN] at hm
                      rw [hc, hbi] at hm
                      have hw' : (W r : ℝ) = (OMA.SplitC6S0.cslices.getD i 0 : ℝ) := by
                        rw [hbi.symm, hw]
                        push_cast
                      rw [hw']
                      exact hm
                  ·
                    by_cases hj1 : r < 19802
                    ·
                          set i := r - 19402 with hi_def
                          have hbi : 19402 + i = r := by omega
                          have hm := OMA.SplitC6S1.master i (List.mem_range.mpr (by omega))
                          have hc := chunkmatch_c6_s1 i (by omega)
                          have hw := wmatch_c6_s1 i (by omega)
                          simp only [OMA.SplitC6S1.P, OMA.SplitC6S1.dfltN] at hm
                          rw [hc, hbi] at hm
                          have hw' : (W r : ℝ) = (OMA.SplitC6S1.cslices.getD i 0 : ℝ) := by
                            rw [hbi.symm, hw]
                            push_cast
                          rw [hw']
                          exact hm
                    ·
                      by_cases hj2 : r < 20202
                      ·
                              set i := r - 19802 with hi_def
                              have hbi : 19802 + i = r := by omega
                              have hm := OMA.SplitC6S2.master i (List.mem_range.mpr (by omega))
                              have hc := chunkmatch_c6_s2 i (by omega)
                              have hw := wmatch_c6_s2 i (by omega)
                              simp only [OMA.SplitC6S2.P, OMA.SplitC6S2.dfltN] at hm
                              rw [hc, hbi] at hm
                              have hw' : (W r : ℝ) = (OMA.SplitC6S2.cslices.getD i 0 : ℝ) := by
                                rw [hbi.symm, hw]
                                push_cast
                              rw [hw']
                              exact hm
                      ·
                        by_cases hj3 : r < 20602
                        ·
                                  set i := r - 20202 with hi_def
                                  have hbi : 20202 + i = r := by omega
                                  have hm := OMA.SplitC6S3.master i (List.mem_range.mpr (by omega))
                                  have hc := chunkmatch_c6_s3 i (by omega)
                                  have hw := wmatch_c6_s3 i (by omega)
                                  simp only [OMA.SplitC6S3.P, OMA.SplitC6S3.dfltN] at hm
                                  rw [hc, hbi] at hm
                                  have hw' : (W r : ℝ) = (OMA.SplitC6S3.cslices.getD i 0 : ℝ) := by
                                    rw [hbi.symm, hw]
                                    push_cast
                                  rw [hw']
                                  exact hm
                        ·
                          by_cases hj4 : r < 21002
                          ·
                                      set i := r - 20602 with hi_def
                                      have hbi : 20602 + i = r := by omega
                                      have hm := OMA.SplitC6S4.master i (List.mem_range.mpr (by omega))
                                      have hc := chunkmatch_c6_s4 i (by omega)
                                      have hw := wmatch_c6_s4 i (by omega)
                                      simp only [OMA.SplitC6S4.P, OMA.SplitC6S4.dfltN] at hm
                                      rw [hc, hbi] at hm
                                      have hw' : (W r : ℝ) = (OMA.SplitC6S4.cslices.getD i 0 : ℝ) := by
                                        rw [hbi.symm, hw]
                                        push_cast
                                      rw [hw']
                                      exact hm
                          ·
                            by_cases hj5 : r < 21402
                            ·
                                          set i := r - 21002 with hi_def
                                          have hbi : 21002 + i = r := by omega
                                          have hm := OMA.SplitC6S5.master i (List.mem_range.mpr (by omega))
                                          have hc := chunkmatch_c6_s5 i (by omega)
                                          have hw := wmatch_c6_s5 i (by omega)
                                          simp only [OMA.SplitC6S5.P, OMA.SplitC6S5.dfltN] at hm
                                          rw [hc, hbi] at hm
                                          have hw' : (W r : ℝ) = (OMA.SplitC6S5.cslices.getD i 0 : ℝ) := by
                                            rw [hbi.symm, hw]
                                            push_cast
                                          rw [hw']
                                          exact hm
                            ·
                              by_cases hj6 : r < 21802
                              ·
                                              set i := r - 21402 with hi_def
                                              have hbi : 21402 + i = r := by omega
                                              have hm := OMA.SplitC6S6.master i (List.mem_range.mpr (by omega))
                                              have hc := chunkmatch_c6_s6 i (by omega)
                                              have hw := wmatch_c6_s6 i (by omega)
                                              simp only [OMA.SplitC6S6.P, OMA.SplitC6S6.dfltN] at hm
                                              rw [hc, hbi] at hm
                                              have hw' : (W r : ℝ) = (OMA.SplitC6S6.cslices.getD i 0 : ℝ) := by
                                                rw [hbi.symm, hw]
                                                push_cast
                                              rw [hw']
                                              exact hm
                              ·
                                set i := r - 21802 with hi_def
                                have hbi : 21802 + i = r := by omega
                                have hm := OMA.SplitC6S7.master i (List.mem_range.mpr (by omega))
                                have hc := chunkmatch_c6_s7 i (by omega)
                                have hw := wmatch_c6_s7 i (by omega)
                                simp only [OMA.SplitC6S7.P, OMA.SplitC6S7.dfltN] at hm
                                rw [hc, hbi] at hm
                                have hw' : (W r : ℝ) = (OMA.SplitC6S7.cslices.getD i 0 : ℝ) := by
                                  rw [hbi.symm, hw]
                                  push_cast
                                rw [hw']
                                exact hm
              ·
                by_cases hk7 : r < 25336
                ·
                    by_cases hj0 : r < 22569
                    ·
                        set i := r - 22169 with hi_def
                        have hbi : 22169 + i = r := by omega
                        have hm := OMA.SplitC7S0.master i (List.mem_range.mpr (by omega))
                        have hc := chunkmatch_c7_s0 i (by omega)
                        have hw := wmatch_c7_s0 i (by omega)
                        simp only [OMA.SplitC7S0.P, OMA.SplitC7S0.dfltN] at hm
                        rw [hc, hbi] at hm
                        have hw' : (W r : ℝ) = (OMA.SplitC7S0.cslices.getD i 0 : ℝ) := by
                          rw [hbi.symm, hw]
                          push_cast
                        rw [hw']
                        exact hm
                    ·
                      by_cases hj1 : r < 22969
                      ·
                            set i := r - 22569 with hi_def
                            have hbi : 22569 + i = r := by omega
                            have hm := OMA.SplitC7S1.master i (List.mem_range.mpr (by omega))
                            have hc := chunkmatch_c7_s1 i (by omega)
                            have hw := wmatch_c7_s1 i (by omega)
                            simp only [OMA.SplitC7S1.P, OMA.SplitC7S1.dfltN] at hm
                            rw [hc, hbi] at hm
                            have hw' : (W r : ℝ) = (OMA.SplitC7S1.cslices.getD i 0 : ℝ) := by
                              rw [hbi.symm, hw]
                              push_cast
                            rw [hw']
                            exact hm
                      ·
                        by_cases hj2 : r < 23369
                        ·
                                set i := r - 22969 with hi_def
                                have hbi : 22969 + i = r := by omega
                                have hm := OMA.SplitC7S2.master i (List.mem_range.mpr (by omega))
                                have hc := chunkmatch_c7_s2 i (by omega)
                                have hw := wmatch_c7_s2 i (by omega)
                                simp only [OMA.SplitC7S2.P, OMA.SplitC7S2.dfltN] at hm
                                rw [hc, hbi] at hm
                                have hw' : (W r : ℝ) = (OMA.SplitC7S2.cslices.getD i 0 : ℝ) := by
                                  rw [hbi.symm, hw]
                                  push_cast
                                rw [hw']
                                exact hm
                        ·
                          by_cases hj3 : r < 23769
                          ·
                                    set i := r - 23369 with hi_def
                                    have hbi : 23369 + i = r := by omega
                                    have hm := OMA.SplitC7S3.master i (List.mem_range.mpr (by omega))
                                    have hc := chunkmatch_c7_s3 i (by omega)
                                    have hw := wmatch_c7_s3 i (by omega)
                                    simp only [OMA.SplitC7S3.P, OMA.SplitC7S3.dfltN] at hm
                                    rw [hc, hbi] at hm
                                    have hw' : (W r : ℝ) = (OMA.SplitC7S3.cslices.getD i 0 : ℝ) := by
                                      rw [hbi.symm, hw]
                                      push_cast
                                    rw [hw']
                                    exact hm
                          ·
                            by_cases hj4 : r < 24169
                            ·
                                        set i := r - 23769 with hi_def
                                        have hbi : 23769 + i = r := by omega
                                        have hm := OMA.SplitC7S4.master i (List.mem_range.mpr (by omega))
                                        have hc := chunkmatch_c7_s4 i (by omega)
                                        have hw := wmatch_c7_s4 i (by omega)
                                        simp only [OMA.SplitC7S4.P, OMA.SplitC7S4.dfltN] at hm
                                        rw [hc, hbi] at hm
                                        have hw' : (W r : ℝ) = (OMA.SplitC7S4.cslices.getD i 0 : ℝ) := by
                                          rw [hbi.symm, hw]
                                          push_cast
                                        rw [hw']
                                        exact hm
                            ·
                              by_cases hj5 : r < 24569
                              ·
                                            set i := r - 24169 with hi_def
                                            have hbi : 24169 + i = r := by omega
                                            have hm := OMA.SplitC7S5.master i (List.mem_range.mpr (by omega))
                                            have hc := chunkmatch_c7_s5 i (by omega)
                                            have hw := wmatch_c7_s5 i (by omega)
                                            simp only [OMA.SplitC7S5.P, OMA.SplitC7S5.dfltN] at hm
                                            rw [hc, hbi] at hm
                                            have hw' : (W r : ℝ) = (OMA.SplitC7S5.cslices.getD i 0 : ℝ) := by
                                              rw [hbi.symm, hw]
                                              push_cast
                                            rw [hw']
                                            exact hm
                              ·
                                by_cases hj6 : r < 24969
                                ·
                                                set i := r - 24569 with hi_def
                                                have hbi : 24569 + i = r := by omega
                                                have hm := OMA.SplitC7S6.master i (List.mem_range.mpr (by omega))
                                                have hc := chunkmatch_c7_s6 i (by omega)
                                                have hw := wmatch_c7_s6 i (by omega)
                                                simp only [OMA.SplitC7S6.P, OMA.SplitC7S6.dfltN] at hm
                                                rw [hc, hbi] at hm
                                                have hw' : (W r : ℝ) = (OMA.SplitC7S6.cslices.getD i 0 : ℝ) := by
                                                  rw [hbi.symm, hw]
                                                  push_cast
                                                rw [hw']
                                                exact hm
                                ·
                                  set i := r - 24969 with hi_def
                                  have hbi : 24969 + i = r := by omega
                                  have hm := OMA.SplitC7S7.master i (List.mem_range.mpr (by omega))
                                  have hc := chunkmatch_c7_s7 i (by omega)
                                  have hw := wmatch_c7_s7 i (by omega)
                                  simp only [OMA.SplitC7S7.P, OMA.SplitC7S7.dfltN] at hm
                                  rw [hc, hbi] at hm
                                  have hw' : (W r : ℝ) = (OMA.SplitC7S7.cslices.getD i 0 : ℝ) := by
                                    rw [hbi.symm, hw]
                                    push_cast
                                  rw [hw']
                                  exact hm
                ·
                  by_cases hk8 : r < 28503
                  ·
                      by_cases hj0 : r < 25736
                      ·
                          set i := r - 25336 with hi_def
                          have hbi : 25336 + i = r := by omega
                          have hm := OMA.SplitC8S0.master i (List.mem_range.mpr (by omega))
                          have hc := chunkmatch_c8_s0 i (by omega)
                          have hw := wmatch_c8_s0 i (by omega)
                          simp only [OMA.SplitC8S0.P, OMA.SplitC8S0.dfltN] at hm
                          rw [hc, hbi] at hm
                          have hw' : (W r : ℝ) = (OMA.SplitC8S0.cslices.getD i 0 : ℝ) := by
                            rw [hbi.symm, hw]
                            push_cast
                          rw [hw']
                          exact hm
                      ·
                        by_cases hj1 : r < 26136
                        ·
                              set i := r - 25736 with hi_def
                              have hbi : 25736 + i = r := by omega
                              have hm := OMA.SplitC8S1.master i (List.mem_range.mpr (by omega))
                              have hc := chunkmatch_c8_s1 i (by omega)
                              have hw := wmatch_c8_s1 i (by omega)
                              simp only [OMA.SplitC8S1.P, OMA.SplitC8S1.dfltN] at hm
                              rw [hc, hbi] at hm
                              have hw' : (W r : ℝ) = (OMA.SplitC8S1.cslices.getD i 0 : ℝ) := by
                                rw [hbi.symm, hw]
                                push_cast
                              rw [hw']
                              exact hm
                        ·
                          by_cases hj2 : r < 26536
                          ·
                                  set i := r - 26136 with hi_def
                                  have hbi : 26136 + i = r := by omega
                                  have hm := OMA.SplitC8S2.master i (List.mem_range.mpr (by omega))
                                  have hc := chunkmatch_c8_s2 i (by omega)
                                  have hw := wmatch_c8_s2 i (by omega)
                                  simp only [OMA.SplitC8S2.P, OMA.SplitC8S2.dfltN] at hm
                                  rw [hc, hbi] at hm
                                  have hw' : (W r : ℝ) = (OMA.SplitC8S2.cslices.getD i 0 : ℝ) := by
                                    rw [hbi.symm, hw]
                                    push_cast
                                  rw [hw']
                                  exact hm
                          ·
                            by_cases hj3 : r < 26936
                            ·
                                      set i := r - 26536 with hi_def
                                      have hbi : 26536 + i = r := by omega
                                      have hm := OMA.SplitC8S3.master i (List.mem_range.mpr (by omega))
                                      have hc := chunkmatch_c8_s3 i (by omega)
                                      have hw := wmatch_c8_s3 i (by omega)
                                      simp only [OMA.SplitC8S3.P, OMA.SplitC8S3.dfltN] at hm
                                      rw [hc, hbi] at hm
                                      have hw' : (W r : ℝ) = (OMA.SplitC8S3.cslices.getD i 0 : ℝ) := by
                                        rw [hbi.symm, hw]
                                        push_cast
                                      rw [hw']
                                      exact hm
                            ·
                              by_cases hj4 : r < 27336
                              ·
                                          set i := r - 26936 with hi_def
                                          have hbi : 26936 + i = r := by omega
                                          have hm := OMA.SplitC8S4.master i (List.mem_range.mpr (by omega))
                                          have hc := chunkmatch_c8_s4 i (by omega)
                                          have hw := wmatch_c8_s4 i (by omega)
                                          simp only [OMA.SplitC8S4.P, OMA.SplitC8S4.dfltN] at hm
                                          rw [hc, hbi] at hm
                                          have hw' : (W r : ℝ) = (OMA.SplitC8S4.cslices.getD i 0 : ℝ) := by
                                            rw [hbi.symm, hw]
                                            push_cast
                                          rw [hw']
                                          exact hm
                              ·
                                by_cases hj5 : r < 27736
                                ·
                                              set i := r - 27336 with hi_def
                                              have hbi : 27336 + i = r := by omega
                                              have hm := OMA.SplitC8S5.master i (List.mem_range.mpr (by omega))
                                              have hc := chunkmatch_c8_s5 i (by omega)
                                              have hw := wmatch_c8_s5 i (by omega)
                                              simp only [OMA.SplitC8S5.P, OMA.SplitC8S5.dfltN] at hm
                                              rw [hc, hbi] at hm
                                              have hw' : (W r : ℝ) = (OMA.SplitC8S5.cslices.getD i 0 : ℝ) := by
                                                rw [hbi.symm, hw]
                                                push_cast
                                              rw [hw']
                                              exact hm
                                ·
                                  by_cases hj6 : r < 28136
                                  ·
                                                  set i := r - 27736 with hi_def
                                                  have hbi : 27736 + i = r := by omega
                                                  have hm := OMA.SplitC8S6.master i (List.mem_range.mpr (by omega))
                                                  have hc := chunkmatch_c8_s6 i (by omega)
                                                  have hw := wmatch_c8_s6 i (by omega)
                                                  simp only [OMA.SplitC8S6.P, OMA.SplitC8S6.dfltN] at hm
                                                  rw [hc, hbi] at hm
                                                  have hw' : (W r : ℝ) = (OMA.SplitC8S6.cslices.getD i 0 : ℝ) := by
                                                    rw [hbi.symm, hw]
                                                    push_cast
                                                  rw [hw']
                                                  exact hm
                                  ·
                                    set i := r - 28136 with hi_def
                                    have hbi : 28136 + i = r := by omega
                                    have hm := OMA.SplitC8S7.master i (List.mem_range.mpr (by omega))
                                    have hc := chunkmatch_c8_s7 i (by omega)
                                    have hw := wmatch_c8_s7 i (by omega)
                                    simp only [OMA.SplitC8S7.P, OMA.SplitC8S7.dfltN] at hm
                                    rw [hc, hbi] at hm
                                    have hw' : (W r : ℝ) = (OMA.SplitC8S7.cslices.getD i 0 : ℝ) := by
                                      rw [hbi.symm, hw]
                                      push_cast
                                    rw [hw']
                                    exact hm
                  ·
                    by_cases hk9 : r < 31670
                    ·
                        by_cases hj0 : r < 28903
                        ·
                            set i := r - 28503 with hi_def
                            have hbi : 28503 + i = r := by omega
                            have hm := OMA.SplitC9S0.master i (List.mem_range.mpr (by omega))
                            have hc := chunkmatch_c9_s0 i (by omega)
                            have hw := wmatch_c9_s0 i (by omega)
                            simp only [OMA.SplitC9S0.P, OMA.SplitC9S0.dfltN] at hm
                            rw [hc, hbi] at hm
                            have hw' : (W r : ℝ) = (OMA.SplitC9S0.cslices.getD i 0 : ℝ) := by
                              rw [hbi.symm, hw]
                              push_cast
                            rw [hw']
                            exact hm
                        ·
                          by_cases hj1 : r < 29303
                          ·
                                set i := r - 28903 with hi_def
                                have hbi : 28903 + i = r := by omega
                                have hm := OMA.SplitC9S1.master i (List.mem_range.mpr (by omega))
                                have hc := chunkmatch_c9_s1 i (by omega)
                                have hw := wmatch_c9_s1 i (by omega)
                                simp only [OMA.SplitC9S1.P, OMA.SplitC9S1.dfltN] at hm
                                rw [hc, hbi] at hm
                                have hw' : (W r : ℝ) = (OMA.SplitC9S1.cslices.getD i 0 : ℝ) := by
                                  rw [hbi.symm, hw]
                                  push_cast
                                rw [hw']
                                exact hm
                          ·
                            by_cases hj2 : r < 29703
                            ·
                                    set i := r - 29303 with hi_def
                                    have hbi : 29303 + i = r := by omega
                                    have hm := OMA.SplitC9S2.master i (List.mem_range.mpr (by omega))
                                    have hc := chunkmatch_c9_s2 i (by omega)
                                    have hw := wmatch_c9_s2 i (by omega)
                                    simp only [OMA.SplitC9S2.P, OMA.SplitC9S2.dfltN] at hm
                                    rw [hc, hbi] at hm
                                    have hw' : (W r : ℝ) = (OMA.SplitC9S2.cslices.getD i 0 : ℝ) := by
                                      rw [hbi.symm, hw]
                                      push_cast
                                    rw [hw']
                                    exact hm
                            ·
                              by_cases hj3 : r < 30103
                              ·
                                        set i := r - 29703 with hi_def
                                        have hbi : 29703 + i = r := by omega
                                        have hm := OMA.SplitC9S3.master i (List.mem_range.mpr (by omega))
                                        have hc := chunkmatch_c9_s3 i (by omega)
                                        have hw := wmatch_c9_s3 i (by omega)
                                        simp only [OMA.SplitC9S3.P, OMA.SplitC9S3.dfltN] at hm
                                        rw [hc, hbi] at hm
                                        have hw' : (W r : ℝ) = (OMA.SplitC9S3.cslices.getD i 0 : ℝ) := by
                                          rw [hbi.symm, hw]
                                          push_cast
                                        rw [hw']
                                        exact hm
                              ·
                                by_cases hj4 : r < 30503
                                ·
                                            set i := r - 30103 with hi_def
                                            have hbi : 30103 + i = r := by omega
                                            have hm := OMA.SplitC9S4.master i (List.mem_range.mpr (by omega))
                                            have hc := chunkmatch_c9_s4 i (by omega)
                                            have hw := wmatch_c9_s4 i (by omega)
                                            simp only [OMA.SplitC9S4.P, OMA.SplitC9S4.dfltN] at hm
                                            rw [hc, hbi] at hm
                                            have hw' : (W r : ℝ) = (OMA.SplitC9S4.cslices.getD i 0 : ℝ) := by
                                              rw [hbi.symm, hw]
                                              push_cast
                                            rw [hw']
                                            exact hm
                                ·
                                  by_cases hj5 : r < 30903
                                  ·
                                                set i := r - 30503 with hi_def
                                                have hbi : 30503 + i = r := by omega
                                                have hm := OMA.SplitC9S5.master i (List.mem_range.mpr (by omega))
                                                have hc := chunkmatch_c9_s5 i (by omega)
                                                have hw := wmatch_c9_s5 i (by omega)
                                                simp only [OMA.SplitC9S5.P, OMA.SplitC9S5.dfltN] at hm
                                                rw [hc, hbi] at hm
                                                have hw' : (W r : ℝ) = (OMA.SplitC9S5.cslices.getD i 0 : ℝ) := by
                                                  rw [hbi.symm, hw]
                                                  push_cast
                                                rw [hw']
                                                exact hm
                                  ·
                                    by_cases hj6 : r < 31303
                                    ·
                                                    set i := r - 30903 with hi_def
                                                    have hbi : 30903 + i = r := by omega
                                                    have hm := OMA.SplitC9S6.master i (List.mem_range.mpr (by omega))
                                                    have hc := chunkmatch_c9_s6 i (by omega)
                                                    have hw := wmatch_c9_s6 i (by omega)
                                                    simp only [OMA.SplitC9S6.P, OMA.SplitC9S6.dfltN] at hm
                                                    rw [hc, hbi] at hm
                                                    have hw' : (W r : ℝ) = (OMA.SplitC9S6.cslices.getD i 0 : ℝ) := by
                                                      rw [hbi.symm, hw]
                                                      push_cast
                                                    rw [hw']
                                                    exact hm
                                    ·
                                      set i := r - 31303 with hi_def
                                      have hbi : 31303 + i = r := by omega
                                      have hm := OMA.SplitC9S7.master i (List.mem_range.mpr (by omega))
                                      have hc := chunkmatch_c9_s7 i (by omega)
                                      have hw := wmatch_c9_s7 i (by omega)
                                      simp only [OMA.SplitC9S7.P, OMA.SplitC9S7.dfltN] at hm
                                      rw [hc, hbi] at hm
                                      have hw' : (W r : ℝ) = (OMA.SplitC9S7.cslices.getD i 0 : ℝ) := by
                                        rw [hbi.symm, hw]
                                        push_cast
                                      rw [hw']
                                      exact hm
                    ·
                      by_cases hk10 : r < 34837
                      ·
                          by_cases hj0 : r < 32070
                          ·
                              set i := r - 31670 with hi_def
                              have hbi : 31670 + i = r := by omega
                              have hm := OMA.SplitC10S0.master i (List.mem_range.mpr (by omega))
                              have hc := chunkmatch_c10_s0 i (by omega)
                              have hw := wmatch_c10_s0 i (by omega)
                              simp only [OMA.SplitC10S0.P, OMA.SplitC10S0.dfltN] at hm
                              rw [hc, hbi] at hm
                              have hw' : (W r : ℝ) = (OMA.SplitC10S0.cslices.getD i 0 : ℝ) := by
                                rw [hbi.symm, hw]
                                push_cast
                              rw [hw']
                              exact hm
                          ·
                            by_cases hj1 : r < 32470
                            ·
                                  set i := r - 32070 with hi_def
                                  have hbi : 32070 + i = r := by omega
                                  have hm := OMA.SplitC10S1.master i (List.mem_range.mpr (by omega))
                                  have hc := chunkmatch_c10_s1 i (by omega)
                                  have hw := wmatch_c10_s1 i (by omega)
                                  simp only [OMA.SplitC10S1.P, OMA.SplitC10S1.dfltN] at hm
                                  rw [hc, hbi] at hm
                                  have hw' : (W r : ℝ) = (OMA.SplitC10S1.cslices.getD i 0 : ℝ) := by
                                    rw [hbi.symm, hw]
                                    push_cast
                                  rw [hw']
                                  exact hm
                            ·
                              by_cases hj2 : r < 32870
                              ·
                                      set i := r - 32470 with hi_def
                                      have hbi : 32470 + i = r := by omega
                                      have hm := OMA.SplitC10S2.master i (List.mem_range.mpr (by omega))
                                      have hc := chunkmatch_c10_s2 i (by omega)
                                      have hw := wmatch_c10_s2 i (by omega)
                                      simp only [OMA.SplitC10S2.P, OMA.SplitC10S2.dfltN] at hm
                                      rw [hc, hbi] at hm
                                      have hw' : (W r : ℝ) = (OMA.SplitC10S2.cslices.getD i 0 : ℝ) := by
                                        rw [hbi.symm, hw]
                                        push_cast
                                      rw [hw']
                                      exact hm
                              ·
                                by_cases hj3 : r < 33270
                                ·
                                          set i := r - 32870 with hi_def
                                          have hbi : 32870 + i = r := by omega
                                          have hm := OMA.SplitC10S3.master i (List.mem_range.mpr (by omega))
                                          have hc := chunkmatch_c10_s3 i (by omega)
                                          have hw := wmatch_c10_s3 i (by omega)
                                          simp only [OMA.SplitC10S3.P, OMA.SplitC10S3.dfltN] at hm
                                          rw [hc, hbi] at hm
                                          have hw' : (W r : ℝ) = (OMA.SplitC10S3.cslices.getD i 0 : ℝ) := by
                                            rw [hbi.symm, hw]
                                            push_cast
                                          rw [hw']
                                          exact hm
                                ·
                                  by_cases hj4 : r < 33670
                                  ·
                                              set i := r - 33270 with hi_def
                                              have hbi : 33270 + i = r := by omega
                                              have hm := OMA.SplitC10S4.master i (List.mem_range.mpr (by omega))
                                              have hc := chunkmatch_c10_s4 i (by omega)
                                              have hw := wmatch_c10_s4 i (by omega)
                                              simp only [OMA.SplitC10S4.P, OMA.SplitC10S4.dfltN] at hm
                                              rw [hc, hbi] at hm
                                              have hw' : (W r : ℝ) = (OMA.SplitC10S4.cslices.getD i 0 : ℝ) := by
                                                rw [hbi.symm, hw]
                                                push_cast
                                              rw [hw']
                                              exact hm
                                  ·
                                    by_cases hj5 : r < 34070
                                    ·
                                                  set i := r - 33670 with hi_def
                                                  have hbi : 33670 + i = r := by omega
                                                  have hm := OMA.SplitC10S5.master i (List.mem_range.mpr (by omega))
                                                  have hc := chunkmatch_c10_s5 i (by omega)
                                                  have hw := wmatch_c10_s5 i (by omega)
                                                  simp only [OMA.SplitC10S5.P, OMA.SplitC10S5.dfltN] at hm
                                                  rw [hc, hbi] at hm
                                                  have hw' : (W r : ℝ) = (OMA.SplitC10S5.cslices.getD i 0 : ℝ) := by
                                                    rw [hbi.symm, hw]
                                                    push_cast
                                                  rw [hw']
                                                  exact hm
                                    ·
                                      by_cases hj6 : r < 34470
                                      ·
                                                      set i := r - 34070 with hi_def
                                                      have hbi : 34070 + i = r := by omega
                                                      have hm := OMA.SplitC10S6.master i (List.mem_range.mpr (by omega))
                                                      have hc := chunkmatch_c10_s6 i (by omega)
                                                      have hw := wmatch_c10_s6 i (by omega)
                                                      simp only [OMA.SplitC10S6.P, OMA.SplitC10S6.dfltN] at hm
                                                      rw [hc, hbi] at hm
                                                      have hw' : (W r : ℝ) = (OMA.SplitC10S6.cslices.getD i 0 : ℝ) := by
                                                        rw [hbi.symm, hw]
                                                        push_cast
                                                      rw [hw']
                                                      exact hm
                                      ·
                                        set i := r - 34470 with hi_def
                                        have hbi : 34470 + i = r := by omega
                                        have hm := OMA.SplitC10S7.master i (List.mem_range.mpr (by omega))
                                        have hc := chunkmatch_c10_s7 i (by omega)
                                        have hw := wmatch_c10_s7 i (by omega)
                                        simp only [OMA.SplitC10S7.P, OMA.SplitC10S7.dfltN] at hm
                                        rw [hc, hbi] at hm
                                        have hw' : (W r : ℝ) = (OMA.SplitC10S7.cslices.getD i 0 : ℝ) := by
                                          rw [hbi.symm, hw]
                                          push_cast
                                        rw [hw']
                                        exact hm
                      ·
                        by_cases hk11 : r < 38004
                        ·
                            by_cases hj0 : r < 35237
                            ·
                                set i := r - 34837 with hi_def
                                have hbi : 34837 + i = r := by omega
                                have hm := OMA.SplitC11S0.master i (List.mem_range.mpr (by omega))
                                have hc := chunkmatch_c11_s0 i (by omega)
                                have hw := wmatch_c11_s0 i (by omega)
                                simp only [OMA.SplitC11S0.P, OMA.SplitC11S0.dfltN] at hm
                                rw [hc, hbi] at hm
                                have hw' : (W r : ℝ) = (OMA.SplitC11S0.cslices.getD i 0 : ℝ) := by
                                  rw [hbi.symm, hw]
                                  push_cast
                                rw [hw']
                                exact hm
                            ·
                              by_cases hj1 : r < 35637
                              ·
                                    set i := r - 35237 with hi_def
                                    have hbi : 35237 + i = r := by omega
                                    have hm := OMA.SplitC11S1.master i (List.mem_range.mpr (by omega))
                                    have hc := chunkmatch_c11_s1 i (by omega)
                                    have hw := wmatch_c11_s1 i (by omega)
                                    simp only [OMA.SplitC11S1.P, OMA.SplitC11S1.dfltN] at hm
                                    rw [hc, hbi] at hm
                                    have hw' : (W r : ℝ) = (OMA.SplitC11S1.cslices.getD i 0 : ℝ) := by
                                      rw [hbi.symm, hw]
                                      push_cast
                                    rw [hw']
                                    exact hm
                              ·
                                by_cases hj2 : r < 36037
                                ·
                                        set i := r - 35637 with hi_def
                                        have hbi : 35637 + i = r := by omega
                                        have hm := OMA.SplitC11S2.master i (List.mem_range.mpr (by omega))
                                        have hc := chunkmatch_c11_s2 i (by omega)
                                        have hw := wmatch_c11_s2 i (by omega)
                                        simp only [OMA.SplitC11S2.P, OMA.SplitC11S2.dfltN] at hm
                                        rw [hc, hbi] at hm
                                        have hw' : (W r : ℝ) = (OMA.SplitC11S2.cslices.getD i 0 : ℝ) := by
                                          rw [hbi.symm, hw]
                                          push_cast
                                        rw [hw']
                                        exact hm
                                ·
                                  by_cases hj3 : r < 36437
                                  ·
                                            set i := r - 36037 with hi_def
                                            have hbi : 36037 + i = r := by omega
                                            have hm := OMA.SplitC11S3.master i (List.mem_range.mpr (by omega))
                                            have hc := chunkmatch_c11_s3 i (by omega)
                                            have hw := wmatch_c11_s3 i (by omega)
                                            simp only [OMA.SplitC11S3.P, OMA.SplitC11S3.dfltN] at hm
                                            rw [hc, hbi] at hm
                                            have hw' : (W r : ℝ) = (OMA.SplitC11S3.cslices.getD i 0 : ℝ) := by
                                              rw [hbi.symm, hw]
                                              push_cast
                                            rw [hw']
                                            exact hm
                                  ·
                                    by_cases hj4 : r < 36837
                                    ·
                                                set i := r - 36437 with hi_def
                                                have hbi : 36437 + i = r := by omega
                                                have hm := OMA.SplitC11S4.master i (List.mem_range.mpr (by omega))
                                                have hc := chunkmatch_c11_s4 i (by omega)
                                                have hw := wmatch_c11_s4 i (by omega)
                                                simp only [OMA.SplitC11S4.P, OMA.SplitC11S4.dfltN] at hm
                                                rw [hc, hbi] at hm
                                                have hw' : (W r : ℝ) = (OMA.SplitC11S4.cslices.getD i 0 : ℝ) := by
                                                  rw [hbi.symm, hw]
                                                  push_cast
                                                rw [hw']
                                                exact hm
                                    ·
                                      by_cases hj5 : r < 37237
                                      ·
                                                    set i := r - 36837 with hi_def
                                                    have hbi : 36837 + i = r := by omega
                                                    have hm := OMA.SplitC11S5.master i (List.mem_range.mpr (by omega))
                                                    have hc := chunkmatch_c11_s5 i (by omega)
                                                    have hw := wmatch_c11_s5 i (by omega)
                                                    simp only [OMA.SplitC11S5.P, OMA.SplitC11S5.dfltN] at hm
                                                    rw [hc, hbi] at hm
                                                    have hw' : (W r : ℝ) = (OMA.SplitC11S5.cslices.getD i 0 : ℝ) := by
                                                      rw [hbi.symm, hw]
                                                      push_cast
                                                    rw [hw']
                                                    exact hm
                                      ·
                                        by_cases hj6 : r < 37637
                                        ·
                                                        set i := r - 37237 with hi_def
                                                        have hbi : 37237 + i = r := by omega
                                                        have hm := OMA.SplitC11S6.master i (List.mem_range.mpr (by omega))
                                                        have hc := chunkmatch_c11_s6 i (by omega)
                                                        have hw := wmatch_c11_s6 i (by omega)
                                                        simp only [OMA.SplitC11S6.P, OMA.SplitC11S6.dfltN] at hm
                                                        rw [hc, hbi] at hm
                                                        have hw' : (W r : ℝ) = (OMA.SplitC11S6.cslices.getD i 0 : ℝ) := by
                                                          rw [hbi.symm, hw]
                                                          push_cast
                                                        rw [hw']
                                                        exact hm
                                        ·
                                          set i := r - 37637 with hi_def
                                          have hbi : 37637 + i = r := by omega
                                          have hm := OMA.SplitC11S7.master i (List.mem_range.mpr (by omega))
                                          have hc := chunkmatch_c11_s7 i (by omega)
                                          have hw := wmatch_c11_s7 i (by omega)
                                          simp only [OMA.SplitC11S7.P, OMA.SplitC11S7.dfltN] at hm
                                          rw [hc, hbi] at hm
                                          have hw' : (W r : ℝ) = (OMA.SplitC11S7.cslices.getD i 0 : ℝ) := by
                                            rw [hbi.symm, hw]
                                            push_cast
                                          rw [hw']
                                          exact hm
                        ·
                          by_cases hk12 : r < 41171
                          ·
                              by_cases hj0 : r < 38404
                              ·
                                  set i := r - 38004 with hi_def
                                  have hbi : 38004 + i = r := by omega
                                  have hm := OMA.SplitC12S0.master i (List.mem_range.mpr (by omega))
                                  have hc := chunkmatch_c12_s0 i (by omega)
                                  have hw := wmatch_c12_s0 i (by omega)
                                  simp only [OMA.SplitC12S0.P, OMA.SplitC12S0.dfltN] at hm
                                  rw [hc, hbi] at hm
                                  have hw' : (W r : ℝ) = (OMA.SplitC12S0.cslices.getD i 0 : ℝ) := by
                                    rw [hbi.symm, hw]
                                    push_cast
                                  rw [hw']
                                  exact hm
                              ·
                                by_cases hj1 : r < 38804
                                ·
                                      set i := r - 38404 with hi_def
                                      have hbi : 38404 + i = r := by omega
                                      have hm := OMA.SplitC12S1.master i (List.mem_range.mpr (by omega))
                                      have hc := chunkmatch_c12_s1 i (by omega)
                                      have hw := wmatch_c12_s1 i (by omega)
                                      simp only [OMA.SplitC12S1.P, OMA.SplitC12S1.dfltN] at hm
                                      rw [hc, hbi] at hm
                                      have hw' : (W r : ℝ) = (OMA.SplitC12S1.cslices.getD i 0 : ℝ) := by
                                        rw [hbi.symm, hw]
                                        push_cast
                                      rw [hw']
                                      exact hm
                                ·
                                  by_cases hj2 : r < 39204
                                  ·
                                          set i := r - 38804 with hi_def
                                          have hbi : 38804 + i = r := by omega
                                          have hm := OMA.SplitC12S2.master i (List.mem_range.mpr (by omega))
                                          have hc := chunkmatch_c12_s2 i (by omega)
                                          have hw := wmatch_c12_s2 i (by omega)
                                          simp only [OMA.SplitC12S2.P, OMA.SplitC12S2.dfltN] at hm
                                          rw [hc, hbi] at hm
                                          have hw' : (W r : ℝ) = (OMA.SplitC12S2.cslices.getD i 0 : ℝ) := by
                                            rw [hbi.symm, hw]
                                            push_cast
                                          rw [hw']
                                          exact hm
                                  ·
                                    by_cases hj3 : r < 39604
                                    ·
                                              set i := r - 39204 with hi_def
                                              have hbi : 39204 + i = r := by omega
                                              have hm := OMA.SplitC12S3.master i (List.mem_range.mpr (by omega))
                                              have hc := chunkmatch_c12_s3 i (by omega)
                                              have hw := wmatch_c12_s3 i (by omega)
                                              simp only [OMA.SplitC12S3.P, OMA.SplitC12S3.dfltN] at hm
                                              rw [hc, hbi] at hm
                                              have hw' : (W r : ℝ) = (OMA.SplitC12S3.cslices.getD i 0 : ℝ) := by
                                                rw [hbi.symm, hw]
                                                push_cast
                                              rw [hw']
                                              exact hm
                                    ·
                                      by_cases hj4 : r < 40004
                                      ·
                                                  set i := r - 39604 with hi_def
                                                  have hbi : 39604 + i = r := by omega
                                                  have hm := OMA.SplitC12S4.master i (List.mem_range.mpr (by omega))
                                                  have hc := chunkmatch_c12_s4 i (by omega)
                                                  have hw := wmatch_c12_s4 i (by omega)
                                                  simp only [OMA.SplitC12S4.P, OMA.SplitC12S4.dfltN] at hm
                                                  rw [hc, hbi] at hm
                                                  have hw' : (W r : ℝ) = (OMA.SplitC12S4.cslices.getD i 0 : ℝ) := by
                                                    rw [hbi.symm, hw]
                                                    push_cast
                                                  rw [hw']
                                                  exact hm
                                      ·
                                        by_cases hj5 : r < 40404
                                        ·
                                                      set i := r - 40004 with hi_def
                                                      have hbi : 40004 + i = r := by omega
                                                      have hm := OMA.SplitC12S5.master i (List.mem_range.mpr (by omega))
                                                      have hc := chunkmatch_c12_s5 i (by omega)
                                                      have hw := wmatch_c12_s5 i (by omega)
                                                      simp only [OMA.SplitC12S5.P, OMA.SplitC12S5.dfltN] at hm
                                                      rw [hc, hbi] at hm
                                                      have hw' : (W r : ℝ) = (OMA.SplitC12S5.cslices.getD i 0 : ℝ) := by
                                                        rw [hbi.symm, hw]
                                                        push_cast
                                                      rw [hw']
                                                      exact hm
                                        ·
                                          by_cases hj6 : r < 40804
                                          ·
                                                          set i := r - 40404 with hi_def
                                                          have hbi : 40404 + i = r := by omega
                                                          have hm := OMA.SplitC12S6.master i (List.mem_range.mpr (by omega))
                                                          have hc := chunkmatch_c12_s6 i (by omega)
                                                          have hw := wmatch_c12_s6 i (by omega)
                                                          simp only [OMA.SplitC12S6.P, OMA.SplitC12S6.dfltN] at hm
                                                          rw [hc, hbi] at hm
                                                          have hw' : (W r : ℝ) = (OMA.SplitC12S6.cslices.getD i 0 : ℝ) := by
                                                            rw [hbi.symm, hw]
                                                            push_cast
                                                          rw [hw']
                                                          exact hm
                                          ·
                                            set i := r - 40804 with hi_def
                                            have hbi : 40804 + i = r := by omega
                                            have hm := OMA.SplitC12S7.master i (List.mem_range.mpr (by omega))
                                            have hc := chunkmatch_c12_s7 i (by omega)
                                            have hw := wmatch_c12_s7 i (by omega)
                                            simp only [OMA.SplitC12S7.P, OMA.SplitC12S7.dfltN] at hm
                                            rw [hc, hbi] at hm
                                            have hw' : (W r : ℝ) = (OMA.SplitC12S7.cslices.getD i 0 : ℝ) := by
                                              rw [hbi.symm, hw]
                                              push_cast
                                            rw [hw']
                                            exact hm
                          ·
                            by_cases hk13 : r < 44338
                            ·
                                by_cases hj0 : r < 41571
                                ·
                                    set i := r - 41171 with hi_def
                                    have hbi : 41171 + i = r := by omega
                                    have hm := OMA.SplitC13S0.master i (List.mem_range.mpr (by omega))
                                    have hc := chunkmatch_c13_s0 i (by omega)
                                    have hw := wmatch_c13_s0 i (by omega)
                                    simp only [OMA.SplitC13S0.P, OMA.SplitC13S0.dfltN] at hm
                                    rw [hc, hbi] at hm
                                    have hw' : (W r : ℝ) = (OMA.SplitC13S0.cslices.getD i 0 : ℝ) := by
                                      rw [hbi.symm, hw]
                                      push_cast
                                    rw [hw']
                                    exact hm
                                ·
                                  by_cases hj1 : r < 41971
                                  ·
                                        set i := r - 41571 with hi_def
                                        have hbi : 41571 + i = r := by omega
                                        have hm := OMA.SplitC13S1.master i (List.mem_range.mpr (by omega))
                                        have hc := chunkmatch_c13_s1 i (by omega)
                                        have hw := wmatch_c13_s1 i (by omega)
                                        simp only [OMA.SplitC13S1.P, OMA.SplitC13S1.dfltN] at hm
                                        rw [hc, hbi] at hm
                                        have hw' : (W r : ℝ) = (OMA.SplitC13S1.cslices.getD i 0 : ℝ) := by
                                          rw [hbi.symm, hw]
                                          push_cast
                                        rw [hw']
                                        exact hm
                                  ·
                                    by_cases hj2 : r < 42371
                                    ·
                                            set i := r - 41971 with hi_def
                                            have hbi : 41971 + i = r := by omega
                                            have hm := OMA.SplitC13S2.master i (List.mem_range.mpr (by omega))
                                            have hc := chunkmatch_c13_s2 i (by omega)
                                            have hw := wmatch_c13_s2 i (by omega)
                                            simp only [OMA.SplitC13S2.P, OMA.SplitC13S2.dfltN] at hm
                                            rw [hc, hbi] at hm
                                            have hw' : (W r : ℝ) = (OMA.SplitC13S2.cslices.getD i 0 : ℝ) := by
                                              rw [hbi.symm, hw]
                                              push_cast
                                            rw [hw']
                                            exact hm
                                    ·
                                      by_cases hj3 : r < 42771
                                      ·
                                                set i := r - 42371 with hi_def
                                                have hbi : 42371 + i = r := by omega
                                                have hm := OMA.SplitC13S3.master i (List.mem_range.mpr (by omega))
                                                have hc := chunkmatch_c13_s3 i (by omega)
                                                have hw := wmatch_c13_s3 i (by omega)
                                                simp only [OMA.SplitC13S3.P, OMA.SplitC13S3.dfltN] at hm
                                                rw [hc, hbi] at hm
                                                have hw' : (W r : ℝ) = (OMA.SplitC13S3.cslices.getD i 0 : ℝ) := by
                                                  rw [hbi.symm, hw]
                                                  push_cast
                                                rw [hw']
                                                exact hm
                                      ·
                                        by_cases hj4 : r < 43171
                                        ·
                                                    set i := r - 42771 with hi_def
                                                    have hbi : 42771 + i = r := by omega
                                                    have hm := OMA.SplitC13S4.master i (List.mem_range.mpr (by omega))
                                                    have hc := chunkmatch_c13_s4 i (by omega)
                                                    have hw := wmatch_c13_s4 i (by omega)
                                                    simp only [OMA.SplitC13S4.P, OMA.SplitC13S4.dfltN] at hm
                                                    rw [hc, hbi] at hm
                                                    have hw' : (W r : ℝ) = (OMA.SplitC13S4.cslices.getD i 0 : ℝ) := by
                                                      rw [hbi.symm, hw]
                                                      push_cast
                                                    rw [hw']
                                                    exact hm
                                        ·
                                          by_cases hj5 : r < 43571
                                          ·
                                                        set i := r - 43171 with hi_def
                                                        have hbi : 43171 + i = r := by omega
                                                        have hm := OMA.SplitC13S5.master i (List.mem_range.mpr (by omega))
                                                        have hc := chunkmatch_c13_s5 i (by omega)
                                                        have hw := wmatch_c13_s5 i (by omega)
                                                        simp only [OMA.SplitC13S5.P, OMA.SplitC13S5.dfltN] at hm
                                                        rw [hc, hbi] at hm
                                                        have hw' : (W r : ℝ) = (OMA.SplitC13S5.cslices.getD i 0 : ℝ) := by
                                                          rw [hbi.symm, hw]
                                                          push_cast
                                                        rw [hw']
                                                        exact hm
                                          ·
                                            by_cases hj6 : r < 43971
                                            ·
                                                            set i := r - 43571 with hi_def
                                                            have hbi : 43571 + i = r := by omega
                                                            have hm := OMA.SplitC13S6.master i (List.mem_range.mpr (by omega))
                                                            have hc := chunkmatch_c13_s6 i (by omega)
                                                            have hw := wmatch_c13_s6 i (by omega)
                                                            simp only [OMA.SplitC13S6.P, OMA.SplitC13S6.dfltN] at hm
                                                            rw [hc, hbi] at hm
                                                            have hw' : (W r : ℝ) = (OMA.SplitC13S6.cslices.getD i 0 : ℝ) := by
                                                              rw [hbi.symm, hw]
                                                              push_cast
                                                            rw [hw']
                                                            exact hm
                                            ·
                                              set i := r - 43971 with hi_def
                                              have hbi : 43971 + i = r := by omega
                                              have hm := OMA.SplitC13S7.master i (List.mem_range.mpr (by omega))
                                              have hc := chunkmatch_c13_s7 i (by omega)
                                              have hw := wmatch_c13_s7 i (by omega)
                                              simp only [OMA.SplitC13S7.P, OMA.SplitC13S7.dfltN] at hm
                                              rw [hc, hbi] at hm
                                              have hw' : (W r : ℝ) = (OMA.SplitC13S7.cslices.getD i 0 : ℝ) := by
                                                rw [hbi.symm, hw]
                                                push_cast
                                              rw [hw']
                                              exact hm
                            ·
                              by_cases hk14 : r < 47505
                              ·
                                  by_cases hj0 : r < 44738
                                  ·
                                      set i := r - 44338 with hi_def
                                      have hbi : 44338 + i = r := by omega
                                      have hm := OMA.SplitC14S0.master i (List.mem_range.mpr (by omega))
                                      have hc := chunkmatch_c14_s0 i (by omega)
                                      have hw := wmatch_c14_s0 i (by omega)
                                      simp only [OMA.SplitC14S0.P, OMA.SplitC14S0.dfltN] at hm
                                      rw [hc, hbi] at hm
                                      have hw' : (W r : ℝ) = (OMA.SplitC14S0.cslices.getD i 0 : ℝ) := by
                                        rw [hbi.symm, hw]
                                        push_cast
                                      rw [hw']
                                      exact hm
                                  ·
                                    by_cases hj1 : r < 45138
                                    ·
                                          set i := r - 44738 with hi_def
                                          have hbi : 44738 + i = r := by omega
                                          have hm := OMA.SplitC14S1.master i (List.mem_range.mpr (by omega))
                                          have hc := chunkmatch_c14_s1 i (by omega)
                                          have hw := wmatch_c14_s1 i (by omega)
                                          simp only [OMA.SplitC14S1.P, OMA.SplitC14S1.dfltN] at hm
                                          rw [hc, hbi] at hm
                                          have hw' : (W r : ℝ) = (OMA.SplitC14S1.cslices.getD i 0 : ℝ) := by
                                            rw [hbi.symm, hw]
                                            push_cast
                                          rw [hw']
                                          exact hm
                                    ·
                                      by_cases hj2 : r < 45538
                                      ·
                                              set i := r - 45138 with hi_def
                                              have hbi : 45138 + i = r := by omega
                                              have hm := OMA.SplitC14S2.master i (List.mem_range.mpr (by omega))
                                              have hc := chunkmatch_c14_s2 i (by omega)
                                              have hw := wmatch_c14_s2 i (by omega)
                                              simp only [OMA.SplitC14S2.P, OMA.SplitC14S2.dfltN] at hm
                                              rw [hc, hbi] at hm
                                              have hw' : (W r : ℝ) = (OMA.SplitC14S2.cslices.getD i 0 : ℝ) := by
                                                rw [hbi.symm, hw]
                                                push_cast
                                              rw [hw']
                                              exact hm
                                      ·
                                        by_cases hj3 : r < 45938
                                        ·
                                                  set i := r - 45538 with hi_def
                                                  have hbi : 45538 + i = r := by omega
                                                  have hm := OMA.SplitC14S3.master i (List.mem_range.mpr (by omega))
                                                  have hc := chunkmatch_c14_s3 i (by omega)
                                                  have hw := wmatch_c14_s3 i (by omega)
                                                  simp only [OMA.SplitC14S3.P, OMA.SplitC14S3.dfltN] at hm
                                                  rw [hc, hbi] at hm
                                                  have hw' : (W r : ℝ) = (OMA.SplitC14S3.cslices.getD i 0 : ℝ) := by
                                                    rw [hbi.symm, hw]
                                                    push_cast
                                                  rw [hw']
                                                  exact hm
                                        ·
                                          by_cases hj4 : r < 46338
                                          ·
                                                      set i := r - 45938 with hi_def
                                                      have hbi : 45938 + i = r := by omega
                                                      have hm := OMA.SplitC14S4.master i (List.mem_range.mpr (by omega))
                                                      have hc := chunkmatch_c14_s4 i (by omega)
                                                      have hw := wmatch_c14_s4 i (by omega)
                                                      simp only [OMA.SplitC14S4.P, OMA.SplitC14S4.dfltN] at hm
                                                      rw [hc, hbi] at hm
                                                      have hw' : (W r : ℝ) = (OMA.SplitC14S4.cslices.getD i 0 : ℝ) := by
                                                        rw [hbi.symm, hw]
                                                        push_cast
                                                      rw [hw']
                                                      exact hm
                                          ·
                                            by_cases hj5 : r < 46738
                                            ·
                                                          set i := r - 46338 with hi_def
                                                          have hbi : 46338 + i = r := by omega
                                                          have hm := OMA.SplitC14S5.master i (List.mem_range.mpr (by omega))
                                                          have hc := chunkmatch_c14_s5 i (by omega)
                                                          have hw := wmatch_c14_s5 i (by omega)
                                                          simp only [OMA.SplitC14S5.P, OMA.SplitC14S5.dfltN] at hm
                                                          rw [hc, hbi] at hm
                                                          have hw' : (W r : ℝ) = (OMA.SplitC14S5.cslices.getD i 0 : ℝ) := by
                                                            rw [hbi.symm, hw]
                                                            push_cast
                                                          rw [hw']
                                                          exact hm
                                            ·
                                              by_cases hj6 : r < 47138
                                              ·
                                                              set i := r - 46738 with hi_def
                                                              have hbi : 46738 + i = r := by omega
                                                              have hm := OMA.SplitC14S6.master i (List.mem_range.mpr (by omega))
                                                              have hc := chunkmatch_c14_s6 i (by omega)
                                                              have hw := wmatch_c14_s6 i (by omega)
                                                              simp only [OMA.SplitC14S6.P, OMA.SplitC14S6.dfltN] at hm
                                                              rw [hc, hbi] at hm
                                                              have hw' : (W r : ℝ) = (OMA.SplitC14S6.cslices.getD i 0 : ℝ) := by
                                                                rw [hbi.symm, hw]
                                                                push_cast
                                                              rw [hw']
                                                              exact hm
                                              ·
                                                set i := r - 47138 with hi_def
                                                have hbi : 47138 + i = r := by omega
                                                have hm := OMA.SplitC14S7.master i (List.mem_range.mpr (by omega))
                                                have hc := chunkmatch_c14_s7 i (by omega)
                                                have hw := wmatch_c14_s7 i (by omega)
                                                simp only [OMA.SplitC14S7.P, OMA.SplitC14S7.dfltN] at hm
                                                rw [hc, hbi] at hm
                                                have hw' : (W r : ℝ) = (OMA.SplitC14S7.cslices.getD i 0 : ℝ) := by
                                                  rw [hbi.symm, hw]
                                                  push_cast
                                                rw [hw']
                                                exact hm
                              ·
                                by_cases hk15 : r < 50672
                                ·
                                    by_cases hj0 : r < 47905
                                    ·
                                        set i := r - 47505 with hi_def
                                        have hbi : 47505 + i = r := by omega
                                        have hm := OMA.SplitC15S0.master i (List.mem_range.mpr (by omega))
                                        have hc := chunkmatch_c15_s0 i (by omega)
                                        have hw := wmatch_c15_s0 i (by omega)
                                        simp only [OMA.SplitC15S0.P, OMA.SplitC15S0.dfltN] at hm
                                        rw [hc, hbi] at hm
                                        have hw' : (W r : ℝ) = (OMA.SplitC15S0.cslices.getD i 0 : ℝ) := by
                                          rw [hbi.symm, hw]
                                          push_cast
                                        rw [hw']
                                        exact hm
                                    ·
                                      by_cases hj1 : r < 48305
                                      ·
                                            set i := r - 47905 with hi_def
                                            have hbi : 47905 + i = r := by omega
                                            have hm := OMA.SplitC15S1.master i (List.mem_range.mpr (by omega))
                                            have hc := chunkmatch_c15_s1 i (by omega)
                                            have hw := wmatch_c15_s1 i (by omega)
                                            simp only [OMA.SplitC15S1.P, OMA.SplitC15S1.dfltN] at hm
                                            rw [hc, hbi] at hm
                                            have hw' : (W r : ℝ) = (OMA.SplitC15S1.cslices.getD i 0 : ℝ) := by
                                              rw [hbi.symm, hw]
                                              push_cast
                                            rw [hw']
                                            exact hm
                                      ·
                                        by_cases hj2 : r < 48705
                                        ·
                                                set i := r - 48305 with hi_def
                                                have hbi : 48305 + i = r := by omega
                                                have hm := OMA.SplitC15S2.master i (List.mem_range.mpr (by omega))
                                                have hc := chunkmatch_c15_s2 i (by omega)
                                                have hw := wmatch_c15_s2 i (by omega)
                                                simp only [OMA.SplitC15S2.P, OMA.SplitC15S2.dfltN] at hm
                                                rw [hc, hbi] at hm
                                                have hw' : (W r : ℝ) = (OMA.SplitC15S2.cslices.getD i 0 : ℝ) := by
                                                  rw [hbi.symm, hw]
                                                  push_cast
                                                rw [hw']
                                                exact hm
                                        ·
                                          by_cases hj3 : r < 49105
                                          ·
                                                    set i := r - 48705 with hi_def
                                                    have hbi : 48705 + i = r := by omega
                                                    have hm := OMA.SplitC15S3.master i (List.mem_range.mpr (by omega))
                                                    have hc := chunkmatch_c15_s3 i (by omega)
                                                    have hw := wmatch_c15_s3 i (by omega)
                                                    simp only [OMA.SplitC15S3.P, OMA.SplitC15S3.dfltN] at hm
                                                    rw [hc, hbi] at hm
                                                    have hw' : (W r : ℝ) = (OMA.SplitC15S3.cslices.getD i 0 : ℝ) := by
                                                      rw [hbi.symm, hw]
                                                      push_cast
                                                    rw [hw']
                                                    exact hm
                                          ·
                                            by_cases hj4 : r < 49505
                                            ·
                                                        set i := r - 49105 with hi_def
                                                        have hbi : 49105 + i = r := by omega
                                                        have hm := OMA.SplitC15S4.master i (List.mem_range.mpr (by omega))
                                                        have hc := chunkmatch_c15_s4 i (by omega)
                                                        have hw := wmatch_c15_s4 i (by omega)
                                                        simp only [OMA.SplitC15S4.P, OMA.SplitC15S4.dfltN] at hm
                                                        rw [hc, hbi] at hm
                                                        have hw' : (W r : ℝ) = (OMA.SplitC15S4.cslices.getD i 0 : ℝ) := by
                                                          rw [hbi.symm, hw]
                                                          push_cast
                                                        rw [hw']
                                                        exact hm
                                            ·
                                              by_cases hj5 : r < 49905
                                              ·
                                                            set i := r - 49505 with hi_def
                                                            have hbi : 49505 + i = r := by omega
                                                            have hm := OMA.SplitC15S5.master i (List.mem_range.mpr (by omega))
                                                            have hc := chunkmatch_c15_s5 i (by omega)
                                                            have hw := wmatch_c15_s5 i (by omega)
                                                            simp only [OMA.SplitC15S5.P, OMA.SplitC15S5.dfltN] at hm
                                                            rw [hc, hbi] at hm
                                                            have hw' : (W r : ℝ) = (OMA.SplitC15S5.cslices.getD i 0 : ℝ) := by
                                                              rw [hbi.symm, hw]
                                                              push_cast
                                                            rw [hw']
                                                            exact hm
                                              ·
                                                by_cases hj6 : r < 50305
                                                ·
                                                                set i := r - 49905 with hi_def
                                                                have hbi : 49905 + i = r := by omega
                                                                have hm := OMA.SplitC15S6.master i (List.mem_range.mpr (by omega))
                                                                have hc := chunkmatch_c15_s6 i (by omega)
                                                                have hw := wmatch_c15_s6 i (by omega)
                                                                simp only [OMA.SplitC15S6.P, OMA.SplitC15S6.dfltN] at hm
                                                                rw [hc, hbi] at hm
                                                                have hw' : (W r : ℝ) = (OMA.SplitC15S6.cslices.getD i 0 : ℝ) := by
                                                                  rw [hbi.symm, hw]
                                                                  push_cast
                                                                rw [hw']
                                                                exact hm
                                                ·
                                                  set i := r - 50305 with hi_def
                                                  have hbi : 50305 + i = r := by omega
                                                  have hm := OMA.SplitC15S7.master i (List.mem_range.mpr (by omega))
                                                  have hc := chunkmatch_c15_s7 i (by omega)
                                                  have hw := wmatch_c15_s7 i (by omega)
                                                  simp only [OMA.SplitC15S7.P, OMA.SplitC15S7.dfltN] at hm
                                                  rw [hc, hbi] at hm
                                                  have hw' : (W r : ℝ) = (OMA.SplitC15S7.cslices.getD i 0 : ℝ) := by
                                                    rw [hbi.symm, hw]
                                                    push_cast
                                                  rw [hw']
                                                  exact hm
                                ·
                                  by_cases hk16 : r < 53839
                                  ·
                                      by_cases hj0 : r < 51072
                                      ·
                                          set i := r - 50672 with hi_def
                                          have hbi : 50672 + i = r := by omega
                                          have hm := OMA.SplitC16S0.master i (List.mem_range.mpr (by omega))
                                          have hc := chunkmatch_c16_s0 i (by omega)
                                          have hw := wmatch_c16_s0 i (by omega)
                                          simp only [OMA.SplitC16S0.P, OMA.SplitC16S0.dfltN] at hm
                                          rw [hc, hbi] at hm
                                          have hw' : (W r : ℝ) = (OMA.SplitC16S0.cslices.getD i 0 : ℝ) := by
                                            rw [hbi.symm, hw]
                                            push_cast
                                          rw [hw']
                                          exact hm
                                      ·
                                        by_cases hj1 : r < 51472
                                        ·
                                              set i := r - 51072 with hi_def
                                              have hbi : 51072 + i = r := by omega
                                              have hm := OMA.SplitC16S1.master i (List.mem_range.mpr (by omega))
                                              have hc := chunkmatch_c16_s1 i (by omega)
                                              have hw := wmatch_c16_s1 i (by omega)
                                              simp only [OMA.SplitC16S1.P, OMA.SplitC16S1.dfltN] at hm
                                              rw [hc, hbi] at hm
                                              have hw' : (W r : ℝ) = (OMA.SplitC16S1.cslices.getD i 0 : ℝ) := by
                                                rw [hbi.symm, hw]
                                                push_cast
                                              rw [hw']
                                              exact hm
                                        ·
                                          by_cases hj2 : r < 51872
                                          ·
                                                  set i := r - 51472 with hi_def
                                                  have hbi : 51472 + i = r := by omega
                                                  have hm := OMA.SplitC16S2.master i (List.mem_range.mpr (by omega))
                                                  have hc := chunkmatch_c16_s2 i (by omega)
                                                  have hw := wmatch_c16_s2 i (by omega)
                                                  simp only [OMA.SplitC16S2.P, OMA.SplitC16S2.dfltN] at hm
                                                  rw [hc, hbi] at hm
                                                  have hw' : (W r : ℝ) = (OMA.SplitC16S2.cslices.getD i 0 : ℝ) := by
                                                    rw [hbi.symm, hw]
                                                    push_cast
                                                  rw [hw']
                                                  exact hm
                                          ·
                                            by_cases hj3 : r < 52272
                                            ·
                                                      set i := r - 51872 with hi_def
                                                      have hbi : 51872 + i = r := by omega
                                                      have hm := OMA.SplitC16S3.master i (List.mem_range.mpr (by omega))
                                                      have hc := chunkmatch_c16_s3 i (by omega)
                                                      have hw := wmatch_c16_s3 i (by omega)
                                                      simp only [OMA.SplitC16S3.P, OMA.SplitC16S3.dfltN] at hm
                                                      rw [hc, hbi] at hm
                                                      have hw' : (W r : ℝ) = (OMA.SplitC16S3.cslices.getD i 0 : ℝ) := by
                                                        rw [hbi.symm, hw]
                                                        push_cast
                                                      rw [hw']
                                                      exact hm
                                            ·
                                              by_cases hj4 : r < 52672
                                              ·
                                                          set i := r - 52272 with hi_def
                                                          have hbi : 52272 + i = r := by omega
                                                          have hm := OMA.SplitC16S4.master i (List.mem_range.mpr (by omega))
                                                          have hc := chunkmatch_c16_s4 i (by omega)
                                                          have hw := wmatch_c16_s4 i (by omega)
                                                          simp only [OMA.SplitC16S4.P, OMA.SplitC16S4.dfltN] at hm
                                                          rw [hc, hbi] at hm
                                                          have hw' : (W r : ℝ) = (OMA.SplitC16S4.cslices.getD i 0 : ℝ) := by
                                                            rw [hbi.symm, hw]
                                                            push_cast
                                                          rw [hw']
                                                          exact hm
                                              ·
                                                by_cases hj5 : r < 53072
                                                ·
                                                              set i := r - 52672 with hi_def
                                                              have hbi : 52672 + i = r := by omega
                                                              have hm := OMA.SplitC16S5.master i (List.mem_range.mpr (by omega))
                                                              have hc := chunkmatch_c16_s5 i (by omega)
                                                              have hw := wmatch_c16_s5 i (by omega)
                                                              simp only [OMA.SplitC16S5.P, OMA.SplitC16S5.dfltN] at hm
                                                              rw [hc, hbi] at hm
                                                              have hw' : (W r : ℝ) = (OMA.SplitC16S5.cslices.getD i 0 : ℝ) := by
                                                                rw [hbi.symm, hw]
                                                                push_cast
                                                              rw [hw']
                                                              exact hm
                                                ·
                                                  by_cases hj6 : r < 53472
                                                  ·
                                                                  set i := r - 53072 with hi_def
                                                                  have hbi : 53072 + i = r := by omega
                                                                  have hm := OMA.SplitC16S6.master i (List.mem_range.mpr (by omega))
                                                                  have hc := chunkmatch_c16_s6 i (by omega)
                                                                  have hw := wmatch_c16_s6 i (by omega)
                                                                  simp only [OMA.SplitC16S6.P, OMA.SplitC16S6.dfltN] at hm
                                                                  rw [hc, hbi] at hm
                                                                  have hw' : (W r : ℝ) = (OMA.SplitC16S6.cslices.getD i 0 : ℝ) := by
                                                                    rw [hbi.symm, hw]
                                                                    push_cast
                                                                  rw [hw']
                                                                  exact hm
                                                  ·
                                                    set i := r - 53472 with hi_def
                                                    have hbi : 53472 + i = r := by omega
                                                    have hm := OMA.SplitC16S7.master i (List.mem_range.mpr (by omega))
                                                    have hc := chunkmatch_c16_s7 i (by omega)
                                                    have hw := wmatch_c16_s7 i (by omega)
                                                    simp only [OMA.SplitC16S7.P, OMA.SplitC16S7.dfltN] at hm
                                                    rw [hc, hbi] at hm
                                                    have hw' : (W r : ℝ) = (OMA.SplitC16S7.cslices.getD i 0 : ℝ) := by
                                                      rw [hbi.symm, hw]
                                                      push_cast
                                                    rw [hw']
                                                    exact hm
                                  ·
                                    by_cases hk17 : r < 57006
                                    ·
                                        by_cases hj0 : r < 54239
                                        ·
                                            set i := r - 53839 with hi_def
                                            have hbi : 53839 + i = r := by omega
                                            have hm := OMA.SplitC17S0.master i (List.mem_range.mpr (by omega))
                                            have hc := chunkmatch_c17_s0 i (by omega)
                                            have hw := wmatch_c17_s0 i (by omega)
                                            simp only [OMA.SplitC17S0.P, OMA.SplitC17S0.dfltN] at hm
                                            rw [hc, hbi] at hm
                                            have hw' : (W r : ℝ) = (OMA.SplitC17S0.cslices.getD i 0 : ℝ) := by
                                              rw [hbi.symm, hw]
                                              push_cast
                                            rw [hw']
                                            exact hm
                                        ·
                                          by_cases hj1 : r < 54639
                                          ·
                                                set i := r - 54239 with hi_def
                                                have hbi : 54239 + i = r := by omega
                                                have hm := OMA.SplitC17S1.master i (List.mem_range.mpr (by omega))
                                                have hc := chunkmatch_c17_s1 i (by omega)
                                                have hw := wmatch_c17_s1 i (by omega)
                                                simp only [OMA.SplitC17S1.P, OMA.SplitC17S1.dfltN] at hm
                                                rw [hc, hbi] at hm
                                                have hw' : (W r : ℝ) = (OMA.SplitC17S1.cslices.getD i 0 : ℝ) := by
                                                  rw [hbi.symm, hw]
                                                  push_cast
                                                rw [hw']
                                                exact hm
                                          ·
                                            by_cases hj2 : r < 55039
                                            ·
                                                    set i := r - 54639 with hi_def
                                                    have hbi : 54639 + i = r := by omega
                                                    have hm := OMA.SplitC17S2.master i (List.mem_range.mpr (by omega))
                                                    have hc := chunkmatch_c17_s2 i (by omega)
                                                    have hw := wmatch_c17_s2 i (by omega)
                                                    simp only [OMA.SplitC17S2.P, OMA.SplitC17S2.dfltN] at hm
                                                    rw [hc, hbi] at hm
                                                    have hw' : (W r : ℝ) = (OMA.SplitC17S2.cslices.getD i 0 : ℝ) := by
                                                      rw [hbi.symm, hw]
                                                      push_cast
                                                    rw [hw']
                                                    exact hm
                                            ·
                                              by_cases hj3 : r < 55439
                                              ·
                                                        set i := r - 55039 with hi_def
                                                        have hbi : 55039 + i = r := by omega
                                                        have hm := OMA.SplitC17S3.master i (List.mem_range.mpr (by omega))
                                                        have hc := chunkmatch_c17_s3 i (by omega)
                                                        have hw := wmatch_c17_s3 i (by omega)
                                                        simp only [OMA.SplitC17S3.P, OMA.SplitC17S3.dfltN] at hm
                                                        rw [hc, hbi] at hm
                                                        have hw' : (W r : ℝ) = (OMA.SplitC17S3.cslices.getD i 0 : ℝ) := by
                                                          rw [hbi.symm, hw]
                                                          push_cast
                                                        rw [hw']
                                                        exact hm
                                              ·
                                                by_cases hj4 : r < 55839
                                                ·
                                                            set i := r - 55439 with hi_def
                                                            have hbi : 55439 + i = r := by omega
                                                            have hm := OMA.SplitC17S4.master i (List.mem_range.mpr (by omega))
                                                            have hc := chunkmatch_c17_s4 i (by omega)
                                                            have hw := wmatch_c17_s4 i (by omega)
                                                            simp only [OMA.SplitC17S4.P, OMA.SplitC17S4.dfltN] at hm
                                                            rw [hc, hbi] at hm
                                                            have hw' : (W r : ℝ) = (OMA.SplitC17S4.cslices.getD i 0 : ℝ) := by
                                                              rw [hbi.symm, hw]
                                                              push_cast
                                                            rw [hw']
                                                            exact hm
                                                ·
                                                  by_cases hj5 : r < 56239
                                                  ·
                                                                set i := r - 55839 with hi_def
                                                                have hbi : 55839 + i = r := by omega
                                                                have hm := OMA.SplitC17S5.master i (List.mem_range.mpr (by omega))
                                                                have hc := chunkmatch_c17_s5 i (by omega)
                                                                have hw := wmatch_c17_s5 i (by omega)
                                                                simp only [OMA.SplitC17S5.P, OMA.SplitC17S5.dfltN] at hm
                                                                rw [hc, hbi] at hm
                                                                have hw' : (W r : ℝ) = (OMA.SplitC17S5.cslices.getD i 0 : ℝ) := by
                                                                  rw [hbi.symm, hw]
                                                                  push_cast
                                                                rw [hw']
                                                                exact hm
                                                  ·
                                                    by_cases hj6 : r < 56639
                                                    ·
                                                                    set i := r - 56239 with hi_def
                                                                    have hbi : 56239 + i = r := by omega
                                                                    have hm := OMA.SplitC17S6.master i (List.mem_range.mpr (by omega))
                                                                    have hc := chunkmatch_c17_s6 i (by omega)
                                                                    have hw := wmatch_c17_s6 i (by omega)
                                                                    simp only [OMA.SplitC17S6.P, OMA.SplitC17S6.dfltN] at hm
                                                                    rw [hc, hbi] at hm
                                                                    have hw' : (W r : ℝ) = (OMA.SplitC17S6.cslices.getD i 0 : ℝ) := by
                                                                      rw [hbi.symm, hw]
                                                                      push_cast
                                                                    rw [hw']
                                                                    exact hm
                                                    ·
                                                      set i := r - 56639 with hi_def
                                                      have hbi : 56639 + i = r := by omega
                                                      have hm := OMA.SplitC17S7.master i (List.mem_range.mpr (by omega))
                                                      have hc := chunkmatch_c17_s7 i (by omega)
                                                      have hw := wmatch_c17_s7 i (by omega)
                                                      simp only [OMA.SplitC17S7.P, OMA.SplitC17S7.dfltN] at hm
                                                      rw [hc, hbi] at hm
                                                      have hw' : (W r : ℝ) = (OMA.SplitC17S7.cslices.getD i 0 : ℝ) := by
                                                        rw [hbi.symm, hw]
                                                        push_cast
                                                      rw [hw']
                                                      exact hm
                                    ·
                                      by_cases hk18 : r < 60173
                                      ·
                                          by_cases hj0 : r < 57406
                                          ·
                                              set i := r - 57006 with hi_def
                                              have hbi : 57006 + i = r := by omega
                                              have hm := OMA.SplitC18S0.master i (List.mem_range.mpr (by omega))
                                              have hc := chunkmatch_c18_s0 i (by omega)
                                              have hw := wmatch_c18_s0 i (by omega)
                                              simp only [OMA.SplitC18S0.P, OMA.SplitC18S0.dfltN] at hm
                                              rw [hc, hbi] at hm
                                              have hw' : (W r : ℝ) = (OMA.SplitC18S0.cslices.getD i 0 : ℝ) := by
                                                rw [hbi.symm, hw]
                                                push_cast
                                              rw [hw']
                                              exact hm
                                          ·
                                            by_cases hj1 : r < 57806
                                            ·
                                                  set i := r - 57406 with hi_def
                                                  have hbi : 57406 + i = r := by omega
                                                  have hm := OMA.SplitC18S1.master i (List.mem_range.mpr (by omega))
                                                  have hc := chunkmatch_c18_s1 i (by omega)
                                                  have hw := wmatch_c18_s1 i (by omega)
                                                  simp only [OMA.SplitC18S1.P, OMA.SplitC18S1.dfltN] at hm
                                                  rw [hc, hbi] at hm
                                                  have hw' : (W r : ℝ) = (OMA.SplitC18S1.cslices.getD i 0 : ℝ) := by
                                                    rw [hbi.symm, hw]
                                                    push_cast
                                                  rw [hw']
                                                  exact hm
                                            ·
                                              by_cases hj2 : r < 58206
                                              ·
                                                      set i := r - 57806 with hi_def
                                                      have hbi : 57806 + i = r := by omega
                                                      have hm := OMA.SplitC18S2.master i (List.mem_range.mpr (by omega))
                                                      have hc := chunkmatch_c18_s2 i (by omega)
                                                      have hw := wmatch_c18_s2 i (by omega)
                                                      simp only [OMA.SplitC18S2.P, OMA.SplitC18S2.dfltN] at hm
                                                      rw [hc, hbi] at hm
                                                      have hw' : (W r : ℝ) = (OMA.SplitC18S2.cslices.getD i 0 : ℝ) := by
                                                        rw [hbi.symm, hw]
                                                        push_cast
                                                      rw [hw']
                                                      exact hm
                                              ·
                                                by_cases hj3 : r < 58606
                                                ·
                                                          set i := r - 58206 with hi_def
                                                          have hbi : 58206 + i = r := by omega
                                                          have hm := OMA.SplitC18S3.master i (List.mem_range.mpr (by omega))
                                                          have hc := chunkmatch_c18_s3 i (by omega)
                                                          have hw := wmatch_c18_s3 i (by omega)
                                                          simp only [OMA.SplitC18S3.P, OMA.SplitC18S3.dfltN] at hm
                                                          rw [hc, hbi] at hm
                                                          have hw' : (W r : ℝ) = (OMA.SplitC18S3.cslices.getD i 0 : ℝ) := by
                                                            rw [hbi.symm, hw]
                                                            push_cast
                                                          rw [hw']
                                                          exact hm
                                                ·
                                                  by_cases hj4 : r < 59006
                                                  ·
                                                              set i := r - 58606 with hi_def
                                                              have hbi : 58606 + i = r := by omega
                                                              have hm := OMA.SplitC18S4.master i (List.mem_range.mpr (by omega))
                                                              have hc := chunkmatch_c18_s4 i (by omega)
                                                              have hw := wmatch_c18_s4 i (by omega)
                                                              simp only [OMA.SplitC18S4.P, OMA.SplitC18S4.dfltN] at hm
                                                              rw [hc, hbi] at hm
                                                              have hw' : (W r : ℝ) = (OMA.SplitC18S4.cslices.getD i 0 : ℝ) := by
                                                                rw [hbi.symm, hw]
                                                                push_cast
                                                              rw [hw']
                                                              exact hm
                                                  ·
                                                    by_cases hj5 : r < 59406
                                                    ·
                                                                  set i := r - 59006 with hi_def
                                                                  have hbi : 59006 + i = r := by omega
                                                                  have hm := OMA.SplitC18S5.master i (List.mem_range.mpr (by omega))
                                                                  have hc := chunkmatch_c18_s5 i (by omega)
                                                                  have hw := wmatch_c18_s5 i (by omega)
                                                                  simp only [OMA.SplitC18S5.P, OMA.SplitC18S5.dfltN] at hm
                                                                  rw [hc, hbi] at hm
                                                                  have hw' : (W r : ℝ) = (OMA.SplitC18S5.cslices.getD i 0 : ℝ) := by
                                                                    rw [hbi.symm, hw]
                                                                    push_cast
                                                                  rw [hw']
                                                                  exact hm
                                                    ·
                                                      by_cases hj6 : r < 59806
                                                      ·
                                                                      set i := r - 59406 with hi_def
                                                                      have hbi : 59406 + i = r := by omega
                                                                      have hm := OMA.SplitC18S6.master i (List.mem_range.mpr (by omega))
                                                                      have hc := chunkmatch_c18_s6 i (by omega)
                                                                      have hw := wmatch_c18_s6 i (by omega)
                                                                      simp only [OMA.SplitC18S6.P, OMA.SplitC18S6.dfltN] at hm
                                                                      rw [hc, hbi] at hm
                                                                      have hw' : (W r : ℝ) = (OMA.SplitC18S6.cslices.getD i 0 : ℝ) := by
                                                                        rw [hbi.symm, hw]
                                                                        push_cast
                                                                      rw [hw']
                                                                      exact hm
                                                      ·
                                                        set i := r - 59806 with hi_def
                                                        have hbi : 59806 + i = r := by omega
                                                        have hm := OMA.SplitC18S7.master i (List.mem_range.mpr (by omega))
                                                        have hc := chunkmatch_c18_s7 i (by omega)
                                                        have hw := wmatch_c18_s7 i (by omega)
                                                        simp only [OMA.SplitC18S7.P, OMA.SplitC18S7.dfltN] at hm
                                                        rw [hc, hbi] at hm
                                                        have hw' : (W r : ℝ) = (OMA.SplitC18S7.cslices.getD i 0 : ℝ) := by
                                                          rw [hbi.symm, hw]
                                                          push_cast
                                                        rw [hw']
                                                        exact hm
                                      ·
                                        by_cases hk19 : r < 63340
                                        ·
                                            by_cases hj0 : r < 60573
                                            ·
                                                set i := r - 60173 with hi_def
                                                have hbi : 60173 + i = r := by omega
                                                have hm := OMA.SplitC19S0.master i (List.mem_range.mpr (by omega))
                                                have hc := chunkmatch_c19_s0 i (by omega)
                                                have hw := wmatch_c19_s0 i (by omega)
                                                simp only [OMA.SplitC19S0.P, OMA.SplitC19S0.dfltN] at hm
                                                rw [hc, hbi] at hm
                                                have hw' : (W r : ℝ) = (OMA.SplitC19S0.cslices.getD i 0 : ℝ) := by
                                                  rw [hbi.symm, hw]
                                                  push_cast
                                                rw [hw']
                                                exact hm
                                            ·
                                              by_cases hj1 : r < 60973
                                              ·
                                                    set i := r - 60573 with hi_def
                                                    have hbi : 60573 + i = r := by omega
                                                    have hm := OMA.SplitC19S1.master i (List.mem_range.mpr (by omega))
                                                    have hc := chunkmatch_c19_s1 i (by omega)
                                                    have hw := wmatch_c19_s1 i (by omega)
                                                    simp only [OMA.SplitC19S1.P, OMA.SplitC19S1.dfltN] at hm
                                                    rw [hc, hbi] at hm
                                                    have hw' : (W r : ℝ) = (OMA.SplitC19S1.cslices.getD i 0 : ℝ) := by
                                                      rw [hbi.symm, hw]
                                                      push_cast
                                                    rw [hw']
                                                    exact hm
                                              ·
                                                by_cases hj2 : r < 61373
                                                ·
                                                        set i := r - 60973 with hi_def
                                                        have hbi : 60973 + i = r := by omega
                                                        have hm := OMA.SplitC19S2.master i (List.mem_range.mpr (by omega))
                                                        have hc := chunkmatch_c19_s2 i (by omega)
                                                        have hw := wmatch_c19_s2 i (by omega)
                                                        simp only [OMA.SplitC19S2.P, OMA.SplitC19S2.dfltN] at hm
                                                        rw [hc, hbi] at hm
                                                        have hw' : (W r : ℝ) = (OMA.SplitC19S2.cslices.getD i 0 : ℝ) := by
                                                          rw [hbi.symm, hw]
                                                          push_cast
                                                        rw [hw']
                                                        exact hm
                                                ·
                                                  by_cases hj3 : r < 61773
                                                  ·
                                                            set i := r - 61373 with hi_def
                                                            have hbi : 61373 + i = r := by omega
                                                            have hm := OMA.SplitC19S3.master i (List.mem_range.mpr (by omega))
                                                            have hc := chunkmatch_c19_s3 i (by omega)
                                                            have hw := wmatch_c19_s3 i (by omega)
                                                            simp only [OMA.SplitC19S3.P, OMA.SplitC19S3.dfltN] at hm
                                                            rw [hc, hbi] at hm
                                                            have hw' : (W r : ℝ) = (OMA.SplitC19S3.cslices.getD i 0 : ℝ) := by
                                                              rw [hbi.symm, hw]
                                                              push_cast
                                                            rw [hw']
                                                            exact hm
                                                  ·
                                                    by_cases hj4 : r < 62173
                                                    ·
                                                                set i := r - 61773 with hi_def
                                                                have hbi : 61773 + i = r := by omega
                                                                have hm := OMA.SplitC19S4.master i (List.mem_range.mpr (by omega))
                                                                have hc := chunkmatch_c19_s4 i (by omega)
                                                                have hw := wmatch_c19_s4 i (by omega)
                                                                simp only [OMA.SplitC19S4.P, OMA.SplitC19S4.dfltN] at hm
                                                                rw [hc, hbi] at hm
                                                                have hw' : (W r : ℝ) = (OMA.SplitC19S4.cslices.getD i 0 : ℝ) := by
                                                                  rw [hbi.symm, hw]
                                                                  push_cast
                                                                rw [hw']
                                                                exact hm
                                                    ·
                                                      by_cases hj5 : r < 62573
                                                      ·
                                                                    set i := r - 62173 with hi_def
                                                                    have hbi : 62173 + i = r := by omega
                                                                    have hm := OMA.SplitC19S5.master i (List.mem_range.mpr (by omega))
                                                                    have hc := chunkmatch_c19_s5 i (by omega)
                                                                    have hw := wmatch_c19_s5 i (by omega)
                                                                    simp only [OMA.SplitC19S5.P, OMA.SplitC19S5.dfltN] at hm
                                                                    rw [hc, hbi] at hm
                                                                    have hw' : (W r : ℝ) = (OMA.SplitC19S5.cslices.getD i 0 : ℝ) := by
                                                                      rw [hbi.symm, hw]
                                                                      push_cast
                                                                    rw [hw']
                                                                    exact hm
                                                      ·
                                                        by_cases hj6 : r < 62973
                                                        ·
                                                                        set i := r - 62573 with hi_def
                                                                        have hbi : 62573 + i = r := by omega
                                                                        have hm := OMA.SplitC19S6.master i (List.mem_range.mpr (by omega))
                                                                        have hc := chunkmatch_c19_s6 i (by omega)
                                                                        have hw := wmatch_c19_s6 i (by omega)
                                                                        simp only [OMA.SplitC19S6.P, OMA.SplitC19S6.dfltN] at hm
                                                                        rw [hc, hbi] at hm
                                                                        have hw' : (W r : ℝ) = (OMA.SplitC19S6.cslices.getD i 0 : ℝ) := by
                                                                          rw [hbi.symm, hw]
                                                                          push_cast
                                                                        rw [hw']
                                                                        exact hm
                                                        ·
                                                          set i := r - 62973 with hi_def
                                                          have hbi : 62973 + i = r := by omega
                                                          have hm := OMA.SplitC19S7.master i (List.mem_range.mpr (by omega))
                                                          have hc := chunkmatch_c19_s7 i (by omega)
                                                          have hw := wmatch_c19_s7 i (by omega)
                                                          simp only [OMA.SplitC19S7.P, OMA.SplitC19S7.dfltN] at hm
                                                          rw [hc, hbi] at hm
                                                          have hw' : (W r : ℝ) = (OMA.SplitC19S7.cslices.getD i 0 : ℝ) := by
                                                            rw [hbi.symm, hw]
                                                            push_cast
                                                          rw [hw']
                                                          exact hm
                                        ·
                                          by_cases hk20 : r < 66507
                                          ·
                                              by_cases hj0 : r < 63740
                                              ·
                                                  set i := r - 63340 with hi_def
                                                  have hbi : 63340 + i = r := by omega
                                                  have hm := OMA.SplitC20S0.master i (List.mem_range.mpr (by omega))
                                                  have hc := chunkmatch_c20_s0 i (by omega)
                                                  have hw := wmatch_c20_s0 i (by omega)
                                                  simp only [OMA.SplitC20S0.P, OMA.SplitC20S0.dfltN] at hm
                                                  rw [hc, hbi] at hm
                                                  have hw' : (W r : ℝ) = (OMA.SplitC20S0.cslices.getD i 0 : ℝ) := by
                                                    rw [hbi.symm, hw]
                                                    push_cast
                                                  rw [hw']
                                                  exact hm
                                              ·
                                                by_cases hj1 : r < 64140
                                                ·
                                                      set i := r - 63740 with hi_def
                                                      have hbi : 63740 + i = r := by omega
                                                      have hm := OMA.SplitC20S1.master i (List.mem_range.mpr (by omega))
                                                      have hc := chunkmatch_c20_s1 i (by omega)
                                                      have hw := wmatch_c20_s1 i (by omega)
                                                      simp only [OMA.SplitC20S1.P, OMA.SplitC20S1.dfltN] at hm
                                                      rw [hc, hbi] at hm
                                                      have hw' : (W r : ℝ) = (OMA.SplitC20S1.cslices.getD i 0 : ℝ) := by
                                                        rw [hbi.symm, hw]
                                                        push_cast
                                                      rw [hw']
                                                      exact hm
                                                ·
                                                  by_cases hj2 : r < 64540
                                                  ·
                                                          set i := r - 64140 with hi_def
                                                          have hbi : 64140 + i = r := by omega
                                                          have hm := OMA.SplitC20S2.master i (List.mem_range.mpr (by omega))
                                                          have hc := chunkmatch_c20_s2 i (by omega)
                                                          have hw := wmatch_c20_s2 i (by omega)
                                                          simp only [OMA.SplitC20S2.P, OMA.SplitC20S2.dfltN] at hm
                                                          rw [hc, hbi] at hm
                                                          have hw' : (W r : ℝ) = (OMA.SplitC20S2.cslices.getD i 0 : ℝ) := by
                                                            rw [hbi.symm, hw]
                                                            push_cast
                                                          rw [hw']
                                                          exact hm
                                                  ·
                                                    by_cases hj3 : r < 64940
                                                    ·
                                                              set i := r - 64540 with hi_def
                                                              have hbi : 64540 + i = r := by omega
                                                              have hm := OMA.SplitC20S3.master i (List.mem_range.mpr (by omega))
                                                              have hc := chunkmatch_c20_s3 i (by omega)
                                                              have hw := wmatch_c20_s3 i (by omega)
                                                              simp only [OMA.SplitC20S3.P, OMA.SplitC20S3.dfltN] at hm
                                                              rw [hc, hbi] at hm
                                                              have hw' : (W r : ℝ) = (OMA.SplitC20S3.cslices.getD i 0 : ℝ) := by
                                                                rw [hbi.symm, hw]
                                                                push_cast
                                                              rw [hw']
                                                              exact hm
                                                    ·
                                                      by_cases hj4 : r < 65340
                                                      ·
                                                                  set i := r - 64940 with hi_def
                                                                  have hbi : 64940 + i = r := by omega
                                                                  have hm := OMA.SplitC20S4.master i (List.mem_range.mpr (by omega))
                                                                  have hc := chunkmatch_c20_s4 i (by omega)
                                                                  have hw := wmatch_c20_s4 i (by omega)
                                                                  simp only [OMA.SplitC20S4.P, OMA.SplitC20S4.dfltN] at hm
                                                                  rw [hc, hbi] at hm
                                                                  have hw' : (W r : ℝ) = (OMA.SplitC20S4.cslices.getD i 0 : ℝ) := by
                                                                    rw [hbi.symm, hw]
                                                                    push_cast
                                                                  rw [hw']
                                                                  exact hm
                                                      ·
                                                        by_cases hj5 : r < 65740
                                                        ·
                                                                      set i := r - 65340 with hi_def
                                                                      have hbi : 65340 + i = r := by omega
                                                                      have hm := OMA.SplitC20S5.master i (List.mem_range.mpr (by omega))
                                                                      have hc := chunkmatch_c20_s5 i (by omega)
                                                                      have hw := wmatch_c20_s5 i (by omega)
                                                                      simp only [OMA.SplitC20S5.P, OMA.SplitC20S5.dfltN] at hm
                                                                      rw [hc, hbi] at hm
                                                                      have hw' : (W r : ℝ) = (OMA.SplitC20S5.cslices.getD i 0 : ℝ) := by
                                                                        rw [hbi.symm, hw]
                                                                        push_cast
                                                                      rw [hw']
                                                                      exact hm
                                                        ·
                                                          by_cases hj6 : r < 66140
                                                          ·
                                                                          set i := r - 65740 with hi_def
                                                                          have hbi : 65740 + i = r := by omega
                                                                          have hm := OMA.SplitC20S6.master i (List.mem_range.mpr (by omega))
                                                                          have hc := chunkmatch_c20_s6 i (by omega)
                                                                          have hw := wmatch_c20_s6 i (by omega)
                                                                          simp only [OMA.SplitC20S6.P, OMA.SplitC20S6.dfltN] at hm
                                                                          rw [hc, hbi] at hm
                                                                          have hw' : (W r : ℝ) = (OMA.SplitC20S6.cslices.getD i 0 : ℝ) := by
                                                                            rw [hbi.symm, hw]
                                                                            push_cast
                                                                          rw [hw']
                                                                          exact hm
                                                          ·
                                                            set i := r - 66140 with hi_def
                                                            have hbi : 66140 + i = r := by omega
                                                            have hm := OMA.SplitC20S7.master i (List.mem_range.mpr (by omega))
                                                            have hc := chunkmatch_c20_s7 i (by omega)
                                                            have hw := wmatch_c20_s7 i (by omega)
                                                            simp only [OMA.SplitC20S7.P, OMA.SplitC20S7.dfltN] at hm
                                                            rw [hc, hbi] at hm
                                                            have hw' : (W r : ℝ) = (OMA.SplitC20S7.cslices.getD i 0 : ℝ) := by
                                                              rw [hbi.symm, hw]
                                                              push_cast
                                                            rw [hw']
                                                            exact hm
                                          ·
                                            by_cases hk21 : r < 69674
                                            ·
                                                by_cases hj0 : r < 66907
                                                ·
                                                    set i := r - 66507 with hi_def
                                                    have hbi : 66507 + i = r := by omega
                                                    have hm := OMA.SplitC21S0.master i (List.mem_range.mpr (by omega))
                                                    have hc := chunkmatch_c21_s0 i (by omega)
                                                    have hw := wmatch_c21_s0 i (by omega)
                                                    simp only [OMA.SplitC21S0.P, OMA.SplitC21S0.dfltN] at hm
                                                    rw [hc, hbi] at hm
                                                    have hw' : (W r : ℝ) = (OMA.SplitC21S0.cslices.getD i 0 : ℝ) := by
                                                      rw [hbi.symm, hw]
                                                      push_cast
                                                    rw [hw']
                                                    exact hm
                                                ·
                                                  by_cases hj1 : r < 67307
                                                  ·
                                                        set i := r - 66907 with hi_def
                                                        have hbi : 66907 + i = r := by omega
                                                        have hm := OMA.SplitC21S1.master i (List.mem_range.mpr (by omega))
                                                        have hc := chunkmatch_c21_s1 i (by omega)
                                                        have hw := wmatch_c21_s1 i (by omega)
                                                        simp only [OMA.SplitC21S1.P, OMA.SplitC21S1.dfltN] at hm
                                                        rw [hc, hbi] at hm
                                                        have hw' : (W r : ℝ) = (OMA.SplitC21S1.cslices.getD i 0 : ℝ) := by
                                                          rw [hbi.symm, hw]
                                                          push_cast
                                                        rw [hw']
                                                        exact hm
                                                  ·
                                                    by_cases hj2 : r < 67707
                                                    ·
                                                            set i := r - 67307 with hi_def
                                                            have hbi : 67307 + i = r := by omega
                                                            have hm := OMA.SplitC21S2.master i (List.mem_range.mpr (by omega))
                                                            have hc := chunkmatch_c21_s2 i (by omega)
                                                            have hw := wmatch_c21_s2 i (by omega)
                                                            simp only [OMA.SplitC21S2.P, OMA.SplitC21S2.dfltN] at hm
                                                            rw [hc, hbi] at hm
                                                            have hw' : (W r : ℝ) = (OMA.SplitC21S2.cslices.getD i 0 : ℝ) := by
                                                              rw [hbi.symm, hw]
                                                              push_cast
                                                            rw [hw']
                                                            exact hm
                                                    ·
                                                      by_cases hj3 : r < 68107
                                                      ·
                                                                set i := r - 67707 with hi_def
                                                                have hbi : 67707 + i = r := by omega
                                                                have hm := OMA.SplitC21S3.master i (List.mem_range.mpr (by omega))
                                                                have hc := chunkmatch_c21_s3 i (by omega)
                                                                have hw := wmatch_c21_s3 i (by omega)
                                                                simp only [OMA.SplitC21S3.P, OMA.SplitC21S3.dfltN] at hm
                                                                rw [hc, hbi] at hm
                                                                have hw' : (W r : ℝ) = (OMA.SplitC21S3.cslices.getD i 0 : ℝ) := by
                                                                  rw [hbi.symm, hw]
                                                                  push_cast
                                                                rw [hw']
                                                                exact hm
                                                      ·
                                                        by_cases hj4 : r < 68507
                                                        ·
                                                                    set i := r - 68107 with hi_def
                                                                    have hbi : 68107 + i = r := by omega
                                                                    have hm := OMA.SplitC21S4.master i (List.mem_range.mpr (by omega))
                                                                    have hc := chunkmatch_c21_s4 i (by omega)
                                                                    have hw := wmatch_c21_s4 i (by omega)
                                                                    simp only [OMA.SplitC21S4.P, OMA.SplitC21S4.dfltN] at hm
                                                                    rw [hc, hbi] at hm
                                                                    have hw' : (W r : ℝ) = (OMA.SplitC21S4.cslices.getD i 0 : ℝ) := by
                                                                      rw [hbi.symm, hw]
                                                                      push_cast
                                                                    rw [hw']
                                                                    exact hm
                                                        ·
                                                          by_cases hj5 : r < 68907
                                                          ·
                                                                        set i := r - 68507 with hi_def
                                                                        have hbi : 68507 + i = r := by omega
                                                                        have hm := OMA.SplitC21S5.master i (List.mem_range.mpr (by omega))
                                                                        have hc := chunkmatch_c21_s5 i (by omega)
                                                                        have hw := wmatch_c21_s5 i (by omega)
                                                                        simp only [OMA.SplitC21S5.P, OMA.SplitC21S5.dfltN] at hm
                                                                        rw [hc, hbi] at hm
                                                                        have hw' : (W r : ℝ) = (OMA.SplitC21S5.cslices.getD i 0 : ℝ) := by
                                                                          rw [hbi.symm, hw]
                                                                          push_cast
                                                                        rw [hw']
                                                                        exact hm
                                                          ·
                                                            by_cases hj6 : r < 69307
                                                            ·
                                                                            set i := r - 68907 with hi_def
                                                                            have hbi : 68907 + i = r := by omega
                                                                            have hm := OMA.SplitC21S6.master i (List.mem_range.mpr (by omega))
                                                                            have hc := chunkmatch_c21_s6 i (by omega)
                                                                            have hw := wmatch_c21_s6 i (by omega)
                                                                            simp only [OMA.SplitC21S6.P, OMA.SplitC21S6.dfltN] at hm
                                                                            rw [hc, hbi] at hm
                                                                            have hw' : (W r : ℝ) = (OMA.SplitC21S6.cslices.getD i 0 : ℝ) := by
                                                                              rw [hbi.symm, hw]
                                                                              push_cast
                                                                            rw [hw']
                                                                            exact hm
                                                            ·
                                                              set i := r - 69307 with hi_def
                                                              have hbi : 69307 + i = r := by omega
                                                              have hm := OMA.SplitC21S7.master i (List.mem_range.mpr (by omega))
                                                              have hc := chunkmatch_c21_s7 i (by omega)
                                                              have hw := wmatch_c21_s7 i (by omega)
                                                              simp only [OMA.SplitC21S7.P, OMA.SplitC21S7.dfltN] at hm
                                                              rw [hc, hbi] at hm
                                                              have hw' : (W r : ℝ) = (OMA.SplitC21S7.cslices.getD i 0 : ℝ) := by
                                                                rw [hbi.symm, hw]
                                                                push_cast
                                                              rw [hw']
                                                              exact hm
                                            ·
                                              by_cases hk22 : r < 72841
                                              ·
                                                  by_cases hj0 : r < 70074
                                                  ·
                                                      set i := r - 69674 with hi_def
                                                      have hbi : 69674 + i = r := by omega
                                                      have hm := OMA.SplitC22S0.master i (List.mem_range.mpr (by omega))
                                                      have hc := chunkmatch_c22_s0 i (by omega)
                                                      have hw := wmatch_c22_s0 i (by omega)
                                                      simp only [OMA.SplitC22S0.P, OMA.SplitC22S0.dfltN] at hm
                                                      rw [hc, hbi] at hm
                                                      have hw' : (W r : ℝ) = (OMA.SplitC22S0.cslices.getD i 0 : ℝ) := by
                                                        rw [hbi.symm, hw]
                                                        push_cast
                                                      rw [hw']
                                                      exact hm
                                                  ·
                                                    by_cases hj1 : r < 70474
                                                    ·
                                                          set i := r - 70074 with hi_def
                                                          have hbi : 70074 + i = r := by omega
                                                          have hm := OMA.SplitC22S1.master i (List.mem_range.mpr (by omega))
                                                          have hc := chunkmatch_c22_s1 i (by omega)
                                                          have hw := wmatch_c22_s1 i (by omega)
                                                          simp only [OMA.SplitC22S1.P, OMA.SplitC22S1.dfltN] at hm
                                                          rw [hc, hbi] at hm
                                                          have hw' : (W r : ℝ) = (OMA.SplitC22S1.cslices.getD i 0 : ℝ) := by
                                                            rw [hbi.symm, hw]
                                                            push_cast
                                                          rw [hw']
                                                          exact hm
                                                    ·
                                                      by_cases hj2 : r < 70874
                                                      ·
                                                              set i := r - 70474 with hi_def
                                                              have hbi : 70474 + i = r := by omega
                                                              have hm := OMA.SplitC22S2.master i (List.mem_range.mpr (by omega))
                                                              have hc := chunkmatch_c22_s2 i (by omega)
                                                              have hw := wmatch_c22_s2 i (by omega)
                                                              simp only [OMA.SplitC22S2.P, OMA.SplitC22S2.dfltN] at hm
                                                              rw [hc, hbi] at hm
                                                              have hw' : (W r : ℝ) = (OMA.SplitC22S2.cslices.getD i 0 : ℝ) := by
                                                                rw [hbi.symm, hw]
                                                                push_cast
                                                              rw [hw']
                                                              exact hm
                                                      ·
                                                        by_cases hj3 : r < 71274
                                                        ·
                                                                  set i := r - 70874 with hi_def
                                                                  have hbi : 70874 + i = r := by omega
                                                                  have hm := OMA.SplitC22S3.master i (List.mem_range.mpr (by omega))
                                                                  have hc := chunkmatch_c22_s3 i (by omega)
                                                                  have hw := wmatch_c22_s3 i (by omega)
                                                                  simp only [OMA.SplitC22S3.P, OMA.SplitC22S3.dfltN] at hm
                                                                  rw [hc, hbi] at hm
                                                                  have hw' : (W r : ℝ) = (OMA.SplitC22S3.cslices.getD i 0 : ℝ) := by
                                                                    rw [hbi.symm, hw]
                                                                    push_cast
                                                                  rw [hw']
                                                                  exact hm
                                                        ·
                                                          by_cases hj4 : r < 71674
                                                          ·
                                                                      set i := r - 71274 with hi_def
                                                                      have hbi : 71274 + i = r := by omega
                                                                      have hm := OMA.SplitC22S4.master i (List.mem_range.mpr (by omega))
                                                                      have hc := chunkmatch_c22_s4 i (by omega)
                                                                      have hw := wmatch_c22_s4 i (by omega)
                                                                      simp only [OMA.SplitC22S4.P, OMA.SplitC22S4.dfltN] at hm
                                                                      rw [hc, hbi] at hm
                                                                      have hw' : (W r : ℝ) = (OMA.SplitC22S4.cslices.getD i 0 : ℝ) := by
                                                                        rw [hbi.symm, hw]
                                                                        push_cast
                                                                      rw [hw']
                                                                      exact hm
                                                          ·
                                                            by_cases hj5 : r < 72074
                                                            ·
                                                                          set i := r - 71674 with hi_def
                                                                          have hbi : 71674 + i = r := by omega
                                                                          have hm := OMA.SplitC22S5.master i (List.mem_range.mpr (by omega))
                                                                          have hc := chunkmatch_c22_s5 i (by omega)
                                                                          have hw := wmatch_c22_s5 i (by omega)
                                                                          simp only [OMA.SplitC22S5.P, OMA.SplitC22S5.dfltN] at hm
                                                                          rw [hc, hbi] at hm
                                                                          have hw' : (W r : ℝ) = (OMA.SplitC22S5.cslices.getD i 0 : ℝ) := by
                                                                            rw [hbi.symm, hw]
                                                                            push_cast
                                                                          rw [hw']
                                                                          exact hm
                                                            ·
                                                              by_cases hj6 : r < 72474
                                                              ·
                                                                              set i := r - 72074 with hi_def
                                                                              have hbi : 72074 + i = r := by omega
                                                                              have hm := OMA.SplitC22S6.master i (List.mem_range.mpr (by omega))
                                                                              have hc := chunkmatch_c22_s6 i (by omega)
                                                                              have hw := wmatch_c22_s6 i (by omega)
                                                                              simp only [OMA.SplitC22S6.P, OMA.SplitC22S6.dfltN] at hm
                                                                              rw [hc, hbi] at hm
                                                                              have hw' : (W r : ℝ) = (OMA.SplitC22S6.cslices.getD i 0 : ℝ) := by
                                                                                rw [hbi.symm, hw]
                                                                                push_cast
                                                                              rw [hw']
                                                                              exact hm
                                                              ·
                                                                set i := r - 72474 with hi_def
                                                                have hbi : 72474 + i = r := by omega
                                                                have hm := OMA.SplitC22S7.master i (List.mem_range.mpr (by omega))
                                                                have hc := chunkmatch_c22_s7 i (by omega)
                                                                have hw := wmatch_c22_s7 i (by omega)
                                                                simp only [OMA.SplitC22S7.P, OMA.SplitC22S7.dfltN] at hm
                                                                rw [hc, hbi] at hm
                                                                have hw' : (W r : ℝ) = (OMA.SplitC22S7.cslices.getD i 0 : ℝ) := by
                                                                  rw [hbi.symm, hw]
                                                                  push_cast
                                                                rw [hw']
                                                                exact hm
                                              ·
                                                by_cases hk23 : r < 76008
                                                ·
                                                    by_cases hj0 : r < 73241
                                                    ·
                                                        set i := r - 72841 with hi_def
                                                        have hbi : 72841 + i = r := by omega
                                                        have hm := OMA.SplitC23S0.master i (List.mem_range.mpr (by omega))
                                                        have hc := chunkmatch_c23_s0 i (by omega)
                                                        have hw := wmatch_c23_s0 i (by omega)
                                                        simp only [OMA.SplitC23S0.P, OMA.SplitC23S0.dfltN] at hm
                                                        rw [hc, hbi] at hm
                                                        have hw' : (W r : ℝ) = (OMA.SplitC23S0.cslices.getD i 0 : ℝ) := by
                                                          rw [hbi.symm, hw]
                                                          push_cast
                                                        rw [hw']
                                                        exact hm
                                                    ·
                                                      by_cases hj1 : r < 73641
                                                      ·
                                                            set i := r - 73241 with hi_def
                                                            have hbi : 73241 + i = r := by omega
                                                            have hm := OMA.SplitC23S1.master i (List.mem_range.mpr (by omega))
                                                            have hc := chunkmatch_c23_s1 i (by omega)
                                                            have hw := wmatch_c23_s1 i (by omega)
                                                            simp only [OMA.SplitC23S1.P, OMA.SplitC23S1.dfltN] at hm
                                                            rw [hc, hbi] at hm
                                                            have hw' : (W r : ℝ) = (OMA.SplitC23S1.cslices.getD i 0 : ℝ) := by
                                                              rw [hbi.symm, hw]
                                                              push_cast
                                                            rw [hw']
                                                            exact hm
                                                      ·
                                                        by_cases hj2 : r < 74041
                                                        ·
                                                                set i := r - 73641 with hi_def
                                                                have hbi : 73641 + i = r := by omega
                                                                have hm := OMA.SplitC23S2.master i (List.mem_range.mpr (by omega))
                                                                have hc := chunkmatch_c23_s2 i (by omega)
                                                                have hw := wmatch_c23_s2 i (by omega)
                                                                simp only [OMA.SplitC23S2.P, OMA.SplitC23S2.dfltN] at hm
                                                                rw [hc, hbi] at hm
                                                                have hw' : (W r : ℝ) = (OMA.SplitC23S2.cslices.getD i 0 : ℝ) := by
                                                                  rw [hbi.symm, hw]
                                                                  push_cast
                                                                rw [hw']
                                                                exact hm
                                                        ·
                                                          by_cases hj3 : r < 74441
                                                          ·
                                                                    set i := r - 74041 with hi_def
                                                                    have hbi : 74041 + i = r := by omega
                                                                    have hm := OMA.SplitC23S3.master i (List.mem_range.mpr (by omega))
                                                                    have hc := chunkmatch_c23_s3 i (by omega)
                                                                    have hw := wmatch_c23_s3 i (by omega)
                                                                    simp only [OMA.SplitC23S3.P, OMA.SplitC23S3.dfltN] at hm
                                                                    rw [hc, hbi] at hm
                                                                    have hw' : (W r : ℝ) = (OMA.SplitC23S3.cslices.getD i 0 : ℝ) := by
                                                                      rw [hbi.symm, hw]
                                                                      push_cast
                                                                    rw [hw']
                                                                    exact hm
                                                          ·
                                                            by_cases hj4 : r < 74841
                                                            ·
                                                                        set i := r - 74441 with hi_def
                                                                        have hbi : 74441 + i = r := by omega
                                                                        have hm := OMA.SplitC23S4.master i (List.mem_range.mpr (by omega))
                                                                        have hc := chunkmatch_c23_s4 i (by omega)
                                                                        have hw := wmatch_c23_s4 i (by omega)
                                                                        simp only [OMA.SplitC23S4.P, OMA.SplitC23S4.dfltN] at hm
                                                                        rw [hc, hbi] at hm
                                                                        have hw' : (W r : ℝ) = (OMA.SplitC23S4.cslices.getD i 0 : ℝ) := by
                                                                          rw [hbi.symm, hw]
                                                                          push_cast
                                                                        rw [hw']
                                                                        exact hm
                                                            ·
                                                              by_cases hj5 : r < 75241
                                                              ·
                                                                            set i := r - 74841 with hi_def
                                                                            have hbi : 74841 + i = r := by omega
                                                                            have hm := OMA.SplitC23S5.master i (List.mem_range.mpr (by omega))
                                                                            have hc := chunkmatch_c23_s5 i (by omega)
                                                                            have hw := wmatch_c23_s5 i (by omega)
                                                                            simp only [OMA.SplitC23S5.P, OMA.SplitC23S5.dfltN] at hm
                                                                            rw [hc, hbi] at hm
                                                                            have hw' : (W r : ℝ) = (OMA.SplitC23S5.cslices.getD i 0 : ℝ) := by
                                                                              rw [hbi.symm, hw]
                                                                              push_cast
                                                                            rw [hw']
                                                                            exact hm
                                                              ·
                                                                by_cases hj6 : r < 75641
                                                                ·
                                                                                set i := r - 75241 with hi_def
                                                                                have hbi : 75241 + i = r := by omega
                                                                                have hm := OMA.SplitC23S6.master i (List.mem_range.mpr (by omega))
                                                                                have hc := chunkmatch_c23_s6 i (by omega)
                                                                                have hw := wmatch_c23_s6 i (by omega)
                                                                                simp only [OMA.SplitC23S6.P, OMA.SplitC23S6.dfltN] at hm
                                                                                rw [hc, hbi] at hm
                                                                                have hw' : (W r : ℝ) = (OMA.SplitC23S6.cslices.getD i 0 : ℝ) := by
                                                                                  rw [hbi.symm, hw]
                                                                                  push_cast
                                                                                rw [hw']
                                                                                exact hm
                                                                ·
                                                                  set i := r - 75641 with hi_def
                                                                  have hbi : 75641 + i = r := by omega
                                                                  have hm := OMA.SplitC23S7.master i (List.mem_range.mpr (by omega))
                                                                  have hc := chunkmatch_c23_s7 i (by omega)
                                                                  have hw := wmatch_c23_s7 i (by omega)
                                                                  simp only [OMA.SplitC23S7.P, OMA.SplitC23S7.dfltN] at hm
                                                                  rw [hc, hbi] at hm
                                                                  have hw' : (W r : ℝ) = (OMA.SplitC23S7.cslices.getD i 0 : ℝ) := by
                                                                    rw [hbi.symm, hw]
                                                                    push_cast
                                                                  rw [hw']
                                                                  exact hm
                                                ·
                                                  by_cases hk24 : r < 79175
                                                  ·
                                                      by_cases hj0 : r < 76408
                                                      ·
                                                          set i := r - 76008 with hi_def
                                                          have hbi : 76008 + i = r := by omega
                                                          have hm := OMA.SplitC24S0.master i (List.mem_range.mpr (by omega))
                                                          have hc := chunkmatch_c24_s0 i (by omega)
                                                          have hw := wmatch_c24_s0 i (by omega)
                                                          simp only [OMA.SplitC24S0.P, OMA.SplitC24S0.dfltN] at hm
                                                          rw [hc, hbi] at hm
                                                          have hw' : (W r : ℝ) = (OMA.SplitC24S0.cslices.getD i 0 : ℝ) := by
                                                            rw [hbi.symm, hw]
                                                            push_cast
                                                          rw [hw']
                                                          exact hm
                                                      ·
                                                        by_cases hj1 : r < 76808
                                                        ·
                                                              set i := r - 76408 with hi_def
                                                              have hbi : 76408 + i = r := by omega
                                                              have hm := OMA.SplitC24S1.master i (List.mem_range.mpr (by omega))
                                                              have hc := chunkmatch_c24_s1 i (by omega)
                                                              have hw := wmatch_c24_s1 i (by omega)
                                                              simp only [OMA.SplitC24S1.P, OMA.SplitC24S1.dfltN] at hm
                                                              rw [hc, hbi] at hm
                                                              have hw' : (W r : ℝ) = (OMA.SplitC24S1.cslices.getD i 0 : ℝ) := by
                                                                rw [hbi.symm, hw]
                                                                push_cast
                                                              rw [hw']
                                                              exact hm
                                                        ·
                                                          by_cases hj2 : r < 77208
                                                          ·
                                                                  set i := r - 76808 with hi_def
                                                                  have hbi : 76808 + i = r := by omega
                                                                  have hm := OMA.SplitC24S2.master i (List.mem_range.mpr (by omega))
                                                                  have hc := chunkmatch_c24_s2 i (by omega)
                                                                  have hw := wmatch_c24_s2 i (by omega)
                                                                  simp only [OMA.SplitC24S2.P, OMA.SplitC24S2.dfltN] at hm
                                                                  rw [hc, hbi] at hm
                                                                  have hw' : (W r : ℝ) = (OMA.SplitC24S2.cslices.getD i 0 : ℝ) := by
                                                                    rw [hbi.symm, hw]
                                                                    push_cast
                                                                  rw [hw']
                                                                  exact hm
                                                          ·
                                                            by_cases hj3 : r < 77608
                                                            ·
                                                                      set i := r - 77208 with hi_def
                                                                      have hbi : 77208 + i = r := by omega
                                                                      have hm := OMA.SplitC24S3.master i (List.mem_range.mpr (by omega))
                                                                      have hc := chunkmatch_c24_s3 i (by omega)
                                                                      have hw := wmatch_c24_s3 i (by omega)
                                                                      simp only [OMA.SplitC24S3.P, OMA.SplitC24S3.dfltN] at hm
                                                                      rw [hc, hbi] at hm
                                                                      have hw' : (W r : ℝ) = (OMA.SplitC24S3.cslices.getD i 0 : ℝ) := by
                                                                        rw [hbi.symm, hw]
                                                                        push_cast
                                                                      rw [hw']
                                                                      exact hm
                                                            ·
                                                              by_cases hj4 : r < 78008
                                                              ·
                                                                          set i := r - 77608 with hi_def
                                                                          have hbi : 77608 + i = r := by omega
                                                                          have hm := OMA.SplitC24S4.master i (List.mem_range.mpr (by omega))
                                                                          have hc := chunkmatch_c24_s4 i (by omega)
                                                                          have hw := wmatch_c24_s4 i (by omega)
                                                                          simp only [OMA.SplitC24S4.P, OMA.SplitC24S4.dfltN] at hm
                                                                          rw [hc, hbi] at hm
                                                                          have hw' : (W r : ℝ) = (OMA.SplitC24S4.cslices.getD i 0 : ℝ) := by
                                                                            rw [hbi.symm, hw]
                                                                            push_cast
                                                                          rw [hw']
                                                                          exact hm
                                                              ·
                                                                by_cases hj5 : r < 78408
                                                                ·
                                                                              set i := r - 78008 with hi_def
                                                                              have hbi : 78008 + i = r := by omega
                                                                              have hm := OMA.SplitC24S5.master i (List.mem_range.mpr (by omega))
                                                                              have hc := chunkmatch_c24_s5 i (by omega)
                                                                              have hw := wmatch_c24_s5 i (by omega)
                                                                              simp only [OMA.SplitC24S5.P, OMA.SplitC24S5.dfltN] at hm
                                                                              rw [hc, hbi] at hm
                                                                              have hw' : (W r : ℝ) = (OMA.SplitC24S5.cslices.getD i 0 : ℝ) := by
                                                                                rw [hbi.symm, hw]
                                                                                push_cast
                                                                              rw [hw']
                                                                              exact hm
                                                                ·
                                                                  by_cases hj6 : r < 78808
                                                                  ·
                                                                                  set i := r - 78408 with hi_def
                                                                                  have hbi : 78408 + i = r := by omega
                                                                                  have hm := OMA.SplitC24S6.master i (List.mem_range.mpr (by omega))
                                                                                  have hc := chunkmatch_c24_s6 i (by omega)
                                                                                  have hw := wmatch_c24_s6 i (by omega)
                                                                                  simp only [OMA.SplitC24S6.P, OMA.SplitC24S6.dfltN] at hm
                                                                                  rw [hc, hbi] at hm
                                                                                  have hw' : (W r : ℝ) = (OMA.SplitC24S6.cslices.getD i 0 : ℝ) := by
                                                                                    rw [hbi.symm, hw]
                                                                                    push_cast
                                                                                  rw [hw']
                                                                                  exact hm
                                                                  ·
                                                                    set i := r - 78808 with hi_def
                                                                    have hbi : 78808 + i = r := by omega
                                                                    have hm := OMA.SplitC24S7.master i (List.mem_range.mpr (by omega))
                                                                    have hc := chunkmatch_c24_s7 i (by omega)
                                                                    have hw := wmatch_c24_s7 i (by omega)
                                                                    simp only [OMA.SplitC24S7.P, OMA.SplitC24S7.dfltN] at hm
                                                                    rw [hc, hbi] at hm
                                                                    have hw' : (W r : ℝ) = (OMA.SplitC24S7.cslices.getD i 0 : ℝ) := by
                                                                      rw [hbi.symm, hw]
                                                                      push_cast
                                                                    rw [hw']
                                                                    exact hm
                                                  ·
                                                    by_cases hk25 : r < 82342
                                                    ·
                                                        by_cases hj0 : r < 79575
                                                        ·
                                                            set i := r - 79175 with hi_def
                                                            have hbi : 79175 + i = r := by omega
                                                            have hm := OMA.SplitC25S0.master i (List.mem_range.mpr (by omega))
                                                            have hc := chunkmatch_c25_s0 i (by omega)
                                                            have hw := wmatch_c25_s0 i (by omega)
                                                            simp only [OMA.SplitC25S0.P, OMA.SplitC25S0.dfltN] at hm
                                                            rw [hc, hbi] at hm
                                                            have hw' : (W r : ℝ) = (OMA.SplitC25S0.cslices.getD i 0 : ℝ) := by
                                                              rw [hbi.symm, hw]
                                                              push_cast
                                                            rw [hw']
                                                            exact hm
                                                        ·
                                                          by_cases hj1 : r < 79975
                                                          ·
                                                                set i := r - 79575 with hi_def
                                                                have hbi : 79575 + i = r := by omega
                                                                have hm := OMA.SplitC25S1.master i (List.mem_range.mpr (by omega))
                                                                have hc := chunkmatch_c25_s1 i (by omega)
                                                                have hw := wmatch_c25_s1 i (by omega)
                                                                simp only [OMA.SplitC25S1.P, OMA.SplitC25S1.dfltN] at hm
                                                                rw [hc, hbi] at hm
                                                                have hw' : (W r : ℝ) = (OMA.SplitC25S1.cslices.getD i 0 : ℝ) := by
                                                                  rw [hbi.symm, hw]
                                                                  push_cast
                                                                rw [hw']
                                                                exact hm
                                                          ·
                                                            by_cases hj2 : r < 80375
                                                            ·
                                                                    set i := r - 79975 with hi_def
                                                                    have hbi : 79975 + i = r := by omega
                                                                    have hm := OMA.SplitC25S2.master i (List.mem_range.mpr (by omega))
                                                                    have hc := chunkmatch_c25_s2 i (by omega)
                                                                    have hw := wmatch_c25_s2 i (by omega)
                                                                    simp only [OMA.SplitC25S2.P, OMA.SplitC25S2.dfltN] at hm
                                                                    rw [hc, hbi] at hm
                                                                    have hw' : (W r : ℝ) = (OMA.SplitC25S2.cslices.getD i 0 : ℝ) := by
                                                                      rw [hbi.symm, hw]
                                                                      push_cast
                                                                    rw [hw']
                                                                    exact hm
                                                            ·
                                                              by_cases hj3 : r < 80775
                                                              ·
                                                                        set i := r - 80375 with hi_def
                                                                        have hbi : 80375 + i = r := by omega
                                                                        have hm := OMA.SplitC25S3.master i (List.mem_range.mpr (by omega))
                                                                        have hc := chunkmatch_c25_s3 i (by omega)
                                                                        have hw := wmatch_c25_s3 i (by omega)
                                                                        simp only [OMA.SplitC25S3.P, OMA.SplitC25S3.dfltN] at hm
                                                                        rw [hc, hbi] at hm
                                                                        have hw' : (W r : ℝ) = (OMA.SplitC25S3.cslices.getD i 0 : ℝ) := by
                                                                          rw [hbi.symm, hw]
                                                                          push_cast
                                                                        rw [hw']
                                                                        exact hm
                                                              ·
                                                                by_cases hj4 : r < 81175
                                                                ·
                                                                            set i := r - 80775 with hi_def
                                                                            have hbi : 80775 + i = r := by omega
                                                                            have hm := OMA.SplitC25S4.master i (List.mem_range.mpr (by omega))
                                                                            have hc := chunkmatch_c25_s4 i (by omega)
                                                                            have hw := wmatch_c25_s4 i (by omega)
                                                                            simp only [OMA.SplitC25S4.P, OMA.SplitC25S4.dfltN] at hm
                                                                            rw [hc, hbi] at hm
                                                                            have hw' : (W r : ℝ) = (OMA.SplitC25S4.cslices.getD i 0 : ℝ) := by
                                                                              rw [hbi.symm, hw]
                                                                              push_cast
                                                                            rw [hw']
                                                                            exact hm
                                                                ·
                                                                  by_cases hj5 : r < 81575
                                                                  ·
                                                                                set i := r - 81175 with hi_def
                                                                                have hbi : 81175 + i = r := by omega
                                                                                have hm := OMA.SplitC25S5.master i (List.mem_range.mpr (by omega))
                                                                                have hc := chunkmatch_c25_s5 i (by omega)
                                                                                have hw := wmatch_c25_s5 i (by omega)
                                                                                simp only [OMA.SplitC25S5.P, OMA.SplitC25S5.dfltN] at hm
                                                                                rw [hc, hbi] at hm
                                                                                have hw' : (W r : ℝ) = (OMA.SplitC25S5.cslices.getD i 0 : ℝ) := by
                                                                                  rw [hbi.symm, hw]
                                                                                  push_cast
                                                                                rw [hw']
                                                                                exact hm
                                                                  ·
                                                                    by_cases hj6 : r < 81975
                                                                    ·
                                                                                    set i := r - 81575 with hi_def
                                                                                    have hbi : 81575 + i = r := by omega
                                                                                    have hm := OMA.SplitC25S6.master i (List.mem_range.mpr (by omega))
                                                                                    have hc := chunkmatch_c25_s6 i (by omega)
                                                                                    have hw := wmatch_c25_s6 i (by omega)
                                                                                    simp only [OMA.SplitC25S6.P, OMA.SplitC25S6.dfltN] at hm
                                                                                    rw [hc, hbi] at hm
                                                                                    have hw' : (W r : ℝ) = (OMA.SplitC25S6.cslices.getD i 0 : ℝ) := by
                                                                                      rw [hbi.symm, hw]
                                                                                      push_cast
                                                                                    rw [hw']
                                                                                    exact hm
                                                                    ·
                                                                      set i := r - 81975 with hi_def
                                                                      have hbi : 81975 + i = r := by omega
                                                                      have hm := OMA.SplitC25S7.master i (List.mem_range.mpr (by omega))
                                                                      have hc := chunkmatch_c25_s7 i (by omega)
                                                                      have hw := wmatch_c25_s7 i (by omega)
                                                                      simp only [OMA.SplitC25S7.P, OMA.SplitC25S7.dfltN] at hm
                                                                      rw [hc, hbi] at hm
                                                                      have hw' : (W r : ℝ) = (OMA.SplitC25S7.cslices.getD i 0 : ℝ) := by
                                                                        rw [hbi.symm, hw]
                                                                        push_cast
                                                                      rw [hw']
                                                                      exact hm
                                                    ·
                                                      by_cases hk26 : r < 85509
                                                      ·
                                                          by_cases hj0 : r < 82742
                                                          ·
                                                              set i := r - 82342 with hi_def
                                                              have hbi : 82342 + i = r := by omega
                                                              have hm := OMA.SplitC26S0.master i (List.mem_range.mpr (by omega))
                                                              have hc := chunkmatch_c26_s0 i (by omega)
                                                              have hw := wmatch_c26_s0 i (by omega)
                                                              simp only [OMA.SplitC26S0.P, OMA.SplitC26S0.dfltN] at hm
                                                              rw [hc, hbi] at hm
                                                              have hw' : (W r : ℝ) = (OMA.SplitC26S0.cslices.getD i 0 : ℝ) := by
                                                                rw [hbi.symm, hw]
                                                                push_cast
                                                              rw [hw']
                                                              exact hm
                                                          ·
                                                            by_cases hj1 : r < 83142
                                                            ·
                                                                  set i := r - 82742 with hi_def
                                                                  have hbi : 82742 + i = r := by omega
                                                                  have hm := OMA.SplitC26S1.master i (List.mem_range.mpr (by omega))
                                                                  have hc := chunkmatch_c26_s1 i (by omega)
                                                                  have hw := wmatch_c26_s1 i (by omega)
                                                                  simp only [OMA.SplitC26S1.P, OMA.SplitC26S1.dfltN] at hm
                                                                  rw [hc, hbi] at hm
                                                                  have hw' : (W r : ℝ) = (OMA.SplitC26S1.cslices.getD i 0 : ℝ) := by
                                                                    rw [hbi.symm, hw]
                                                                    push_cast
                                                                  rw [hw']
                                                                  exact hm
                                                            ·
                                                              by_cases hj2 : r < 83542
                                                              ·
                                                                      set i := r - 83142 with hi_def
                                                                      have hbi : 83142 + i = r := by omega
                                                                      have hm := OMA.SplitC26S2.master i (List.mem_range.mpr (by omega))
                                                                      have hc := chunkmatch_c26_s2 i (by omega)
                                                                      have hw := wmatch_c26_s2 i (by omega)
                                                                      simp only [OMA.SplitC26S2.P, OMA.SplitC26S2.dfltN] at hm
                                                                      rw [hc, hbi] at hm
                                                                      have hw' : (W r : ℝ) = (OMA.SplitC26S2.cslices.getD i 0 : ℝ) := by
                                                                        rw [hbi.symm, hw]
                                                                        push_cast
                                                                      rw [hw']
                                                                      exact hm
                                                              ·
                                                                by_cases hj3 : r < 83942
                                                                ·
                                                                          set i := r - 83542 with hi_def
                                                                          have hbi : 83542 + i = r := by omega
                                                                          have hm := OMA.SplitC26S3.master i (List.mem_range.mpr (by omega))
                                                                          have hc := chunkmatch_c26_s3 i (by omega)
                                                                          have hw := wmatch_c26_s3 i (by omega)
                                                                          simp only [OMA.SplitC26S3.P, OMA.SplitC26S3.dfltN] at hm
                                                                          rw [hc, hbi] at hm
                                                                          have hw' : (W r : ℝ) = (OMA.SplitC26S3.cslices.getD i 0 : ℝ) := by
                                                                            rw [hbi.symm, hw]
                                                                            push_cast
                                                                          rw [hw']
                                                                          exact hm
                                                                ·
                                                                  by_cases hj4 : r < 84342
                                                                  ·
                                                                              set i := r - 83942 with hi_def
                                                                              have hbi : 83942 + i = r := by omega
                                                                              have hm := OMA.SplitC26S4.master i (List.mem_range.mpr (by omega))
                                                                              have hc := chunkmatch_c26_s4 i (by omega)
                                                                              have hw := wmatch_c26_s4 i (by omega)
                                                                              simp only [OMA.SplitC26S4.P, OMA.SplitC26S4.dfltN] at hm
                                                                              rw [hc, hbi] at hm
                                                                              have hw' : (W r : ℝ) = (OMA.SplitC26S4.cslices.getD i 0 : ℝ) := by
                                                                                rw [hbi.symm, hw]
                                                                                push_cast
                                                                              rw [hw']
                                                                              exact hm
                                                                  ·
                                                                    by_cases hj5 : r < 84742
                                                                    ·
                                                                                  set i := r - 84342 with hi_def
                                                                                  have hbi : 84342 + i = r := by omega
                                                                                  have hm := OMA.SplitC26S5.master i (List.mem_range.mpr (by omega))
                                                                                  have hc := chunkmatch_c26_s5 i (by omega)
                                                                                  have hw := wmatch_c26_s5 i (by omega)
                                                                                  simp only [OMA.SplitC26S5.P, OMA.SplitC26S5.dfltN] at hm
                                                                                  rw [hc, hbi] at hm
                                                                                  have hw' : (W r : ℝ) = (OMA.SplitC26S5.cslices.getD i 0 : ℝ) := by
                                                                                    rw [hbi.symm, hw]
                                                                                    push_cast
                                                                                  rw [hw']
                                                                                  exact hm
                                                                    ·
                                                                      by_cases hj6 : r < 85142
                                                                      ·
                                                                                      set i := r - 84742 with hi_def
                                                                                      have hbi : 84742 + i = r := by omega
                                                                                      have hm := OMA.SplitC26S6.master i (List.mem_range.mpr (by omega))
                                                                                      have hc := chunkmatch_c26_s6 i (by omega)
                                                                                      have hw := wmatch_c26_s6 i (by omega)
                                                                                      simp only [OMA.SplitC26S6.P, OMA.SplitC26S6.dfltN] at hm
                                                                                      rw [hc, hbi] at hm
                                                                                      have hw' : (W r : ℝ) = (OMA.SplitC26S6.cslices.getD i 0 : ℝ) := by
                                                                                        rw [hbi.symm, hw]
                                                                                        push_cast
                                                                                      rw [hw']
                                                                                      exact hm
                                                                      ·
                                                                        set i := r - 85142 with hi_def
                                                                        have hbi : 85142 + i = r := by omega
                                                                        have hm := OMA.SplitC26S7.master i (List.mem_range.mpr (by omega))
                                                                        have hc := chunkmatch_c26_s7 i (by omega)
                                                                        have hw := wmatch_c26_s7 i (by omega)
                                                                        simp only [OMA.SplitC26S7.P, OMA.SplitC26S7.dfltN] at hm
                                                                        rw [hc, hbi] at hm
                                                                        have hw' : (W r : ℝ) = (OMA.SplitC26S7.cslices.getD i 0 : ℝ) := by
                                                                          rw [hbi.symm, hw]
                                                                          push_cast
                                                                        rw [hw']
                                                                        exact hm
                                                      ·
                                                        by_cases hk27 : r < 88676
                                                        ·
                                                            by_cases hj0 : r < 85909
                                                            ·
                                                                set i := r - 85509 with hi_def
                                                                have hbi : 85509 + i = r := by omega
                                                                have hm := OMA.SplitC27S0.master i (List.mem_range.mpr (by omega))
                                                                have hc := chunkmatch_c27_s0 i (by omega)
                                                                have hw := wmatch_c27_s0 i (by omega)
                                                                simp only [OMA.SplitC27S0.P, OMA.SplitC27S0.dfltN] at hm
                                                                rw [hc, hbi] at hm
                                                                have hw' : (W r : ℝ) = (OMA.SplitC27S0.cslices.getD i 0 : ℝ) := by
                                                                  rw [hbi.symm, hw]
                                                                  push_cast
                                                                rw [hw']
                                                                exact hm
                                                            ·
                                                              by_cases hj1 : r < 86309
                                                              ·
                                                                    set i := r - 85909 with hi_def
                                                                    have hbi : 85909 + i = r := by omega
                                                                    have hm := OMA.SplitC27S1.master i (List.mem_range.mpr (by omega))
                                                                    have hc := chunkmatch_c27_s1 i (by omega)
                                                                    have hw := wmatch_c27_s1 i (by omega)
                                                                    simp only [OMA.SplitC27S1.P, OMA.SplitC27S1.dfltN] at hm
                                                                    rw [hc, hbi] at hm
                                                                    have hw' : (W r : ℝ) = (OMA.SplitC27S1.cslices.getD i 0 : ℝ) := by
                                                                      rw [hbi.symm, hw]
                                                                      push_cast
                                                                    rw [hw']
                                                                    exact hm
                                                              ·
                                                                by_cases hj2 : r < 86709
                                                                ·
                                                                        set i := r - 86309 with hi_def
                                                                        have hbi : 86309 + i = r := by omega
                                                                        have hm := OMA.SplitC27S2.master i (List.mem_range.mpr (by omega))
                                                                        have hc := chunkmatch_c27_s2 i (by omega)
                                                                        have hw := wmatch_c27_s2 i (by omega)
                                                                        simp only [OMA.SplitC27S2.P, OMA.SplitC27S2.dfltN] at hm
                                                                        rw [hc, hbi] at hm
                                                                        have hw' : (W r : ℝ) = (OMA.SplitC27S2.cslices.getD i 0 : ℝ) := by
                                                                          rw [hbi.symm, hw]
                                                                          push_cast
                                                                        rw [hw']
                                                                        exact hm
                                                                ·
                                                                  by_cases hj3 : r < 87109
                                                                  ·
                                                                            set i := r - 86709 with hi_def
                                                                            have hbi : 86709 + i = r := by omega
                                                                            have hm := OMA.SplitC27S3.master i (List.mem_range.mpr (by omega))
                                                                            have hc := chunkmatch_c27_s3 i (by omega)
                                                                            have hw := wmatch_c27_s3 i (by omega)
                                                                            simp only [OMA.SplitC27S3.P, OMA.SplitC27S3.dfltN] at hm
                                                                            rw [hc, hbi] at hm
                                                                            have hw' : (W r : ℝ) = (OMA.SplitC27S3.cslices.getD i 0 : ℝ) := by
                                                                              rw [hbi.symm, hw]
                                                                              push_cast
                                                                            rw [hw']
                                                                            exact hm
                                                                  ·
                                                                    by_cases hj4 : r < 87509
                                                                    ·
                                                                                set i := r - 87109 with hi_def
                                                                                have hbi : 87109 + i = r := by omega
                                                                                have hm := OMA.SplitC27S4.master i (List.mem_range.mpr (by omega))
                                                                                have hc := chunkmatch_c27_s4 i (by omega)
                                                                                have hw := wmatch_c27_s4 i (by omega)
                                                                                simp only [OMA.SplitC27S4.P, OMA.SplitC27S4.dfltN] at hm
                                                                                rw [hc, hbi] at hm
                                                                                have hw' : (W r : ℝ) = (OMA.SplitC27S4.cslices.getD i 0 : ℝ) := by
                                                                                  rw [hbi.symm, hw]
                                                                                  push_cast
                                                                                rw [hw']
                                                                                exact hm
                                                                    ·
                                                                      by_cases hj5 : r < 87909
                                                                      ·
                                                                                    set i := r - 87509 with hi_def
                                                                                    have hbi : 87509 + i = r := by omega
                                                                                    have hm := OMA.SplitC27S5.master i (List.mem_range.mpr (by omega))
                                                                                    have hc := chunkmatch_c27_s5 i (by omega)
                                                                                    have hw := wmatch_c27_s5 i (by omega)
                                                                                    simp only [OMA.SplitC27S5.P, OMA.SplitC27S5.dfltN] at hm
                                                                                    rw [hc, hbi] at hm
                                                                                    have hw' : (W r : ℝ) = (OMA.SplitC27S5.cslices.getD i 0 : ℝ) := by
                                                                                      rw [hbi.symm, hw]
                                                                                      push_cast
                                                                                    rw [hw']
                                                                                    exact hm
                                                                      ·
                                                                        by_cases hj6 : r < 88309
                                                                        ·
                                                                                        set i := r - 87909 with hi_def
                                                                                        have hbi : 87909 + i = r := by omega
                                                                                        have hm := OMA.SplitC27S6.master i (List.mem_range.mpr (by omega))
                                                                                        have hc := chunkmatch_c27_s6 i (by omega)
                                                                                        have hw := wmatch_c27_s6 i (by omega)
                                                                                        simp only [OMA.SplitC27S6.P, OMA.SplitC27S6.dfltN] at hm
                                                                                        rw [hc, hbi] at hm
                                                                                        have hw' : (W r : ℝ) = (OMA.SplitC27S6.cslices.getD i 0 : ℝ) := by
                                                                                          rw [hbi.symm, hw]
                                                                                          push_cast
                                                                                        rw [hw']
                                                                                        exact hm
                                                                        ·
                                                                          set i := r - 88309 with hi_def
                                                                          have hbi : 88309 + i = r := by omega
                                                                          have hm := OMA.SplitC27S7.master i (List.mem_range.mpr (by omega))
                                                                          have hc := chunkmatch_c27_s7 i (by omega)
                                                                          have hw := wmatch_c27_s7 i (by omega)
                                                                          simp only [OMA.SplitC27S7.P, OMA.SplitC27S7.dfltN] at hm
                                                                          rw [hc, hbi] at hm
                                                                          have hw' : (W r : ℝ) = (OMA.SplitC27S7.cslices.getD i 0 : ℝ) := by
                                                                            rw [hbi.symm, hw]
                                                                            push_cast
                                                                          rw [hw']
                                                                          exact hm
                                                        ·
                                                          by_cases hk28 : r < 91843
                                                          ·
                                                              by_cases hj0 : r < 89076
                                                              ·
                                                                  set i := r - 88676 with hi_def
                                                                  have hbi : 88676 + i = r := by omega
                                                                  have hm := OMA.SplitC28S0.master i (List.mem_range.mpr (by omega))
                                                                  have hc := chunkmatch_c28_s0 i (by omega)
                                                                  have hw := wmatch_c28_s0 i (by omega)
                                                                  simp only [OMA.SplitC28S0.P, OMA.SplitC28S0.dfltN] at hm
                                                                  rw [hc, hbi] at hm
                                                                  have hw' : (W r : ℝ) = (OMA.SplitC28S0.cslices.getD i 0 : ℝ) := by
                                                                    rw [hbi.symm, hw]
                                                                    push_cast
                                                                  rw [hw']
                                                                  exact hm
                                                              ·
                                                                by_cases hj1 : r < 89476
                                                                ·
                                                                      set i := r - 89076 with hi_def
                                                                      have hbi : 89076 + i = r := by omega
                                                                      have hm := OMA.SplitC28S1.master i (List.mem_range.mpr (by omega))
                                                                      have hc := chunkmatch_c28_s1 i (by omega)
                                                                      have hw := wmatch_c28_s1 i (by omega)
                                                                      simp only [OMA.SplitC28S1.P, OMA.SplitC28S1.dfltN] at hm
                                                                      rw [hc, hbi] at hm
                                                                      have hw' : (W r : ℝ) = (OMA.SplitC28S1.cslices.getD i 0 : ℝ) := by
                                                                        rw [hbi.symm, hw]
                                                                        push_cast
                                                                      rw [hw']
                                                                      exact hm
                                                                ·
                                                                  by_cases hj2 : r < 89876
                                                                  ·
                                                                          set i := r - 89476 with hi_def
                                                                          have hbi : 89476 + i = r := by omega
                                                                          have hm := OMA.SplitC28S2.master i (List.mem_range.mpr (by omega))
                                                                          have hc := chunkmatch_c28_s2 i (by omega)
                                                                          have hw := wmatch_c28_s2 i (by omega)
                                                                          simp only [OMA.SplitC28S2.P, OMA.SplitC28S2.dfltN] at hm
                                                                          rw [hc, hbi] at hm
                                                                          have hw' : (W r : ℝ) = (OMA.SplitC28S2.cslices.getD i 0 : ℝ) := by
                                                                            rw [hbi.symm, hw]
                                                                            push_cast
                                                                          rw [hw']
                                                                          exact hm
                                                                  ·
                                                                    by_cases hj3 : r < 90276
                                                                    ·
                                                                              set i := r - 89876 with hi_def
                                                                              have hbi : 89876 + i = r := by omega
                                                                              have hm := OMA.SplitC28S3.master i (List.mem_range.mpr (by omega))
                                                                              have hc := chunkmatch_c28_s3 i (by omega)
                                                                              have hw := wmatch_c28_s3 i (by omega)
                                                                              simp only [OMA.SplitC28S3.P, OMA.SplitC28S3.dfltN] at hm
                                                                              rw [hc, hbi] at hm
                                                                              have hw' : (W r : ℝ) = (OMA.SplitC28S3.cslices.getD i 0 : ℝ) := by
                                                                                rw [hbi.symm, hw]
                                                                                push_cast
                                                                              rw [hw']
                                                                              exact hm
                                                                    ·
                                                                      by_cases hj4 : r < 90676
                                                                      ·
                                                                                  set i := r - 90276 with hi_def
                                                                                  have hbi : 90276 + i = r := by omega
                                                                                  have hm := OMA.SplitC28S4.master i (List.mem_range.mpr (by omega))
                                                                                  have hc := chunkmatch_c28_s4 i (by omega)
                                                                                  have hw := wmatch_c28_s4 i (by omega)
                                                                                  simp only [OMA.SplitC28S4.P, OMA.SplitC28S4.dfltN] at hm
                                                                                  rw [hc, hbi] at hm
                                                                                  have hw' : (W r : ℝ) = (OMA.SplitC28S4.cslices.getD i 0 : ℝ) := by
                                                                                    rw [hbi.symm, hw]
                                                                                    push_cast
                                                                                  rw [hw']
                                                                                  exact hm
                                                                      ·
                                                                        by_cases hj5 : r < 91076
                                                                        ·
                                                                                      set i := r - 90676 with hi_def
                                                                                      have hbi : 90676 + i = r := by omega
                                                                                      have hm := OMA.SplitC28S5.master i (List.mem_range.mpr (by omega))
                                                                                      have hc := chunkmatch_c28_s5 i (by omega)
                                                                                      have hw := wmatch_c28_s5 i (by omega)
                                                                                      simp only [OMA.SplitC28S5.P, OMA.SplitC28S5.dfltN] at hm
                                                                                      rw [hc, hbi] at hm
                                                                                      have hw' : (W r : ℝ) = (OMA.SplitC28S5.cslices.getD i 0 : ℝ) := by
                                                                                        rw [hbi.symm, hw]
                                                                                        push_cast
                                                                                      rw [hw']
                                                                                      exact hm
                                                                        ·
                                                                          by_cases hj6 : r < 91476
                                                                          ·
                                                                                          set i := r - 91076 with hi_def
                                                                                          have hbi : 91076 + i = r := by omega
                                                                                          have hm := OMA.SplitC28S6.master i (List.mem_range.mpr (by omega))
                                                                                          have hc := chunkmatch_c28_s6 i (by omega)
                                                                                          have hw := wmatch_c28_s6 i (by omega)
                                                                                          simp only [OMA.SplitC28S6.P, OMA.SplitC28S6.dfltN] at hm
                                                                                          rw [hc, hbi] at hm
                                                                                          have hw' : (W r : ℝ) = (OMA.SplitC28S6.cslices.getD i 0 : ℝ) := by
                                                                                            rw [hbi.symm, hw]
                                                                                            push_cast
                                                                                          rw [hw']
                                                                                          exact hm
                                                                          ·
                                                                            set i := r - 91476 with hi_def
                                                                            have hbi : 91476 + i = r := by omega
                                                                            have hm := OMA.SplitC28S7.master i (List.mem_range.mpr (by omega))
                                                                            have hc := chunkmatch_c28_s7 i (by omega)
                                                                            have hw := wmatch_c28_s7 i (by omega)
                                                                            simp only [OMA.SplitC28S7.P, OMA.SplitC28S7.dfltN] at hm
                                                                            rw [hc, hbi] at hm
                                                                            have hw' : (W r : ℝ) = (OMA.SplitC28S7.cslices.getD i 0 : ℝ) := by
                                                                              rw [hbi.symm, hw]
                                                                              push_cast
                                                                            rw [hw']
                                                                            exact hm
                                                          ·
                                                            by_cases hk29 : r < 95010
                                                            ·
                                                                by_cases hj0 : r < 92243
                                                                ·
                                                                    set i := r - 91843 with hi_def
                                                                    have hbi : 91843 + i = r := by omega
                                                                    have hm := OMA.SplitC29S0.master i (List.mem_range.mpr (by omega))
                                                                    have hc := chunkmatch_c29_s0 i (by omega)
                                                                    have hw := wmatch_c29_s0 i (by omega)
                                                                    simp only [OMA.SplitC29S0.P, OMA.SplitC29S0.dfltN] at hm
                                                                    rw [hc, hbi] at hm
                                                                    have hw' : (W r : ℝ) = (OMA.SplitC29S0.cslices.getD i 0 : ℝ) := by
                                                                      rw [hbi.symm, hw]
                                                                      push_cast
                                                                    rw [hw']
                                                                    exact hm
                                                                ·
                                                                  by_cases hj1 : r < 92643
                                                                  ·
                                                                        set i := r - 92243 with hi_def
                                                                        have hbi : 92243 + i = r := by omega
                                                                        have hm := OMA.SplitC29S1.master i (List.mem_range.mpr (by omega))
                                                                        have hc := chunkmatch_c29_s1 i (by omega)
                                                                        have hw := wmatch_c29_s1 i (by omega)
                                                                        simp only [OMA.SplitC29S1.P, OMA.SplitC29S1.dfltN] at hm
                                                                        rw [hc, hbi] at hm
                                                                        have hw' : (W r : ℝ) = (OMA.SplitC29S1.cslices.getD i 0 : ℝ) := by
                                                                          rw [hbi.symm, hw]
                                                                          push_cast
                                                                        rw [hw']
                                                                        exact hm
                                                                  ·
                                                                    by_cases hj2 : r < 93043
                                                                    ·
                                                                            set i := r - 92643 with hi_def
                                                                            have hbi : 92643 + i = r := by omega
                                                                            have hm := OMA.SplitC29S2.master i (List.mem_range.mpr (by omega))
                                                                            have hc := chunkmatch_c29_s2 i (by omega)
                                                                            have hw := wmatch_c29_s2 i (by omega)
                                                                            simp only [OMA.SplitC29S2.P, OMA.SplitC29S2.dfltN] at hm
                                                                            rw [hc, hbi] at hm
                                                                            have hw' : (W r : ℝ) = (OMA.SplitC29S2.cslices.getD i 0 : ℝ) := by
                                                                              rw [hbi.symm, hw]
                                                                              push_cast
                                                                            rw [hw']
                                                                            exact hm
                                                                    ·
                                                                      by_cases hj3 : r < 93443
                                                                      ·
                                                                                set i := r - 93043 with hi_def
                                                                                have hbi : 93043 + i = r := by omega
                                                                                have hm := OMA.SplitC29S3.master i (List.mem_range.mpr (by omega))
                                                                                have hc := chunkmatch_c29_s3 i (by omega)
                                                                                have hw := wmatch_c29_s3 i (by omega)
                                                                                simp only [OMA.SplitC29S3.P, OMA.SplitC29S3.dfltN] at hm
                                                                                rw [hc, hbi] at hm
                                                                                have hw' : (W r : ℝ) = (OMA.SplitC29S3.cslices.getD i 0 : ℝ) := by
                                                                                  rw [hbi.symm, hw]
                                                                                  push_cast
                                                                                rw [hw']
                                                                                exact hm
                                                                      ·
                                                                        by_cases hj4 : r < 93843
                                                                        ·
                                                                                    set i := r - 93443 with hi_def
                                                                                    have hbi : 93443 + i = r := by omega
                                                                                    have hm := OMA.SplitC29S4.master i (List.mem_range.mpr (by omega))
                                                                                    have hc := chunkmatch_c29_s4 i (by omega)
                                                                                    have hw := wmatch_c29_s4 i (by omega)
                                                                                    simp only [OMA.SplitC29S4.P, OMA.SplitC29S4.dfltN] at hm
                                                                                    rw [hc, hbi] at hm
                                                                                    have hw' : (W r : ℝ) = (OMA.SplitC29S4.cslices.getD i 0 : ℝ) := by
                                                                                      rw [hbi.symm, hw]
                                                                                      push_cast
                                                                                    rw [hw']
                                                                                    exact hm
                                                                        ·
                                                                          by_cases hj5 : r < 94243
                                                                          ·
                                                                                        set i := r - 93843 with hi_def
                                                                                        have hbi : 93843 + i = r := by omega
                                                                                        have hm := OMA.SplitC29S5.master i (List.mem_range.mpr (by omega))
                                                                                        have hc := chunkmatch_c29_s5 i (by omega)
                                                                                        have hw := wmatch_c29_s5 i (by omega)
                                                                                        simp only [OMA.SplitC29S5.P, OMA.SplitC29S5.dfltN] at hm
                                                                                        rw [hc, hbi] at hm
                                                                                        have hw' : (W r : ℝ) = (OMA.SplitC29S5.cslices.getD i 0 : ℝ) := by
                                                                                          rw [hbi.symm, hw]
                                                                                          push_cast
                                                                                        rw [hw']
                                                                                        exact hm
                                                                          ·
                                                                            by_cases hj6 : r < 94643
                                                                            ·
                                                                                            set i := r - 94243 with hi_def
                                                                                            have hbi : 94243 + i = r := by omega
                                                                                            have hm := OMA.SplitC29S6.master i (List.mem_range.mpr (by omega))
                                                                                            have hc := chunkmatch_c29_s6 i (by omega)
                                                                                            have hw := wmatch_c29_s6 i (by omega)
                                                                                            simp only [OMA.SplitC29S6.P, OMA.SplitC29S6.dfltN] at hm
                                                                                            rw [hc, hbi] at hm
                                                                                            have hw' : (W r : ℝ) = (OMA.SplitC29S6.cslices.getD i 0 : ℝ) := by
                                                                                              rw [hbi.symm, hw]
                                                                                              push_cast
                                                                                            rw [hw']
                                                                                            exact hm
                                                                            ·
                                                                              set i := r - 94643 with hi_def
                                                                              have hbi : 94643 + i = r := by omega
                                                                              have hm := OMA.SplitC29S7.master i (List.mem_range.mpr (by omega))
                                                                              have hc := chunkmatch_c29_s7 i (by omega)
                                                                              have hw := wmatch_c29_s7 i (by omega)
                                                                              simp only [OMA.SplitC29S7.P, OMA.SplitC29S7.dfltN] at hm
                                                                              rw [hc, hbi] at hm
                                                                              have hw' : (W r : ℝ) = (OMA.SplitC29S7.cslices.getD i 0 : ℝ) := by
                                                                                rw [hbi.symm, hw]
                                                                                push_cast
                                                                              rw [hw']
                                                                              exact hm
                                                            ·
                                                              by_cases hk30 : r < 98177
                                                              ·
                                                                  by_cases hj0 : r < 95410
                                                                  ·
                                                                      set i := r - 95010 with hi_def
                                                                      have hbi : 95010 + i = r := by omega
                                                                      have hm := OMA.SplitC30S0.master i (List.mem_range.mpr (by omega))
                                                                      have hc := chunkmatch_c30_s0 i (by omega)
                                                                      have hw := wmatch_c30_s0 i (by omega)
                                                                      simp only [OMA.SplitC30S0.P, OMA.SplitC30S0.dfltN] at hm
                                                                      rw [hc, hbi] at hm
                                                                      have hw' : (W r : ℝ) = (OMA.SplitC30S0.cslices.getD i 0 : ℝ) := by
                                                                        rw [hbi.symm, hw]
                                                                        push_cast
                                                                      rw [hw']
                                                                      exact hm
                                                                  ·
                                                                    by_cases hj1 : r < 95810
                                                                    ·
                                                                          set i := r - 95410 with hi_def
                                                                          have hbi : 95410 + i = r := by omega
                                                                          have hm := OMA.SplitC30S1.master i (List.mem_range.mpr (by omega))
                                                                          have hc := chunkmatch_c30_s1 i (by omega)
                                                                          have hw := wmatch_c30_s1 i (by omega)
                                                                          simp only [OMA.SplitC30S1.P, OMA.SplitC30S1.dfltN] at hm
                                                                          rw [hc, hbi] at hm
                                                                          have hw' : (W r : ℝ) = (OMA.SplitC30S1.cslices.getD i 0 : ℝ) := by
                                                                            rw [hbi.symm, hw]
                                                                            push_cast
                                                                          rw [hw']
                                                                          exact hm
                                                                    ·
                                                                      by_cases hj2 : r < 96210
                                                                      ·
                                                                              set i := r - 95810 with hi_def
                                                                              have hbi : 95810 + i = r := by omega
                                                                              have hm := OMA.SplitC30S2.master i (List.mem_range.mpr (by omega))
                                                                              have hc := chunkmatch_c30_s2 i (by omega)
                                                                              have hw := wmatch_c30_s2 i (by omega)
                                                                              simp only [OMA.SplitC30S2.P, OMA.SplitC30S2.dfltN] at hm
                                                                              rw [hc, hbi] at hm
                                                                              have hw' : (W r : ℝ) = (OMA.SplitC30S2.cslices.getD i 0 : ℝ) := by
                                                                                rw [hbi.symm, hw]
                                                                                push_cast
                                                                              rw [hw']
                                                                              exact hm
                                                                      ·
                                                                        by_cases hj3 : r < 96610
                                                                        ·
                                                                                  set i := r - 96210 with hi_def
                                                                                  have hbi : 96210 + i = r := by omega
                                                                                  have hm := OMA.SplitC30S3.master i (List.mem_range.mpr (by omega))
                                                                                  have hc := chunkmatch_c30_s3 i (by omega)
                                                                                  have hw := wmatch_c30_s3 i (by omega)
                                                                                  simp only [OMA.SplitC30S3.P, OMA.SplitC30S3.dfltN] at hm
                                                                                  rw [hc, hbi] at hm
                                                                                  have hw' : (W r : ℝ) = (OMA.SplitC30S3.cslices.getD i 0 : ℝ) := by
                                                                                    rw [hbi.symm, hw]
                                                                                    push_cast
                                                                                  rw [hw']
                                                                                  exact hm
                                                                        ·
                                                                          by_cases hj4 : r < 97010
                                                                          ·
                                                                                      set i := r - 96610 with hi_def
                                                                                      have hbi : 96610 + i = r := by omega
                                                                                      have hm := OMA.SplitC30S4.master i (List.mem_range.mpr (by omega))
                                                                                      have hc := chunkmatch_c30_s4 i (by omega)
                                                                                      have hw := wmatch_c30_s4 i (by omega)
                                                                                      simp only [OMA.SplitC30S4.P, OMA.SplitC30S4.dfltN] at hm
                                                                                      rw [hc, hbi] at hm
                                                                                      have hw' : (W r : ℝ) = (OMA.SplitC30S4.cslices.getD i 0 : ℝ) := by
                                                                                        rw [hbi.symm, hw]
                                                                                        push_cast
                                                                                      rw [hw']
                                                                                      exact hm
                                                                          ·
                                                                            by_cases hj5 : r < 97410
                                                                            ·
                                                                                          set i := r - 97010 with hi_def
                                                                                          have hbi : 97010 + i = r := by omega
                                                                                          have hm := OMA.SplitC30S5.master i (List.mem_range.mpr (by omega))
                                                                                          have hc := chunkmatch_c30_s5 i (by omega)
                                                                                          have hw := wmatch_c30_s5 i (by omega)
                                                                                          simp only [OMA.SplitC30S5.P, OMA.SplitC30S5.dfltN] at hm
                                                                                          rw [hc, hbi] at hm
                                                                                          have hw' : (W r : ℝ) = (OMA.SplitC30S5.cslices.getD i 0 : ℝ) := by
                                                                                            rw [hbi.symm, hw]
                                                                                            push_cast
                                                                                          rw [hw']
                                                                                          exact hm
                                                                            ·
                                                                              by_cases hj6 : r < 97810
                                                                              ·
                                                                                              set i := r - 97410 with hi_def
                                                                                              have hbi : 97410 + i = r := by omega
                                                                                              have hm := OMA.SplitC30S6.master i (List.mem_range.mpr (by omega))
                                                                                              have hc := chunkmatch_c30_s6 i (by omega)
                                                                                              have hw := wmatch_c30_s6 i (by omega)
                                                                                              simp only [OMA.SplitC30S6.P, OMA.SplitC30S6.dfltN] at hm
                                                                                              rw [hc, hbi] at hm
                                                                                              have hw' : (W r : ℝ) = (OMA.SplitC30S6.cslices.getD i 0 : ℝ) := by
                                                                                                rw [hbi.symm, hw]
                                                                                                push_cast
                                                                                              rw [hw']
                                                                                              exact hm
                                                                              ·
                                                                                set i := r - 97810 with hi_def
                                                                                have hbi : 97810 + i = r := by omega
                                                                                have hm := OMA.SplitC30S7.master i (List.mem_range.mpr (by omega))
                                                                                have hc := chunkmatch_c30_s7 i (by omega)
                                                                                have hw := wmatch_c30_s7 i (by omega)
                                                                                simp only [OMA.SplitC30S7.P, OMA.SplitC30S7.dfltN] at hm
                                                                                rw [hc, hbi] at hm
                                                                                have hw' : (W r : ℝ) = (OMA.SplitC30S7.cslices.getD i 0 : ℝ) := by
                                                                                  rw [hbi.symm, hw]
                                                                                  push_cast
                                                                                rw [hw']
                                                                                exact hm
                                                              ·
                                                                · -- chunk 31 (last: bounds from negations + hr)
                                                                    by_cases hj0 : r < 98577
                                                                    ·
                                                                        set i := r - 98177 with hi_def
                                                                        have hbi : 98177 + i = r := by omega
                                                                        have hm := OMA.SplitC31S0.master i (List.mem_range.mpr (by omega))
                                                                        have hc := chunkmatch_c31_s0 i (by omega)
                                                                        have hw := wmatch_c31_s0 i (by omega)
                                                                        simp only [OMA.SplitC31S0.P, OMA.SplitC31S0.dfltN] at hm
                                                                        rw [hc, hbi] at hm
                                                                        have hw' : (W r : ℝ) = (OMA.SplitC31S0.cslices.getD i 0 : ℝ) := by
                                                                          rw [hbi.symm, hw]
                                                                          push_cast
                                                                        rw [hw']
                                                                        exact hm
                                                                    ·
                                                                      by_cases hj1 : r < 98977
                                                                      ·
                                                                            set i := r - 98577 with hi_def
                                                                            have hbi : 98577 + i = r := by omega
                                                                            have hm := OMA.SplitC31S1.master i (List.mem_range.mpr (by omega))
                                                                            have hc := chunkmatch_c31_s1 i (by omega)
                                                                            have hw := wmatch_c31_s1 i (by omega)
                                                                            simp only [OMA.SplitC31S1.P, OMA.SplitC31S1.dfltN] at hm
                                                                            rw [hc, hbi] at hm
                                                                            have hw' : (W r : ℝ) = (OMA.SplitC31S1.cslices.getD i 0 : ℝ) := by
                                                                              rw [hbi.symm, hw]
                                                                              push_cast
                                                                            rw [hw']
                                                                            exact hm
                                                                      ·
                                                                        by_cases hj2 : r < 99377
                                                                        ·
                                                                                set i := r - 98977 with hi_def
                                                                                have hbi : 98977 + i = r := by omega
                                                                                have hm := OMA.SplitC31S2.master i (List.mem_range.mpr (by omega))
                                                                                have hc := chunkmatch_c31_s2 i (by omega)
                                                                                have hw := wmatch_c31_s2 i (by omega)
                                                                                simp only [OMA.SplitC31S2.P, OMA.SplitC31S2.dfltN] at hm
                                                                                rw [hc, hbi] at hm
                                                                                have hw' : (W r : ℝ) = (OMA.SplitC31S2.cslices.getD i 0 : ℝ) := by
                                                                                  rw [hbi.symm, hw]
                                                                                  push_cast
                                                                                rw [hw']
                                                                                exact hm
                                                                        ·
                                                                          by_cases hj3 : r < 99777
                                                                          ·
                                                                                    set i := r - 99377 with hi_def
                                                                                    have hbi : 99377 + i = r := by omega
                                                                                    have hm := OMA.SplitC31S3.master i (List.mem_range.mpr (by omega))
                                                                                    have hc := chunkmatch_c31_s3 i (by omega)
                                                                                    have hw := wmatch_c31_s3 i (by omega)
                                                                                    simp only [OMA.SplitC31S3.P, OMA.SplitC31S3.dfltN] at hm
                                                                                    rw [hc, hbi] at hm
                                                                                    have hw' : (W r : ℝ) = (OMA.SplitC31S3.cslices.getD i 0 : ℝ) := by
                                                                                      rw [hbi.symm, hw]
                                                                                      push_cast
                                                                                    rw [hw']
                                                                                    exact hm
                                                                          ·
                                                                            by_cases hj4 : r < 100177
                                                                            ·
                                                                                        set i := r - 99777 with hi_def
                                                                                        have hbi : 99777 + i = r := by omega
                                                                                        have hm := OMA.SplitC31S4.master i (List.mem_range.mpr (by omega))
                                                                                        have hc := chunkmatch_c31_s4 i (by omega)
                                                                                        have hw := wmatch_c31_s4 i (by omega)
                                                                                        simp only [OMA.SplitC31S4.P, OMA.SplitC31S4.dfltN] at hm
                                                                                        rw [hc, hbi] at hm
                                                                                        have hw' : (W r : ℝ) = (OMA.SplitC31S4.cslices.getD i 0 : ℝ) := by
                                                                                          rw [hbi.symm, hw]
                                                                                          push_cast
                                                                                        rw [hw']
                                                                                        exact hm
                                                                            ·
                                                                              by_cases hj5 : r < 100577
                                                                              ·
                                                                                            set i := r - 100177 with hi_def
                                                                                            have hbi : 100177 + i = r := by omega
                                                                                            have hm := OMA.SplitC31S5.master i (List.mem_range.mpr (by omega))
                                                                                            have hc := chunkmatch_c31_s5 i (by omega)
                                                                                            have hw := wmatch_c31_s5 i (by omega)
                                                                                            simp only [OMA.SplitC31S5.P, OMA.SplitC31S5.dfltN] at hm
                                                                                            rw [hc, hbi] at hm
                                                                                            have hw' : (W r : ℝ) = (OMA.SplitC31S5.cslices.getD i 0 : ℝ) := by
                                                                                              rw [hbi.symm, hw]
                                                                                              push_cast
                                                                                            rw [hw']
                                                                                            exact hm
                                                                              ·
                                                                                by_cases hj6 : r < 100977
                                                                                ·
                                                                                                set i := r - 100577 with hi_def
                                                                                                have hbi : 100577 + i = r := by omega
                                                                                                have hm := OMA.SplitC31S6.master i (List.mem_range.mpr (by omega))
                                                                                                have hc := chunkmatch_c31_s6 i (by omega)
                                                                                                have hw := wmatch_c31_s6 i (by omega)
                                                                                                simp only [OMA.SplitC31S6.P, OMA.SplitC31S6.dfltN] at hm
                                                                                                rw [hc, hbi] at hm
                                                                                                have hw' : (W r : ℝ) = (OMA.SplitC31S6.cslices.getD i 0 : ℝ) := by
                                                                                                  rw [hbi.symm, hw]
                                                                                                  push_cast
                                                                                                rw [hw']
                                                                                                exact hm
                                                                                ·
                                                                                  set i := r - 100977 with hi_def
                                                                                  have hbi : 100977 + i = r := by omega
                                                                                  have hm := OMA.SplitC31S7.master i (List.mem_range.mpr (by omega))
                                                                                  have hc := chunkmatch_c31_s7 i (by omega)
                                                                                  have hw := wmatch_c31_s7 i (by omega)
                                                                                  simp only [OMA.SplitC31S7.P, OMA.SplitC31S7.dfltN] at hm
                                                                                  rw [hc, hbi] at hm
                                                                                  have hw' : (W r : ℝ) = (OMA.SplitC31S7.cslices.getD i 0 : ℝ) := by
                                                                                    rw [hbi.symm, hw]
                                                                                    push_cast
                                                                                  rw [hw']
                                                                                  exact hm

/-- THE per-prime real bound: log(q/(q-1)) <= W(rankOf q)/10^15. -/
theorem log_le_W (q : ℕ) (hq : q.Prime) (h7 : 7 ≤ q)
    (hX : q < 1800000) (h5 : q % 5 ≠ 1) :
    Real.log ((q : ℝ) / ((q : ℝ) - 1)) ≤ (W (rankOf q) : ℝ) / 1000000000000000 := by
  obtain ⟨hrlt, hqr⟩ := rankOf_valid q hq h7 hX h5
  have hd := master_dispatch (rankOf q) hrlt
  rw [hqr] at hd
  exact hd

-- ===================== re-emitted m-world lemmas (verbatim lineage) =====================
theorem l1_pair_kill_m (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (p q : ℕ)
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hne : p ≠ q)
    (hdvd : p ∣ q - 1) : False := by
  have hq' : q ∈ m.primeFactors.erase p := Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩
  have h1 : (q - 1) ∣ ∏ p' ∈ m.primeFactors.erase p, (p' - 1) :=
    Finset.dvd_prod_of_mem (fun p' => p' - 1) hq'
  have h2 : p ∣ ∏ p' ∈ m.primeFactors.erase p, (p' - 1) := Nat.dvd_trans hdvd h1
  have h3 : p ∣ 12 * ∏ p' ∈ m.primeFactors.erase p, (p' - 1) := by
    obtain ⟨k, hk⟩ := h2
    use 12 * k
    rw [hk]
    ring
  have h4 := mworld_giuga_mod m hm0 hsq heq p hp
  rw [Nat.dvd_iff_mod_eq_zero] at h3
  have h5 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

-- ===================== residue corollaries (hypothesis-free unless noted) =====================

theorem l5_no_factor_one_mod5 (m : ℕ) (hm0 : m ≠ 0) (hsq : Squarefree m)
    (heq : 12 * m.totient = 5 * m + 1) (q : ℕ) (hq : q ∈ m.primeFactors)
    (hq1 : q % 5 = 1) : False := by
  have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
  have h1 : (q - 1) ∣ ∏ p' ∈ m.primeFactors, (p' - 1) :=
    Finset.dvd_prod_of_mem (fun p' => p' - 1) hq
  have h5 : 5 ∣ q - 1 := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have h6 : 5 ∣ ∏ p' ∈ m.primeFactors, (p' - 1) := Nat.dvd_trans h5 h1
  rw [← phi_eq_prod_pred m hm0 hsq] at h6
  have h7 := l5_mod5_m m heq
  rw [Nat.dvd_iff_mod_eq_zero] at h6
  omega

-- ===================== the all-small kill =====================
theorem kill_all_small (m : ℕ)
    (heq : 12 * m.totient = 5 * m + 1) (hsq : Squarefree m) (hodd : m % 2 = 1)
    (h3 : ¬ 3 ∣ m) (h5 : ¬ 5 ∣ m)
    (hbig : 96 ≤ m.primeFactors.card) (hg1 : m % 96 = 19)
    (hX : ∀ q ∈ m.primeFactors, q < 1800000) : False := by sorry
  -- compile-round assembly:
  -- (1) q in PF -> q odd (hodd) -> q >= 3; h3 -> q >= 5... q = 5 excluded by h5 ->
  --     q >= 7; l5_no_factor_one_mod5 (above) -> q % 5 != 1; rankOf_valid applies.
  -- (2) S := PF.toList.map rankOf; hSlt: rankOf_lt; Nodup: rankOf injective on PF
  --     (plistAt (rankOf q) = q, List.Pairwise of PF).
  -- (3) hdisj: k in (inc q1).map fst x (inc q2).map fst -> emitted edge fact
  --     (edge k names nodes i,j with PX i | PX j - 1, bounded decide over the
  --     142857-edge data, re-emitted) -> l1_pair_kill_m contradiction.
  -- (4) upper: h1_dual_mass: (S.map W).sum <= 855904197833751;
  --     sum_{q in PF} log(q/(q-1)) <= (S.map (fun i => (W i : ℕ))).sum / 10^15
  --     via Finset.sum_le_sum + log_le_W + cast_sum -> <= 855904197833751/10^15.
  -- (5) lower: sum_{q in PF} log(q/(q-1)) = log(prod q/(q-1)) = log(m/phi(m))
  --     (phi_eq_prod_pred, squarefree; prod q = m via radical) = log(12m/(5m+1))
  --     (heq, 12 | 5m+1 from l6) >= log(12*323323/1616616): m >= 7^96 (prod_le_prod',
  --     factors >= 7, card >= 96) and monotonicity of 12x/(5x+1).
  -- (6) 855904197833751/10^15 < log(12*323323/1616616): SOLVED, no exp needed -
  --     3879876/1616616 = 2 * (1939938/1616616); log(1939938/1616616) >= 323322/1939938
  --     (Real.log_le_sub_one_of_pos on the reciprocal, field_simp, linarith); log 2 >
  --     0.6931471803 (Real.log_two_gt_d9); sum 0.8598132... > 855904197833751/1000000000000000
  --     (norm_num). PROBE-VERIFIED: scratch_stage/probe_forcedconst_t65.lean RC=0
  --     15.5 s zero warnings. -> 855904197833751/10^15 < lower <= upper. linarith.

end OMA.GateKillT57
