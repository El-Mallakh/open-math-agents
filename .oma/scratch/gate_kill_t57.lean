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
import audit_base_t76
import audit_bundle_t76_b0
import audit_bundle_t76_b1
import audit_bundle_t76_b2
import audit_bundle_t76_b3
import audit_bundle_t76_b4
import audit_bundle_t76_b5
import audit_bundle_t76_b6
import audit_bundle_t76_b7
import audit_bundle_t76_b8
import audit_bundle_t76_b9
import audit_bundle_t76_b10
import audit_bundle_t76_b11
import audit_bundle_t76_b12
import audit_bundle_t76_b13
import audit_bundle_t76_b14
import audit_bundle_t76_b15
import audit_bundle_t76_b16
import audit_bundle_t76_b17
import audit_bundle_t76_b18
import audit_bundle_t76_b19
import audit_bundle_t76_b20
import audit_bundle_t76_b21
import audit_bundle_t76_b22
import audit_bundle_t76_b23
import audit_bundle_t76_b24
import audit_bundle_t76_b25
import audit_bundle_t76_b26
import audit_bundle_t76_b27
import audit_bundle_t76_b28
import audit_bundle_t76_b29
import audit_bundle_t76_b30
import audit_bundle_t76_b31
import h1_wire_tail_t56

namespace OMA.GateKillT57
open OMA.A254576WireTailT56
open OMA.AuditBaseT76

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
    rankOf q < 101325 ∧ plistAt (rankOf q) = q := by
  have hb : (q - 7) / 4096 < 440 := by omega
  interval_cases (q - 7) / 4096
  · -- span 0 (a = 7, n = 4096)
    have hj : q - 7 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s7 (q - 7) hj
      have hq' : 7 + (q - 7) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.corr_s7 (q - 7) hj
      have hq' : 7 + (q - 7) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 1 (a = 4103, n = 4096)
    have hj : q - 4103 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s4103 (q - 4103) hj
      have hq' : 4103 + (q - 4103) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.corr_s4103 (q - 4103) hj
      have hq' : 4103 + (q - 4103) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 2 (a = 8199, n = 4096)
    have hj : q - 8199 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s8199 (q - 8199) hj
      have hq' : 8199 + (q - 8199) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.corr_s8199 (q - 8199) hj
      have hq' : 8199 + (q - 8199) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 3 (a = 12295, n = 4096)
    have hj : q - 12295 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s12295 (q - 12295) hj
      have hq' : 12295 + (q - 12295) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.corr_s12295 (q - 12295) hj
      have hq' : 12295 + (q - 12295) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 4 (a = 16391, n = 4096)
    have hj : q - 16391 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s16391 (q - 16391) hj
      have hq' : 16391 + (q - 16391) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.corr_s16391 (q - 16391) hj
      have hq' : 16391 + (q - 16391) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 5 (a = 20487, n = 4096)
    have hj : q - 20487 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s20487 (q - 20487) hj
      have hq' : 20487 + (q - 20487) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.corr_s20487 (q - 20487) hj
      have hq' : 20487 + (q - 20487) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 6 (a = 24583, n = 4096)
    have hj : q - 24583 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s24583 (q - 24583) hj
      have hq' : 24583 + (q - 24583) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.corr_s24583 (q - 24583) hj
      have hq' : 24583 + (q - 24583) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 7 (a = 28679, n = 4096)
    have hj : q - 28679 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s28679 (q - 28679) hj
      have hq' : 28679 + (q - 28679) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.corr_s28679 (q - 28679) hj
      have hq' : 28679 + (q - 28679) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 8 (a = 32775, n = 4096)
    have hj : q - 32775 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s32775 (q - 32775) hj
      have hq' : 32775 + (q - 32775) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s32775 (q - 32775) hj
      have hq' : 32775 + (q - 32775) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 9 (a = 36871, n = 4096)
    have hj : q - 36871 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s36871 (q - 36871) hj
      have hq' : 36871 + (q - 36871) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s36871 (q - 36871) hj
      have hq' : 36871 + (q - 36871) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 10 (a = 40967, n = 4096)
    have hj : q - 40967 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s40967 (q - 40967) hj
      have hq' : 40967 + (q - 40967) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s40967 (q - 40967) hj
      have hq' : 40967 + (q - 40967) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 11 (a = 45063, n = 4096)
    have hj : q - 45063 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s45063 (q - 45063) hj
      have hq' : 45063 + (q - 45063) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s45063 (q - 45063) hj
      have hq' : 45063 + (q - 45063) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 12 (a = 49159, n = 4096)
    have hj : q - 49159 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s49159 (q - 49159) hj
      have hq' : 49159 + (q - 49159) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s49159 (q - 49159) hj
      have hq' : 49159 + (q - 49159) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 13 (a = 53255, n = 4096)
    have hj : q - 53255 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s53255 (q - 53255) hj
      have hq' : 53255 + (q - 53255) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s53255 (q - 53255) hj
      have hq' : 53255 + (q - 53255) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 14 (a = 57351, n = 4096)
    have hj : q - 57351 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s57351 (q - 57351) hj
      have hq' : 57351 + (q - 57351) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s57351 (q - 57351) hj
      have hq' : 57351 + (q - 57351) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 15 (a = 61447, n = 4096)
    have hj : q - 61447 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s61447 (q - 61447) hj
      have hq' : 61447 + (q - 61447) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s61447 (q - 61447) hj
      have hq' : 61447 + (q - 61447) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 16 (a = 65543, n = 4096)
    have hj : q - 65543 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s65543 (q - 65543) hj
      have hq' : 65543 + (q - 65543) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s65543 (q - 65543) hj
      have hq' : 65543 + (q - 65543) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 17 (a = 69639, n = 4096)
    have hj : q - 69639 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s69639 (q - 69639) hj
      have hq' : 69639 + (q - 69639) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s69639 (q - 69639) hj
      have hq' : 69639 + (q - 69639) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 18 (a = 73735, n = 4096)
    have hj : q - 73735 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s73735 (q - 73735) hj
      have hq' : 73735 + (q - 73735) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s73735 (q - 73735) hj
      have hq' : 73735 + (q - 73735) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 19 (a = 77831, n = 4096)
    have hj : q - 77831 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s77831 (q - 77831) hj
      have hq' : 77831 + (q - 77831) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s77831 (q - 77831) hj
      have hq' : 77831 + (q - 77831) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 20 (a = 81927, n = 4096)
    have hj : q - 81927 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s81927 (q - 81927) hj
      have hq' : 81927 + (q - 81927) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s81927 (q - 81927) hj
      have hq' : 81927 + (q - 81927) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 21 (a = 86023, n = 4096)
    have hj : q - 86023 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s86023 (q - 86023) hj
      have hq' : 86023 + (q - 86023) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s86023 (q - 86023) hj
      have hq' : 86023 + (q - 86023) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 22 (a = 90119, n = 4096)
    have hj : q - 90119 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s90119 (q - 90119) hj
      have hq' : 90119 + (q - 90119) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s90119 (q - 90119) hj
      have hq' : 90119 + (q - 90119) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 23 (a = 94215, n = 4096)
    have hj : q - 94215 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s94215 (q - 94215) hj
      have hq' : 94215 + (q - 94215) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s94215 (q - 94215) hj
      have hq' : 94215 + (q - 94215) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 24 (a = 98311, n = 4096)
    have hj : q - 98311 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s98311 (q - 98311) hj
      have hq' : 98311 + (q - 98311) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s98311 (q - 98311) hj
      have hq' : 98311 + (q - 98311) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 25 (a = 102407, n = 4096)
    have hj : q - 102407 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s102407 (q - 102407) hj
      have hq' : 102407 + (q - 102407) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s102407 (q - 102407) hj
      have hq' : 102407 + (q - 102407) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 26 (a = 106503, n = 4096)
    have hj : q - 106503 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s106503 (q - 106503) hj
      have hq' : 106503 + (q - 106503) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s106503 (q - 106503) hj
      have hq' : 106503 + (q - 106503) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 27 (a = 110599, n = 4096)
    have hj : q - 110599 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B0.comp_s110599 (q - 110599) hj
      have hq' : 110599 + (q - 110599) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s110599 (q - 110599) hj
      have hq' : 110599 + (q - 110599) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 28 (a = 114695, n = 4096)
    have hj : q - 114695 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s114695 (q - 114695) hj
      have hq' : 114695 + (q - 114695) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s114695 (q - 114695) hj
      have hq' : 114695 + (q - 114695) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 29 (a = 118791, n = 4096)
    have hj : q - 118791 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s118791 (q - 118791) hj
      have hq' : 118791 + (q - 118791) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s118791 (q - 118791) hj
      have hq' : 118791 + (q - 118791) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 30 (a = 122887, n = 4096)
    have hj : q - 122887 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s122887 (q - 122887) hj
      have hq' : 122887 + (q - 122887) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s122887 (q - 122887) hj
      have hq' : 122887 + (q - 122887) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 31 (a = 126983, n = 4096)
    have hj : q - 126983 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s126983 (q - 126983) hj
      have hq' : 126983 + (q - 126983) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s126983 (q - 126983) hj
      have hq' : 126983 + (q - 126983) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 32 (a = 131079, n = 4096)
    have hj : q - 131079 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s131079 (q - 131079) hj
      have hq' : 131079 + (q - 131079) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s131079 (q - 131079) hj
      have hq' : 131079 + (q - 131079) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 33 (a = 135175, n = 4096)
    have hj : q - 135175 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s135175 (q - 135175) hj
      have hq' : 135175 + (q - 135175) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s135175 (q - 135175) hj
      have hq' : 135175 + (q - 135175) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 34 (a = 139271, n = 4096)
    have hj : q - 139271 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s139271 (q - 139271) hj
      have hq' : 139271 + (q - 139271) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s139271 (q - 139271) hj
      have hq' : 139271 + (q - 139271) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 35 (a = 143367, n = 4096)
    have hj : q - 143367 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s143367 (q - 143367) hj
      have hq' : 143367 + (q - 143367) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B16.corr_s143367 (q - 143367) hj
      have hq' : 143367 + (q - 143367) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 36 (a = 147463, n = 4096)
    have hj : q - 147463 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s147463 (q - 147463) hj
      have hq' : 147463 + (q - 147463) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s147463 (q - 147463) hj
      have hq' : 147463 + (q - 147463) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 37 (a = 151559, n = 4096)
    have hj : q - 151559 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s151559 (q - 151559) hj
      have hq' : 151559 + (q - 151559) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s151559 (q - 151559) hj
      have hq' : 151559 + (q - 151559) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 38 (a = 155655, n = 4096)
    have hj : q - 155655 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s155655 (q - 155655) hj
      have hq' : 155655 + (q - 155655) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s155655 (q - 155655) hj
      have hq' : 155655 + (q - 155655) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 39 (a = 159751, n = 4096)
    have hj : q - 159751 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s159751 (q - 159751) hj
      have hq' : 159751 + (q - 159751) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s159751 (q - 159751) hj
      have hq' : 159751 + (q - 159751) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 40 (a = 163847, n = 4096)
    have hj : q - 163847 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s163847 (q - 163847) hj
      have hq' : 163847 + (q - 163847) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s163847 (q - 163847) hj
      have hq' : 163847 + (q - 163847) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 41 (a = 167943, n = 4096)
    have hj : q - 167943 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s167943 (q - 167943) hj
      have hq' : 167943 + (q - 167943) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s167943 (q - 167943) hj
      have hq' : 167943 + (q - 167943) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 42 (a = 172039, n = 4096)
    have hj : q - 172039 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s172039 (q - 172039) hj
      have hq' : 172039 + (q - 172039) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s172039 (q - 172039) hj
      have hq' : 172039 + (q - 172039) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 43 (a = 176135, n = 4096)
    have hj : q - 176135 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s176135 (q - 176135) hj
      have hq' : 176135 + (q - 176135) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s176135 (q - 176135) hj
      have hq' : 176135 + (q - 176135) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 44 (a = 180231, n = 4096)
    have hj : q - 180231 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s180231 (q - 180231) hj
      have hq' : 180231 + (q - 180231) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s180231 (q - 180231) hj
      have hq' : 180231 + (q - 180231) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 45 (a = 184327, n = 4096)
    have hj : q - 184327 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s184327 (q - 184327) hj
      have hq' : 184327 + (q - 184327) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s184327 (q - 184327) hj
      have hq' : 184327 + (q - 184327) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 46 (a = 188423, n = 4096)
    have hj : q - 188423 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s188423 (q - 188423) hj
      have hq' : 188423 + (q - 188423) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s188423 (q - 188423) hj
      have hq' : 188423 + (q - 188423) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 47 (a = 192519, n = 4096)
    have hj : q - 192519 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s192519 (q - 192519) hj
      have hq' : 192519 + (q - 192519) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s192519 (q - 192519) hj
      have hq' : 192519 + (q - 192519) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 48 (a = 196615, n = 4096)
    have hj : q - 196615 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s196615 (q - 196615) hj
      have hq' : 196615 + (q - 196615) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s196615 (q - 196615) hj
      have hq' : 196615 + (q - 196615) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 49 (a = 200711, n = 4096)
    have hj : q - 200711 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s200711 (q - 200711) hj
      have hq' : 200711 + (q - 200711) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s200711 (q - 200711) hj
      have hq' : 200711 + (q - 200711) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 50 (a = 204807, n = 4096)
    have hj : q - 204807 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s204807 (q - 204807) hj
      have hq' : 204807 + (q - 204807) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s204807 (q - 204807) hj
      have hq' : 204807 + (q - 204807) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 51 (a = 208903, n = 4096)
    have hj : q - 208903 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s208903 (q - 208903) hj
      have hq' : 208903 + (q - 208903) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s208903 (q - 208903) hj
      have hq' : 208903 + (q - 208903) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 52 (a = 212999, n = 4096)
    have hj : q - 212999 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s212999 (q - 212999) hj
      have hq' : 212999 + (q - 212999) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s212999 (q - 212999) hj
      have hq' : 212999 + (q - 212999) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 53 (a = 217095, n = 4096)
    have hj : q - 217095 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s217095 (q - 217095) hj
      have hq' : 217095 + (q - 217095) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s217095 (q - 217095) hj
      have hq' : 217095 + (q - 217095) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 54 (a = 221191, n = 4096)
    have hj : q - 221191 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s221191 (q - 221191) hj
      have hq' : 221191 + (q - 221191) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s221191 (q - 221191) hj
      have hq' : 221191 + (q - 221191) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 55 (a = 225287, n = 4096)
    have hj : q - 225287 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B1.comp_s225287 (q - 225287) hj
      have hq' : 225287 + (q - 225287) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s225287 (q - 225287) hj
      have hq' : 225287 + (q - 225287) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 56 (a = 229383, n = 4096)
    have hj : q - 229383 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s229383 (q - 229383) hj
      have hq' : 229383 + (q - 229383) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s229383 (q - 229383) hj
      have hq' : 229383 + (q - 229383) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 57 (a = 233479, n = 4096)
    have hj : q - 233479 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s233479 (q - 233479) hj
      have hq' : 233479 + (q - 233479) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s233479 (q - 233479) hj
      have hq' : 233479 + (q - 233479) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 58 (a = 237575, n = 4096)
    have hj : q - 237575 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s237575 (q - 237575) hj
      have hq' : 237575 + (q - 237575) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s237575 (q - 237575) hj
      have hq' : 237575 + (q - 237575) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 59 (a = 241671, n = 4096)
    have hj : q - 241671 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s241671 (q - 241671) hj
      have hq' : 241671 + (q - 241671) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s241671 (q - 241671) hj
      have hq' : 241671 + (q - 241671) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 60 (a = 245767, n = 4096)
    have hj : q - 245767 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s245767 (q - 245767) hj
      have hq' : 245767 + (q - 245767) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s245767 (q - 245767) hj
      have hq' : 245767 + (q - 245767) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 61 (a = 249863, n = 4096)
    have hj : q - 249863 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s249863 (q - 249863) hj
      have hq' : 249863 + (q - 249863) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s249863 (q - 249863) hj
      have hq' : 249863 + (q - 249863) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 62 (a = 253959, n = 4096)
    have hj : q - 253959 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s253959 (q - 253959) hj
      have hq' : 253959 + (q - 253959) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s253959 (q - 253959) hj
      have hq' : 253959 + (q - 253959) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 63 (a = 258055, n = 4096)
    have hj : q - 258055 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s258055 (q - 258055) hj
      have hq' : 258055 + (q - 258055) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B17.corr_s258055 (q - 258055) hj
      have hq' : 258055 + (q - 258055) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 64 (a = 262151, n = 4096)
    have hj : q - 262151 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s262151 (q - 262151) hj
      have hq' : 262151 + (q - 262151) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s262151 (q - 262151) hj
      have hq' : 262151 + (q - 262151) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 65 (a = 266247, n = 4096)
    have hj : q - 266247 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s266247 (q - 266247) hj
      have hq' : 266247 + (q - 266247) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s266247 (q - 266247) hj
      have hq' : 266247 + (q - 266247) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 66 (a = 270343, n = 4096)
    have hj : q - 270343 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s270343 (q - 270343) hj
      have hq' : 270343 + (q - 270343) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s270343 (q - 270343) hj
      have hq' : 270343 + (q - 270343) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 67 (a = 274439, n = 4096)
    have hj : q - 274439 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s274439 (q - 274439) hj
      have hq' : 274439 + (q - 274439) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s274439 (q - 274439) hj
      have hq' : 274439 + (q - 274439) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 68 (a = 278535, n = 4096)
    have hj : q - 278535 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s278535 (q - 278535) hj
      have hq' : 278535 + (q - 278535) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s278535 (q - 278535) hj
      have hq' : 278535 + (q - 278535) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 69 (a = 282631, n = 4096)
    have hj : q - 282631 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s282631 (q - 282631) hj
      have hq' : 282631 + (q - 282631) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s282631 (q - 282631) hj
      have hq' : 282631 + (q - 282631) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 70 (a = 286727, n = 4096)
    have hj : q - 286727 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s286727 (q - 286727) hj
      have hq' : 286727 + (q - 286727) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s286727 (q - 286727) hj
      have hq' : 286727 + (q - 286727) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 71 (a = 290823, n = 4096)
    have hj : q - 290823 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s290823 (q - 290823) hj
      have hq' : 290823 + (q - 290823) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s290823 (q - 290823) hj
      have hq' : 290823 + (q - 290823) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 72 (a = 294919, n = 4096)
    have hj : q - 294919 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s294919 (q - 294919) hj
      have hq' : 294919 + (q - 294919) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s294919 (q - 294919) hj
      have hq' : 294919 + (q - 294919) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 73 (a = 299015, n = 4096)
    have hj : q - 299015 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s299015 (q - 299015) hj
      have hq' : 299015 + (q - 299015) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s299015 (q - 299015) hj
      have hq' : 299015 + (q - 299015) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 74 (a = 303111, n = 4096)
    have hj : q - 303111 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s303111 (q - 303111) hj
      have hq' : 303111 + (q - 303111) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s303111 (q - 303111) hj
      have hq' : 303111 + (q - 303111) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 75 (a = 307207, n = 4096)
    have hj : q - 307207 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s307207 (q - 307207) hj
      have hq' : 307207 + (q - 307207) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s307207 (q - 307207) hj
      have hq' : 307207 + (q - 307207) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 76 (a = 311303, n = 4096)
    have hj : q - 311303 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s311303 (q - 311303) hj
      have hq' : 311303 + (q - 311303) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s311303 (q - 311303) hj
      have hq' : 311303 + (q - 311303) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 77 (a = 315399, n = 4096)
    have hj : q - 315399 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s315399 (q - 315399) hj
      have hq' : 315399 + (q - 315399) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s315399 (q - 315399) hj
      have hq' : 315399 + (q - 315399) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 78 (a = 319495, n = 4096)
    have hj : q - 319495 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s319495 (q - 319495) hj
      have hq' : 319495 + (q - 319495) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s319495 (q - 319495) hj
      have hq' : 319495 + (q - 319495) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 79 (a = 323591, n = 4096)
    have hj : q - 323591 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s323591 (q - 323591) hj
      have hq' : 323591 + (q - 323591) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s323591 (q - 323591) hj
      have hq' : 323591 + (q - 323591) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 80 (a = 327687, n = 4096)
    have hj : q - 327687 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s327687 (q - 327687) hj
      have hq' : 327687 + (q - 327687) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s327687 (q - 327687) hj
      have hq' : 327687 + (q - 327687) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 81 (a = 331783, n = 4096)
    have hj : q - 331783 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s331783 (q - 331783) hj
      have hq' : 331783 + (q - 331783) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s331783 (q - 331783) hj
      have hq' : 331783 + (q - 331783) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 82 (a = 335879, n = 4096)
    have hj : q - 335879 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s335879 (q - 335879) hj
      have hq' : 335879 + (q - 335879) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s335879 (q - 335879) hj
      have hq' : 335879 + (q - 335879) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 83 (a = 339975, n = 4096)
    have hj : q - 339975 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B2.comp_s339975 (q - 339975) hj
      have hq' : 339975 + (q - 339975) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s339975 (q - 339975) hj
      have hq' : 339975 + (q - 339975) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 84 (a = 344071, n = 4096)
    have hj : q - 344071 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s344071 (q - 344071) hj
      have hq' : 344071 + (q - 344071) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s344071 (q - 344071) hj
      have hq' : 344071 + (q - 344071) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 85 (a = 348167, n = 4096)
    have hj : q - 348167 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s348167 (q - 348167) hj
      have hq' : 348167 + (q - 348167) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s348167 (q - 348167) hj
      have hq' : 348167 + (q - 348167) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 86 (a = 352263, n = 4096)
    have hj : q - 352263 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s352263 (q - 352263) hj
      have hq' : 352263 + (q - 352263) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s352263 (q - 352263) hj
      have hq' : 352263 + (q - 352263) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 87 (a = 356359, n = 4096)
    have hj : q - 356359 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s356359 (q - 356359) hj
      have hq' : 356359 + (q - 356359) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s356359 (q - 356359) hj
      have hq' : 356359 + (q - 356359) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 88 (a = 360455, n = 4096)
    have hj : q - 360455 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s360455 (q - 360455) hj
      have hq' : 360455 + (q - 360455) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s360455 (q - 360455) hj
      have hq' : 360455 + (q - 360455) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 89 (a = 364551, n = 4096)
    have hj : q - 364551 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s364551 (q - 364551) hj
      have hq' : 364551 + (q - 364551) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s364551 (q - 364551) hj
      have hq' : 364551 + (q - 364551) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 90 (a = 368647, n = 4096)
    have hj : q - 368647 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s368647 (q - 368647) hj
      have hq' : 368647 + (q - 368647) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s368647 (q - 368647) hj
      have hq' : 368647 + (q - 368647) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 91 (a = 372743, n = 4096)
    have hj : q - 372743 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s372743 (q - 372743) hj
      have hq' : 372743 + (q - 372743) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B18.corr_s372743 (q - 372743) hj
      have hq' : 372743 + (q - 372743) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 92 (a = 376839, n = 4096)
    have hj : q - 376839 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s376839 (q - 376839) hj
      have hq' : 376839 + (q - 376839) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s376839 (q - 376839) hj
      have hq' : 376839 + (q - 376839) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 93 (a = 380935, n = 4096)
    have hj : q - 380935 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s380935 (q - 380935) hj
      have hq' : 380935 + (q - 380935) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s380935 (q - 380935) hj
      have hq' : 380935 + (q - 380935) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 94 (a = 385031, n = 4096)
    have hj : q - 385031 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s385031 (q - 385031) hj
      have hq' : 385031 + (q - 385031) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s385031 (q - 385031) hj
      have hq' : 385031 + (q - 385031) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 95 (a = 389127, n = 4096)
    have hj : q - 389127 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s389127 (q - 389127) hj
      have hq' : 389127 + (q - 389127) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s389127 (q - 389127) hj
      have hq' : 389127 + (q - 389127) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 96 (a = 393223, n = 4096)
    have hj : q - 393223 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s393223 (q - 393223) hj
      have hq' : 393223 + (q - 393223) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s393223 (q - 393223) hj
      have hq' : 393223 + (q - 393223) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 97 (a = 397319, n = 4096)
    have hj : q - 397319 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s397319 (q - 397319) hj
      have hq' : 397319 + (q - 397319) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s397319 (q - 397319) hj
      have hq' : 397319 + (q - 397319) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 98 (a = 401415, n = 4096)
    have hj : q - 401415 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s401415 (q - 401415) hj
      have hq' : 401415 + (q - 401415) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s401415 (q - 401415) hj
      have hq' : 401415 + (q - 401415) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 99 (a = 405511, n = 4096)
    have hj : q - 405511 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s405511 (q - 405511) hj
      have hq' : 405511 + (q - 405511) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s405511 (q - 405511) hj
      have hq' : 405511 + (q - 405511) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 100 (a = 409607, n = 4096)
    have hj : q - 409607 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s409607 (q - 409607) hj
      have hq' : 409607 + (q - 409607) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s409607 (q - 409607) hj
      have hq' : 409607 + (q - 409607) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 101 (a = 413703, n = 4096)
    have hj : q - 413703 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s413703 (q - 413703) hj
      have hq' : 413703 + (q - 413703) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s413703 (q - 413703) hj
      have hq' : 413703 + (q - 413703) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 102 (a = 417799, n = 4096)
    have hj : q - 417799 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s417799 (q - 417799) hj
      have hq' : 417799 + (q - 417799) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s417799 (q - 417799) hj
      have hq' : 417799 + (q - 417799) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 103 (a = 421895, n = 4096)
    have hj : q - 421895 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s421895 (q - 421895) hj
      have hq' : 421895 + (q - 421895) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s421895 (q - 421895) hj
      have hq' : 421895 + (q - 421895) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 104 (a = 425991, n = 4096)
    have hj : q - 425991 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s425991 (q - 425991) hj
      have hq' : 425991 + (q - 425991) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s425991 (q - 425991) hj
      have hq' : 425991 + (q - 425991) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 105 (a = 430087, n = 4096)
    have hj : q - 430087 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s430087 (q - 430087) hj
      have hq' : 430087 + (q - 430087) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s430087 (q - 430087) hj
      have hq' : 430087 + (q - 430087) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 106 (a = 434183, n = 4096)
    have hj : q - 434183 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s434183 (q - 434183) hj
      have hq' : 434183 + (q - 434183) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s434183 (q - 434183) hj
      have hq' : 434183 + (q - 434183) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 107 (a = 438279, n = 4096)
    have hj : q - 438279 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s438279 (q - 438279) hj
      have hq' : 438279 + (q - 438279) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s438279 (q - 438279) hj
      have hq' : 438279 + (q - 438279) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 108 (a = 442375, n = 4096)
    have hj : q - 442375 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s442375 (q - 442375) hj
      have hq' : 442375 + (q - 442375) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s442375 (q - 442375) hj
      have hq' : 442375 + (q - 442375) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 109 (a = 446471, n = 4096)
    have hj : q - 446471 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s446471 (q - 446471) hj
      have hq' : 446471 + (q - 446471) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s446471 (q - 446471) hj
      have hq' : 446471 + (q - 446471) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 110 (a = 450567, n = 4096)
    have hj : q - 450567 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s450567 (q - 450567) hj
      have hq' : 450567 + (q - 450567) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s450567 (q - 450567) hj
      have hq' : 450567 + (q - 450567) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 111 (a = 454663, n = 4096)
    have hj : q - 454663 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B3.comp_s454663 (q - 454663) hj
      have hq' : 454663 + (q - 454663) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s454663 (q - 454663) hj
      have hq' : 454663 + (q - 454663) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 112 (a = 458759, n = 4096)
    have hj : q - 458759 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s458759 (q - 458759) hj
      have hq' : 458759 + (q - 458759) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s458759 (q - 458759) hj
      have hq' : 458759 + (q - 458759) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 113 (a = 462855, n = 4096)
    have hj : q - 462855 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s462855 (q - 462855) hj
      have hq' : 462855 + (q - 462855) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s462855 (q - 462855) hj
      have hq' : 462855 + (q - 462855) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 114 (a = 466951, n = 4096)
    have hj : q - 466951 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s466951 (q - 466951) hj
      have hq' : 466951 + (q - 466951) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s466951 (q - 466951) hj
      have hq' : 466951 + (q - 466951) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 115 (a = 471047, n = 4096)
    have hj : q - 471047 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s471047 (q - 471047) hj
      have hq' : 471047 + (q - 471047) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s471047 (q - 471047) hj
      have hq' : 471047 + (q - 471047) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 116 (a = 475143, n = 4096)
    have hj : q - 475143 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s475143 (q - 475143) hj
      have hq' : 475143 + (q - 475143) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s475143 (q - 475143) hj
      have hq' : 475143 + (q - 475143) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 117 (a = 479239, n = 4096)
    have hj : q - 479239 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s479239 (q - 479239) hj
      have hq' : 479239 + (q - 479239) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s479239 (q - 479239) hj
      have hq' : 479239 + (q - 479239) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 118 (a = 483335, n = 4096)
    have hj : q - 483335 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s483335 (q - 483335) hj
      have hq' : 483335 + (q - 483335) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s483335 (q - 483335) hj
      have hq' : 483335 + (q - 483335) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 119 (a = 487431, n = 4096)
    have hj : q - 487431 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s487431 (q - 487431) hj
      have hq' : 487431 + (q - 487431) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B19.corr_s487431 (q - 487431) hj
      have hq' : 487431 + (q - 487431) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 120 (a = 491527, n = 4096)
    have hj : q - 491527 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s491527 (q - 491527) hj
      have hq' : 491527 + (q - 491527) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s491527 (q - 491527) hj
      have hq' : 491527 + (q - 491527) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 121 (a = 495623, n = 4096)
    have hj : q - 495623 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s495623 (q - 495623) hj
      have hq' : 495623 + (q - 495623) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s495623 (q - 495623) hj
      have hq' : 495623 + (q - 495623) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 122 (a = 499719, n = 4096)
    have hj : q - 499719 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s499719 (q - 499719) hj
      have hq' : 499719 + (q - 499719) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s499719 (q - 499719) hj
      have hq' : 499719 + (q - 499719) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 123 (a = 503815, n = 4096)
    have hj : q - 503815 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s503815 (q - 503815) hj
      have hq' : 503815 + (q - 503815) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s503815 (q - 503815) hj
      have hq' : 503815 + (q - 503815) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 124 (a = 507911, n = 4096)
    have hj : q - 507911 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s507911 (q - 507911) hj
      have hq' : 507911 + (q - 507911) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s507911 (q - 507911) hj
      have hq' : 507911 + (q - 507911) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 125 (a = 512007, n = 4096)
    have hj : q - 512007 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s512007 (q - 512007) hj
      have hq' : 512007 + (q - 512007) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s512007 (q - 512007) hj
      have hq' : 512007 + (q - 512007) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 126 (a = 516103, n = 4096)
    have hj : q - 516103 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s516103 (q - 516103) hj
      have hq' : 516103 + (q - 516103) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s516103 (q - 516103) hj
      have hq' : 516103 + (q - 516103) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 127 (a = 520199, n = 4096)
    have hj : q - 520199 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s520199 (q - 520199) hj
      have hq' : 520199 + (q - 520199) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s520199 (q - 520199) hj
      have hq' : 520199 + (q - 520199) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 128 (a = 524295, n = 4096)
    have hj : q - 524295 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s524295 (q - 524295) hj
      have hq' : 524295 + (q - 524295) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s524295 (q - 524295) hj
      have hq' : 524295 + (q - 524295) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 129 (a = 528391, n = 4096)
    have hj : q - 528391 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s528391 (q - 528391) hj
      have hq' : 528391 + (q - 528391) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s528391 (q - 528391) hj
      have hq' : 528391 + (q - 528391) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 130 (a = 532487, n = 4096)
    have hj : q - 532487 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s532487 (q - 532487) hj
      have hq' : 532487 + (q - 532487) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s532487 (q - 532487) hj
      have hq' : 532487 + (q - 532487) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 131 (a = 536583, n = 4096)
    have hj : q - 536583 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s536583 (q - 536583) hj
      have hq' : 536583 + (q - 536583) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s536583 (q - 536583) hj
      have hq' : 536583 + (q - 536583) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 132 (a = 540679, n = 4096)
    have hj : q - 540679 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s540679 (q - 540679) hj
      have hq' : 540679 + (q - 540679) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s540679 (q - 540679) hj
      have hq' : 540679 + (q - 540679) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 133 (a = 544775, n = 4096)
    have hj : q - 544775 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s544775 (q - 544775) hj
      have hq' : 544775 + (q - 544775) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s544775 (q - 544775) hj
      have hq' : 544775 + (q - 544775) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 134 (a = 548871, n = 4096)
    have hj : q - 548871 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s548871 (q - 548871) hj
      have hq' : 548871 + (q - 548871) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s548871 (q - 548871) hj
      have hq' : 548871 + (q - 548871) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 135 (a = 552967, n = 4096)
    have hj : q - 552967 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s552967 (q - 552967) hj
      have hq' : 552967 + (q - 552967) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s552967 (q - 552967) hj
      have hq' : 552967 + (q - 552967) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 136 (a = 557063, n = 4096)
    have hj : q - 557063 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s557063 (q - 557063) hj
      have hq' : 557063 + (q - 557063) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s557063 (q - 557063) hj
      have hq' : 557063 + (q - 557063) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 137 (a = 561159, n = 4096)
    have hj : q - 561159 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s561159 (q - 561159) hj
      have hq' : 561159 + (q - 561159) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s561159 (q - 561159) hj
      have hq' : 561159 + (q - 561159) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 138 (a = 565255, n = 4096)
    have hj : q - 565255 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s565255 (q - 565255) hj
      have hq' : 565255 + (q - 565255) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s565255 (q - 565255) hj
      have hq' : 565255 + (q - 565255) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 139 (a = 569351, n = 4096)
    have hj : q - 569351 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B4.comp_s569351 (q - 569351) hj
      have hq' : 569351 + (q - 569351) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s569351 (q - 569351) hj
      have hq' : 569351 + (q - 569351) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 140 (a = 573447, n = 4096)
    have hj : q - 573447 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s573447 (q - 573447) hj
      have hq' : 573447 + (q - 573447) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s573447 (q - 573447) hj
      have hq' : 573447 + (q - 573447) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 141 (a = 577543, n = 4096)
    have hj : q - 577543 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s577543 (q - 577543) hj
      have hq' : 577543 + (q - 577543) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s577543 (q - 577543) hj
      have hq' : 577543 + (q - 577543) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 142 (a = 581639, n = 4096)
    have hj : q - 581639 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s581639 (q - 581639) hj
      have hq' : 581639 + (q - 581639) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s581639 (q - 581639) hj
      have hq' : 581639 + (q - 581639) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 143 (a = 585735, n = 4096)
    have hj : q - 585735 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s585735 (q - 585735) hj
      have hq' : 585735 + (q - 585735) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s585735 (q - 585735) hj
      have hq' : 585735 + (q - 585735) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 144 (a = 589831, n = 4096)
    have hj : q - 589831 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s589831 (q - 589831) hj
      have hq' : 589831 + (q - 589831) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s589831 (q - 589831) hj
      have hq' : 589831 + (q - 589831) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 145 (a = 593927, n = 4096)
    have hj : q - 593927 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s593927 (q - 593927) hj
      have hq' : 593927 + (q - 593927) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s593927 (q - 593927) hj
      have hq' : 593927 + (q - 593927) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 146 (a = 598023, n = 4096)
    have hj : q - 598023 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s598023 (q - 598023) hj
      have hq' : 598023 + (q - 598023) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s598023 (q - 598023) hj
      have hq' : 598023 + (q - 598023) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 147 (a = 602119, n = 4096)
    have hj : q - 602119 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s602119 (q - 602119) hj
      have hq' : 602119 + (q - 602119) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B20.corr_s602119 (q - 602119) hj
      have hq' : 602119 + (q - 602119) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 148 (a = 606215, n = 4096)
    have hj : q - 606215 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s606215 (q - 606215) hj
      have hq' : 606215 + (q - 606215) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s606215 (q - 606215) hj
      have hq' : 606215 + (q - 606215) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 149 (a = 610311, n = 4096)
    have hj : q - 610311 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s610311 (q - 610311) hj
      have hq' : 610311 + (q - 610311) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s610311 (q - 610311) hj
      have hq' : 610311 + (q - 610311) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 150 (a = 614407, n = 4096)
    have hj : q - 614407 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s614407 (q - 614407) hj
      have hq' : 614407 + (q - 614407) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s614407 (q - 614407) hj
      have hq' : 614407 + (q - 614407) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 151 (a = 618503, n = 4096)
    have hj : q - 618503 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s618503 (q - 618503) hj
      have hq' : 618503 + (q - 618503) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s618503 (q - 618503) hj
      have hq' : 618503 + (q - 618503) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 152 (a = 622599, n = 4096)
    have hj : q - 622599 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s622599 (q - 622599) hj
      have hq' : 622599 + (q - 622599) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s622599 (q - 622599) hj
      have hq' : 622599 + (q - 622599) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 153 (a = 626695, n = 4096)
    have hj : q - 626695 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s626695 (q - 626695) hj
      have hq' : 626695 + (q - 626695) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s626695 (q - 626695) hj
      have hq' : 626695 + (q - 626695) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 154 (a = 630791, n = 4096)
    have hj : q - 630791 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s630791 (q - 630791) hj
      have hq' : 630791 + (q - 630791) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s630791 (q - 630791) hj
      have hq' : 630791 + (q - 630791) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 155 (a = 634887, n = 4096)
    have hj : q - 634887 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s634887 (q - 634887) hj
      have hq' : 634887 + (q - 634887) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s634887 (q - 634887) hj
      have hq' : 634887 + (q - 634887) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 156 (a = 638983, n = 4096)
    have hj : q - 638983 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s638983 (q - 638983) hj
      have hq' : 638983 + (q - 638983) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s638983 (q - 638983) hj
      have hq' : 638983 + (q - 638983) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 157 (a = 643079, n = 4096)
    have hj : q - 643079 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s643079 (q - 643079) hj
      have hq' : 643079 + (q - 643079) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s643079 (q - 643079) hj
      have hq' : 643079 + (q - 643079) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 158 (a = 647175, n = 4096)
    have hj : q - 647175 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s647175 (q - 647175) hj
      have hq' : 647175 + (q - 647175) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s647175 (q - 647175) hj
      have hq' : 647175 + (q - 647175) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 159 (a = 651271, n = 4096)
    have hj : q - 651271 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s651271 (q - 651271) hj
      have hq' : 651271 + (q - 651271) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s651271 (q - 651271) hj
      have hq' : 651271 + (q - 651271) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 160 (a = 655367, n = 4096)
    have hj : q - 655367 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s655367 (q - 655367) hj
      have hq' : 655367 + (q - 655367) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s655367 (q - 655367) hj
      have hq' : 655367 + (q - 655367) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 161 (a = 659463, n = 4096)
    have hj : q - 659463 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s659463 (q - 659463) hj
      have hq' : 659463 + (q - 659463) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s659463 (q - 659463) hj
      have hq' : 659463 + (q - 659463) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 162 (a = 663559, n = 4096)
    have hj : q - 663559 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s663559 (q - 663559) hj
      have hq' : 663559 + (q - 663559) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s663559 (q - 663559) hj
      have hq' : 663559 + (q - 663559) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 163 (a = 667655, n = 4096)
    have hj : q - 667655 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s667655 (q - 667655) hj
      have hq' : 667655 + (q - 667655) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s667655 (q - 667655) hj
      have hq' : 667655 + (q - 667655) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 164 (a = 671751, n = 4096)
    have hj : q - 671751 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s671751 (q - 671751) hj
      have hq' : 671751 + (q - 671751) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s671751 (q - 671751) hj
      have hq' : 671751 + (q - 671751) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 165 (a = 675847, n = 4096)
    have hj : q - 675847 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s675847 (q - 675847) hj
      have hq' : 675847 + (q - 675847) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s675847 (q - 675847) hj
      have hq' : 675847 + (q - 675847) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 166 (a = 679943, n = 4096)
    have hj : q - 679943 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s679943 (q - 679943) hj
      have hq' : 679943 + (q - 679943) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s679943 (q - 679943) hj
      have hq' : 679943 + (q - 679943) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 167 (a = 684039, n = 4096)
    have hj : q - 684039 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B5.comp_s684039 (q - 684039) hj
      have hq' : 684039 + (q - 684039) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s684039 (q - 684039) hj
      have hq' : 684039 + (q - 684039) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 168 (a = 688135, n = 4096)
    have hj : q - 688135 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s688135 (q - 688135) hj
      have hq' : 688135 + (q - 688135) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s688135 (q - 688135) hj
      have hq' : 688135 + (q - 688135) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 169 (a = 692231, n = 4096)
    have hj : q - 692231 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s692231 (q - 692231) hj
      have hq' : 692231 + (q - 692231) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s692231 (q - 692231) hj
      have hq' : 692231 + (q - 692231) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 170 (a = 696327, n = 4096)
    have hj : q - 696327 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s696327 (q - 696327) hj
      have hq' : 696327 + (q - 696327) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s696327 (q - 696327) hj
      have hq' : 696327 + (q - 696327) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 171 (a = 700423, n = 4096)
    have hj : q - 700423 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s700423 (q - 700423) hj
      have hq' : 700423 + (q - 700423) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s700423 (q - 700423) hj
      have hq' : 700423 + (q - 700423) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 172 (a = 704519, n = 4096)
    have hj : q - 704519 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s704519 (q - 704519) hj
      have hq' : 704519 + (q - 704519) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s704519 (q - 704519) hj
      have hq' : 704519 + (q - 704519) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 173 (a = 708615, n = 4096)
    have hj : q - 708615 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s708615 (q - 708615) hj
      have hq' : 708615 + (q - 708615) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s708615 (q - 708615) hj
      have hq' : 708615 + (q - 708615) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 174 (a = 712711, n = 4096)
    have hj : q - 712711 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s712711 (q - 712711) hj
      have hq' : 712711 + (q - 712711) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s712711 (q - 712711) hj
      have hq' : 712711 + (q - 712711) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 175 (a = 716807, n = 4096)
    have hj : q - 716807 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s716807 (q - 716807) hj
      have hq' : 716807 + (q - 716807) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B21.corr_s716807 (q - 716807) hj
      have hq' : 716807 + (q - 716807) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 176 (a = 720903, n = 4096)
    have hj : q - 720903 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s720903 (q - 720903) hj
      have hq' : 720903 + (q - 720903) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s720903 (q - 720903) hj
      have hq' : 720903 + (q - 720903) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 177 (a = 724999, n = 4096)
    have hj : q - 724999 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s724999 (q - 724999) hj
      have hq' : 724999 + (q - 724999) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s724999 (q - 724999) hj
      have hq' : 724999 + (q - 724999) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 178 (a = 729095, n = 4096)
    have hj : q - 729095 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s729095 (q - 729095) hj
      have hq' : 729095 + (q - 729095) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s729095 (q - 729095) hj
      have hq' : 729095 + (q - 729095) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 179 (a = 733191, n = 4096)
    have hj : q - 733191 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s733191 (q - 733191) hj
      have hq' : 733191 + (q - 733191) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s733191 (q - 733191) hj
      have hq' : 733191 + (q - 733191) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 180 (a = 737287, n = 4096)
    have hj : q - 737287 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s737287 (q - 737287) hj
      have hq' : 737287 + (q - 737287) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s737287 (q - 737287) hj
      have hq' : 737287 + (q - 737287) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 181 (a = 741383, n = 4096)
    have hj : q - 741383 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s741383 (q - 741383) hj
      have hq' : 741383 + (q - 741383) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s741383 (q - 741383) hj
      have hq' : 741383 + (q - 741383) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 182 (a = 745479, n = 4096)
    have hj : q - 745479 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s745479 (q - 745479) hj
      have hq' : 745479 + (q - 745479) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s745479 (q - 745479) hj
      have hq' : 745479 + (q - 745479) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 183 (a = 749575, n = 4096)
    have hj : q - 749575 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s749575 (q - 749575) hj
      have hq' : 749575 + (q - 749575) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s749575 (q - 749575) hj
      have hq' : 749575 + (q - 749575) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 184 (a = 753671, n = 4096)
    have hj : q - 753671 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s753671 (q - 753671) hj
      have hq' : 753671 + (q - 753671) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s753671 (q - 753671) hj
      have hq' : 753671 + (q - 753671) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 185 (a = 757767, n = 4096)
    have hj : q - 757767 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s757767 (q - 757767) hj
      have hq' : 757767 + (q - 757767) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s757767 (q - 757767) hj
      have hq' : 757767 + (q - 757767) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 186 (a = 761863, n = 4096)
    have hj : q - 761863 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s761863 (q - 761863) hj
      have hq' : 761863 + (q - 761863) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s761863 (q - 761863) hj
      have hq' : 761863 + (q - 761863) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 187 (a = 765959, n = 4096)
    have hj : q - 765959 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s765959 (q - 765959) hj
      have hq' : 765959 + (q - 765959) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s765959 (q - 765959) hj
      have hq' : 765959 + (q - 765959) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 188 (a = 770055, n = 4096)
    have hj : q - 770055 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s770055 (q - 770055) hj
      have hq' : 770055 + (q - 770055) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s770055 (q - 770055) hj
      have hq' : 770055 + (q - 770055) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 189 (a = 774151, n = 4096)
    have hj : q - 774151 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s774151 (q - 774151) hj
      have hq' : 774151 + (q - 774151) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s774151 (q - 774151) hj
      have hq' : 774151 + (q - 774151) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 190 (a = 778247, n = 4096)
    have hj : q - 778247 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s778247 (q - 778247) hj
      have hq' : 778247 + (q - 778247) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s778247 (q - 778247) hj
      have hq' : 778247 + (q - 778247) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 191 (a = 782343, n = 4096)
    have hj : q - 782343 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s782343 (q - 782343) hj
      have hq' : 782343 + (q - 782343) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s782343 (q - 782343) hj
      have hq' : 782343 + (q - 782343) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 192 (a = 786439, n = 4096)
    have hj : q - 786439 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s786439 (q - 786439) hj
      have hq' : 786439 + (q - 786439) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s786439 (q - 786439) hj
      have hq' : 786439 + (q - 786439) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 193 (a = 790535, n = 4096)
    have hj : q - 790535 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s790535 (q - 790535) hj
      have hq' : 790535 + (q - 790535) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s790535 (q - 790535) hj
      have hq' : 790535 + (q - 790535) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 194 (a = 794631, n = 4096)
    have hj : q - 794631 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s794631 (q - 794631) hj
      have hq' : 794631 + (q - 794631) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s794631 (q - 794631) hj
      have hq' : 794631 + (q - 794631) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 195 (a = 798727, n = 4096)
    have hj : q - 798727 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B6.comp_s798727 (q - 798727) hj
      have hq' : 798727 + (q - 798727) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s798727 (q - 798727) hj
      have hq' : 798727 + (q - 798727) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 196 (a = 802823, n = 4096)
    have hj : q - 802823 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s802823 (q - 802823) hj
      have hq' : 802823 + (q - 802823) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s802823 (q - 802823) hj
      have hq' : 802823 + (q - 802823) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 197 (a = 806919, n = 4096)
    have hj : q - 806919 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s806919 (q - 806919) hj
      have hq' : 806919 + (q - 806919) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s806919 (q - 806919) hj
      have hq' : 806919 + (q - 806919) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 198 (a = 811015, n = 4096)
    have hj : q - 811015 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s811015 (q - 811015) hj
      have hq' : 811015 + (q - 811015) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s811015 (q - 811015) hj
      have hq' : 811015 + (q - 811015) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 199 (a = 815111, n = 4096)
    have hj : q - 815111 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s815111 (q - 815111) hj
      have hq' : 815111 + (q - 815111) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s815111 (q - 815111) hj
      have hq' : 815111 + (q - 815111) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 200 (a = 819207, n = 4096)
    have hj : q - 819207 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s819207 (q - 819207) hj
      have hq' : 819207 + (q - 819207) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s819207 (q - 819207) hj
      have hq' : 819207 + (q - 819207) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 201 (a = 823303, n = 4096)
    have hj : q - 823303 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s823303 (q - 823303) hj
      have hq' : 823303 + (q - 823303) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s823303 (q - 823303) hj
      have hq' : 823303 + (q - 823303) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 202 (a = 827399, n = 4096)
    have hj : q - 827399 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s827399 (q - 827399) hj
      have hq' : 827399 + (q - 827399) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s827399 (q - 827399) hj
      have hq' : 827399 + (q - 827399) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 203 (a = 831495, n = 4096)
    have hj : q - 831495 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s831495 (q - 831495) hj
      have hq' : 831495 + (q - 831495) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B22.corr_s831495 (q - 831495) hj
      have hq' : 831495 + (q - 831495) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 204 (a = 835591, n = 4096)
    have hj : q - 835591 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s835591 (q - 835591) hj
      have hq' : 835591 + (q - 835591) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s835591 (q - 835591) hj
      have hq' : 835591 + (q - 835591) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 205 (a = 839687, n = 4096)
    have hj : q - 839687 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s839687 (q - 839687) hj
      have hq' : 839687 + (q - 839687) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s839687 (q - 839687) hj
      have hq' : 839687 + (q - 839687) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 206 (a = 843783, n = 4096)
    have hj : q - 843783 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s843783 (q - 843783) hj
      have hq' : 843783 + (q - 843783) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s843783 (q - 843783) hj
      have hq' : 843783 + (q - 843783) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 207 (a = 847879, n = 4096)
    have hj : q - 847879 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s847879 (q - 847879) hj
      have hq' : 847879 + (q - 847879) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s847879 (q - 847879) hj
      have hq' : 847879 + (q - 847879) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 208 (a = 851975, n = 4096)
    have hj : q - 851975 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s851975 (q - 851975) hj
      have hq' : 851975 + (q - 851975) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s851975 (q - 851975) hj
      have hq' : 851975 + (q - 851975) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 209 (a = 856071, n = 4096)
    have hj : q - 856071 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s856071 (q - 856071) hj
      have hq' : 856071 + (q - 856071) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s856071 (q - 856071) hj
      have hq' : 856071 + (q - 856071) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 210 (a = 860167, n = 4096)
    have hj : q - 860167 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s860167 (q - 860167) hj
      have hq' : 860167 + (q - 860167) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s860167 (q - 860167) hj
      have hq' : 860167 + (q - 860167) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 211 (a = 864263, n = 4096)
    have hj : q - 864263 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s864263 (q - 864263) hj
      have hq' : 864263 + (q - 864263) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s864263 (q - 864263) hj
      have hq' : 864263 + (q - 864263) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 212 (a = 868359, n = 4096)
    have hj : q - 868359 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s868359 (q - 868359) hj
      have hq' : 868359 + (q - 868359) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s868359 (q - 868359) hj
      have hq' : 868359 + (q - 868359) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 213 (a = 872455, n = 4096)
    have hj : q - 872455 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s872455 (q - 872455) hj
      have hq' : 872455 + (q - 872455) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s872455 (q - 872455) hj
      have hq' : 872455 + (q - 872455) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 214 (a = 876551, n = 4096)
    have hj : q - 876551 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s876551 (q - 876551) hj
      have hq' : 876551 + (q - 876551) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s876551 (q - 876551) hj
      have hq' : 876551 + (q - 876551) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 215 (a = 880647, n = 4096)
    have hj : q - 880647 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s880647 (q - 880647) hj
      have hq' : 880647 + (q - 880647) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s880647 (q - 880647) hj
      have hq' : 880647 + (q - 880647) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 216 (a = 884743, n = 4096)
    have hj : q - 884743 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s884743 (q - 884743) hj
      have hq' : 884743 + (q - 884743) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s884743 (q - 884743) hj
      have hq' : 884743 + (q - 884743) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 217 (a = 888839, n = 4096)
    have hj : q - 888839 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s888839 (q - 888839) hj
      have hq' : 888839 + (q - 888839) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s888839 (q - 888839) hj
      have hq' : 888839 + (q - 888839) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 218 (a = 892935, n = 4096)
    have hj : q - 892935 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s892935 (q - 892935) hj
      have hq' : 892935 + (q - 892935) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s892935 (q - 892935) hj
      have hq' : 892935 + (q - 892935) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 219 (a = 897031, n = 4096)
    have hj : q - 897031 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s897031 (q - 897031) hj
      have hq' : 897031 + (q - 897031) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s897031 (q - 897031) hj
      have hq' : 897031 + (q - 897031) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 220 (a = 901127, n = 4096)
    have hj : q - 901127 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s901127 (q - 901127) hj
      have hq' : 901127 + (q - 901127) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s901127 (q - 901127) hj
      have hq' : 901127 + (q - 901127) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 221 (a = 905223, n = 4096)
    have hj : q - 905223 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s905223 (q - 905223) hj
      have hq' : 905223 + (q - 905223) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s905223 (q - 905223) hj
      have hq' : 905223 + (q - 905223) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 222 (a = 909319, n = 4096)
    have hj : q - 909319 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s909319 (q - 909319) hj
      have hq' : 909319 + (q - 909319) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s909319 (q - 909319) hj
      have hq' : 909319 + (q - 909319) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 223 (a = 913415, n = 4096)
    have hj : q - 913415 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B7.comp_s913415 (q - 913415) hj
      have hq' : 913415 + (q - 913415) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s913415 (q - 913415) hj
      have hq' : 913415 + (q - 913415) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 224 (a = 917511, n = 4096)
    have hj : q - 917511 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s917511 (q - 917511) hj
      have hq' : 917511 + (q - 917511) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s917511 (q - 917511) hj
      have hq' : 917511 + (q - 917511) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 225 (a = 921607, n = 4096)
    have hj : q - 921607 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s921607 (q - 921607) hj
      have hq' : 921607 + (q - 921607) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s921607 (q - 921607) hj
      have hq' : 921607 + (q - 921607) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 226 (a = 925703, n = 4096)
    have hj : q - 925703 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s925703 (q - 925703) hj
      have hq' : 925703 + (q - 925703) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s925703 (q - 925703) hj
      have hq' : 925703 + (q - 925703) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 227 (a = 929799, n = 4096)
    have hj : q - 929799 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s929799 (q - 929799) hj
      have hq' : 929799 + (q - 929799) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s929799 (q - 929799) hj
      have hq' : 929799 + (q - 929799) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 228 (a = 933895, n = 4096)
    have hj : q - 933895 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s933895 (q - 933895) hj
      have hq' : 933895 + (q - 933895) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s933895 (q - 933895) hj
      have hq' : 933895 + (q - 933895) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 229 (a = 937991, n = 4096)
    have hj : q - 937991 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s937991 (q - 937991) hj
      have hq' : 937991 + (q - 937991) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s937991 (q - 937991) hj
      have hq' : 937991 + (q - 937991) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 230 (a = 942087, n = 4096)
    have hj : q - 942087 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s942087 (q - 942087) hj
      have hq' : 942087 + (q - 942087) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s942087 (q - 942087) hj
      have hq' : 942087 + (q - 942087) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 231 (a = 946183, n = 4096)
    have hj : q - 946183 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s946183 (q - 946183) hj
      have hq' : 946183 + (q - 946183) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B23.corr_s946183 (q - 946183) hj
      have hq' : 946183 + (q - 946183) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 232 (a = 950279, n = 4096)
    have hj : q - 950279 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s950279 (q - 950279) hj
      have hq' : 950279 + (q - 950279) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s950279 (q - 950279) hj
      have hq' : 950279 + (q - 950279) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 233 (a = 954375, n = 4096)
    have hj : q - 954375 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s954375 (q - 954375) hj
      have hq' : 954375 + (q - 954375) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s954375 (q - 954375) hj
      have hq' : 954375 + (q - 954375) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 234 (a = 958471, n = 4096)
    have hj : q - 958471 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s958471 (q - 958471) hj
      have hq' : 958471 + (q - 958471) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s958471 (q - 958471) hj
      have hq' : 958471 + (q - 958471) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 235 (a = 962567, n = 4096)
    have hj : q - 962567 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s962567 (q - 962567) hj
      have hq' : 962567 + (q - 962567) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s962567 (q - 962567) hj
      have hq' : 962567 + (q - 962567) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 236 (a = 966663, n = 4096)
    have hj : q - 966663 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s966663 (q - 966663) hj
      have hq' : 966663 + (q - 966663) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s966663 (q - 966663) hj
      have hq' : 966663 + (q - 966663) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 237 (a = 970759, n = 4096)
    have hj : q - 970759 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s970759 (q - 970759) hj
      have hq' : 970759 + (q - 970759) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s970759 (q - 970759) hj
      have hq' : 970759 + (q - 970759) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 238 (a = 974855, n = 4096)
    have hj : q - 974855 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s974855 (q - 974855) hj
      have hq' : 974855 + (q - 974855) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s974855 (q - 974855) hj
      have hq' : 974855 + (q - 974855) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 239 (a = 978951, n = 4096)
    have hj : q - 978951 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s978951 (q - 978951) hj
      have hq' : 978951 + (q - 978951) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s978951 (q - 978951) hj
      have hq' : 978951 + (q - 978951) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 240 (a = 983047, n = 4096)
    have hj : q - 983047 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s983047 (q - 983047) hj
      have hq' : 983047 + (q - 983047) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s983047 (q - 983047) hj
      have hq' : 983047 + (q - 983047) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 241 (a = 987143, n = 4096)
    have hj : q - 987143 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s987143 (q - 987143) hj
      have hq' : 987143 + (q - 987143) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s987143 (q - 987143) hj
      have hq' : 987143 + (q - 987143) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 242 (a = 991239, n = 4096)
    have hj : q - 991239 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s991239 (q - 991239) hj
      have hq' : 991239 + (q - 991239) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s991239 (q - 991239) hj
      have hq' : 991239 + (q - 991239) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 243 (a = 995335, n = 4096)
    have hj : q - 995335 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s995335 (q - 995335) hj
      have hq' : 995335 + (q - 995335) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s995335 (q - 995335) hj
      have hq' : 995335 + (q - 995335) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 244 (a = 999431, n = 4096)
    have hj : q - 999431 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s999431 (q - 999431) hj
      have hq' : 999431 + (q - 999431) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s999431 (q - 999431) hj
      have hq' : 999431 + (q - 999431) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 245 (a = 1003527, n = 4096)
    have hj : q - 1003527 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s1003527 (q - 1003527) hj
      have hq' : 1003527 + (q - 1003527) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s1003527 (q - 1003527) hj
      have hq' : 1003527 + (q - 1003527) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 246 (a = 1007623, n = 4096)
    have hj : q - 1007623 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s1007623 (q - 1007623) hj
      have hq' : 1007623 + (q - 1007623) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s1007623 (q - 1007623) hj
      have hq' : 1007623 + (q - 1007623) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 247 (a = 1011719, n = 4096)
    have hj : q - 1011719 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s1011719 (q - 1011719) hj
      have hq' : 1011719 + (q - 1011719) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s1011719 (q - 1011719) hj
      have hq' : 1011719 + (q - 1011719) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 248 (a = 1015815, n = 4096)
    have hj : q - 1015815 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s1015815 (q - 1015815) hj
      have hq' : 1015815 + (q - 1015815) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s1015815 (q - 1015815) hj
      have hq' : 1015815 + (q - 1015815) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 249 (a = 1019911, n = 4096)
    have hj : q - 1019911 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s1019911 (q - 1019911) hj
      have hq' : 1019911 + (q - 1019911) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s1019911 (q - 1019911) hj
      have hq' : 1019911 + (q - 1019911) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 250 (a = 1024007, n = 4096)
    have hj : q - 1024007 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s1024007 (q - 1024007) hj
      have hq' : 1024007 + (q - 1024007) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s1024007 (q - 1024007) hj
      have hq' : 1024007 + (q - 1024007) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 251 (a = 1028103, n = 4096)
    have hj : q - 1028103 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B8.comp_s1028103 (q - 1028103) hj
      have hq' : 1028103 + (q - 1028103) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s1028103 (q - 1028103) hj
      have hq' : 1028103 + (q - 1028103) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 252 (a = 1032199, n = 4096)
    have hj : q - 1032199 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1032199 (q - 1032199) hj
      have hq' : 1032199 + (q - 1032199) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s1032199 (q - 1032199) hj
      have hq' : 1032199 + (q - 1032199) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 253 (a = 1036295, n = 4096)
    have hj : q - 1036295 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1036295 (q - 1036295) hj
      have hq' : 1036295 + (q - 1036295) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s1036295 (q - 1036295) hj
      have hq' : 1036295 + (q - 1036295) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 254 (a = 1040391, n = 4096)
    have hj : q - 1040391 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1040391 (q - 1040391) hj
      have hq' : 1040391 + (q - 1040391) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s1040391 (q - 1040391) hj
      have hq' : 1040391 + (q - 1040391) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 255 (a = 1044487, n = 4096)
    have hj : q - 1044487 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1044487 (q - 1044487) hj
      have hq' : 1044487 + (q - 1044487) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s1044487 (q - 1044487) hj
      have hq' : 1044487 + (q - 1044487) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 256 (a = 1048583, n = 4096)
    have hj : q - 1048583 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1048583 (q - 1048583) hj
      have hq' : 1048583 + (q - 1048583) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s1048583 (q - 1048583) hj
      have hq' : 1048583 + (q - 1048583) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 257 (a = 1052679, n = 4096)
    have hj : q - 1052679 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1052679 (q - 1052679) hj
      have hq' : 1052679 + (q - 1052679) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s1052679 (q - 1052679) hj
      have hq' : 1052679 + (q - 1052679) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 258 (a = 1056775, n = 4096)
    have hj : q - 1056775 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1056775 (q - 1056775) hj
      have hq' : 1056775 + (q - 1056775) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s1056775 (q - 1056775) hj
      have hq' : 1056775 + (q - 1056775) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 259 (a = 1060871, n = 4096)
    have hj : q - 1060871 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1060871 (q - 1060871) hj
      have hq' : 1060871 + (q - 1060871) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B24.corr_s1060871 (q - 1060871) hj
      have hq' : 1060871 + (q - 1060871) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 260 (a = 1064967, n = 4096)
    have hj : q - 1064967 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1064967 (q - 1064967) hj
      have hq' : 1064967 + (q - 1064967) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1064967 (q - 1064967) hj
      have hq' : 1064967 + (q - 1064967) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 261 (a = 1069063, n = 4096)
    have hj : q - 1069063 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1069063 (q - 1069063) hj
      have hq' : 1069063 + (q - 1069063) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1069063 (q - 1069063) hj
      have hq' : 1069063 + (q - 1069063) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 262 (a = 1073159, n = 4096)
    have hj : q - 1073159 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1073159 (q - 1073159) hj
      have hq' : 1073159 + (q - 1073159) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1073159 (q - 1073159) hj
      have hq' : 1073159 + (q - 1073159) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 263 (a = 1077255, n = 4096)
    have hj : q - 1077255 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1077255 (q - 1077255) hj
      have hq' : 1077255 + (q - 1077255) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1077255 (q - 1077255) hj
      have hq' : 1077255 + (q - 1077255) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 264 (a = 1081351, n = 4096)
    have hj : q - 1081351 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1081351 (q - 1081351) hj
      have hq' : 1081351 + (q - 1081351) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1081351 (q - 1081351) hj
      have hq' : 1081351 + (q - 1081351) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 265 (a = 1085447, n = 4096)
    have hj : q - 1085447 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1085447 (q - 1085447) hj
      have hq' : 1085447 + (q - 1085447) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1085447 (q - 1085447) hj
      have hq' : 1085447 + (q - 1085447) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 266 (a = 1089543, n = 4096)
    have hj : q - 1089543 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1089543 (q - 1089543) hj
      have hq' : 1089543 + (q - 1089543) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1089543 (q - 1089543) hj
      have hq' : 1089543 + (q - 1089543) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 267 (a = 1093639, n = 4096)
    have hj : q - 1093639 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1093639 (q - 1093639) hj
      have hq' : 1093639 + (q - 1093639) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1093639 (q - 1093639) hj
      have hq' : 1093639 + (q - 1093639) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 268 (a = 1097735, n = 4096)
    have hj : q - 1097735 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1097735 (q - 1097735) hj
      have hq' : 1097735 + (q - 1097735) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1097735 (q - 1097735) hj
      have hq' : 1097735 + (q - 1097735) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 269 (a = 1101831, n = 4096)
    have hj : q - 1101831 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1101831 (q - 1101831) hj
      have hq' : 1101831 + (q - 1101831) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1101831 (q - 1101831) hj
      have hq' : 1101831 + (q - 1101831) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 270 (a = 1105927, n = 4096)
    have hj : q - 1105927 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1105927 (q - 1105927) hj
      have hq' : 1105927 + (q - 1105927) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1105927 (q - 1105927) hj
      have hq' : 1105927 + (q - 1105927) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 271 (a = 1110023, n = 4096)
    have hj : q - 1110023 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1110023 (q - 1110023) hj
      have hq' : 1110023 + (q - 1110023) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1110023 (q - 1110023) hj
      have hq' : 1110023 + (q - 1110023) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 272 (a = 1114119, n = 4096)
    have hj : q - 1114119 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1114119 (q - 1114119) hj
      have hq' : 1114119 + (q - 1114119) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1114119 (q - 1114119) hj
      have hq' : 1114119 + (q - 1114119) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 273 (a = 1118215, n = 4096)
    have hj : q - 1118215 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1118215 (q - 1118215) hj
      have hq' : 1118215 + (q - 1118215) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1118215 (q - 1118215) hj
      have hq' : 1118215 + (q - 1118215) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 274 (a = 1122311, n = 4096)
    have hj : q - 1122311 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1122311 (q - 1122311) hj
      have hq' : 1122311 + (q - 1122311) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1122311 (q - 1122311) hj
      have hq' : 1122311 + (q - 1122311) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 275 (a = 1126407, n = 4096)
    have hj : q - 1126407 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1126407 (q - 1126407) hj
      have hq' : 1126407 + (q - 1126407) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1126407 (q - 1126407) hj
      have hq' : 1126407 + (q - 1126407) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 276 (a = 1130503, n = 4096)
    have hj : q - 1130503 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1130503 (q - 1130503) hj
      have hq' : 1130503 + (q - 1130503) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1130503 (q - 1130503) hj
      have hq' : 1130503 + (q - 1130503) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 277 (a = 1134599, n = 4096)
    have hj : q - 1134599 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1134599 (q - 1134599) hj
      have hq' : 1134599 + (q - 1134599) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1134599 (q - 1134599) hj
      have hq' : 1134599 + (q - 1134599) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 278 (a = 1138695, n = 4096)
    have hj : q - 1138695 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1138695 (q - 1138695) hj
      have hq' : 1138695 + (q - 1138695) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1138695 (q - 1138695) hj
      have hq' : 1138695 + (q - 1138695) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 279 (a = 1142791, n = 4096)
    have hj : q - 1142791 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B9.comp_s1142791 (q - 1142791) hj
      have hq' : 1142791 + (q - 1142791) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1142791 (q - 1142791) hj
      have hq' : 1142791 + (q - 1142791) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 280 (a = 1146887, n = 4096)
    have hj : q - 1146887 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1146887 (q - 1146887) hj
      have hq' : 1146887 + (q - 1146887) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1146887 (q - 1146887) hj
      have hq' : 1146887 + (q - 1146887) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 281 (a = 1150983, n = 4096)
    have hj : q - 1150983 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1150983 (q - 1150983) hj
      have hq' : 1150983 + (q - 1150983) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1150983 (q - 1150983) hj
      have hq' : 1150983 + (q - 1150983) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 282 (a = 1155079, n = 4096)
    have hj : q - 1155079 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1155079 (q - 1155079) hj
      have hq' : 1155079 + (q - 1155079) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1155079 (q - 1155079) hj
      have hq' : 1155079 + (q - 1155079) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 283 (a = 1159175, n = 4096)
    have hj : q - 1159175 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1159175 (q - 1159175) hj
      have hq' : 1159175 + (q - 1159175) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1159175 (q - 1159175) hj
      have hq' : 1159175 + (q - 1159175) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 284 (a = 1163271, n = 4096)
    have hj : q - 1163271 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1163271 (q - 1163271) hj
      have hq' : 1163271 + (q - 1163271) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1163271 (q - 1163271) hj
      have hq' : 1163271 + (q - 1163271) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 285 (a = 1167367, n = 4096)
    have hj : q - 1167367 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1167367 (q - 1167367) hj
      have hq' : 1167367 + (q - 1167367) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1167367 (q - 1167367) hj
      have hq' : 1167367 + (q - 1167367) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 286 (a = 1171463, n = 4096)
    have hj : q - 1171463 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1171463 (q - 1171463) hj
      have hq' : 1171463 + (q - 1171463) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1171463 (q - 1171463) hj
      have hq' : 1171463 + (q - 1171463) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 287 (a = 1175559, n = 4096)
    have hj : q - 1175559 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1175559 (q - 1175559) hj
      have hq' : 1175559 + (q - 1175559) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B25.corr_s1175559 (q - 1175559) hj
      have hq' : 1175559 + (q - 1175559) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 288 (a = 1179655, n = 4096)
    have hj : q - 1179655 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1179655 (q - 1179655) hj
      have hq' : 1179655 + (q - 1179655) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1179655 (q - 1179655) hj
      have hq' : 1179655 + (q - 1179655) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 289 (a = 1183751, n = 4096)
    have hj : q - 1183751 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1183751 (q - 1183751) hj
      have hq' : 1183751 + (q - 1183751) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1183751 (q - 1183751) hj
      have hq' : 1183751 + (q - 1183751) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 290 (a = 1187847, n = 4096)
    have hj : q - 1187847 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1187847 (q - 1187847) hj
      have hq' : 1187847 + (q - 1187847) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1187847 (q - 1187847) hj
      have hq' : 1187847 + (q - 1187847) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 291 (a = 1191943, n = 4096)
    have hj : q - 1191943 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1191943 (q - 1191943) hj
      have hq' : 1191943 + (q - 1191943) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1191943 (q - 1191943) hj
      have hq' : 1191943 + (q - 1191943) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 292 (a = 1196039, n = 4096)
    have hj : q - 1196039 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1196039 (q - 1196039) hj
      have hq' : 1196039 + (q - 1196039) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1196039 (q - 1196039) hj
      have hq' : 1196039 + (q - 1196039) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 293 (a = 1200135, n = 4096)
    have hj : q - 1200135 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1200135 (q - 1200135) hj
      have hq' : 1200135 + (q - 1200135) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1200135 (q - 1200135) hj
      have hq' : 1200135 + (q - 1200135) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 294 (a = 1204231, n = 4096)
    have hj : q - 1204231 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1204231 (q - 1204231) hj
      have hq' : 1204231 + (q - 1204231) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1204231 (q - 1204231) hj
      have hq' : 1204231 + (q - 1204231) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 295 (a = 1208327, n = 4096)
    have hj : q - 1208327 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1208327 (q - 1208327) hj
      have hq' : 1208327 + (q - 1208327) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1208327 (q - 1208327) hj
      have hq' : 1208327 + (q - 1208327) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 296 (a = 1212423, n = 4096)
    have hj : q - 1212423 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1212423 (q - 1212423) hj
      have hq' : 1212423 + (q - 1212423) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1212423 (q - 1212423) hj
      have hq' : 1212423 + (q - 1212423) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 297 (a = 1216519, n = 4096)
    have hj : q - 1216519 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1216519 (q - 1216519) hj
      have hq' : 1216519 + (q - 1216519) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1216519 (q - 1216519) hj
      have hq' : 1216519 + (q - 1216519) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 298 (a = 1220615, n = 4096)
    have hj : q - 1220615 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1220615 (q - 1220615) hj
      have hq' : 1220615 + (q - 1220615) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1220615 (q - 1220615) hj
      have hq' : 1220615 + (q - 1220615) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 299 (a = 1224711, n = 4096)
    have hj : q - 1224711 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1224711 (q - 1224711) hj
      have hq' : 1224711 + (q - 1224711) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1224711 (q - 1224711) hj
      have hq' : 1224711 + (q - 1224711) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 300 (a = 1228807, n = 4096)
    have hj : q - 1228807 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1228807 (q - 1228807) hj
      have hq' : 1228807 + (q - 1228807) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1228807 (q - 1228807) hj
      have hq' : 1228807 + (q - 1228807) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 301 (a = 1232903, n = 4096)
    have hj : q - 1232903 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1232903 (q - 1232903) hj
      have hq' : 1232903 + (q - 1232903) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1232903 (q - 1232903) hj
      have hq' : 1232903 + (q - 1232903) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 302 (a = 1236999, n = 4096)
    have hj : q - 1236999 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1236999 (q - 1236999) hj
      have hq' : 1236999 + (q - 1236999) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1236999 (q - 1236999) hj
      have hq' : 1236999 + (q - 1236999) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 303 (a = 1241095, n = 4096)
    have hj : q - 1241095 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1241095 (q - 1241095) hj
      have hq' : 1241095 + (q - 1241095) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1241095 (q - 1241095) hj
      have hq' : 1241095 + (q - 1241095) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 304 (a = 1245191, n = 4096)
    have hj : q - 1245191 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1245191 (q - 1245191) hj
      have hq' : 1245191 + (q - 1245191) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1245191 (q - 1245191) hj
      have hq' : 1245191 + (q - 1245191) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 305 (a = 1249287, n = 4096)
    have hj : q - 1249287 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1249287 (q - 1249287) hj
      have hq' : 1249287 + (q - 1249287) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1249287 (q - 1249287) hj
      have hq' : 1249287 + (q - 1249287) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 306 (a = 1253383, n = 4096)
    have hj : q - 1253383 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1253383 (q - 1253383) hj
      have hq' : 1253383 + (q - 1253383) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1253383 (q - 1253383) hj
      have hq' : 1253383 + (q - 1253383) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 307 (a = 1257479, n = 4096)
    have hj : q - 1257479 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B10.comp_s1257479 (q - 1257479) hj
      have hq' : 1257479 + (q - 1257479) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1257479 (q - 1257479) hj
      have hq' : 1257479 + (q - 1257479) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 308 (a = 1261575, n = 4096)
    have hj : q - 1261575 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1261575 (q - 1261575) hj
      have hq' : 1261575 + (q - 1261575) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1261575 (q - 1261575) hj
      have hq' : 1261575 + (q - 1261575) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 309 (a = 1265671, n = 4096)
    have hj : q - 1265671 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1265671 (q - 1265671) hj
      have hq' : 1265671 + (q - 1265671) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1265671 (q - 1265671) hj
      have hq' : 1265671 + (q - 1265671) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 310 (a = 1269767, n = 4096)
    have hj : q - 1269767 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1269767 (q - 1269767) hj
      have hq' : 1269767 + (q - 1269767) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1269767 (q - 1269767) hj
      have hq' : 1269767 + (q - 1269767) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 311 (a = 1273863, n = 4096)
    have hj : q - 1273863 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1273863 (q - 1273863) hj
      have hq' : 1273863 + (q - 1273863) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1273863 (q - 1273863) hj
      have hq' : 1273863 + (q - 1273863) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 312 (a = 1277959, n = 4096)
    have hj : q - 1277959 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1277959 (q - 1277959) hj
      have hq' : 1277959 + (q - 1277959) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1277959 (q - 1277959) hj
      have hq' : 1277959 + (q - 1277959) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 313 (a = 1282055, n = 4096)
    have hj : q - 1282055 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1282055 (q - 1282055) hj
      have hq' : 1282055 + (q - 1282055) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1282055 (q - 1282055) hj
      have hq' : 1282055 + (q - 1282055) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 314 (a = 1286151, n = 4096)
    have hj : q - 1286151 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1286151 (q - 1286151) hj
      have hq' : 1286151 + (q - 1286151) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1286151 (q - 1286151) hj
      have hq' : 1286151 + (q - 1286151) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 315 (a = 1290247, n = 4096)
    have hj : q - 1290247 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1290247 (q - 1290247) hj
      have hq' : 1290247 + (q - 1290247) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B26.corr_s1290247 (q - 1290247) hj
      have hq' : 1290247 + (q - 1290247) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 316 (a = 1294343, n = 4096)
    have hj : q - 1294343 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1294343 (q - 1294343) hj
      have hq' : 1294343 + (q - 1294343) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1294343 (q - 1294343) hj
      have hq' : 1294343 + (q - 1294343) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 317 (a = 1298439, n = 4096)
    have hj : q - 1298439 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1298439 (q - 1298439) hj
      have hq' : 1298439 + (q - 1298439) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1298439 (q - 1298439) hj
      have hq' : 1298439 + (q - 1298439) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 318 (a = 1302535, n = 4096)
    have hj : q - 1302535 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1302535 (q - 1302535) hj
      have hq' : 1302535 + (q - 1302535) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1302535 (q - 1302535) hj
      have hq' : 1302535 + (q - 1302535) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 319 (a = 1306631, n = 4096)
    have hj : q - 1306631 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1306631 (q - 1306631) hj
      have hq' : 1306631 + (q - 1306631) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1306631 (q - 1306631) hj
      have hq' : 1306631 + (q - 1306631) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 320 (a = 1310727, n = 4096)
    have hj : q - 1310727 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1310727 (q - 1310727) hj
      have hq' : 1310727 + (q - 1310727) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1310727 (q - 1310727) hj
      have hq' : 1310727 + (q - 1310727) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 321 (a = 1314823, n = 4096)
    have hj : q - 1314823 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1314823 (q - 1314823) hj
      have hq' : 1314823 + (q - 1314823) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1314823 (q - 1314823) hj
      have hq' : 1314823 + (q - 1314823) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 322 (a = 1318919, n = 4096)
    have hj : q - 1318919 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1318919 (q - 1318919) hj
      have hq' : 1318919 + (q - 1318919) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1318919 (q - 1318919) hj
      have hq' : 1318919 + (q - 1318919) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 323 (a = 1323015, n = 4096)
    have hj : q - 1323015 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1323015 (q - 1323015) hj
      have hq' : 1323015 + (q - 1323015) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1323015 (q - 1323015) hj
      have hq' : 1323015 + (q - 1323015) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 324 (a = 1327111, n = 4096)
    have hj : q - 1327111 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1327111 (q - 1327111) hj
      have hq' : 1327111 + (q - 1327111) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1327111 (q - 1327111) hj
      have hq' : 1327111 + (q - 1327111) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 325 (a = 1331207, n = 4096)
    have hj : q - 1331207 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1331207 (q - 1331207) hj
      have hq' : 1331207 + (q - 1331207) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1331207 (q - 1331207) hj
      have hq' : 1331207 + (q - 1331207) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 326 (a = 1335303, n = 4096)
    have hj : q - 1335303 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1335303 (q - 1335303) hj
      have hq' : 1335303 + (q - 1335303) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1335303 (q - 1335303) hj
      have hq' : 1335303 + (q - 1335303) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 327 (a = 1339399, n = 4096)
    have hj : q - 1339399 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1339399 (q - 1339399) hj
      have hq' : 1339399 + (q - 1339399) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1339399 (q - 1339399) hj
      have hq' : 1339399 + (q - 1339399) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 328 (a = 1343495, n = 4096)
    have hj : q - 1343495 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1343495 (q - 1343495) hj
      have hq' : 1343495 + (q - 1343495) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1343495 (q - 1343495) hj
      have hq' : 1343495 + (q - 1343495) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 329 (a = 1347591, n = 4096)
    have hj : q - 1347591 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1347591 (q - 1347591) hj
      have hq' : 1347591 + (q - 1347591) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1347591 (q - 1347591) hj
      have hq' : 1347591 + (q - 1347591) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 330 (a = 1351687, n = 4096)
    have hj : q - 1351687 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1351687 (q - 1351687) hj
      have hq' : 1351687 + (q - 1351687) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1351687 (q - 1351687) hj
      have hq' : 1351687 + (q - 1351687) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 331 (a = 1355783, n = 4096)
    have hj : q - 1355783 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1355783 (q - 1355783) hj
      have hq' : 1355783 + (q - 1355783) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1355783 (q - 1355783) hj
      have hq' : 1355783 + (q - 1355783) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 332 (a = 1359879, n = 4096)
    have hj : q - 1359879 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1359879 (q - 1359879) hj
      have hq' : 1359879 + (q - 1359879) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1359879 (q - 1359879) hj
      have hq' : 1359879 + (q - 1359879) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 333 (a = 1363975, n = 4096)
    have hj : q - 1363975 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1363975 (q - 1363975) hj
      have hq' : 1363975 + (q - 1363975) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1363975 (q - 1363975) hj
      have hq' : 1363975 + (q - 1363975) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 334 (a = 1368071, n = 4096)
    have hj : q - 1368071 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1368071 (q - 1368071) hj
      have hq' : 1368071 + (q - 1368071) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1368071 (q - 1368071) hj
      have hq' : 1368071 + (q - 1368071) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 335 (a = 1372167, n = 4096)
    have hj : q - 1372167 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B11.comp_s1372167 (q - 1372167) hj
      have hq' : 1372167 + (q - 1372167) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1372167 (q - 1372167) hj
      have hq' : 1372167 + (q - 1372167) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 336 (a = 1376263, n = 4096)
    have hj : q - 1376263 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1376263 (q - 1376263) hj
      have hq' : 1376263 + (q - 1376263) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1376263 (q - 1376263) hj
      have hq' : 1376263 + (q - 1376263) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 337 (a = 1380359, n = 4096)
    have hj : q - 1380359 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1380359 (q - 1380359) hj
      have hq' : 1380359 + (q - 1380359) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1380359 (q - 1380359) hj
      have hq' : 1380359 + (q - 1380359) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 338 (a = 1384455, n = 4096)
    have hj : q - 1384455 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1384455 (q - 1384455) hj
      have hq' : 1384455 + (q - 1384455) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1384455 (q - 1384455) hj
      have hq' : 1384455 + (q - 1384455) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 339 (a = 1388551, n = 4096)
    have hj : q - 1388551 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1388551 (q - 1388551) hj
      have hq' : 1388551 + (q - 1388551) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1388551 (q - 1388551) hj
      have hq' : 1388551 + (q - 1388551) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 340 (a = 1392647, n = 4096)
    have hj : q - 1392647 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1392647 (q - 1392647) hj
      have hq' : 1392647 + (q - 1392647) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1392647 (q - 1392647) hj
      have hq' : 1392647 + (q - 1392647) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 341 (a = 1396743, n = 4096)
    have hj : q - 1396743 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1396743 (q - 1396743) hj
      have hq' : 1396743 + (q - 1396743) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1396743 (q - 1396743) hj
      have hq' : 1396743 + (q - 1396743) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 342 (a = 1400839, n = 4096)
    have hj : q - 1400839 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1400839 (q - 1400839) hj
      have hq' : 1400839 + (q - 1400839) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1400839 (q - 1400839) hj
      have hq' : 1400839 + (q - 1400839) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 343 (a = 1404935, n = 4096)
    have hj : q - 1404935 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1404935 (q - 1404935) hj
      have hq' : 1404935 + (q - 1404935) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B27.corr_s1404935 (q - 1404935) hj
      have hq' : 1404935 + (q - 1404935) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 344 (a = 1409031, n = 4096)
    have hj : q - 1409031 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1409031 (q - 1409031) hj
      have hq' : 1409031 + (q - 1409031) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1409031 (q - 1409031) hj
      have hq' : 1409031 + (q - 1409031) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 345 (a = 1413127, n = 4096)
    have hj : q - 1413127 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1413127 (q - 1413127) hj
      have hq' : 1413127 + (q - 1413127) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1413127 (q - 1413127) hj
      have hq' : 1413127 + (q - 1413127) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 346 (a = 1417223, n = 4096)
    have hj : q - 1417223 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1417223 (q - 1417223) hj
      have hq' : 1417223 + (q - 1417223) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1417223 (q - 1417223) hj
      have hq' : 1417223 + (q - 1417223) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 347 (a = 1421319, n = 4096)
    have hj : q - 1421319 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1421319 (q - 1421319) hj
      have hq' : 1421319 + (q - 1421319) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1421319 (q - 1421319) hj
      have hq' : 1421319 + (q - 1421319) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 348 (a = 1425415, n = 4096)
    have hj : q - 1425415 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1425415 (q - 1425415) hj
      have hq' : 1425415 + (q - 1425415) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1425415 (q - 1425415) hj
      have hq' : 1425415 + (q - 1425415) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 349 (a = 1429511, n = 4096)
    have hj : q - 1429511 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1429511 (q - 1429511) hj
      have hq' : 1429511 + (q - 1429511) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1429511 (q - 1429511) hj
      have hq' : 1429511 + (q - 1429511) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 350 (a = 1433607, n = 4096)
    have hj : q - 1433607 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1433607 (q - 1433607) hj
      have hq' : 1433607 + (q - 1433607) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1433607 (q - 1433607) hj
      have hq' : 1433607 + (q - 1433607) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 351 (a = 1437703, n = 4096)
    have hj : q - 1437703 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1437703 (q - 1437703) hj
      have hq' : 1437703 + (q - 1437703) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1437703 (q - 1437703) hj
      have hq' : 1437703 + (q - 1437703) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 352 (a = 1441799, n = 4096)
    have hj : q - 1441799 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1441799 (q - 1441799) hj
      have hq' : 1441799 + (q - 1441799) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1441799 (q - 1441799) hj
      have hq' : 1441799 + (q - 1441799) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 353 (a = 1445895, n = 4096)
    have hj : q - 1445895 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1445895 (q - 1445895) hj
      have hq' : 1445895 + (q - 1445895) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1445895 (q - 1445895) hj
      have hq' : 1445895 + (q - 1445895) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 354 (a = 1449991, n = 4096)
    have hj : q - 1449991 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1449991 (q - 1449991) hj
      have hq' : 1449991 + (q - 1449991) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1449991 (q - 1449991) hj
      have hq' : 1449991 + (q - 1449991) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 355 (a = 1454087, n = 4096)
    have hj : q - 1454087 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1454087 (q - 1454087) hj
      have hq' : 1454087 + (q - 1454087) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1454087 (q - 1454087) hj
      have hq' : 1454087 + (q - 1454087) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 356 (a = 1458183, n = 4096)
    have hj : q - 1458183 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1458183 (q - 1458183) hj
      have hq' : 1458183 + (q - 1458183) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1458183 (q - 1458183) hj
      have hq' : 1458183 + (q - 1458183) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 357 (a = 1462279, n = 4096)
    have hj : q - 1462279 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1462279 (q - 1462279) hj
      have hq' : 1462279 + (q - 1462279) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1462279 (q - 1462279) hj
      have hq' : 1462279 + (q - 1462279) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 358 (a = 1466375, n = 4096)
    have hj : q - 1466375 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1466375 (q - 1466375) hj
      have hq' : 1466375 + (q - 1466375) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1466375 (q - 1466375) hj
      have hq' : 1466375 + (q - 1466375) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 359 (a = 1470471, n = 4096)
    have hj : q - 1470471 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1470471 (q - 1470471) hj
      have hq' : 1470471 + (q - 1470471) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1470471 (q - 1470471) hj
      have hq' : 1470471 + (q - 1470471) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 360 (a = 1474567, n = 4096)
    have hj : q - 1474567 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1474567 (q - 1474567) hj
      have hq' : 1474567 + (q - 1474567) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1474567 (q - 1474567) hj
      have hq' : 1474567 + (q - 1474567) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 361 (a = 1478663, n = 4096)
    have hj : q - 1478663 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1478663 (q - 1478663) hj
      have hq' : 1478663 + (q - 1478663) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1478663 (q - 1478663) hj
      have hq' : 1478663 + (q - 1478663) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 362 (a = 1482759, n = 4096)
    have hj : q - 1482759 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1482759 (q - 1482759) hj
      have hq' : 1482759 + (q - 1482759) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1482759 (q - 1482759) hj
      have hq' : 1482759 + (q - 1482759) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 363 (a = 1486855, n = 4096)
    have hj : q - 1486855 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B12.comp_s1486855 (q - 1486855) hj
      have hq' : 1486855 + (q - 1486855) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1486855 (q - 1486855) hj
      have hq' : 1486855 + (q - 1486855) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 364 (a = 1490951, n = 4096)
    have hj : q - 1490951 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1490951 (q - 1490951) hj
      have hq' : 1490951 + (q - 1490951) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1490951 (q - 1490951) hj
      have hq' : 1490951 + (q - 1490951) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 365 (a = 1495047, n = 4096)
    have hj : q - 1495047 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1495047 (q - 1495047) hj
      have hq' : 1495047 + (q - 1495047) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1495047 (q - 1495047) hj
      have hq' : 1495047 + (q - 1495047) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 366 (a = 1499143, n = 4096)
    have hj : q - 1499143 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1499143 (q - 1499143) hj
      have hq' : 1499143 + (q - 1499143) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1499143 (q - 1499143) hj
      have hq' : 1499143 + (q - 1499143) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 367 (a = 1503239, n = 4096)
    have hj : q - 1503239 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1503239 (q - 1503239) hj
      have hq' : 1503239 + (q - 1503239) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1503239 (q - 1503239) hj
      have hq' : 1503239 + (q - 1503239) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 368 (a = 1507335, n = 4096)
    have hj : q - 1507335 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1507335 (q - 1507335) hj
      have hq' : 1507335 + (q - 1507335) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1507335 (q - 1507335) hj
      have hq' : 1507335 + (q - 1507335) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 369 (a = 1511431, n = 4096)
    have hj : q - 1511431 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1511431 (q - 1511431) hj
      have hq' : 1511431 + (q - 1511431) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1511431 (q - 1511431) hj
      have hq' : 1511431 + (q - 1511431) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 370 (a = 1515527, n = 4096)
    have hj : q - 1515527 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1515527 (q - 1515527) hj
      have hq' : 1515527 + (q - 1515527) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1515527 (q - 1515527) hj
      have hq' : 1515527 + (q - 1515527) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 371 (a = 1519623, n = 4096)
    have hj : q - 1519623 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1519623 (q - 1519623) hj
      have hq' : 1519623 + (q - 1519623) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B28.corr_s1519623 (q - 1519623) hj
      have hq' : 1519623 + (q - 1519623) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 372 (a = 1523719, n = 4096)
    have hj : q - 1523719 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1523719 (q - 1523719) hj
      have hq' : 1523719 + (q - 1523719) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1523719 (q - 1523719) hj
      have hq' : 1523719 + (q - 1523719) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 373 (a = 1527815, n = 4096)
    have hj : q - 1527815 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1527815 (q - 1527815) hj
      have hq' : 1527815 + (q - 1527815) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1527815 (q - 1527815) hj
      have hq' : 1527815 + (q - 1527815) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 374 (a = 1531911, n = 4096)
    have hj : q - 1531911 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1531911 (q - 1531911) hj
      have hq' : 1531911 + (q - 1531911) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1531911 (q - 1531911) hj
      have hq' : 1531911 + (q - 1531911) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 375 (a = 1536007, n = 4096)
    have hj : q - 1536007 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1536007 (q - 1536007) hj
      have hq' : 1536007 + (q - 1536007) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1536007 (q - 1536007) hj
      have hq' : 1536007 + (q - 1536007) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 376 (a = 1540103, n = 4096)
    have hj : q - 1540103 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1540103 (q - 1540103) hj
      have hq' : 1540103 + (q - 1540103) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1540103 (q - 1540103) hj
      have hq' : 1540103 + (q - 1540103) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 377 (a = 1544199, n = 4096)
    have hj : q - 1544199 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1544199 (q - 1544199) hj
      have hq' : 1544199 + (q - 1544199) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1544199 (q - 1544199) hj
      have hq' : 1544199 + (q - 1544199) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 378 (a = 1548295, n = 4096)
    have hj : q - 1548295 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1548295 (q - 1548295) hj
      have hq' : 1548295 + (q - 1548295) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1548295 (q - 1548295) hj
      have hq' : 1548295 + (q - 1548295) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 379 (a = 1552391, n = 4096)
    have hj : q - 1552391 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1552391 (q - 1552391) hj
      have hq' : 1552391 + (q - 1552391) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1552391 (q - 1552391) hj
      have hq' : 1552391 + (q - 1552391) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 380 (a = 1556487, n = 4096)
    have hj : q - 1556487 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1556487 (q - 1556487) hj
      have hq' : 1556487 + (q - 1556487) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1556487 (q - 1556487) hj
      have hq' : 1556487 + (q - 1556487) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 381 (a = 1560583, n = 4096)
    have hj : q - 1560583 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1560583 (q - 1560583) hj
      have hq' : 1560583 + (q - 1560583) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1560583 (q - 1560583) hj
      have hq' : 1560583 + (q - 1560583) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 382 (a = 1564679, n = 4096)
    have hj : q - 1564679 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1564679 (q - 1564679) hj
      have hq' : 1564679 + (q - 1564679) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1564679 (q - 1564679) hj
      have hq' : 1564679 + (q - 1564679) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 383 (a = 1568775, n = 4096)
    have hj : q - 1568775 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1568775 (q - 1568775) hj
      have hq' : 1568775 + (q - 1568775) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1568775 (q - 1568775) hj
      have hq' : 1568775 + (q - 1568775) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 384 (a = 1572871, n = 4096)
    have hj : q - 1572871 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1572871 (q - 1572871) hj
      have hq' : 1572871 + (q - 1572871) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1572871 (q - 1572871) hj
      have hq' : 1572871 + (q - 1572871) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 385 (a = 1576967, n = 4096)
    have hj : q - 1576967 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1576967 (q - 1576967) hj
      have hq' : 1576967 + (q - 1576967) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1576967 (q - 1576967) hj
      have hq' : 1576967 + (q - 1576967) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 386 (a = 1581063, n = 4096)
    have hj : q - 1581063 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1581063 (q - 1581063) hj
      have hq' : 1581063 + (q - 1581063) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1581063 (q - 1581063) hj
      have hq' : 1581063 + (q - 1581063) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 387 (a = 1585159, n = 4096)
    have hj : q - 1585159 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1585159 (q - 1585159) hj
      have hq' : 1585159 + (q - 1585159) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1585159 (q - 1585159) hj
      have hq' : 1585159 + (q - 1585159) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 388 (a = 1589255, n = 4096)
    have hj : q - 1589255 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1589255 (q - 1589255) hj
      have hq' : 1589255 + (q - 1589255) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1589255 (q - 1589255) hj
      have hq' : 1589255 + (q - 1589255) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 389 (a = 1593351, n = 4096)
    have hj : q - 1593351 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1593351 (q - 1593351) hj
      have hq' : 1593351 + (q - 1593351) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1593351 (q - 1593351) hj
      have hq' : 1593351 + (q - 1593351) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 390 (a = 1597447, n = 4096)
    have hj : q - 1597447 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1597447 (q - 1597447) hj
      have hq' : 1597447 + (q - 1597447) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1597447 (q - 1597447) hj
      have hq' : 1597447 + (q - 1597447) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 391 (a = 1601543, n = 4096)
    have hj : q - 1601543 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B13.comp_s1601543 (q - 1601543) hj
      have hq' : 1601543 + (q - 1601543) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1601543 (q - 1601543) hj
      have hq' : 1601543 + (q - 1601543) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 392 (a = 1605639, n = 4096)
    have hj : q - 1605639 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1605639 (q - 1605639) hj
      have hq' : 1605639 + (q - 1605639) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1605639 (q - 1605639) hj
      have hq' : 1605639 + (q - 1605639) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 393 (a = 1609735, n = 4096)
    have hj : q - 1609735 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1609735 (q - 1609735) hj
      have hq' : 1609735 + (q - 1609735) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1609735 (q - 1609735) hj
      have hq' : 1609735 + (q - 1609735) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 394 (a = 1613831, n = 4096)
    have hj : q - 1613831 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1613831 (q - 1613831) hj
      have hq' : 1613831 + (q - 1613831) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1613831 (q - 1613831) hj
      have hq' : 1613831 + (q - 1613831) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 395 (a = 1617927, n = 4096)
    have hj : q - 1617927 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1617927 (q - 1617927) hj
      have hq' : 1617927 + (q - 1617927) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1617927 (q - 1617927) hj
      have hq' : 1617927 + (q - 1617927) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 396 (a = 1622023, n = 4096)
    have hj : q - 1622023 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1622023 (q - 1622023) hj
      have hq' : 1622023 + (q - 1622023) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1622023 (q - 1622023) hj
      have hq' : 1622023 + (q - 1622023) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 397 (a = 1626119, n = 4096)
    have hj : q - 1626119 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1626119 (q - 1626119) hj
      have hq' : 1626119 + (q - 1626119) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1626119 (q - 1626119) hj
      have hq' : 1626119 + (q - 1626119) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 398 (a = 1630215, n = 4096)
    have hj : q - 1630215 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1630215 (q - 1630215) hj
      have hq' : 1630215 + (q - 1630215) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1630215 (q - 1630215) hj
      have hq' : 1630215 + (q - 1630215) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 399 (a = 1634311, n = 4096)
    have hj : q - 1634311 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1634311 (q - 1634311) hj
      have hq' : 1634311 + (q - 1634311) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B29.corr_s1634311 (q - 1634311) hj
      have hq' : 1634311 + (q - 1634311) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 400 (a = 1638407, n = 4096)
    have hj : q - 1638407 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1638407 (q - 1638407) hj
      have hq' : 1638407 + (q - 1638407) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1638407 (q - 1638407) hj
      have hq' : 1638407 + (q - 1638407) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 401 (a = 1642503, n = 4096)
    have hj : q - 1642503 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1642503 (q - 1642503) hj
      have hq' : 1642503 + (q - 1642503) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1642503 (q - 1642503) hj
      have hq' : 1642503 + (q - 1642503) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 402 (a = 1646599, n = 4096)
    have hj : q - 1646599 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1646599 (q - 1646599) hj
      have hq' : 1646599 + (q - 1646599) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1646599 (q - 1646599) hj
      have hq' : 1646599 + (q - 1646599) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 403 (a = 1650695, n = 4096)
    have hj : q - 1650695 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1650695 (q - 1650695) hj
      have hq' : 1650695 + (q - 1650695) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1650695 (q - 1650695) hj
      have hq' : 1650695 + (q - 1650695) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 404 (a = 1654791, n = 4096)
    have hj : q - 1654791 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1654791 (q - 1654791) hj
      have hq' : 1654791 + (q - 1654791) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1654791 (q - 1654791) hj
      have hq' : 1654791 + (q - 1654791) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 405 (a = 1658887, n = 4096)
    have hj : q - 1658887 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1658887 (q - 1658887) hj
      have hq' : 1658887 + (q - 1658887) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1658887 (q - 1658887) hj
      have hq' : 1658887 + (q - 1658887) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 406 (a = 1662983, n = 4096)
    have hj : q - 1662983 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1662983 (q - 1662983) hj
      have hq' : 1662983 + (q - 1662983) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1662983 (q - 1662983) hj
      have hq' : 1662983 + (q - 1662983) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 407 (a = 1667079, n = 4096)
    have hj : q - 1667079 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1667079 (q - 1667079) hj
      have hq' : 1667079 + (q - 1667079) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1667079 (q - 1667079) hj
      have hq' : 1667079 + (q - 1667079) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 408 (a = 1671175, n = 4096)
    have hj : q - 1671175 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1671175 (q - 1671175) hj
      have hq' : 1671175 + (q - 1671175) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1671175 (q - 1671175) hj
      have hq' : 1671175 + (q - 1671175) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 409 (a = 1675271, n = 4096)
    have hj : q - 1675271 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1675271 (q - 1675271) hj
      have hq' : 1675271 + (q - 1675271) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1675271 (q - 1675271) hj
      have hq' : 1675271 + (q - 1675271) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 410 (a = 1679367, n = 4096)
    have hj : q - 1679367 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1679367 (q - 1679367) hj
      have hq' : 1679367 + (q - 1679367) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1679367 (q - 1679367) hj
      have hq' : 1679367 + (q - 1679367) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 411 (a = 1683463, n = 4096)
    have hj : q - 1683463 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1683463 (q - 1683463) hj
      have hq' : 1683463 + (q - 1683463) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1683463 (q - 1683463) hj
      have hq' : 1683463 + (q - 1683463) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 412 (a = 1687559, n = 4096)
    have hj : q - 1687559 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1687559 (q - 1687559) hj
      have hq' : 1687559 + (q - 1687559) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1687559 (q - 1687559) hj
      have hq' : 1687559 + (q - 1687559) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 413 (a = 1691655, n = 4096)
    have hj : q - 1691655 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1691655 (q - 1691655) hj
      have hq' : 1691655 + (q - 1691655) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1691655 (q - 1691655) hj
      have hq' : 1691655 + (q - 1691655) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 414 (a = 1695751, n = 4096)
    have hj : q - 1695751 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1695751 (q - 1695751) hj
      have hq' : 1695751 + (q - 1695751) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1695751 (q - 1695751) hj
      have hq' : 1695751 + (q - 1695751) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 415 (a = 1699847, n = 4096)
    have hj : q - 1699847 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1699847 (q - 1699847) hj
      have hq' : 1699847 + (q - 1699847) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1699847 (q - 1699847) hj
      have hq' : 1699847 + (q - 1699847) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 416 (a = 1703943, n = 4096)
    have hj : q - 1703943 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1703943 (q - 1703943) hj
      have hq' : 1703943 + (q - 1703943) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1703943 (q - 1703943) hj
      have hq' : 1703943 + (q - 1703943) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 417 (a = 1708039, n = 4096)
    have hj : q - 1708039 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1708039 (q - 1708039) hj
      have hq' : 1708039 + (q - 1708039) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1708039 (q - 1708039) hj
      have hq' : 1708039 + (q - 1708039) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 418 (a = 1712135, n = 4096)
    have hj : q - 1712135 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1712135 (q - 1712135) hj
      have hq' : 1712135 + (q - 1712135) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1712135 (q - 1712135) hj
      have hq' : 1712135 + (q - 1712135) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 419 (a = 1716231, n = 4096)
    have hj : q - 1716231 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B14.comp_s1716231 (q - 1716231) hj
      have hq' : 1716231 + (q - 1716231) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1716231 (q - 1716231) hj
      have hq' : 1716231 + (q - 1716231) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 420 (a = 1720327, n = 4096)
    have hj : q - 1720327 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1720327 (q - 1720327) hj
      have hq' : 1720327 + (q - 1720327) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1720327 (q - 1720327) hj
      have hq' : 1720327 + (q - 1720327) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 421 (a = 1724423, n = 4096)
    have hj : q - 1724423 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1724423 (q - 1724423) hj
      have hq' : 1724423 + (q - 1724423) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1724423 (q - 1724423) hj
      have hq' : 1724423 + (q - 1724423) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 422 (a = 1728519, n = 4096)
    have hj : q - 1728519 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1728519 (q - 1728519) hj
      have hq' : 1728519 + (q - 1728519) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1728519 (q - 1728519) hj
      have hq' : 1728519 + (q - 1728519) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 423 (a = 1732615, n = 4096)
    have hj : q - 1732615 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1732615 (q - 1732615) hj
      have hq' : 1732615 + (q - 1732615) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1732615 (q - 1732615) hj
      have hq' : 1732615 + (q - 1732615) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 424 (a = 1736711, n = 4096)
    have hj : q - 1736711 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1736711 (q - 1736711) hj
      have hq' : 1736711 + (q - 1736711) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1736711 (q - 1736711) hj
      have hq' : 1736711 + (q - 1736711) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 425 (a = 1740807, n = 4096)
    have hj : q - 1740807 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1740807 (q - 1740807) hj
      have hq' : 1740807 + (q - 1740807) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1740807 (q - 1740807) hj
      have hq' : 1740807 + (q - 1740807) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 426 (a = 1744903, n = 4096)
    have hj : q - 1744903 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1744903 (q - 1744903) hj
      have hq' : 1744903 + (q - 1744903) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1744903 (q - 1744903) hj
      have hq' : 1744903 + (q - 1744903) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 427 (a = 1748999, n = 4096)
    have hj : q - 1748999 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1748999 (q - 1748999) hj
      have hq' : 1748999 + (q - 1748999) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B30.corr_s1748999 (q - 1748999) hj
      have hq' : 1748999 + (q - 1748999) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 428 (a = 1753095, n = 4096)
    have hj : q - 1753095 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1753095 (q - 1753095) hj
      have hq' : 1753095 + (q - 1753095) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B31.corr_s1753095 (q - 1753095) hj
      have hq' : 1753095 + (q - 1753095) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 429 (a = 1757191, n = 4096)
    have hj : q - 1757191 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1757191 (q - 1757191) hj
      have hq' : 1757191 + (q - 1757191) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B31.corr_s1757191 (q - 1757191) hj
      have hq' : 1757191 + (q - 1757191) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 430 (a = 1761287, n = 4096)
    have hj : q - 1761287 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1761287 (q - 1761287) hj
      have hq' : 1761287 + (q - 1761287) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B31.corr_s1761287 (q - 1761287) hj
      have hq' : 1761287 + (q - 1761287) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 431 (a = 1765383, n = 4096)
    have hj : q - 1765383 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1765383 (q - 1765383) hj
      have hq' : 1765383 + (q - 1765383) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B31.corr_s1765383 (q - 1765383) hj
      have hq' : 1765383 + (q - 1765383) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 432 (a = 1769479, n = 4096)
    have hj : q - 1769479 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1769479 (q - 1769479) hj
      have hq' : 1769479 + (q - 1769479) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B31.corr_s1769479 (q - 1769479) hj
      have hq' : 1769479 + (q - 1769479) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 433 (a = 1773575, n = 4096)
    have hj : q - 1773575 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1773575 (q - 1773575) hj
      have hq' : 1773575 + (q - 1773575) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B31.corr_s1773575 (q - 1773575) hj
      have hq' : 1773575 + (q - 1773575) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 434 (a = 1777671, n = 4096)
    have hj : q - 1777671 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1777671 (q - 1777671) hj
      have hq' : 1777671 + (q - 1777671) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B31.corr_s1777671 (q - 1777671) hj
      have hq' : 1777671 + (q - 1777671) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 435 (a = 1781767, n = 4096)
    have hj : q - 1781767 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1781767 (q - 1781767) hj
      have hq' : 1781767 + (q - 1781767) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B31.corr_s1781767 (q - 1781767) hj
      have hq' : 1781767 + (q - 1781767) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 436 (a = 1785863, n = 4096)
    have hj : q - 1785863 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1785863 (q - 1785863) hj
      have hq' : 1785863 + (q - 1785863) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B31.corr_s1785863 (q - 1785863) hj
      have hq' : 1785863 + (q - 1785863) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 437 (a = 1789959, n = 4096)
    have hj : q - 1789959 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1789959 (q - 1789959) hj
      have hq' : 1789959 + (q - 1789959) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B31.corr_s1789959 (q - 1789959) hj
      have hq' : 1789959 + (q - 1789959) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 438 (a = 1794055, n = 4096)
    have hj : q - 1794055 < 4096 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1794055 (q - 1794055) hj
      have hq' : 1794055 + (q - 1794055) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B31.corr_s1794055 (q - 1794055) hj
      have hq' : 1794055 + (q - 1794055) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt
  · -- span 439 (a = 1798151, n = 1849)
    have hj : q - 1798151 < 1849 := by omega
    have hcomp : compB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B15.comp_s1798151 (q - 1798151) hj
      have hq' : 1798151 + (q - 1798151) = q := by omega
      rw [← hq']
      exact this
    have hlt : infoAt q < 2000000 := by
      rcases compB_true q hcomp with h | h | ⟨h2, hkq, hdvd⟩
      · exact h
      · exact absurd h h5
      · have := hq.eq_one_or_self_of_dvd (infoAt q - 2000000) hdvd
        omega
    have hcorr : corrB q = true := by
      have := all_range_eq_true OMA.AuditBundleT76B31.corr_s1798151 (q - 1798151) hj
      have hq' : 1798151 + (q - 1798151) = q := by omega
      rw [← hq']
      exact this
    exact corrB_true q hcorr hlt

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
