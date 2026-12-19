-- fac_part_10.lean (t387): gap-table entries 4000..4399 (400 entries).
-- hprime_4000.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

import BandCFacEntry
import gen.gen_t386_facp_00
import gen.gen_t386_facp_01
import gen.gen_t386_facp_02
import gen.gen_t386_facp_03
import gen.gen_t386_facp_04
import gen.gen_t386_facp_05
import gen.gen_t386_facp_06
import gen.gen_t386_facp_07
import gen.gen_t386_facp_08
import gen.gen_t386_facp_09
import gen.gen_t386_facp_10
import gen.gen_t386_facp_11
import gen.gen_t386_facp_12
import gen.gen_t386_facp_13
import gen.gen_t386_facp_14
import gen.gen_t386_facp_15
import gen.gen_t386_facp_16
import gen.gen_t386_facp_17
import gen.gen_t386_facp_18
import gen.gen_t386_facp_19
import gen.gen_t386_facp_20
import gen.gen_t386_facp_21
import gen.gen_t386_facp_22
import gen.gen_t386_facp_23
import gen.gen_t386_facp_24
import gen.gen_t386_facp_25
import gen.gen_t386_facp_26
import gen.gen_t386_facp_27
import gen.gen_t386_facp_28
import gen.gen_t386_facp_29
import gen.gen_t386_facp_30
import gen.gen_t386_facp_31

private theorem hprime_4000 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (895507, 1), (6937939, 1), (15231663431, 1), (39212737112327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP895507
  · exact FacP7.primeP6937939
  · exact FacP13.primeP15231663431
  · exact FacP17.primeP39212737112327

private theorem hprime_4001 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (191903, 1), (146832756307591993561696504091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP4.primeP191903
  · exact FacP28.primeP146832756307591993561696504091

private theorem hprime_4002 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (61, 1), (139, 1), (1247668165503401556469360859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP61
  · exact FacP0.primeP139
  · exact FacP27.primeP1247668165503401556469360859

private theorem hprime_4003 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7229, 1), (113191769784828782761788620065297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7229
  · exact FacP29.primeP113191769784828782761788620065297

private theorem hprime_4004 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (229, 1), (16187, 1), (43522259245222519253384369531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP229
  · exact FacP1.primeP16187
  · exact FacP28.primeP43522259245222519253384369531

private theorem hprime_4005 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (1453, 1), (14845473538016811840046678916213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP1453
  · exact FacP29.primeP14845473538016811840046678916213

private theorem hprime_4006 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 2), (84878191896011, 1), (2120973809432923021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP17.primeP84878191896011
  · exact FacP21.primeP2120973809432923021

private theorem hprime_4007 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (307, 1), (26987504149839870645441431654035927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP307
  · exact FacP30.primeP26987504149839870645441431654035927

private theorem hprime_4008 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (16927547641897, 1), (6593803941037516087127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP17.primeP16927547641897
  · exact FacP24.primeP6593803941037516087127

private theorem hprime_4009 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1567, 1), (37295094493, 1), (118098126947, 1), (118514255147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1567
  · exact FacP13.primeP37295094493
  · exact FacP14.primeP118098126947
  · exact FacP14.primeP118514255147

private theorem hprime_4010 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1955706587, 1), (4235765149723023979439185301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP1955706587
  · exact FacP27.primeP4235765149723023979439185301

private theorem hprime_4011 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (29, 1), (6031566523316477932676999824453381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP30.primeP6031566523316477932676999824453381

private theorem hprime_4012 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (7503321189233453737721178471496037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP7503321189233453737721178471496037

private theorem hprime_4013 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (167, 1), (11218473061, 1), (436469768277328667114759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP13.primeP11218473061
  · exact FacP25.primeP436469768277328667114759

private theorem hprime_4014 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (79, 1), (28537, 1), (4010241939031, 1), (98089971277957957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP2.primeP28537
  · exact FacP16.primeP4010241939031
  · exact FacP20.primeP98089971277957957

private theorem hprime_4015 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (167, 1), (2917, 1), (2054444412792871241612928163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP0.primeP2917
  · exact FacP27.primeP2054444412792871241612928163

private theorem hprime_4016 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (36106565727319, 1), (917381714701591883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP17.primeP36106565727319
  · exact FacP21.primeP917381714701591883

private theorem hprime_4017 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (47, 1), (709, 1), (9545911, 1), (7981942741, 1), (2260671511513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP47
  · exact FacP0.primeP709
  · exact FacP8.primeP9545911
  · exact FacP12.primeP7981942741
  · exact FacP16.primeP2260671511513

private theorem hprime_4018 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (377231, 1), (46111848378058406859515337217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP4.primeP377231
  · exact FacP28.primeP46111848378058406859515337217

private theorem hprime_4019 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (5107, 1), (14683379, 1), (29572729693906167674651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP5107
  · exact FacP8.primeP14683379
  · exact FacP24.primeP29572729693906167674651

private theorem hprime_4020 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (101, 1), (313, 1), (331, 1), (58111440210913, 1), (6099422516600473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP0.primeP313
  · exact FacP0.primeP331
  · exact FacP17.primeP58111440210913
  · exact FacP19.primeP6099422516600473

private theorem hprime_4021 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (32062507641586195880590079152280407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP30.primeP32062507641586195880590079152280407

private theorem hprime_4022 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8527, 1), (35005583, 1), (153195247333, 1), (146184916004147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP8527
  · exact FacP9.primeP35005583
  · exact FacP14.primeP153195247333
  · exact FacP18.primeP146184916004147

private theorem hprime_4023 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1073927792317571, 1), (761023887038548272199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP1073927792317571
  · exact FacP23.primeP761023887038548272199

private theorem hprime_4024 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (101, 1), (475948269811388482955851467561551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP30.primeP475948269811388482955851467561551

private theorem hprime_4025 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (821, 1), (283700401, 1), (3502805311, 1), (24822692523947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP821
  · exact FacP10.primeP283700401
  · exact FacP12.primeP3502805311
  · exact FacP17.primeP24822692523947

private theorem hprime_4026 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (101, 1), (218943534373, 1), (1274108291295669593041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP101
  · exact FacP14.primeP218943534373
  · exact FacP23.primeP1274108291295669593041

private theorem hprime_4027 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (71, 1), (131, 1), (23917, 1), (11197549529, 1), (5045936872793107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP131
  · exact FacP1.primeP23917
  · exact FacP13.primeP11197549529
  · exact FacP19.primeP5045936872793107

private theorem hprime_4028 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (27773, 1), (190362119183, 1), (701361938604884002559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP27773
  · exact FacP14.primeP190362119183
  · exact FacP23.primeP701361938604884002559

private theorem hprime_4029 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (31, 1), (784831, 1), (91432563758491, 1), (218843068284523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP5.primeP784831
  · exact FacP17.primeP91432563758491
  · exact FacP18.primeP218843068284523

private theorem hprime_4030 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3707488537437856693626602718526620337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3707488537437856693626602718526620337

private theorem hprime_4031 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53, 1), (113, 1), (1873, 1), (169337461708213925101280961263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP1873
  · exact FacP28.primeP169337461708213925101280961263

private theorem hprime_4032 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (4397, 1), (37142519889195717586445531188393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP4397
  · exact FacP29.primeP37142519889195717586445531188393

private theorem hprime_4033 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (182857, 1), (4948631888692957595755990909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP182857
  · exact FacP27.primeP4948631888692957595755990909

private theorem hprime_4034 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (21622685165036916284169901376613697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP30.primeP21622685165036916284169901376613697

private theorem hprime_4035 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (51977, 1), (826669454490044102598732928069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP2.primeP51977
  · exact FacP28.primeP826669454490044102598732928069

private theorem hprime_4036 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131, 1), (62759591, 1), (1006324222542370016801869097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP9.primeP62759591
  · exact FacP27.primeP1006324222542370016801869097

private theorem hprime_4037 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (11496512261311988536666897272348887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP30.primeP11496512261311988536666897272348887

private theorem hprime_4038 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (709, 1), (1413623, 1), (115567229998252571018229107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP709
  · exact FacP6.primeP1413623
  · exact FacP26.primeP115567229998252571018229107

private theorem hprime_4039 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (179, 1), (3832443232619, 1), (71835108816727863127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP179
  · exact FacP16.primeP3832443232619
  · exact FacP22.primeP71835108816727863127

private theorem hprime_4040 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (46749149, 1), (16006154429, 1), (1090592708017908119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP46749149
  · exact FacP13.primeP16006154429
  · exact FacP21.primeP1090592708017908119

private theorem hprime_4041 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (97, 1), (43793, 1), (15210707, 1), (971363672537809293439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP2.primeP43793
  · exact FacP8.primeP15210707
  · exact FacP23.primeP971363672537809293439

private theorem hprime_4042 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41047, 1), (2149973524633061, 1), (9244706970278501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP41047
  · exact FacP19.primeP2149973524633061
  · exact FacP19.primeP9244706970278501

private theorem hprime_4043 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (349, 1), (34883554333564332917060517715501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP349
  · exact FacP29.primeP34883554333564332917060517715501

private theorem hprime_4044 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (74293, 1), (1325300660311582055352825419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP3.primeP74293
  · exact FacP27.primeP1325300660311582055352825419

private theorem hprime_4045 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (29, 1), (7511597, 1), (748720092473587620591934093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP7.primeP7511597
  · exact FacP27.primeP748720092473587620591934093

private theorem hprime_4046 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (59, 1), (103, 2), (426062449749471078996308703307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP59
  · exact FacP0.primeP103
  · exact FacP28.primeP426062449749471078996308703307

private theorem hprime_4047 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (397, 1), (2053999577224057761580556236340881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP397
  · exact FacP30.primeP2053999577224057761580556236340881

private theorem hprime_4048 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5039, 1), (2660447891, 1), (276366234301949618067391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5039
  · exact FacP12.primeP2660447891
  · exact FacP25.primeP276366234301949618067391

private theorem hprime_4049 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (17, 1), (19, 1), (23, 1), (12179051, 1), (31667269, 1), (261806782557350047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP8.primeP12179051
  · exact FacP9.primeP31667269
  · exact FacP21.primeP261806782557350047

private theorem hprime_4050 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (19207, 1), (319663618523477112473948323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP1.primeP19207
  · exact FacP27.primeP319663618523477112473948323

private theorem hprime_4051 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (302624967468942897615377571334171633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP302624967468942897615377571334171633

private theorem hprime_4052 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (47, 1), (291111533, 1), (57695694954472177647419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP47
  · exact FacP10.primeP291111533
  · exact FacP24.primeP57695694954472177647419

private theorem hprime_4053 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53192492060410583905834139984520973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP53192492060410583905834139984520973

private theorem hprime_4054 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (549169, 1), (12170333200326097852772795696881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP549169
  · exact FacP29.primeP12170333200326097852772795696881

private theorem hprime_4055 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8263510980840404634769548641431811021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP8263510980840404634769548641431811021

private theorem hprime_4056 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (349, 1), (243073, 1), (124245743, 1), (550547009, 1), (10802040049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP349
  · exact FacP4.primeP243073
  · exact FacP10.primeP124245743
  · exact FacP11.primeP550547009
  · exact FacP13.primeP10802040049

private theorem hprime_4057 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (128561928823583, 1), (408076258701515394671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP128561928823583
  · exact FacP23.primeP408076258701515394671

private theorem hprime_4058 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (10091, 1), (90019, 1), (121181, 1), (184013245477, 1), (407893691903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP10091
  · exact FacP3.primeP90019
  · exact FacP3.primeP121181
  · exact FacP14.primeP184013245477
  · exact FacP15.primeP407893691903

private theorem hprime_4059 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (227, 1), (4283, 1), (36629, 1), (212039, 1), (2915684820593621431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP227
  · exact FacP0.primeP4283
  · exact FacP2.primeP36629
  · exact FacP4.primeP212039
  · exact FacP21.primeP2915684820593621431

private theorem hprime_4060 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8261430474543397401551222736234341851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP8261430474543397401551222736234341851

private theorem hprime_4061 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (10169630352185501, 1), (16019113406432123311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP19.primeP10169630352185501
  · exact FacP22.primeP16019113406432123311

private theorem hprime_4062 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (60689, 1), (253580329, 1), (3457787308197527087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP2.primeP60689
  · exact FacP10.primeP253580329
  · exact FacP21.primeP3457787308197527087

private theorem hprime_4063 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53, 1), (996227093, 1), (4431140404677337732647907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP11.primeP996227093
  · exact FacP26.primeP4431140404677337732647907

private theorem hprime_4064 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (167, 1), (12771431, 1), (3780879582850811272524689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP0.primeP167
  · exact FacP8.primeP12771431
  · exact FacP25.primeP3780879582850811272524689

private theorem hprime_4065 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (337, 1), (24809, 1), (253272889102625926106007514567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP337
  · exact FacP1.primeP24809
  · exact FacP28.primeP253272889102625926106007514567

private theorem hprime_4066 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (479291740216651, 1), (1698961390724172023539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP479291740216651
  · exact FacP23.primeP1698961390724172023539

private theorem hprime_4067 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1111046204687, 1), (146577348949937951812409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP1111046204687
  · exact FacP25.primeP146577348949937951812409

private theorem hprime_4068 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6329, 1), (29613127, 1), (22782665309, 1), (1934194356176101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP6329
  · exact FacP9.primeP29613127
  · exact FacP13.primeP22782665309
  · exact FacP19.primeP1934194356176101

private theorem hprime_4069 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (23203, 1), (7017501327318160766214512951123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP23203
  · exact FacP29.primeP7017501327318160766214512951123

private theorem hprime_4070 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (337, 1), (78438439, 1), (1211930501608045305520859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP337
  · exact FacP9.primeP78438439
  · exact FacP25.primeP1211930501608045305520859

private theorem hprime_4071 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (882842777, 1), (22485326438866985128800847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP11.primeP882842777
  · exact FacP26.primeP22485326438866985128800847

private theorem hprime_4072 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (67, 1), (1471, 1), (91961, 1), (21311077, 1), (842724049443931829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP1471
  · exact FacP3.primeP91961
  · exact FacP8.primeP21311077
  · exact FacP21.primeP842724049443931829

private theorem hprime_4073 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (7054641214079, 1), (9215397841729467759971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP16.primeP7054641214079
  · exact FacP24.primeP9215397841729467759971

private theorem hprime_4074 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (35381863393439157200893391817360961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP35381863393439157200893391817360961

private theorem hprime_4075 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (3089, 1), (1892507, 1), (2669683558664642791695227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3089
  · exact FacP6.primeP1892507
  · exact FacP25.primeP2669683558664642791695227

private theorem hprime_4076 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (37, 1), (1176979763232164466424538357474947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP37
  · exact FacP30.primeP1176979763232164466424538357474947

private theorem hprime_4077 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23981, 1), (344238794348819976588438191141561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP23981
  · exact FacP29.primeP344238794348819976588438191141561

private theorem hprime_4078 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (1931, 1), (5837719, 1), (1110186761245299913316507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP1931
  · exact FacP7.primeP5837719
  · exact FacP25.primeP1110186761245299913316507

private theorem hprime_4079 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (823, 1), (4523, 1), (786763, 1), (946133, 1), (6403451, 1), (580266787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP823
  · exact FacP0.primeP4523
  · exact FacP5.primeP786763
  · exact FacP5.primeP946133
  · exact FacP7.primeP6403451
  · exact FacP11.primeP580266787

private theorem hprime_4080 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (59, 1), (61, 1), (7673, 1), (534582907452104542386356471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP59
  · exact FacP0.primeP61
  · exact FacP0.primeP7673
  · exact FacP27.primeP534582907452104542386356471

private theorem hprime_4081 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (239, 1), (1324160475003189361898735613743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP239
  · exact FacP28.primeP1324160475003189361898735613743

private theorem hprime_4082 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1231, 1), (121617472017941, 1), (3572380834684380907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1231
  · exact FacP18.primeP121617472017941
  · exact FacP21.primeP3572380834684380907

private theorem hprime_4083 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (71, 1), (1019, 1), (932051, 1), (52386944089, 1), (7937210110493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP71
  · exact FacP0.primeP1019
  · exact FacP5.primeP932051
  · exact FacP14.primeP52386944089
  · exact FacP16.primeP7937210110493

private theorem hprime_4084 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1171, 1), (23934809, 1), (889402589, 1), (84903168909192091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1171
  · exact FacP8.primeP23934809
  · exact FacP11.primeP889402589
  · exact FacP20.primeP84903168909192091

private theorem hprime_4085 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (10771, 1), (133877, 1), (31011663467, 1), (343025044896041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP10771
  · exact FacP3.primeP133877
  · exact FacP13.primeP31011663467
  · exact FacP18.primeP343025044896041

private theorem hprime_4086 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (22500397304471, 1), (36131342129545562771173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP17.primeP22500397304471
  · exact FacP24.primeP36131342129545562771173

private theorem hprime_4087 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (907, 1), (3191, 1), (164503, 1), (173573, 1), (1325659, 1), (426628474303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP907
  · exact FacP0.primeP3191
  · exact FacP4.primeP164503
  · exact FacP4.primeP173573
  · exact FacP6.primeP1325659
  · exact FacP15.primeP426628474303

private theorem hprime_4088 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (10134349, 1), (19020497, 1), (42798139122163727818783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP10134349
  · exact FacP8.primeP19020497
  · exact FacP24.primeP42798139122163727818783

private theorem hprime_4089 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (97, 1), (331, 1), (2371, 1), (340541, 1), (566843203, 1), (1286381529761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP97
  · exact FacP0.primeP331
  · exact FacP0.primeP2371
  · exact FacP4.primeP340541
  · exact FacP11.primeP566843203
  · exact FacP15.primeP1286381529761

private theorem hprime_4090 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (812725640851678893113633526255272357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP812725640851678893113633526255272357

private theorem hprime_4091 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (719, 1), (558491897, 1), (119035600000352536889177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP719
  · exact FacP11.primeP558491897
  · exact FacP25.primeP119035600000352536889177

private theorem hprime_4092 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131893, 1), (1049234578081987281341732694719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP131893
  · exact FacP28.primeP1049234578081987281341732694719

private theorem hprime_4093 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 2), (18583, 1), (189017, 1), (2377569673, 1), (3417317792878487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP1.primeP18583
  · exact FacP4.primeP189017
  · exact FacP12.primeP2377569673
  · exact FacP19.primeP3417317792878487

private theorem hprime_4094 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (14937626413, 1), (34950741761926924789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP13.primeP14937626413
  · exact FacP22.primeP34950741761926924789

private theorem hprime_4095 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (571, 1), (16223, 1), (79858935860071003475614851623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP571
  · exact FacP1.primeP16223
  · exact FacP28.primeP79858935860071003475614851623

private theorem hprime_4096 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3070850500405627430354310611381999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3070850500405627430354310611381999

private theorem hprime_4097 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (127, 1), (5711, 1), (139109053, 1), (1339813896614959508593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP0.primeP127
  · exact FacP0.primeP5711
  · exact FacP10.primeP139109053
  · exact FacP23.primeP1339813896614959508593

private theorem hprime_4098 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (347, 1), (474289, 1), (232304804107, 1), (1118184403274501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP347
  · exact FacP5.primeP474289
  · exact FacP14.primeP232304804107
  · exact FacP18.primeP1118184403274501

private theorem hprime_4099 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (575916419029746915845382467080463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP575916419029746915845382467080463

private theorem hprime_4100 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7759, 1), (25141331, 1), (4163516359729352255472113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7759
  · exact FacP8.primeP25141331
  · exact FacP25.primeP4163516359729352255472113

private theorem hprime_4101 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (812156654684908604209910472553014863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP812156654684908604209910472553014863

private theorem hprime_4102 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1223, 1), (19463, 1), (128437, 1), (405893, 1), (2980279951822181579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1223
  · exact FacP1.primeP19463
  · exact FacP3.primeP128437
  · exact FacP5.primeP405893
  · exact FacP21.primeP2980279951822181579

private theorem hprime_4103 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (379, 1), (188861, 1), (36036799, 1), (22924773841298527001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP0.primeP379
  · exact FacP4.primeP188861
  · exact FacP9.primeP36036799
  · exact FacP22.primeP22924773841298527001

private theorem hprime_4104 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (149, 1), (63389, 1), (3486781, 1), (107317781317, 1), (2332478745437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP149
  · exact FacP2.primeP63389
  · exact FacP7.primeP3486781
  · exact FacP14.primeP107317781317
  · exact FacP16.primeP2332478745437

private theorem hprime_4105 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (317, 1), (326251, 1), (19725946955801, 1), (68480896970957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP317
  · exact FacP4.primeP326251
  · exact FacP17.primeP19725946955801
  · exact FacP17.primeP68480896970957

private theorem hprime_4106 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (42723703051549120364233579880690687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP30.primeP42723703051549120364233579880690687

private theorem hprime_4107 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (13, 1), (2660844446387, 1), (3053974784475587038021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP16.primeP2660844446387
  · exact FacP24.primeP3053974784475587038021

private theorem hprime_4108 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (59, 1), (276263872177, 1), (1345774227096336927713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP59
  · exact FacP15.primeP276263872177
  · exact FacP23.primeP1345774227096336927713

private theorem hprime_4109 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (686439979, 1), (2591750783, 1), (456107569378568567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP686439979
  · exact FacP12.primeP2591750783
  · exact FacP21.primeP456107569378568567

private theorem hprime_4110 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (83, 1), (185796216263494473541605882960979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP29.primeP185796216263494473541605882960979

private theorem hprime_4111 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (197, 1), (11069, 1), (135283, 1), (1948561421, 1), (14334587236916917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP1.primeP11069
  · exact FacP3.primeP135283
  · exact FacP12.primeP1948561421
  · exact FacP19.primeP14334587236916917

private theorem hprime_4112 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (71, 1), (773, 1), (18104909, 1), (48023027545269497131027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP773
  · exact FacP8.primeP18104909
  · exact FacP24.primeP48023027545269497131027

private theorem hprime_4113 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (1288513, 1), (13394653675104272636053097689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP6.primeP1288513
  · exact FacP27.primeP13394653675104272636053097689

private theorem hprime_4114 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (811, 1), (16931, 1), (1417232458129, 1), (423314420653826417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP811
  · exact FacP1.primeP16931
  · exact FacP15.primeP1417232458129
  · exact FacP21.primeP423314420653826417

private theorem hprime_4115 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (63803, 1), (1040861153, 1), (12212702421052678192051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP63803
  · exact FacP11.primeP1040861153
  · exact FacP24.primeP12212702421052678192051

private theorem hprime_4116 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (139, 1), (173, 1), (2495326957, 1), (696223830775093711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP139
  · exact FacP0.primeP173
  · exact FacP12.primeP2495326957
  · exact FacP21.primeP696223830775093711

private theorem hprime_4117 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (126467284301140445435992619043700037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP126467284301140445435992619043700037

private theorem hprime_4118 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (14389, 1), (56358195116489670930385532287397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP14389
  · exact FacP29.primeP56358195116489670930385532287397

private theorem hprime_4119 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (163, 1), (3877, 1), (7051436773, 1), (21090822271406891161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP163
  · exact FacP0.primeP3877
  · exact FacP12.primeP7051436773
  · exact FacP22.primeP21090822271406891161

private theorem hprime_4120 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (327443, 1), (1036831, 1), (477688741790360075587501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP327443
  · exact FacP6.primeP1036831
  · exact FacP25.primeP477688741790360075587501

private theorem hprime_4121 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (367, 1), (747277, 1), (2310090343848517615472485631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP367
  · exact FacP5.primeP747277
  · exact FacP27.primeP2310090343848517615472485631

private theorem hprime_4122 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (270973, 1), (20816129, 1), (143724635634109869438871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP270973
  · exact FacP8.primeP20816129
  · exact FacP25.primeP143724635634109869438871

private theorem hprime_4123 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (1471, 1), (42390855635287384391033120681413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP1471
  · exact FacP29.primeP42390855635287384391033120681413

private theorem hprime_4124 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (71, 1), (2283036487990286723183046211468921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP30.primeP2283036487990286723183046211468921

private theorem hprime_4125 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (3666463943605153299835349739882157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP3666463943605153299835349739882157

private theorem hprime_4126 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5869, 1), (1402680335636757348481641980428859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5869
  · exact FacP30.primeP1402680335636757348481641980428859

private theorem hprime_4127 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1851329, 1), (437606305457584261035517388963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1851329
  · exact FacP28.primeP437606305457584261035517388963

private theorem hprime_4128 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (74779, 1), (204407651451894036443814419299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP3.primeP74779
  · exact FacP28.primeP204407651451894036443814419299

private theorem hprime_4129 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 2), (167, 1), (1201, 1), (1993, 1), (4513, 1), (113123, 1), (18259978164897943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP167
  · exact FacP0.primeP1201
  · exact FacP0.primeP1993
  · exact FacP0.primeP4513
  · exact FacP3.primeP113123
  · exact FacP20.primeP18259978164897943

private theorem hprime_4130 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (534495115467552551989944700286637743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP534495115467552551989944700286637743

private theorem hprime_4131 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2647832527, 1), (112488905677, 1), (349692457177871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP2647832527
  · exact FacP14.primeP112488905677
  · exact FacP18.primeP349692457177871

private theorem hprime_4132 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (194423104995162920501364080674743499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP30.primeP194423104995162920501364080674743499

private theorem hprime_4133 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (1097, 1), (10712438760581, 1), (2723380155813865349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP1097
  · exact FacP16.primeP10712438760581
  · exact FacP21.primeP2723380155813865349

private theorem hprime_4134 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (283, 1), (4951, 1), (9209, 1), (366443491, 1), (171303720251077087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP0.primeP4951
  · exact FacP0.primeP9209
  · exact FacP10.primeP366443491
  · exact FacP20.primeP171303720251077087

private theorem hprime_4135 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7699, 1), (3477631, 1), (386871297871, 1), (794564077151599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP7699
  · exact FacP7.primeP3477631
  · exact FacP15.primeP386871297871
  · exact FacP18.primeP794564077151599

private theorem hprime_4136 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (10433, 1), (15373, 1), (9086983, 1), (685185387871871401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP1.primeP10433
  · exact FacP1.primeP15373
  · exact FacP8.primeP9086983
  · exact FacP21.primeP685185387871871401

private theorem hprime_4137 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (47, 1), (1997, 1), (230959, 1), (65280059689489504479407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP47
  · exact FacP0.primeP1997
  · exact FacP4.primeP230959
  · exact FacP24.primeP65280059689489504479407

private theorem hprime_4138 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (554347, 1), (2010212721947, 1), (145339907680882769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP554347
  · exact FacP16.primeP2010212721947
  · exact FacP20.primeP145339907680882769

private theorem hprime_4139 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1987, 1), (93601, 1), (119993131, 1), (7256067577065771131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1987
  · exact FacP3.primeP93601
  · exact FacP10.primeP119993131
  · exact FacP22.primeP7256067577065771131

private theorem hprime_4140 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (47, 1), (1528540480286511717345617518757743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP47
  · exact FacP30.primeP1528540480286511717345617518757743

private theorem hprime_4141 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (200499513459737, 1), (4557023815297999387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP18.primeP200499513459737
  · exact FacP22.primeP4557023815297999387

private theorem hprime_4142 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12037, 1), (29717600964254554913687245503613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12037
  · exact FacP29.primeP29717600964254554913687245503613

private theorem hprime_4143 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1439, 1), (39080154453299591704652647353829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1439
  · exact FacP29.primeP39080154453299591704652647353829

private theorem hprime_4144 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (107, 1), (150379889117, 1), (14531083118160729031673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP107
  · exact FacP14.primeP150379889117
  · exact FacP24.primeP14531083118160729031673

private theorem hprime_4145 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1613, 1), (170603, 1), (1294231, 1), (1971111227, 1), (1153082920039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1613
  · exact FacP4.primeP170603
  · exact FacP6.primeP1294231
  · exact FacP12.primeP1971111227
  · exact FacP15.primeP1153082920039

private theorem hprime_4146 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (29, 1), (211, 1), (577, 1), (599, 1), (2856773321, 1), (20575238929095679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP211
  · exact FacP0.primeP577
  · exact FacP0.primeP599
  · exact FacP12.primeP2856773321
  · exact FacP20.primeP20575238929095679

private theorem hprime_4147 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (1367, 1), (927187, 1), (2177933209141952702464961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP0.primeP1367
  · exact FacP5.primeP927187
  · exact FacP25.primeP2177933209141952702464961

private theorem hprime_4148 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (80094631711, 1), (653580414383959835370397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP80094631711
  · exact FacP25.primeP653580414383959835370397

private theorem hprime_4149 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 2), (23, 1), (709, 1), (29579269451, 1), (106881857872542231077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP709
  · exact FacP13.primeP29579269451
  · exact FacP23.primeP106881857872542231077

private theorem hprime_4150 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4576193, 1), (64159446187, 1), (2755912490694539719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP4576193
  · exact FacP14.primeP64159446187
  · exact FacP21.primeP2755912490694539719

private theorem hprime_4151 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (89, 1), (67429, 1), (170462443, 1), (44790847068698123137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP3.primeP67429
  · exact FacP10.primeP170462443
  · exact FacP22.primeP44790847068698123137

private theorem hprime_4152 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (52342819607824255516009331597107661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP52342819607824255516009331597107661

private theorem hprime_4153 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (9349746567089353, 1), (1632608621857684451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP19.primeP9349746567089353
  · exact FacP21.primeP1632608621857684451

private theorem hprime_4154 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (192341, 1), (7071015313, 1), (159686606658654192707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP4.primeP192341
  · exact FacP12.primeP7071015313
  · exact FacP23.primeP159686606658654192707

private theorem hprime_4155 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (101, 1), (1321, 1), (1439, 1), (15506723, 1), (29754313, 1), (1826494354277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP0.primeP1321
  · exact FacP0.primeP1439
  · exact FacP8.primeP15506723
  · exact FacP9.primeP29754313
  · exact FacP16.primeP1826494354277

private theorem hprime_4156 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8223611025706675439239868203166623757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP8223611025706675439239868203166623757

private theorem hprime_4157 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (101, 1), (1601693182224314831910791646436123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP30.primeP1601693182224314831910791646436123

private theorem hprime_4158 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (9851, 1), (9516843150203, 1), (128759453207760763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP1.primeP9851
  · exact FacP16.primeP9516843150203
  · exact FacP20.primeP128759453207760763

private theorem hprime_4159 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (197, 1), (199, 1), (11171, 1), (39098107, 1), (10186910050206691337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP0.primeP199
  · exact FacP1.primeP11171
  · exact FacP9.primeP39098107
  · exact FacP22.primeP10186910050206691337

private theorem hprime_4160 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (20287, 1), (249402641, 1), (10722281211560639939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP1.primeP20287
  · exact FacP10.primeP249402641
  · exact FacP22.primeP10722281211560639939

private theorem hprime_4161 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (1931, 1), (175349, 1), (1277949730535105444694836767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP1931
  · exact FacP4.primeP175349
  · exact FacP27.primeP1277949730535105444694836767

private theorem hprime_4162 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (79, 1), (431, 1), (157307, 1), (8677043, 1), (559114261, 1), (841034093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP79
  · exact FacP0.primeP431
  · exact FacP3.primeP157307
  · exact FacP8.primeP8677043
  · exact FacP11.primeP559114261
  · exact FacP11.primeP841034093

private theorem hprime_4163 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (229, 1), (587, 1), (66400255249, 1), (3623616226085051737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP229
  · exact FacP0.primeP587
  · exact FacP14.primeP66400255249
  · exact FacP21.primeP3623616226085051737

private theorem hprime_4164 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (163, 1), (193, 1), (7983131712341, 1), (32735034650210347087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP163
  · exact FacP0.primeP193
  · exact FacP16.primeP7983131712341
  · exact FacP22.primeP32735034650210347087

private theorem hprime_4165 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (1723, 1), (33394798537151, 1), (1080908775343118363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP1723
  · exact FacP17.primeP33394798537151
  · exact FacP21.primeP1080908775343118363

private theorem hprime_4166 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (421, 1), (5107391, 1), (140345435636990926621056523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP421
  · exact FacP7.primeP5107391
  · exact FacP26.primeP140345435636990926621056523

private theorem hprime_4167 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (19, 1), (23, 1), (2101413788414405575035024721871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP28.primeP2101413788414405575035024721871

private theorem hprime_4168 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (199, 1), (4061610063311164533921193438716953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP199
  · exact FacP30.primeP4061610063311164533921193438716953

private theorem hprime_4169 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (389, 1), (2879, 1), (33637, 1), (46933, 1), (29596086543497945993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP389
  · exact FacP0.primeP2879
  · exact FacP2.primeP33637
  · exact FacP2.primeP46933
  · exact FacP22.primeP29596086543497945993

private theorem hprime_4170 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (149, 1), (6128209729, 1), (119933324207191172921543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP0.primeP149
  · exact FacP12.primeP6128209729
  · exact FacP25.primeP119933324207191172921543

private theorem hprime_4171 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 2), (43, 1), (641, 1), (971, 1), (6217, 1), (34114877, 1), (95234905255471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP641
  · exact FacP0.primeP971
  · exact FacP0.primeP6217
  · exact FacP9.primeP34114877
  · exact FacP17.primeP95234905255471

private theorem hprime_4172 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (47, 1), (79507031, 1), (7540411993, 1), (26194194037336447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP9.primeP79507031
  · exact FacP12.primeP7540411993
  · exact FacP20.primeP26194194037336447

private theorem hprime_4173 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (1987, 1), (38260769, 1), (4046419191158932631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP1987
  · exact FacP9.primeP38260769
  · exact FacP21.primeP4046419191158932631

private theorem hprime_4174 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (97, 1), (8677, 1), (9817, 1), (69067, 1), (2256227, 1), (125513839791727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP0.primeP8677
  · exact FacP1.primeP9817
  · exact FacP3.primeP69067
  · exact FacP6.primeP2256227
  · exact FacP18.primeP125513839791727

private theorem hprime_4175 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (89, 1), (298811524309643, 1), (646407445503963497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP89
  · exact FacP18.primeP298811524309643
  · exact FacP21.primeP646407445503963497

private theorem hprime_4176 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (50233871, 1), (77705977, 1), (8194744941439614013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP9.primeP50233871
  · exact FacP9.primeP77705977
  · exact FacP22.primeP8194744941439614013

private theorem hprime_4177 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (1523, 1), (1905257, 1), (2009911, 1), (7704807571689431513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP1523
  · exact FacP6.primeP1905257
  · exact FacP6.primeP2009911
  · exact FacP22.primeP7704807571689431513

private theorem hprime_4178 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (318085907, 1), (983737481, 1), (240865083505814059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP10.primeP318085907
  · exact FacP11.primeP983737481
  · exact FacP20.primeP240865083505814059

private theorem hprime_4179 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1303, 1), (8714158875421, 1), (4607449308407646637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1303
  · exact FacP16.primeP8714158875421
  · exact FacP22.primeP4607449308407646637

private theorem hprime_4180 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (92831, 1), (486865439, 1), (17870813971218826585817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP92831
  · exact FacP11.primeP486865439
  · exact FacP24.primeP17870813971218826585817

private theorem hprime_4181 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (71, 1), (823, 1), (8161, 1), (985890824195923664958283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP71
  · exact FacP0.primeP823
  · exact FacP0.primeP8161
  · exact FacP25.primeP985890824195923664958283

private theorem hprime_4182 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (37, 1), (4599339861003153511911056548727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP37
  · exact FacP29.primeP4599339861003153511911056548727

private theorem hprime_4183 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (257, 1), (1241137349063, 1), (462610920411755930779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP257
  · exact FacP15.primeP1241137349063
  · exact FacP23.primeP462610920411755930779

private theorem hprime_4184 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (432297427607333381284206526757325839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP30.primeP432297427607333381284206526757325839

private theorem hprime_4185 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (883, 1), (2593, 1), (5197, 1), (13999, 1), (9012043, 1), (537836537143669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP883
  · exact FacP0.primeP2593
  · exact FacP0.primeP5197
  · exact FacP1.primeP13999
  · exact FacP8.primeP9012043
  · exact FacP18.primeP537836537143669

private theorem hprime_4186 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (37, 1), (94191749062973, 1), (13356611789614929013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP37
  · exact FacP17.primeP94191749062973
  · exact FacP22.primeP13356611789614929013

private theorem hprime_4187 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (859, 1), (939830980368270911931597043074223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP859
  · exact FacP30.primeP939830980368270911931597043074223

private theorem hprime_4188 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (5233, 1), (240571, 1), (60510883, 1), (6341529562120184143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP5233
  · exact FacP4.primeP240571
  · exact FacP9.primeP60510883
  · exact FacP22.primeP6341529562120184143

private theorem hprime_4189 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (41, 1), (12849409545889843, 1), (61290377235395417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP19.primeP12849409545889843
  · exact FacP20.primeP61290377235395417

private theorem hprime_4190 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (214033, 1), (113093377387009, 1), (33345545535202609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP214033
  · exact FacP18.primeP113093377387009
  · exact FacP20.primeP33345545535202609

private theorem hprime_4191 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (3301, 1), (90353, 1), (1020365250043, 1), (10737433676083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP3301
  · exact FacP3.primeP90353
  · exact FacP15.primeP1020365250043
  · exact FacP16.primeP10737433676083

private theorem hprime_4192 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (24291143, 1), (9135976013554588588993997707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP8.primeP24291143
  · exact FacP27.primeP9135976013554588588993997707

private theorem hprime_4193 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (159553, 1), (787333, 1), (16805495648020860456734039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP159553
  · exact FacP5.primeP787333
  · exact FacP26.primeP16805495648020860456734039

private theorem hprime_4194 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (14771, 1), (54627968892063481268344392233057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP14771
  · exact FacP29.primeP54627968892063481268344392233057

private theorem hprime_4195 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (31, 1), (5077, 1), (3835650938839, 1), (41852351861882591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP5077
  · exact FacP16.primeP3835650938839
  · exact FacP20.primeP41852351861882591

private theorem hprime_4196 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (25533163, 1), (444955564135475399048805859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP8.primeP25533163
  · exact FacP27.primeP444955564135475399048805859

private theorem hprime_4197 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (806504746527223724505462947344884337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP806504746527223724505462947344884337

private theorem hprime_4198 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9222865661, 1), (933431189819, 1), (428282268479309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP9222865661
  · exact FacP15.primeP933431189819
  · exact FacP18.primeP428282268479309

private theorem hprime_4199 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (97441, 1), (209173, 1), (3146215098233, 1), (127975692827327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP97441
  · exact FacP4.primeP209173
  · exact FacP16.primeP3146215098233
  · exact FacP18.primeP127975692827327

private theorem hprime_4200 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4049, 1), (6449, 1), (2497491829127, 1), (309926291970761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP4049
  · exact FacP0.primeP6449
  · exact FacP16.primeP2497491829127
  · exact FacP18.primeP309926291970761

private theorem hprime_4201 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (28463, 1), (1231676501035035746630663340791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP28463
  · exact FacP28.primeP1231676501035035746630663340791

private theorem hprime_4202 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (86165753, 1), (66645291035581, 1), (84051281754481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP9.primeP86165753
  · exact FacP17.primeP66645291035581
  · exact FacP17.primeP84051281754481

private theorem hprime_4203 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3102587155890749, 1), (2644548162350111954023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP3102587155890749
  · exact FacP23.primeP2644548162350111954023

private theorem hprime_4204 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (487, 1), (121682849120366746837753733042261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP487
  · exact FacP29.primeP121682849120366746837753733042261

private theorem hprime_4205 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (41, 1), (1627, 1), (11051927728045529099922895131863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP1627
  · exact FacP29.primeP11051927728045529099922895131863

private theorem hprime_4206 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (90492024529, 1), (346649860061, 1), (261535255281011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP90492024529
  · exact FacP15.primeP346649860061
  · exact FacP18.primeP261535255281011

private theorem hprime_4207 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (774773, 1), (1762703911, 1), (391050086790432116237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP774773
  · exact FacP11.primeP1762703911
  · exact FacP23.primeP391050086790432116237

private theorem hprime_4208 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (24697, 1), (63383629, 1), (4266731530059176844622837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP24697
  · exact FacP9.primeP63383629
  · exact FacP25.primeP4266731530059176844622837

private theorem hprime_4209 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131, 1), (337, 1), (1184163955280377438596697123687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP0.primeP337
  · exact FacP28.primeP1184163955280377438596697123687

private theorem hprime_4210 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (208008319, 1), (1359768800382900826279518373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP10.primeP208008319
  · exact FacP27.primeP1359768800382900826279518373

private theorem hprime_4211 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (48442453, 1), (3973588805951, 1), (837183670776767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP48442453
  · exact FacP16.primeP3973588805951
  · exact FacP18.primeP837183670776767

private theorem hprime_4212 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1873661129, 1), (1740272449327, 1), (5902908477229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP1873661129
  · exact FacP15.primeP1740272449327
  · exact FacP16.primeP5902908477229

private theorem hprime_4213 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (142559, 1), (25851512853369217811111651162641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP142559
  · exact FacP29.primeP25851512853369217811111651162641

private theorem hprime_4214 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (211, 1), (2403806833, 1), (112013518469, 1), (1277459132111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP0.primeP211
  · exact FacP12.primeP2403806833
  · exact FacP14.primeP112013518469
  · exact FacP15.primeP1277459132111

private theorem hprime_4215 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (179, 1), (3833, 1), (4406431, 1), (292401584021625411207353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP179
  · exact FacP0.primeP3833
  · exact FacP7.primeP4406431
  · exact FacP25.primeP292401584021625411207353

private theorem hprime_4216 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (479, 1), (1681641389584887043486973739554341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP479
  · exact FacP30.primeP1681641389584887043486973739554341

private theorem hprime_4217 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (3581, 1), (17300095327709787101110968948173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP3581
  · exact FacP29.primeP17300095327709787101110968948173

private theorem hprime_4218 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (161068872316441200985048194195428059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP161068872316441200985048194195428059

private theorem hprime_4219 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (263, 1), (449, 1), (9730393, 1), (21006581647, 1), (166567823677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP263
  · exact FacP0.primeP449
  · exact FacP8.primeP9730393
  · exact FacP13.primeP21006581647
  · exact FacP14.primeP166567823677

private theorem hprime_4220 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (43, 1), (3169, 1), (3527, 1), (47317, 1), (4138105379, 1), (91520418343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP43
  · exact FacP0.primeP3169
  · exact FacP0.primeP3527
  · exact FacP2.primeP47317
  · exact FacP12.primeP4138105379
  · exact FacP14.primeP91520418343

private theorem hprime_4221 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (4933, 1), (126845947, 1), (113178320389, 1), (2548822629329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP4933
  · exact FacP10.primeP126845947
  · exact FacP14.primeP113178320389
  · exact FacP16.primeP2548822629329

private theorem hprime_4222 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (16394921, 1), (106203793, 1), (341950010352439382513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP16394921
  · exact FacP9.primeP106203793
  · exact FacP23.primeP341950010352439382513

private theorem hprime_4223 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2153, 1), (15907, 1), (135277, 1), (180189277, 1), (4412966366808851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2153
  · exact FacP1.primeP15907
  · exact FacP3.primeP135277
  · exact FacP10.primeP180189277
  · exact FacP19.primeP4412966366808851

private theorem hprime_4224 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (3105863, 1), (87063168557, 1), (30689473613222617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP7.primeP3105863
  · exact FacP14.primeP87063168557
  · exact FacP20.primeP30689473613222617

private theorem hprime_4225 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (189848423, 1), (12757584899737, 1), (15866699214943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP189848423
  · exact FacP16.primeP12757584899737
  · exact FacP17.primeP15866699214943

private theorem hprime_4226 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4451, 1), (232363135584211, 1), (7925224652544471227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4451
  · exact FacP18.primeP232363135584211
  · exact FacP22.primeP7925224652544471227

private theorem hprime_4227 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (89, 1), (23873, 1), (1064153, 1), (35740902133, 1), (6512057824777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP1.primeP23873
  · exact FacP6.primeP1064153
  · exact FacP13.primeP35740902133
  · exact FacP16.primeP6512057824777

private theorem hprime_4228 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (263, 1), (48947111, 1), (64843633127042280919841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP263
  · exact FacP9.primeP48947111
  · exact FacP24.primeP64843633127042280919841

private theorem hprime_4229 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (167, 1), (5554065283042553, 1), (691415862301854581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP167
  · exact FacP19.primeP5554065283042553
  · exact FacP21.primeP691415862301854581

private theorem hprime_4230 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (340762021, 1), (4092238763, 1), (4494271481467379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP10.primeP340762021
  · exact FacP12.primeP4092238763
  · exact FacP19.primeP4494271481467379

private theorem hprime_4231 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (463581201344477, 1), (17677577417763212726743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP463581201344477
  · exact FacP24.primeP17677577417763212726743

private theorem hprime_4232 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (727, 1), (599939, 1), (1361021, 1), (66163474874666471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP727
  · exact FacP5.primeP599939
  · exact FacP6.primeP1361021
  · exact FacP20.primeP66163474874666471

private theorem hprime_4233 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 2), (463, 1), (1997, 1), (2161, 1), (2323421, 1), (2979107, 1), (42496921969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP463
  · exact FacP0.primeP1997
  · exact FacP0.primeP2161
  · exact FacP6.primeP2323421
  · exact FacP7.primeP2979107
  · exact FacP13.primeP42496921969

private theorem hprime_4234 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (42345381476965886454572517681919771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP30.primeP42345381476965886454572517681919771

private theorem hprime_4235 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (11503194193, 1), (712122005828710990944738523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP11503194193
  · exact FacP27.primeP712122005828710990944738523

private theorem hprime_4236 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (31, 1), (1274041, 1), (1949882338464767534778861797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP6.primeP1274041
  · exact FacP27.primeP1949882338464767534778861797

private theorem hprime_4237 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (42318422888364545327508845027518877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP30.primeP42318422888364545327508845027518877

private theorem hprime_4238 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (6109997, 1), (50532865523677, 1), (477012954339223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP6109997
  · exact FacP17.primeP50532865523677
  · exact FacP18.primeP477012954339223

private theorem hprime_4239 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (797, 1), (1657, 1), (450796348940945277254538420563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP797
  · exact FacP0.primeP1657
  · exact FacP28.primeP450796348940945277254538420563

private theorem hprime_4240 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (73, 1), (152297, 1), (208795021, 1), (1384653079, 1), (33217129229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP73
  · exact FacP3.primeP152297
  · exact FacP10.primeP208795021
  · exact FacP11.primeP1384653079
  · exact FacP13.primeP33217129229

private theorem hprime_4241 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (1093, 1), (339307, 1), (52870502659275174454825823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP1093
  · exact FacP4.primeP339307
  · exact FacP26.primeP52870502659275174454825823

private theorem hprime_4242 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (617, 1), (4754531, 1), (11495563, 1), (1548913024132614541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP617
  · exact FacP7.primeP4754531
  · exact FacP8.primeP11495563
  · exact FacP21.primeP1548913024132614541

private theorem hprime_4243 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (6247, 1), (128662328309708061990849339275707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP6247
  · exact FacP29.primeP128662328309708061990849339275707

private theorem hprime_4244 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (29, 1), (1283, 1), (7013, 1), (616041334468031810592460001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP1283
  · exact FacP0.primeP7013
  · exact FacP27.primeP616041334468031810592460001

private theorem hprime_4245 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (803672719003516101648392070944496067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP803672719003516101648392070944496067

private theorem hprime_4246 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (30467, 1), (179041, 1), (33140853679, 1), (75347140226459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP2.primeP30467
  · exact FacP4.primeP179041
  · exact FacP13.primeP33140853679
  · exact FacP17.primeP75347140226459

private theorem hprime_4247 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4009151, 1), (918192600707738718211686237139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP4009151
  · exact FacP28.primeP918192600707738718211686237139

private theorem hprime_4248 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (103, 1), (74481129820247, 1), (274800684242558162231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP17.primeP74481129820247
  · exact FacP23.primeP274800684242558162231

private theorem hprime_4249 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (739, 1), (189271, 1), (314839271, 1), (185905320057618716369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP739
  · exact FacP4.primeP189271
  · exact FacP10.primeP314839271
  · exact FacP23.primeP185905320057618716369

private theorem hprime_4250 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (117320834386926319, 1), (1369445482978734871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP20.primeP117320834386926319
  · exact FacP21.primeP1369445482978734871

private theorem hprime_4251 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47303, 1), (3197861265061472659282186878487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP47303
  · exact FacP29.primeP3197861265061472659282186878487

private theorem hprime_4252 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (29, 1), (179, 1), (1918769, 1), (3207796884961670792485307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP179
  · exact FacP6.primeP1918769
  · exact FacP25.primeP3207796884961670792485307

private theorem hprime_4253 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (593, 1), (1657, 1), (21265809359299, 1), (573563056893349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP593
  · exact FacP0.primeP1657
  · exact FacP17.primeP21265809359299
  · exact FacP18.primeP573563056893349

private theorem hprime_4254 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (389, 1), (401, 1), (7049236237, 1), (6783907472238299173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP389
  · exact FacP0.primeP401
  · exact FacP12.primeP7049236237
  · exact FacP22.primeP6783907472238299173

private theorem hprime_4255 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5323, 1), (1347161561, 1), (74428943751421146917039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5323
  · exact FacP11.primeP1347161561
  · exact FacP24.primeP74428943751421146917039

private theorem hprime_4256 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (823, 1), (9949, 1), (116993, 1), (12894926907574525795649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP823
  · exact FacP1.primeP9949
  · exact FacP3.primeP116993
  · exact FacP24.primeP12894926907574525795649

private theorem hprime_4257 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (31045657169, 1), (125510185901, 1), (30553475921861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP31045657169
  · exact FacP14.primeP125510185901
  · exact FacP17.primeP30553475921861

private theorem hprime_4258 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (193, 1), (2251, 1), (65088773, 1), (289368060096386036584969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP193
  · exact FacP0.primeP2251
  · exact FacP9.primeP65088773
  · exact FacP25.primeP289368060096386036584969

private theorem hprime_4259 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (49211727793, 1), (276516863080879274180381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP14.primeP49211727793
  · exact FacP25.primeP276516863080879274180381

private theorem hprime_4260 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (5584551211, 1), (28750159202404315812450563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP5584551211
  · exact FacP26.primeP28750159202404315812450563

private theorem hprime_4261 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (103, 1), (149, 1), (4073, 1), (130890347775077364952500358033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP0.primeP149
  · exact FacP0.primeP4073
  · exact FacP28.primeP130890347775077364952500358033

private theorem hprime_4262 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (4157, 1), (56929, 1), (907223, 1), (66185783, 1), (12710599091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP4157
  · exact FacP2.primeP56929
  · exact FacP5.primeP907223
  · exact FacP9.primeP66185783
  · exact FacP13.primeP12710599091

private theorem hprime_4263 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (149, 1), (150767, 1), (1146419, 1), (35031734057, 1), (2335760786999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP149
  · exact FacP3.primeP150767
  · exact FacP6.primeP1146419
  · exact FacP13.primeP35031734057
  · exact FacP16.primeP2335760786999

private theorem hprime_4264 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (73, 1), (633586091549, 1), (47773852336736208677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP73
  · exact FacP15.primeP633586091549
  · exact FacP22.primeP47773852336736208677

private theorem hprime_4265 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8167, 1), (32213, 1), (6499373, 1), (3820971137, 1), (1252041308197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP8167
  · exact FacP2.primeP32213
  · exact FacP7.primeP6499373
  · exact FacP12.primeP3820971137
  · exact FacP15.primeP1252041308197

private theorem hprime_4266 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (331, 1), (45919061, 1), (4558639837, 1), (53092497189639613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP331
  · exact FacP9.primeP45919061
  · exact FacP12.primeP4558639837
  · exact FacP20.primeP53092497189639613

private theorem hprime_4267 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (131, 1), (2699, 1), (48279658677143176938259900871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP131
  · exact FacP0.primeP2699
  · exact FacP28.primeP48279658677143176938259900871

private theorem hprime_4268 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (233, 1), (853, 1), (41928527065273, 1), (96263881667701261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP233
  · exact FacP0.primeP853
  · exact FacP17.primeP41928527065273
  · exact FacP20.primeP96263881667701261

private theorem hprime_4269 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (134521801, 1), (5962880459638538404641557389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP134521801
  · exact FacP27.primeP5962880459638538404641557389

private theorem hprime_4270 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (4021, 1), (17299, 1), (112461631127, 1), (127374794590789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP4021
  · exact FacP1.primeP17299
  · exact FacP14.primeP112461631127
  · exact FacP18.primeP127374794590789

private theorem hprime_4271 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (283, 1), (233007821, 1), (539083841, 1), (382419286038431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP283
  · exact FacP10.primeP233007821
  · exact FacP11.primeP539083841
  · exact FacP18.primeP382419286038431

private theorem hprime_4272 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (449, 1), (35671, 1), (131545688649440470231717672109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP449
  · exact FacP2.primeP35671
  · exact FacP28.primeP131545688649440470231717672109

private theorem hprime_4273 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (17, 1), (13370759, 1), (462293143158767926282285249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP8.primeP13370759
  · exact FacP27.primeP462293143158767926282285249

private theorem hprime_4274 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (727, 1), (1085753, 1), (221154518859849464257871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP727
  · exact FacP6.primeP1085753
  · exact FacP25.primeP221154518859849464257871

private theorem hprime_4275 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (3067, 1), (17021, 1), (17808323833, 1), (544132610507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP3067
  · exact FacP1.primeP17021
  · exact FacP13.primeP17808323833
  · exact FacP15.primeP544132610507

private theorem hprime_4276 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (1531, 1), (760166258218720289617338873211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1531
  · exact FacP28.primeP760166258218720289617338873211

private theorem hprime_4277 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (547, 1), (77118388861757465650588408807981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP547
  · exact FacP29.primeP77118388861757465650588408807981

private theorem hprime_4278 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2729, 1), (19061983, 1), (15406808314307884020426577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2729
  · exact FacP8.primeP19061983
  · exact FacP26.primeP15406808314307884020426577

private theorem hprime_4279 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (73, 1), (103, 1), (373, 1), (17377, 1), (1743601, 1), (375813900440754469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP73
  · exact FacP0.primeP103
  · exact FacP0.primeP373
  · exact FacP1.primeP17377
  · exact FacP6.primeP1743601
  · exact FacP21.primeP375813900440754469

private theorem hprime_4280 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (10303, 1), (142442677604651824459107510893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP10303
  · exact FacP28.primeP142442677604651824459107510893

private theorem hprime_4281 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (628568374851149286009208457717723621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP628568374851149286009208457717723621

private theorem hprime_4282 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (13, 1), (23, 1), (32562521, 1), (392964779, 1), (38529986685708647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP9.primeP32562521
  · exact FacP10.primeP392964779
  · exact FacP20.primeP38529986685708647

private theorem hprime_4283 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (1289, 1), (12107, 1), (166794268241, 1), (10517436490891487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1289
  · exact FacP1.primeP12107
  · exact FacP14.primeP166794268241
  · exact FacP19.primeP10517436490891487

private theorem hprime_4284 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (179, 1), (75550801, 1), (163334341041541232847079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP179
  · exact FacP9.primeP75550801
  · exact FacP25.primeP163334341041541232847079

private theorem hprime_4285 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1193, 1), (1739356429879, 1), (386056691769907021709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1193
  · exact FacP15.primeP1739356429879
  · exact FacP23.primeP386056691769907021709

private theorem hprime_4286 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (23, 1), (7271111, 1), (986998791288100762095313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP7271111
  · exact FacP25.primeP986998791288100762095313

private theorem hprime_4287 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (683, 1), (27539, 1), (42588923205591860821458461717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP683
  · exact FacP1.primeP27539
  · exact FacP28.primeP42588923205591860821458461717

private theorem hprime_4288 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8731661537, 1), (139496996948161313299340521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP8731661537
  · exact FacP26.primeP139496996948161313299340521

private theorem hprime_4289 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (778966271, 1), (612780883645094966229679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP11.primeP778966271
  · exact FacP25.primeP612780883645094966229679

private theorem hprime_4290 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (167, 1), (35537, 1), (134956983548451832613498403721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP2.primeP35537
  · exact FacP28.primeP134956983548451832613498403721

private theorem hprime_4291 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41038907182666676050993688884686917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP41038907182666676050993688884686917

private theorem hprime_4292 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (7204609, 1), (40866893, 1), (183193471, 1), (2567094569071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP7.primeP7204609
  · exact FacP9.primeP40866893
  · exact FacP10.primeP183193471
  · exact FacP16.primeP2567094569071

private theorem hprime_4293 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (71, 1), (1112516281, 1), (1116849272531, 1), (1815719319937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP11.primeP1112516281
  · exact FacP15.primeP1116849272531
  · exact FacP16.primeP1815719319937

private theorem hprime_4294 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (297601, 1), (254489557001959, 1), (10574126003234083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP297601
  · exact FacP18.primeP254489557001959
  · exact FacP19.primeP10574126003234083

private theorem hprime_4295 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (257639, 1), (85344841, 1), (114448739, 1), (29780879800781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP4.primeP257639
  · exact FacP9.primeP85344841
  · exact FacP10.primeP114448739
  · exact FacP17.primeP29780879800781

private theorem hprime_4296 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (233, 1), (480661, 1), (420535809659153934762146639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP233
  · exact FacP5.primeP480661
  · exact FacP27.primeP420535809659153934762146639

private theorem hprime_4297 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (57413, 1), (116288315809556539890344201181511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP57413
  · exact FacP29.primeP116288315809556539890344201181511

private theorem hprime_4298 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1013, 1), (5814371, 1), (206771856424835175182532121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1013
  · exact FacP7.primeP5814371
  · exact FacP26.primeP206771856424835175182532121

private theorem hprime_4299 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (127, 1), (707933, 1), (18833929, 1), (1318641133098466403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP127
  · exact FacP5.primeP707933
  · exact FacP8.primeP18833929
  · exact FacP21.primeP1318641133098466403

private theorem hprime_4300 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (27457, 1), (1166181307190446822500783770183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP27457
  · exact FacP28.primeP1166181307190446822500783770183

private theorem hprime_4301 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (380930424791198961794420591309449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP380930424791198961794420591309449

private theorem hprime_4302 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (67, 1), (38459, 1), (50416571977697984179018147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP67
  · exact FacP2.primeP38459
  · exact FacP26.primeP50416571977697984179018147

private theorem hprime_4303 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (132469, 1), (393772892754438948912533148827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP132469
  · exact FacP28.primeP393772892754438948912533148827

private theorem hprime_4304 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (47, 1), (22943, 1), (619677677, 1), (5533552663, 1), (43291062271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP1.primeP22943
  · exact FacP11.primeP619677677
  · exact FacP12.primeP5533552663
  · exact FacP14.primeP43291062271

private theorem hprime_4305 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (59, 1), (67, 1), (4493682423941, 1), (1456582138528397953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP67
  · exact FacP16.primeP4493682423941
  · exact FacP21.primeP1456582138528397953

private theorem hprime_4306 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (599, 1), (1895538739, 1), (704803984319210120164669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP599
  · exact FacP12.primeP1895538739
  · exact FacP25.primeP704803984319210120164669

private theorem hprime_4307 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (21245557, 1), (37663088823932540366714381771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP21245557
  · exact FacP28.primeP37663088823932540366714381771

private theorem hprime_4308 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (33453483383, 1), (56744878841601947367276457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP33453483383
  · exact FacP26.primeP56744878841601947367276457

private theorem hprime_4309 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (5819327, 1), (171125983012661138579090123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP7.primeP5819327
  · exact FacP26.primeP171125983012661138579090123

private theorem hprime_4310 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (79, 1), (3322607, 1), (49853884159, 1), (12228275113130519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP7.primeP3322607
  · exact FacP14.primeP49853884159
  · exact FacP19.primeP12228275113130519

private theorem hprime_4311 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (1721, 1), (390721, 1), (195030269933, 1), (4002035041116907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1721
  · exact FacP5.primeP390721
  · exact FacP14.primeP195030269933
  · exact FacP19.primeP4002035041116907

private theorem hprime_4312 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (16120882697, 1), (198857508608259057813007877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP16120882697
  · exact FacP26.primeP198857508608259057813007877

private theorem hprime_4313 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (677, 1), (35969, 1), (4678211, 1), (16265940923, 1), (17228322647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP677
  · exact FacP2.primeP35969
  · exact FacP7.primeP4678211
  · exact FacP13.primeP16265940923
  · exact FacP13.primeP17228322647

private theorem hprime_4314 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (533395925268030194287486025537296963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP533395925268030194287486025537296963

private theorem hprime_4315 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3613, 1), (16481, 1), (6461791725997596311756476037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3613
  · exact FacP1.primeP16481
  · exact FacP27.primeP6461791725997596311756476037

private theorem hprime_4316 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (139, 1), (247739, 1), (532006801, 1), (15266566373195714611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP139
  · exact FacP4.primeP247739
  · exact FacP11.primeP532006801
  · exact FacP22.primeP15266566373195714611

private theorem hprime_4317 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (607, 1), (107069, 1), (497309, 1), (3068851, 1), (44858335081699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP607
  · exact FacP3.primeP107069
  · exact FacP5.primeP497309
  · exact FacP7.primeP3068851
  · exact FacP17.primeP44858335081699

private theorem hprime_4318 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (191, 1), (577, 1), (122221183414489, 1), (605915728924131559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP191
  · exact FacP0.primeP577
  · exact FacP18.primeP122221183414489
  · exact FacP21.primeP605915728924131559

private theorem hprime_4319 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (14211405202613540872374750358559077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP14211405202613540872374750358559077

private theorem hprime_4320 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (17, 1), (103, 1), (191, 1), (214213, 1), (51700514819, 1), (2521823198129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP103
  · exact FacP0.primeP191
  · exact FacP4.primeP214213
  · exact FacP14.primeP51700514819
  · exact FacP16.primeP2521823198129

private theorem hprime_4321 : ∀ q e, (q, e) ∈ [(5, 1), (17, 1), (63727, 1), (193153, 1), (1356190683155576009771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP17
  · exact FacP2.primeP63727
  · exact FacP4.primeP193153
  · exact FacP23.primeP1356190683155576009771

private theorem hprime_4322 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (443, 1), (23893, 1), (18262849677660988114254559909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP443
  · exact FacP1.primeP23893
  · exact FacP27.primeP18262849677660988114254559909

private theorem hprime_4323 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (347990327, 1), (2974222799, 1), (7883066201737856861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP347990327
  · exact FacP12.primeP2974222799
  · exact FacP22.primeP7883066201737856861

private theorem hprime_4324 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37945514961763, 1), (21066174154812991349729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP17.primeP37945514961763
  · exact FacP24.primeP21066174154812991349729

private theorem hprime_4325 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1217388430447767466067242826082523201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP1217388430447767466067242826082523201

private theorem hprime_4326 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (109, 1), (44453, 1), (4165793147597978930386443491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP109
  · exact FacP2.primeP44453
  · exact FacP27.primeP4165793147597978930386443491

private theorem hprime_4327 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (131, 1), (1908323056182727, 1), (37614924704427601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP19.primeP1908323056182727
  · exact FacP20.primeP37614924704427601

private theorem hprime_4328 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (47, 1), (2200867, 1), (14932117, 1), (639957341, 1), (7082037881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP6.primeP2200867
  · exact FacP8.primeP14932117
  · exact FacP11.primeP639957341
  · exact FacP12.primeP7082037881

private theorem hprime_4329 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (931084277, 1), (788808425635853544029624773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP931084277
  · exact FacP27.primeP788808425635853544029624773

private theorem hprime_4330 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5413, 1), (38961759864367, 1), (38676680902044655273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5413
  · exact FacP17.primeP38961759864367
  · exact FacP22.primeP38676680902044655273

private theorem hprime_4331 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (839, 1), (853, 1), (207697683899, 1), (176692517435631437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP839
  · exact FacP0.primeP853
  · exact FacP14.primeP207697683899
  · exact FacP20.primeP176692517435631437

private theorem hprime_4332 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1050503, 1), (760400052962413552938353415211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1050503
  · exact FacP28.primeP760400052962413552938353415211

private theorem hprime_4333 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (138461, 1), (1153752761208374080691468330593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP138461
  · exact FacP28.primeP1153752761208374080691468330593

private theorem hprime_4334 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (138959, 1), (161900953, 1), (18303917656572447479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP3.primeP138959
  · exact FacP10.primeP161900953
  · exact FacP22.primeP18303917656572447479

private theorem hprime_4335 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (151, 1), (3518945489, 1), (2079953302340283521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP151
  · exact FacP12.primeP3518945489
  · exact FacP21.primeP2079953302340283521

private theorem hprime_4336 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (51481, 1), (813866984603, 1), (19059326941723671349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP51481
  · exact FacP15.primeP813866984603
  · exact FacP22.primeP19059326941723671349

private theorem hprime_4337 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (329969719, 1), (1803156001732466177754188443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP329969719
  · exact FacP27.primeP1803156001732466177754188443

private theorem hprime_4338 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (199103, 1), (544500653, 1), (75205819439544752006803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP199103
  · exact FacP11.primeP544500653
  · exact FacP24.primeP75205819439544752006803

private theorem hprime_4339 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (809, 1), (15053, 1), (115455834449, 1), (22716251140240393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP809
  · exact FacP1.primeP15053
  · exact FacP14.primeP115455834449
  · exact FacP20.primeP22716251140240393

private theorem hprime_4340 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (11353, 1), (282348083136687887791436305279559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP11353
  · exact FacP29.primeP282348083136687887791436305279559

private theorem hprime_4341 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (12097, 1), (134047, 1), (130681940159, 1), (198303766939283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP1.primeP12097
  · exact FacP3.primeP134047
  · exact FacP14.primeP130681940159
  · exact FacP18.primeP198303766939283

private theorem hprime_4342 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (11621, 1), (1675687191021423488484879347543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP1.primeP11621
  · exact FacP28.primeP1675687191021423488484879347543

private theorem hprime_4343 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (2725711, 1), (15064963, 1), (3888420338856573817967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP2725711
  · exact FacP8.primeP15064963
  · exact FacP24.primeP3888420338856573817967

private theorem hprime_4344 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (45337, 1), (243624421, 1), (23806979055852963990443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP2.primeP45337
  · exact FacP10.primeP243624421
  · exact FacP24.primeP23806979055852963990443

private theorem hprime_4345 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (29, 1), (938939, 1), (7805496781, 1), (163298987400377201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP5.primeP938939
  · exact FacP12.primeP7805496781
  · exact FacP20.primeP163298987400377201

private theorem hprime_4346 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (47, 1), (9127336951477015850649929507221361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP47
  · exact FacP30.primeP9127336951477015850649929507221361

private theorem hprime_4347 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (138497, 1), (520780497103997255363359271699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP3.primeP138497
  · exact FacP28.primeP520780497103997255363359271699

private theorem hprime_4348 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (257, 1), (62247707, 1), (1618453976318214379707023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP257
  · exact FacP9.primeP62247707
  · exact FacP25.primeP1618453976318214379707023

private theorem hprime_4349 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (470881867, 1), (477043439, 1), (273276629538210983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP11.primeP470881867
  · exact FacP11.primeP477043439
  · exact FacP21.primeP273276629538210983

private theorem hprime_4350 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (12111889, 1), (1819739501, 1), (2309332601, 1), (72098430403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP12111889
  · exact FacP12.primeP1819739501
  · exact FacP12.primeP2309332601
  · exact FacP14.primeP72098430403

private theorem hprime_4351 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (104051558582221320424336580742446521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP104051558582221320424336580742446521

private theorem hprime_4352 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (271, 1), (2069, 1), (950913454450547322419274495973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP271
  · exact FacP0.primeP2069
  · exact FacP28.primeP950913454450547322419274495973

private theorem hprime_4353 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (313, 1), (47819, 1), (53306875072483102610056811969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP313
  · exact FacP2.primeP47819
  · exact FacP28.primeP53306875072483102610056811969

private theorem hprime_4354 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (53, 1), (313, 1), (10267, 1), (527671, 1), (38390579, 1), (1393037448007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP313
  · exact FacP1.primeP10267
  · exact FacP5.primeP527671
  · exact FacP9.primeP38390579
  · exact FacP15.primeP1393037448007

private theorem hprime_4355 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (24391, 1), (334067173172208461419510905332359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP24391
  · exact FacP29.primeP334067173172208461419510905332359

private theorem hprime_4356 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (303049, 1), (205624981, 1), (12799935283783344935593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP303049
  · exact FacP10.primeP205624981
  · exact FacP24.primeP12799935283783344935593

private theorem hprime_4357 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (62711893257160828663825572942587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP29.primeP62711893257160828663825572942587

private theorem hprime_4358 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (47, 1), (953, 1), (3533, 1), (1587449, 1), (29629769242944775393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP953
  · exact FacP0.primeP3533
  · exact FacP6.primeP1587449
  · exact FacP22.primeP29629769242944775393

private theorem hprime_4359 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (2203, 1), (21293417846593950862145972520083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP2203
  · exact FacP29.primeP21293417846593950862145972520083

private theorem hprime_4360 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (281, 1), (953, 1), (105499, 1), (522603101, 1), (142424660631380203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP281
  · exact FacP0.primeP953
  · exact FacP3.primeP105499
  · exact FacP11.primeP522603101
  · exact FacP20.primeP142424660631380203

private theorem hprime_4361 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (59, 1), (4519, 1), (1754632799, 1), (41567760185245869671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP59
  · exact FacP0.primeP4519
  · exact FacP11.primeP1754632799
  · exact FacP22.primeP41567760185245869671

private theorem hprime_4362 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (409, 1), (946628760757, 1), (2280657348488262673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP409
  · exact FacP15.primeP946628760757
  · exact FacP21.primeP2280657348488262673

private theorem hprime_4363 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2503, 1), (3169, 1), (5591, 1), (262321, 1), (104576166030914776903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2503
  · exact FacP0.primeP3169
  · exact FacP0.primeP5591
  · exact FacP4.primeP262321
  · exact FacP23.primeP104576166030914776903

private theorem hprime_4364 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (665713, 1), (35189969, 1), (8500804619, 1), (40895656420103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP665713
  · exact FacP9.primeP35189969
  · exact FacP13.primeP8500804619
  · exact FacP17.primeP40895656420103

private theorem hprime_4365 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1341313, 1), (3508768189, 1), (1730271558518956568173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1341313
  · exact FacP12.primeP3508768189
  · exact FacP23.primeP1730271558518956568173

private theorem hprime_4366 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (797057188504304433300406411242152623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP797057188504304433300406411242152623

private theorem hprime_4367 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (34653493560903390488855324564511223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP34653493560903390488855324564511223

private theorem hprime_4368 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (659, 1), (30615920139601587612195611040373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP659
  · exact FacP29.primeP30615920139601587612195611040373

private theorem hprime_4369 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89317, 1), (67966709, 1), (20914251283, 1), (52571693643827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP89317
  · exact FacP9.primeP67966709
  · exact FacP13.primeP20914251283
  · exact FacP17.primeP52571693643827

private theorem hprime_4370 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (118078124921, 1), (1349732378119133590896737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP118078124921
  · exact FacP25.primeP1349732378119133590896737

private theorem hprime_4371 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (10389565251503, 1), (783515290157121335849341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP16.primeP10389565251503
  · exact FacP25.primeP783515290157121335849341

private theorem hprime_4372 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (79, 1), (181, 1), (6876097, 1), (529701358527624871205591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP0.primeP181
  · exact FacP7.primeP6876097
  · exact FacP25.primeP529701358527624871205591

private theorem hprime_4373 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (31858675503669240170275001045628947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP31858675503669240170275001045628947

private theorem hprime_4374 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (472777639, 1), (1527388381167234934782493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP472777639
  · exact FacP25.primeP1527388381167234934782493

private theorem hprime_4375 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (2699, 1), (1473529, 1), (22488329, 1), (468653085355634513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP2699
  · exact FacP6.primeP1473529
  · exact FacP8.primeP22488329
  · exact FacP21.primeP468653085355634513

private theorem hprime_4376 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (79, 1), (173, 1), (67181, 1), (262883, 1), (659845739048786346781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP173
  · exact FacP3.primeP67181
  · exact FacP4.primeP262883
  · exact FacP23.primeP659845739048786346781

private theorem hprime_4377 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (64617673055973749, 1), (12322100537273711641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP20.primeP64617673055973749
  · exact FacP22.primeP12322100537273711641

private theorem hprime_4378 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (245417, 1), (1772845891, 1), (5070744833661049589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP4.primeP245417
  · exact FacP11.primeP1772845891
  · exact FacP22.primeP5070744833661049589

private theorem hprime_4379 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (110501, 1), (3772572613, 1), (16010190842311165399903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP110501
  · exact FacP12.primeP3772572613
  · exact FacP24.primeP16010190842311165399903

private theorem hprime_4380 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (401809, 1), (23168221, 1), (56259210909177708093947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP401809
  · exact FacP8.primeP23168221
  · exact FacP24.primeP56259210909177708093947

private theorem hprime_4381 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (317, 1), (2940381989, 1), (8729825043312406110280627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP317
  · exact FacP12.primeP2940381989
  · exact FacP26.primeP8729825043312406110280627

private theorem hprime_4382 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (223, 1), (732827, 1), (7250627115426291654670133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP223
  · exact FacP5.primeP732827
  · exact FacP26.primeP7250627115426291654670133

private theorem hprime_4383 : ∀ q e, (q, e) ∈ [(5, 2), (23, 1), (1553, 1), (88169, 1), (46615213, 1), (7190439902538059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP1553
  · exact FacP3.primeP88169
  · exact FacP9.primeP46615213
  · exact FacP19.primeP7190439902538059

private theorem hprime_4384 : ∀ q e, (q, e) ∈ [(5, 1), (23, 2), (21207469, 1), (65383517371390879440725797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP8.primeP21207469
  · exact FacP26.primeP65383517371390879440725797

private theorem hprime_4385 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1039, 1), (22727, 1), (93251969, 1), (28692477221, 1), (33262711213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1039
  · exact FacP1.primeP22727
  · exact FacP9.primeP93251969
  · exact FacP13.primeP28692477221
  · exact FacP13.primeP33262711213

private theorem hprime_4386 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 2), (23, 1), (29, 1), (233, 1), (3671, 1), (2480035937273, 1), (15311654752061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP233
  · exact FacP0.primeP3671
  · exact FacP16.primeP2480035937273
  · exact FacP17.primeP15311654752061

private theorem hprime_4387 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (241, 1), (2237, 1), (24251, 1), (60617, 1), (1409399, 1), (142681949567579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP241
  · exact FacP0.primeP2237
  · exact FacP1.primeP24251
  · exact FacP2.primeP60617
  · exact FacP6.primeP1409399
  · exact FacP18.primeP142681949567579

private theorem hprime_4388 : ∀ q e, (q, e) ∈ [(7, 1), (23, 1), (151, 1), (50261, 1), (2002020707, 1), (15763775808082493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP151
  · exact FacP2.primeP50261
  · exact FacP12.primeP2002020707
  · exact FacP20.primeP15763775808082493

private theorem hprime_4389 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (256483, 1), (1089824739690841786063063298941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP256483
  · exact FacP28.primeP1089824739690841786063063298941

private theorem hprime_4390 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (733, 1), (1085706919988460273024432243575303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP733
  · exact FacP30.primeP1085706919988460273024432243575303

private theorem hprime_4391 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (74226371, 1), (6628180983328370023712527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP9.primeP74226371
  · exact FacP26.primeP6628180983328370023712527

private theorem hprime_4392 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (28209043, 1), (602839001, 1), (251695993917971833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP28209043
  · exact FacP11.primeP602839001
  · exact FacP21.primeP251695993917971833

private theorem hprime_4393 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (113662451239, 1), (1522647566901032225016661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP14.primeP113662451239
  · exact FacP25.primeP1522647566901032225016661

private theorem hprime_4394 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (61198603556020112312834835554499281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP30.primeP61198603556020112312834835554499281

private theorem hprime_4395 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (22409, 1), (8852008120226126413119310294319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP1.primeP22409
  · exact FacP29.primeP8852008120226126413119310294319

private theorem hprime_4396 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (3917, 1), (151751028589, 1), (267670415141438879749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3917
  · exact FacP14.primeP151751028589
  · exact FacP23.primeP267670415141438879749

private theorem hprime_4397 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (811, 1), (27967, 1), (1034419, 1), (788460605986410150427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP811
  · exact FacP1.primeP27967
  · exact FacP6.primeP1034419
  · exact FacP23.primeP788460605986410150427

private theorem hprime_4398 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3433, 1), (9182581, 1), (2289437159, 1), (50773661032711567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3433
  · exact FacP8.primeP9182581
  · exact FacP12.primeP2289437159
  · exact FacP20.primeP50773661032711567

private theorem hprime_4399 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61226782039, 1), (132812993658063771990404231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP61226782039
  · exact FacP26.primeP132812993658063771990404231

def facTablePart_10 : List BandCFacEntry := [
  { C := 125067215, D := 65691648, P := 91122825253, Q := 86742351360, lo := 631485, hi := 1262968, k := 18047142502165, N0 := 129879915961501680142917860102088909035, pe := [(5, 1), (7, 1), (895507, 1), (6937939, 1), (15231663431, 1), (39212737112327, 1)], hprime := hprime_4000, heq := rfl },
  { C := 125067215, D := 65691648, P := 34611415219, Q := 32947568640, lo := 631525, hi := 1263047, k := 6854460492355, N0 := 18738134878407724516412712409342490045, pe := [(5, 1), (7, 1), (19, 1), (191903, 1), (146832756307591993561696504091, 1)], hprime := hprime_4001, heq := rfl },
  { C := 125067215, D := 65691648, P := 670639091, Q := 638400000, lo := 631662, hi := 1263321, k := 132784898435, N0 := 7035020619576722295206967631101565, pe := [(5, 1), (7, 1), (19, 1), (61, 1), (139, 1), (1247668165503401556469360859, 1)], hprime := hprime_4002, heq := rfl },
  { C := 125067215, D := 65691648, P := 205211008591, Q := 195346065600, lo := 631723, hi := 1263443, k := 40627342773535, N0 := 658701959538494452820900797233885770465, pe := [(5, 1), (7, 1), (23, 1), (7229, 1), (113191769784828782761788620065297, 1)], hprime := hprime_4003, heq := rfl },
  { C := 125067215, D := 65691648, P := 91119380351, Q := 86739072000, lo := 631770, hi := 1263538, k := 18038316019535, N0 := 129870095823633546961542347098498060465, pe := [(5, 1), (7, 1), (23, 1), (229, 1), (16187, 1), (43522259245222519253384369531, 1)], hprime := hprime_4004, heq := rfl },
  { C := 125067215, D := 65691648, P := 25049075993, Q := 23844912000, lo := 631794, hi := 1263584, k := 4958622082505, N0 := 9814565238085984559632460131692157495, pe := [(5, 1), (7, 1), (13, 1), (1453, 1), (14845473538016811840046678916213, 1)], hprime := hprime_4005, heq := rfl },
  { C := 125067215, D := 65691648, P := 28546564757, Q := 27174268800, lo := 631974, hi := 1263945, k := 5649358823045, N0 := 12746629199955063598189618926821400955, pe := [(5, 1), (7, 2), (17, 2), (84878191896011, 1), (2120973809432923021, 1)], hprime := hprime_4006, heq := rfl },
  { C := 125067215, D := 65691648, P := 136157242801, Q := 129611865600, lo := 632008, hi := 1264013, k := 26944037148385, N0 := 289980732090029410085268183122616035615, pe := [(5, 1), (7, 1), (307, 1), (26987504149839870645441431654035927, 1)], hprime := hprime_4007, heq := rfl },
  { C := 125067215, D := 65691648, P := 68886169721, Q := 65574660480, lo := 632143, hi := 1264282, k := 13628920545065, N0 := 74225258684905099194390806079627346135, pe := [(5, 1), (7, 1), (19, 1), (16927547641897, 1), (6593803941037516087127, 1)], hprime := hprime_4008, heq := rfl },
  { C := 125067215, D := 65691648, P := 205173502529, Q := 195310362240, lo := 632330, hi := 1264656, k := 40580947656305, N0 := 658461200900513085340520268876629918095, pe := [(5, 1), (7, 1), (23, 1), (1567, 1), (37295094493, 1), (118098126947, 1), (118514255147, 1)], hprime := hprime_4009, heq := rfl },
  { C := 125067215, D := 65691648, P := 136146971563, Q := 129602088000, lo := 632387, hi := 1264771, k := 26925853440955, N0 := 289936983150442572775185854067774719045, pe := [(5, 1), (7, 1), (1955706587, 1), (4235765149723023979439185301, 1)], hprime := hprime_4010, heq := rfl },
  { C := 125067215, D := 65691648, P := 52342357547, Q := 49826145600, lo := 632436, hi := 1264870, k := 10350966375995, N0 := 42854280148163575711670083752741272005, pe := [(5, 1), (7, 2), (29, 1), (6031566523316477932676999824453381, 1)], hprime := hprime_4011, heq := rfl },
  { C := 125067215, D := 65691648, P := 10840916231, Q := 10319769600, lo := 632701, hi := 1265399, k := 2142949134935, N0 := 1838313691362196165741688725516529065, pe := [(5, 1), (7, 2), (7503321189233453737721178471496037, 1)], hprime := hprime_4012, heq := rfl },
  { C := 125067215, D := 65691648, P := 205142815751, Q := 195281150400, lo := 632827, hi := 1265651, k := 40542988014935, N0 := 658264249293008273848020131349076241065, pe := [(5, 1), (7, 1), (23, 1), (167, 1), (11218473061, 1), (436469768277328667114759, 1)], hprime := hprime_4013, heq := rfl },
  { C := 125067215, D := 65691648, P := 44545669873, Q := 42404261760, lo := 632866, hi := 1265729, k := 8803150047265, N0 := 31038350477600468337473184392137299935, pe := [(5, 1), (7, 1), (79, 1), (28537, 1), (4010241939031, 1), (98089971277957957, 1)], hprime := hprime_4014, heq := rfl },
  { C := 125067215, D := 65691648, P := 13233271543, Q := 12597119136, lo := 632914, hi := 1265826, k := 2614970589511, N0 := 2739189591251197300813235541326913209, pe := [(7, 1), (17, 1), (23, 1), (167, 1), (2917, 1), (2054444412792871241612928163, 1)], hprime := hprime_4015, heq := rfl },
  { C := 125067215, D := 65691648, P := 981589733, Q := 934402560, lo := 632990, hi := 1265976, k := 193944734165, N0 := 15071193946405703598336845797013035, pe := [(5, 1), (7, 1), (13, 1), (36106565727319, 1), (917381714701591883, 1)], hprime := hprime_4016, heq := rfl },
  { C := 125067215, D := 65691648, P := 84732532043, Q := 80659138560, lo := 6330439, hi := 12660875, k := 1674017223515, N0 := 112301975451069168607812852420163947685, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (47, 1), (709, 1), (9545911, 1), (7981942741, 1), (2260671511513, 1)], hprime := hprime_4017, heq := rfl },
  { C := 125067215, D := 65691648, P := 205122357899, Q := 195261675840, lo := 633159, hi := 1266315, k := 40517681587355, N0 := 658132964587669280469955944622171315045, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (377231, 1), (46111848378058406859515337217, 1)], hprime := hprime_4018, heq := rfl },
  { C := 125067215, D := 65691648, P := 8031626731, Q := 7645528800, lo := 633255, hi := 1266507, k := 1586241200635, N0 := 1009008156430833797791062831456591365, pe := [(5, 1), (7, 1), (13, 1), (5107, 1), (14683379, 1), (29572729693906167674651, 1)], hprime := hprime_4019, heq := rfl },
  { C := 125067215, D := 65691648, P := 91098710939, Q := 86719395840, lo := 633487, hi := 1266971, k := 17985357123755, N0 := 129811182792910489517545438969045282645, pe := [(5, 1), (7, 1), (101, 1), (313, 1), (331, 1), (58111440210913, 1), (6099422516600473, 1)], hprime := hprime_4020, heq := rfl },
  { C := 125067215, D := 65691648, P := 15353374427, Q := 14615304000, lo := 633497, hi := 1266991, k := 3031124873195, N0 := 3687188378782412526267859102512246805, pe := [(5, 1), (23, 1), (32062507641586195880590079152280407, 1)], hprime := hprime_4021, heq := rfl },
  { C := 125067215, D := 65691648, P := 122301342739, Q := 116421883200, lo := 6335760, hi := 12671517, k := 2414215825315, N0 := 233964236643521852186376372477230446685, pe := [(5, 1), (7, 1), (8527, 1), (35005583, 1), (153195247333, 1), (146184916004147, 1)], hprime := hprime_4022, heq := rfl },
  { C := 125067215, D := 65691648, P := 205088261479, Q := 195229218240, lo := 633714, hi := 1267424, k := 40475504208055, N0 := 657914185841136968751438723706599446345, pe := [(5, 1), (7, 1), (23, 1), (1073927792317571, 1), (761023887038548272199, 1)], hprime := hprime_4023, heq := rfl },
  { C := 125067215, D := 65691648, P := 205078032553, Q := 195219480960, lo := 633880, hi := 1267757, k := 40462850994265, N0 := 657848559309253990314333560691562368935, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (101, 1), (475948269811388482955851467561551, 1)], hprime := hprime_4024, heq := rfl },
  { C := 125067215, D := 65691648, P := 32284057763, Q := 30732092160, lo := 634095, hi := 1268187, k := 6367639019315, N0 := 16302862827907451211264576214580551885, pe := [(5, 1), (7, 1), (23, 1), (821, 1), (283700401, 1), (3502805311, 1), (24822692523947, 1)], hprime := hprime_4025, heq := rfl },
  { C := 125067215, D := 65691648, P := 205060984343, Q := 195203252160, lo := 634158, hi := 1268313, k := 40441762304615, N0 := 657739189030040528897055728240484658585, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (101, 1), (218943534373, 1), (1274108291295669593041, 1)], hprime := hprime_4026, heq := rfl },
  { C := 125067215, D := 65691648, P := 205050755417, Q := 195193514880, lo := 634325, hi := 1268647, k := 40429109090825, N0 := 657673571226867353633427492314228483575, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (71, 1), (131, 1), (23917, 1), (11197549529, 1), (5045936872793107, 1)], hprime := hprime_4027, heq := rfl },
  { C := 125067215, D := 65691648, P := 91088376233, Q := 86709557760, lo := 634349, hi := 1268695, k := 17958877675865, N0 := 129781731289575508995425951263521095335, pe := [(5, 1), (7, 1), (27773, 1), (190362119183, 1), (701361938604884002559, 1)], hprime := hprime_4028, heq := rfl },
  { C := 125067215, D := 65691648, P := 136081920389, Q := 129540163200, lo := 634800, hi := 1269597, k := 26810689960565, N0 := 289659983176053510384991319579252311435, pe := [(5, 1), (7, 1), (17, 1), (31, 1), (784831, 1), (91432563758491, 1), (218843068284523, 1)], hprime := hprime_4029, heq := rfl },
  { C := 125067215, D := 65691648, P := 91081486429, Q := 86702999040, lo := 634925, hi := 1269847, k := 17941224710605, N0 := 129762098810324984276931095148431711795, pe := [(5, 1), (7, 1), (3707488537437856693626602718526620337, 1)], hprime := hprime_4030, heq := rfl },
  { C := 125067215, D := 65691648, P := 65194817951, Q := 62060671680, lo := 6351604, hi := 12703205, k := 1283728680815, N0 := 66483393723366681557626681286004234385, pe := [(5, 1), (7, 1), (53, 1), (113, 1), (1873, 1), (169337461708213925101280961263, 1)], hprime := hprime_4031, heq := rfl },
  { C := 125067215, D := 65691648, P := 204999610787, Q := 195144828480, lo := 635161, hi := 1270318, k := 40365843021875, N0 := 657345531309994120166094027557340184525, pe := [(5, 2), (7, 1), (23, 1), (4397, 1), (37142519889195717586445531188393, 1)], hprime := hprime_4032, heq := rfl },
  { C := 125067215, D := 65691648, P := 6824211671, Q := 6496156800, lo := 635293, hi := 1270583, k := 1343454346535, N0 := 728438044922936158405158349865845465, pe := [(5, 1), (7, 1), (23, 1), (182857, 1), (4948631888692957595755990909, 1)], hprime := hprime_4033, heq := rfl },
  { C := 125067215, D := 65691648, P := 44538639029, Q := 42397568640, lo := 635371, hi := 1270739, k := 8767062103205, N0 := 31028553211827974867783808475440655195, pe := [(5, 1), (7, 1), (41, 1), (21622685165036916284169901376613697, 1)], hprime := hprime_4034, heq := rfl },
  { C := 125067215, D := 65691648, P := 204975743293, Q := 195122108160, lo := 635551, hi := 1271100, k := 40336318856365, N0 := 657192474020063896396243551747297706835, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (51977, 1), (826669454490044102598732928069, 1)], hprime := hprime_4035, heq := rfl },
  { C := 125067215, D := 65691648, P := 136061377913, Q := 129520608000, lo := 635566, hi := 1271130, k := 26774322545705, N0 := 289572537003397481319305563302544014295, pe := [(5, 1), (7, 1), (131, 1), (62759591, 1), (1006324222542370016801869097, 1)], hprime := hprime_4036, heq := rfl },
  { C := 125067215, D := 65691648, P := 204958695083, Q := 195105879360, lo := 635831, hi := 1271659, k := 40315230166715, N0 := 657083158295286704813196513601100636485, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (11496512261311988536666897272348887, 1)], hprime := hprime_4037, heq := rfl },
  { C := 125067215, D := 65691648, P := 172642108207, Q := 164342566080, lo := 63597137, hi := 127194271, k := 339510066175, N0 := 466208756601221442204827812301628212225, pe := [(5, 2), (7, 1), (23, 1), (709, 1), (1413623, 1), (115567229998252571018229107, 1)], hprime := hprime_4038, heq := rfl },
  { C := 125067215, D := 65691648, P := 68858441257, Q := 65548264320, lo := 636217, hi := 1272431, k := 13536186709465, N0 := 74165514789389186655131383437183044135, pe := [(5, 1), (7, 1), (43, 1), (179, 1), (3832443232619, 1), (71835108816727863127, 1)], hprime := hprime_4039, heq := rfl },
  { C := 125067215, D := 65691648, P := 204934827589, Q := 195083159040, lo := 636223, hi := 1272443, k := 40285706001205, N0 := 656930131555840792150515282601791317195, pe := [(5, 1), (7, 1), (23, 1), (46749149, 1), (16006154429, 1), (1090592708017908119, 1)], hprime := hprime_4040, heq := rfl },
  { C := 125067215, D := 65691648, P := 204917779379, Q := 195066930240, lo := 636503, hi := 1273003, k := 40264617311555, N0 := 656820837652838108501160562177546502845, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (97, 1), (43793, 1), (15210707, 1), (971363672537809293439, 1)], hprime := hprime_4041, heq := rfl },
  { C := 125067215, D := 65691648, P := 204907550453, Q := 195057192960, lo := 636671, hi := 1273340, k := 40251964097765, N0 := 656755265675391399898286193467390065435, pe := [(5, 1), (7, 1), (23, 1), (41047, 1), (2149973524633061, 1), (9244706970278501, 1)], hprime := hprime_4042, heq := rfl },
  { C := 125067215, D := 65691648, P := 204887092601, Q := 195037718400, lo := 637008, hi := 1274014, k := 40226657670185, N0 := 656624131540296511262698999021955705815, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (349, 1), (34883554333564332917060517715501, 1)], hprime := hprime_4043, heq := rfl },
  { C := 125067215, D := 65691648, P := 10836398359, Q := 10315468800, lo := 637078, hi := 1274154, k := 2127338464615, N0 := 1836781783299036660982998744917023385, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (74293, 1), (1325300660311582055352825419, 1)], hprime := hprime_4044, heq := rfl },
  { C := 125067215, D := 65691648, P := 204863225107, Q := 195014998080, lo := 637402, hi := 1274801, k := 40197133504675, N0 := 656471158264198143037563946441429413725, pe := [(5, 2), (7, 1), (23, 1), (29, 1), (7511597, 1), (748720092473587620591934093, 1)], hprime := hprime_4045, heq := rfl },
  { C := 125067215, D := 65691648, P := 136010021723, Q := 129471720000, lo := 637491, hi := 1274979, k := 26683404008555, N0 := 289353979329037757412753775722074391445, pe := [(5, 1), (7, 1), (31, 1), (59, 1), (103, 2), (426062449749471078996308703307, 1)], hprime := hprime_4046, heq := rfl },
  { C := 125067215, D := 65691648, P := 204856405823, Q := 195008506560, lo := 637515, hi := 1275026, k := 40188698028815, N0 := 656427454887150499734722064791000454385, pe := [(5, 1), (7, 1), (23, 1), (397, 1), (2053999577224057761580556236340881, 1)], hprime := hprime_4047, heq := rfl },
  { C := 125067215, D := 65691648, P := 91050482311, Q := 86673484800, lo := 637532, hi := 1275061, k := 17861786366935, N0 := 129673771031128299776593785947604225065, pe := [(5, 1), (7, 1), (5039, 1), (2660447891, 1), (276366234301949618067391, 1)], hprime := hprime_4048, heq := rfl },
  { C := 125067215, D := 65691648, P := 204846176897, Q := 194998769280, lo := 637684, hi := 1275364, k := 40176044815025, N0 := 656361902549300848272170782030601047375, pe := [(5, 3), (7, 1), (17, 1), (19, 1), (23, 1), (12179051, 1), (31667269, 1), (261806782557350047, 1)], hprime := hprime_4049, heq := rfl },
  { C := 125067215, D := 65691648, P := 8029561957, Q := 7643563200, lo := 637705, hi := 1275407, k := 1574768367445, N0 := 1008489419516639691832406789124368555, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (19207, 1), (319663618523477112473948323, 1)], hprime := hprime_4050, heq := rfl },
  { C := 125067215, D := 65691648, P := 68848043083, Q := 65538365760, lo := 637759, hi := 1275516, k := 13501411521115, N0 := 74143117029891009915767504976872050085, pe := [(5, 1), (7, 2), (302624967468942897615377571334171633, 1)], hprime := hprime_4051, heq := rfl },
  { C := 125067215, D := 65691648, P := 91047037409, Q := 86670205440, lo := 637823, hi := 1275643, k := 17852959884305, N0 := 129663958689745908239474442836105690095, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (47, 1), (291111533, 1), (57695694954472177647419, 1)], hprime := hprime_4052, heq := rfl },
  { C := 125067215, D := 65691648, P := 52321391951, Q := 49806187200, lo := 637832, hi := 1275661, k := 10259294024735, N0 := 42819956108630520044196482687539383265, pe := [(5, 1), (7, 1), (23, 1), (53192492060410583905834139984520973, 1)], hprime := hprime_4053, heq := rfl },
  { C := 125067215, D := 65691648, P := 122291071501, Q := 116412105600, lo := 6383306, hi := 12766610, k := 2396032117885, N0 := 233924939965145899109828420402115466115, pe := [(5, 1), (7, 1), (549169, 1), (12170333200326097852772795696881, 1)], hprime := hprime_4054, heq := rfl },
  { C := 125067215, D := 65691648, P := 135979208009, Q := 129442387200, lo := 638652, hi := 1277302, k := 26628852886265, N0 := 289222884329414162216934202450113385735, pe := [(5, 1), (7, 1), (8263510980840404634769548641431811021, 1)], hprime := hprime_4055, heq := rfl },
  { C := 125067215, D := 65691648, P := 204784803341, Q := 194940345600, lo := 638699, hi := 1277396, k := 40100125532285, N0 := 655968657260792639487993886292354211715, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (349, 1), (243073, 1), (124245743, 1), (550547009, 1), (10802040049, 1)], hprime := hprime_4056, heq := rfl },
  { C := 125067215, D := 65691648, P := 10834704157, Q := 10313856000, lo := 638736, hi := 1277470, k := 2121484463245, N0 := 1836207482402239276076419364206416755, pe := [(5, 1), (7, 1), (128561928823583, 1), (408076258701515394671, 1)], hprime := hprime_4057, heq := rfl },
  { C := 125067215, D := 65691648, P := 135968936771, Q := 129432609600, lo := 639041, hi := 1278078, k := 26610669178835, N0 := 289179192597038337009679594572179845165, pe := [(5, 1), (7, 1), (10091, 1), (90019, 1), (121181, 1), (184013245477, 1), (407893691903, 1)], hprime := hprime_4058, heq := rfl },
  { C := 125067215, D := 65691648, P := 204754116563, Q := 194911133760, lo := 639209, hi := 1278415, k := 40062165890915, N0 := 655772078805631913661632381810184112285, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (227, 1), (4283, 1), (36629, 1), (212039, 1), (2915684820593621431, 1)], hprime := hprime_4059, heq := rfl },
  { C := 125067215, D := 65691648, P := 135962089279, Q := 129426091200, lo := 639300, hi := 1278596, k := 26598546707215, N0 := 289150066609018909054292795768201964785, pe := [(5, 1), (7, 1), (8261430474543397401551222736234341851, 1)], hprime := hprime_4060, heq := rfl },
  { C := 125067215, D := 65691648, P := 204743887637, Q := 194901396480, lo := 639379, hi := 1278755, k := 40049512677125, N0 := 655706559200444024099619575632713089275, pe := [(5, 2), (7, 1), (23, 1), (10169630352185501, 1), (16019113406432123311, 1)], hprime := hprime_4061, heq := rfl },
  { C := 125067215, D := 65691648, P := 6823237549, Q := 6495229440, lo := 639433, hi := 1278862, k := 1334566578205, N0 := 728230090587671633675176861403060195, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (60689, 1), (253580329, 1), (3457787308197527087, 1)], hprime := hprime_4062, heq := rfl },
  { C := 125067215, D := 65691648, P := 22880476687, Q := 21780561600, lo := 639518, hi := 1279034, k := 4474623516895, N0 := 8188753040069246117755691006732771105, pe := [(5, 1), (7, 1), (53, 1), (996227093, 1), (4431140404677337732647907, 1)], hprime := hprime_4063, heq := rfl },
  { C := 125067215, D := 65691648, P := 204733658711, Q := 194891659200, lo := 639549, hi := 1279095, k := 40036859463335, N0 := 655641042868522310727660617113534904665, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (167, 1), (12771431, 1), (3780879582850811272524689, 1)], hprime := hprime_4064, heq := rfl },
  { C := 125067215, D := 65691648, P := 68834178851, Q := 65525167680, lo := 639828, hi := 1279654, k := 13455044603315, N0 := 74113258612286414656010677358789431885, pe := [(5, 1), (7, 1), (337, 1), (24809, 1), (253272889102625926106007514567, 1)], hprime := hprime_4065, heq := rfl },
  { C := 125067215, D := 65691648, P := 204713200859, Q := 194872184640, lo := 639889, hi := 1279776, k := 40011553035755, N0 := 655510020024477412553904243050057050645, pe := [(5, 1), (7, 1), (23, 1), (479291740216651, 1), (1698961390724172023539, 1)], hprime := hprime_4066, heq := rfl },
  { C := 125067215, D := 65691648, P := 204709791217, Q := 194868938880, lo := 639946, hi := 1279889, k := 40007335297825, N0 := 655488184156740109154410232573257956575, pe := [(5, 2), (7, 1), (23, 1), (1111046204687, 1), (146577348949937951812409, 1)], hprime := hprime_4067, heq := rfl },
  { C := 125067215, D := 65691648, P := 135941546803, Q := 129406536000, lo := 640078, hi := 1280153, k := 26562179292355, N0 := 289062697446070011665490510306561827645, pe := [(5, 1), (7, 1), (6329, 1), (29613127, 1), (22782665309, 1), (1934194356176101, 1)], hprime := hprime_4068, heq := rfl },
  { C := 125067215, D := 65691648, P := 204692743007, Q := 194852710080, lo := 640230, hi := 1280458, k := 39986246608175, N0 := 655379010273497219140363259619750550225, pe := [(5, 2), (7, 1), (23, 1), (23203, 1), (7017501327318160766214512951123, 1)], hprime := hprime_4069, heq := rfl },
  { C := 125067215, D := 65691648, P := 15346996057, Q := 14609232000, lo := 640503, hi := 1281003, k := 2996723700745, N0 := 3684125357685218075063484319899659255, pe := [(5, 1), (23, 1), (337, 1), (78438439, 1), (1211930501608045305520859, 1)], hprime := hprime_4070, heq := rfl },
  { C := 125067215, D := 65691648, P := 204662056229, Q := 194823498240, lo := 640743, hi := 1281482, k := 39948286966805, N0 := 655182520196523250445455641911487087595, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (882842777, 1), (22485326438866985128800847, 1)], hprime := hprime_4071, heq := rfl },
  { C := 125067215, D := 65691648, P := 204658646587, Q := 194820252480, lo := 640800, hi := 1281596, k := 39944069228875, N0 := 655160689784229574029384710865176057525, pe := [(5, 2), (7, 1), (23, 1), (67, 1), (1471, 1), (91961, 1), (21311077, 1), (842724049443931829, 1)], hprime := hprime_4072, heq := rfl },
  { C := 125067215, D := 65691648, P := 135921004327, Q := 129386980800, lo := 640859, hi := 1281715, k := 26525811877495, N0 := 288975341484785193992725391270361946505, pe := [(5, 1), (7, 1), (127, 1), (7054641214079, 1), (9215397841729467759971, 1)], hprime := hprime_4073, heq := rfl },
  { C := 125067215, D := 65691648, P := 204648417661, Q := 194810515200, lo := 640971, hi := 1281938, k := 39931416015085, N0 := 655095200729525995574541149498438192915, pe := [(5, 1), (7, 1), (23, 2), (35381863393439157200893391817360961, 1)], hprime := hprime_4074, heq := rfl },
  { C := 125067215, D := 65691648, P := 135917580581, Q := 129383721600, lo := 640989, hi := 1281975, k := 26519750641685, N0 := 288960783441399509908545929277913102315, pe := [(5, 1), (7, 1), (23, 2), (3089, 1), (1892507, 1), (2669683558664642791695227, 1)], hprime := hprime_4075, heq := rfl },
  { C := 125067215, D := 65691648, P := 91009143487, Q := 86634132480, lo := 641044, hi := 1282084, k := 17755868575375, N0 := 129556047437780503641681059699054791025, pe := [(5, 2), (7, 1), (17, 1), (37, 1), (1176979763232164466424538357474947, 1)], hprime := hprime_4076, heq := rfl },
  { C := 125067215, D := 65691648, P := 135910733089, Q := 129377203200, lo := 641250, hi := 1282497, k := 26507628170065, N0 := 288931668454766815049856769161802101935, pe := [(5, 1), (7, 1), (23981, 1), (344238794348819976588438191141561, 1)], hprime := hprime_4077, heq := rfl },
  { C := 125067215, D := 65691648, P := 204607501957, Q := 194771566080, lo := 641656, hi := 1283309, k := 39880803159925, N0 := 654833277243373443655705380614415118475, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (1931, 1), (5837719, 1), (1110186761245299913316507, 1)], hprime := hprime_4078, heq := rfl },
  { C := 125067215, D := 65691648, P := 204597273031, Q := 194761828800, lo := 641827, hi := 1283652, k := 39868149946135, N0 := 654767804555000746151131057539141445865, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (823, 1), (4523, 1), (786763, 1), (946133, 1), (6403451, 1), (580266787, 1)], hprime := hprime_4079, heq := rfl },
  { C := 125067215, D := 65691648, P := 135886766867, Q := 129354388800, lo := 642165, hi := 1284327, k := 26465199519395, N0 := 288829777553008452795977229377673824605, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (59, 1), (61, 1), (7673, 1), (534582907452104542386356471, 1)], hprime := hprime_4080, heq := rfl },
  { C := 125067215, D := 65691648, P := 8027497183, Q := 7641597600, lo := 642220, hi := 1284436, k := 1563295534255, N0 := 1007970815979552790117746030215377745, pe := [(5, 1), (7, 2), (13, 1), (239, 1), (1324160475003189361898735613743, 1)], hprime := hprime_4081, heq := rfl },
  { C := 125067215, D := 65691648, P := 34593626549, Q := 32930634240, lo := 642245, hi := 1284487, k := 6736588164005, N0 := 18718878260312196353737327784114402395, pe := [(5, 1), (7, 1), (1231, 1), (121617472017941, 1), (3572380834684380907, 1)], hprime := hprime_4082, heq := rfl },
  { C := 125067215, D := 65691648, P := 204566586253, Q := 194732616960, lo := 642343, hi := 1284682, k := 39830190304765, N0 := 654571406129479710777731174263077458435, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (71, 1), (1019, 1), (932051, 1), (52386944089, 1), (7937210110493, 1)], hprime := hprime_4083, heq := rfl },
  { C := 125067215, D := 65691648, P := 68816848561, Q := 65508670080, lo := 642435, hi := 1284866, k := 13397085956065, N0 := 74075944046626521212485195150648367135, pe := [(5, 1), (7, 1), (1171, 1), (23934809, 1), (889402589, 1), (84903168909192091, 1)], hprime := hprime_4084, heq := rfl },
  { C := 125067215, D := 65691648, P := 204549538043, Q := 194716388160, lo := 642629, hi := 1285256, k := 39809101615115, N0 := 654462308622447598531607313336402948085, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (10771, 1), (133877, 1), (31011663467, 1), (343025044896041, 1)], hprime := hprime_4085, heq := rfl },
  { C := 125067215, D := 65691648, P := 204546128401, Q := 194713142400, lo := 642687, hi := 1285371, k := 39804883877185, N0 := 654440490212129901479067157037165658815, pe := [(5, 1), (7, 1), (23, 1), (22500397304471, 1), (36131342129545562771173, 1)], hprime := hprime_4086, heq := rfl },
  { C := 125067215, D := 65691648, P := 10226485639, Q := 9734860800, lo := 64277814, hi := 128555625, k := 19897971415, N0 := 1635836109251443404684625338982796585, pe := [(5, 1), (7, 1), (907, 1), (3191, 1), (164503, 1), (173573, 1), (1325659, 1), (426628474303, 1)], hprime := hprime_4087, heq := rfl },
  { C := 125067215, D := 65691648, P := 135866224391, Q := 129334833600, lo := 642951, hi := 1285899, k := 26428832104535, N0 := 288742456796161181032644554142647959465, pe := [(5, 1), (7, 1), (10134349, 1), (19020497, 1), (42798139122163727818783, 1)], hprime := hprime_4088, heq := rfl },
  { C := 125067215, D := 65691648, P := 204529080191, Q := 194696913600, lo := 642974, hi := 1285945, k := 39783795187535, N0 := 654331403615985043199789454971467276465, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (97, 1), (331, 1), (2371, 1), (340541, 1), (566843203, 1), (1286381529761, 1)], hprime := hprime_4089, heq := rfl },
  { C := 125067215, D := 65691648, P := 204515441623, Q := 194683930560, lo := 643204, hi := 1286405, k := 39766924235815, N0 := 654244140885601508956474988635494247385, pe := [(5, 1), (7, 1), (23, 1), (812725640851678893113633526255272357, 1)], hprime := hprime_4090, heq := rfl },
  { C := 125067215, D := 65691648, P := 204498393413, Q := 194667701760, lo := 643491, hi := 1286980, k := 39745835546165, N0 := 654135070655787531627466524861260057035, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (719, 1), (558491897, 1), (119035600000352536889177, 1)], hprime := hprime_4091, heq := rfl },
  { C := 125067215, D := 65691648, P := 17596949039, Q := 16751024640, lo := 643553, hi := 1287103, k := 3419775757055, N0 := 4843534367243864197430180260660057345, pe := [(5, 1), (7, 1), (131893, 1), (1049234578081987281341732694719, 1)], hprime := hprime_4092, heq := rfl },
  { C := 125067215, D := 65691648, P := 135849105661, Q := 129318537600, lo := 643608, hi := 1287213, k := 26398525925485, N0 := 288669699583392959901840160244004378515, pe := [(5, 1), (7, 1), (17, 2), (18583, 1), (189017, 1), (2377569673, 1), (3417317792878487, 1)], hprime := hprime_4093, heq := rfl },
  { C := 125067215, D := 65691648, P := 591010367, Q := 562598400, lo := 6438955, hi := 12877907, k := 11479508495, N0 := 5463578955302077227159682864683505, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (14937626413, 1), (34950741761926924789, 1)], hprime := hprime_4094, heq := rfl },
  { C := 125067215, D := 65691648, P := 90974694467, Q := 86601338880, lo := 644002, hi := 1288002, k := 17667603749075, N0 := 129457985282058844046786106307651905325, pe := [(5, 2), (7, 1), (571, 1), (16223, 1), (79858935860071003475614851623, 1)], hprime := hprime_4095, heq := rfl },
  { C := 125067215, D := 65691648, P := 68806450387, Q := 65498771520, lo := 644009, hi := 1288015, k := 13362310767715, N0 := 74053559817281705482994200393476905885, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3070850500405627430354310611381999, 1)], hprime := hprime_4096, heq := rfl },
  { C := 125067215, D := 65691648, P := 135835410677, Q := 129305500800, lo := 644135, hi := 1288267, k := 26374280982245, N0 := 288611500414010422855215228337809641755, pe := [(5, 1), (7, 1), (61, 1), (127, 1), (5711, 1), (139109053, 1), (1339813896614959508593, 1)], hprime := hprime_4097, heq := rfl },
  { C := 125067215, D := 65691648, P := 204457477709, Q := 194628752640, lo := 644183, hi := 1288363, k := 39695222691005, N0 := 653873339201250649525123151930416835395, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (347, 1), (474289, 1), (232304804107, 1), (1118184403274501, 1)], hprime := hprime_4098, heq := rfl },
  { C := 125067215, D := 65691648, P := 10829056817, Q := 10308480000, lo := 644330, hi := 1288657, k := 2101971125345, N0 := 1834293794609743926967543157651274655, pe := [(5, 1), (7, 2), (13, 1), (575916419029746915845382467080463, 1)], hprime := hprime_4099, heq := rfl },
  { C := 125067215, D := 65691648, P := 204447248783, Q := 194619015360, lo := 644356, hi := 1288709, k := 39682569477215, N0 := 653807914520781869474671927843438125985, pe := [(5, 1), (7, 1), (23, 1), (7759, 1), (25141331, 1), (4163516359729352255472113, 1)], hprime := hprime_4100, heq := rfl },
  { C := 125067215, D := 65691648, P := 204443839141, Q := 194615769600, lo := 644414, hi := 1288825, k := 39678351739285, N0 := 653786107021351426388977930405176964715, pe := [(5, 1), (7, 1), (23, 1), (812156654684908604209910472553014863, 1)], hprime := hprime_4101, heq := rfl },
  { C := 125067215, D := 65691648, P := 90967804663, Q := 86594780160, lo := 644598, hi := 1289192, k := 17649950783815, N0 := 129438377306049221638810641281995507385, pe := [(5, 1), (7, 1), (1223, 1), (19463, 1), (128437, 1), (405893, 1), (2980279951822181579, 1)], hprime := hprime_4102, heq := rfl },
  { C := 125067215, D := 65691648, P := 122277376517, Q := 116399068800, lo := 6447836, hi := 12895669, k := 2371787174645, N0 := 233872549527958437119556715689633369355, pe := [(5, 1), (7, 1), (113, 1), (379, 1), (188861, 1), (36036799, 1), (22924773841298527001, 1)], hprime := hprime_4103, heq := rfl },
  { C := 125067215, D := 65691648, P := 135814868201, Q := 129285945600, lo := 644927, hi := 1289851, k := 26337913567385, N0 := 288524212661323350381975469166384416615, pe := [(5, 1), (7, 1), (149, 1), (63389, 1), (3486781, 1), (107317781317, 1), (2332478745437, 1)], hprime := hprime_4104, heq := rfl },
  { C := 125067215, D := 65691648, P := 135808020709, Q := 129279427200, lo := 645191, hi := 1290380, k := 26325791095765, N0 := 288495119677464121716681586426007176235, pe := [(5, 1), (7, 1), (59, 1), (317, 1), (326251, 1), (19725946955801, 1), (68480896970957, 1)], hprime := hprime_4105, heq := rfl },
  { C := 125067215, D := 65691648, P := 204392694511, Q := 194567083200, lo := 645282, hi := 1290560, k := 39615085670335, N0 := 653459038173443795970952604275164057665, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (42723703051549120364233579880690687, 1)], hprime := hprime_4106, heq := rfl },
  { C := 125067215, D := 65691648, P := 90957469957, Q := 86584942080, lo := 645493, hi := 1290983, k := 17623471335925, N0 := 129408968126493981471224647276401022475, pe := [(5, 2), (7, 2), (13, 1), (2660844446387, 1), (3053974784475587038021, 1)], hprime := hprime_4107, heq := rfl },
  { C := 125067215, D := 65691648, P := 204375646301, Q := 194550854400, lo := 645571, hi := 1291140, k := 39593996980685, N0 := 653350033408953342443021093666786635315, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (59, 1), (276263872177, 1), (1345774227096336927713, 1)], hprime := hprime_4108, heq := rfl },
  { C := 125067215, D := 65691648, P := 204355188449, Q := 194531379840, lo := 645920, hi := 1291836, k := 39568690553105, N0 := 653219239693540777573034055683807469295, pe := [(5, 1), (7, 1), (23, 1), (686439979, 1), (2591750783, 1), (456107569378568567, 1)], hprime := hprime_4109, heq := rfl },
  { C := 125067215, D := 65691648, P := 29370929453, Q := 27959003520, lo := 645956, hi := 1291909, k := 5686685018525, N0 := 13493450206136286140959127250041099875, pe := [(5, 3), (7, 1), (83, 1), (185796216263494473541605882960979, 1)], hprime := hprime_4110, heq := rfl },
  { C := 125067215, D := 65691648, P := 135784054487, Q := 129256612800, lo := 646119, hi := 1292234, k := 26283362445095, N0 := 288393305785412891139685517456947058905, pe := [(5, 1), (7, 1), (197, 1), (11069, 1), (135283, 1), (1948561421, 1), (14334587236916917, 1)], hprime := hprime_4111, heq := rfl },
  { C := 125067215, D := 65691648, P := 204324501671, Q := 194502168000, lo := 646443, hi := 1292883, k := 39530730911735, N0 := 653023073669918251693457356146535008265, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (71, 1), (773, 1), (18104909, 1), (48023027545269497131027, 1)], hprime := hprime_4112, heq := rfl },
  { C := 125067215, D := 65691648, P := 204321092029, Q := 194498922240, lo := 646501, hi := 1292999, k := 39526513173805, N0 := 653001279263552513367978749341445200595, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (1288513, 1), (13394653675104272636053097689, 1)], hprime := hprime_4113, heq := rfl },
  { C := 125067215, D := 65691648, P := 135766935757, Q := 129240316800, lo := 646783, hi := 1293563, k := 26253056266045, N0 := 288320592578191602395671678309770997955, pe := [(5, 1), (7, 1), (811, 1), (16931, 1), (1417232458129, 1), (423314420653826417, 1)], hprime := hprime_4114, heq := rfl },
  { C := 125067215, D := 65691648, P := 204304043819, Q := 194482693440, lo := 646792, hi := 1293581, k := 39505424484155, N0 := 652892312687167448724008794746484226245, pe := [(5, 1), (7, 1), (23, 1), (63803, 1), (1040861153, 1), (12212702421052678192051, 1)], hprime := hprime_4115, heq := rfl },
  { C := 125067215, D := 65691648, P := 8025432409, Q := 7639632000, lo := 646801, hi := 1293599, k := 1551822701065, N0 := 1007452345819573092647080554729618935, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (139, 1), (173, 1), (2495326957, 1), (696223830775093711, 1)], hprime := hprime_4116, heq := rfl },
  { C := 125067215, D := 65691648, P := 44507000231, Q := 42367449600, lo := 646902, hi := 1293802, k := 8604666354935, N0 := 30984484653779409131818191665706509065, pe := [(5, 1), (7, 2), (126467284301140445435992619043700037, 1)], hprime := hprime_4117, heq := rfl },
  { C := 125067215, D := 65691648, P := 204290405251, Q := 194469710400, lo := 647025, hi := 1294048, k := 39488553532435, N0 := 652805145972591749388940526387101123565, pe := [(5, 1), (7, 1), (23, 1), (14389, 1), (56358195116489670930385532287397, 1)], hprime := hprime_4118, heq := rfl },
  { C := 125067215, D := 65691648, P := 52286449291, Q := 49772923200, lo := 647042, hi := 1294081, k := 10106506772635, N0 := 42762779934717306289678303443349995365, pe := [(5, 1), (7, 1), (13, 1), (163, 1), (3877, 1), (7051436773, 1), (21090822271406891161, 1)], hprime := hprime_4119, heq := rfl },
  { C := 125067215, D := 65691648, P := 204283585967, Q := 194463218880, lo := 647142, hi := 1294281, k := 39480118056575, N0 := 652761564797481350514775623979604797825, pe := [(5, 2), (7, 1), (23, 1), (327443, 1), (1036831, 1), (477688741790360075587501, 1)], hprime := hprime_4120, heq := rfl },
  { C := 125067215, D := 65691648, P := 135753240773, Q := 129227280000, lo := 647316, hi := 1294628, k := 26228811322805, N0 := 288262428613246611258479190204750277195, pe := [(5, 1), (7, 1), (13, 1), (367, 1), (747277, 1), (2310090343848517615472485631, 1)], hprime := hprime_4121, heq := rfl },
  { C := 125067215, D := 65691648, P := 204259718473, Q := 194440498560, lo := 647551, hi := 1295098, k := 39450593891065, N0 := 652609042141026571120386932357392592135, pe := [(5, 1), (7, 1), (23, 1), (270973, 1), (20816129, 1), (143724635634109869438871, 1)], hprime := hprime_4122, heq := rfl },
  { C := 125067215, D := 65691648, P := 204252899189, Q := 194434007040, lo := 647667, hi := 1295332, k := 39442158415205, N0 := 652565467512448524626329725266481943195, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (1471, 1), (42390855635287384391033120681413, 1)], hprime := hprime_4123, heq := rfl },
  { C := 125067215, D := 65691648, P := 204232441337, Q := 194414532480, lo := 648018, hi := 1296034, k := 39416851987625, N0 := 652434752355424188317635031082530898775, pe := [(5, 2), (7, 1), (23, 1), (71, 1), (2283036487990286723183046211468921, 1)], hprime := hprime_4124, heq := rfl },
  { C := 125067215, D := 65691648, P := 204208573843, Q := 194391812160, lo := 648428, hi := 1296854, k := 39387327822115, N0 := 652282267887074797807207895473735141085, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (3666463943605153299835349739882157, 1)], hprime := hprime_4125, heq := rfl },
  { C := 125067215, D := 65691648, P := 135722427059, Q := 129197947200, lo := 648517, hi := 1297032, k := 26174260200515, N0 := 288131581144824510738356487409794071485, pe := [(5, 1), (7, 1), (5869, 1), (1402680335636757348481641980428859, 1)], hprime := hprime_4126, heq := rfl },
  { C := 125067215, D := 65691648, P := 204191525633, Q := 194375583360, lo := 648721, hi := 1297440, k := 39366239132465, N0 := 652173361320569629980891814614142870735, pe := [(5, 1), (7, 1), (23, 1), (1851329, 1), (437606305457584261035517388963, 1)], hprime := hprime_4127, heq := rfl },
  { C := 125067215, D := 65691648, P := 204188115991, Q := 194372337600, lo := 648780, hi := 1297557, k := 39362021394535, N0 := 652151581098357321812313214328322029465, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (74779, 1), (204407651451894036443814419299, 1)], hprime := hprime_4128, heq := rfl },
  { C := 125067215, D := 65691648, P := 135715579567, Q := 129191428800, lo := 648785, hi := 1297567, k := 26162137728895, N0 := 288102507963461401647118354307577215105, pe := [(5, 1), (7, 1), (47, 2), (167, 1), (1201, 1), (1993, 1), (4513, 1), (113123, 1), (18259978164897943, 1)], hprime := hprime_4129, heq := rfl },
  { C := 125067215, D := 65691648, P := 34582953347, Q := 32920473600, lo := 648859, hi := 1297714, k := 6665864766995, N0 := 18707329041364339319648064510032321005, pe := [(5, 1), (7, 1), (534495115467552551989944700286637743, 1)], hprime := hprime_4130, heq := rfl },
  { C := 125067215, D := 65691648, P := 15266287721, Q := 14532403200, lo := 648862, hi := 1297721, k := 2942562780185, N0 := 3645478270151625554083572824673827815, pe := [(5, 1), (7, 1), (2647832527, 1), (112488905677, 1), (349692457177871, 1)], hprime := hprime_4131, heq := rfl },
  { C := 125067215, D := 65691648, P := 90916131133, Q := 86545589760, lo := 649101, hi := 1298198, k := 17517553544365, N0 := 129291364821783342133407113648704426835, pe := [(5, 1), (7, 1), (19, 1), (194423104995162920501364080674743499, 1)], hprime := hprime_4132, heq := rfl },
  { C := 125067215, D := 65691648, P := 15339342013, Q := 14601945600, lo := 649126, hi := 1298248, k := 2955442293805, N0 := 3680451412444979695981613598345098195, pe := [(5, 1), (23, 1), (1097, 1), (10712438760581, 1), (2723380155813865349, 1)], hprime := hprime_4133, heq := rfl },
  { C := 125067215, D := 65691648, P := 204167658139, Q := 194352863040, lo := 649132, hi := 1298262, k := 39336714966955, N0 := 652020907402704550577633923816080271445, pe := [(5, 1), (7, 1), (23, 1), (283, 1), (4951, 1), (9209, 1), (366443491, 1), (171303720251077087, 1)], hprime := hprime_4134, heq := rfl },
  { C := 125067215, D := 65691648, P := 135705308329, Q := 129181651200, lo := 649187, hi := 1298372, k := 26143954021465, N0 := 288058900941763421284435564326218650535, pe := [(5, 1), (7, 1), (7699, 1), (3477631, 1), (386871297871, 1), (794564077151599, 1)], hprime := hprime_4135, heq := rfl },
  { C := 125067215, D := 65691648, P := 13218780973, Q := 12583324656, lo := 649359, hi := 1298716, k := 2545955245981, N0 := 2733193884111430129946781355502858339, pe := [(7, 1), (17, 1), (23, 1), (10433, 1), (15373, 1), (9086983, 1), (685185387871871401, 1)], hprime := hprime_4136, heq := rfl },
  { C := 125067215, D := 65691648, P := 10823974211, Q := 10303641600, lo := 649454, hi := 1298905, k := 2084409121235, N0 := 1832572328663096610455188538552542765, pe := [(5, 1), (7, 1), (37, 1), (47, 1), (1997, 1), (230959, 1), (65280059689489504479407, 1)], hprime := hprime_4137, heq := rfl },
  { C := 125067215, D := 65691648, P := 204147200287, Q := 194333388480, lo := 649485, hi := 1298968, k := 39311408539375, N0 := 651890246800116484103170023937009867025, pe := [(5, 2), (7, 1), (23, 1), (554347, 1), (2010212721947, 1), (145339907680882769, 1)], hprime := hprime_4138, heq := rfl },
  { C := 125067215, D := 65691648, P := 204130152077, Q := 194317159680, lo := 649780, hi := 1299556, k := 39290319849725, N0 := 651781372966273078177392419660345980675, pe := [(5, 2), (7, 1), (23, 1), (1987, 1), (93601, 1), (119993131, 1), (7256067577065771131, 1)], hprime := hprime_4139, heq := rfl },
  { C := 125067215, D := 65691648, P := 52275966493, Q := 49762944000, lo := 649860, hi := 1299716, k := 10060670597005, N0 := 42745634531212300175570193912060282995, pe := [(5, 1), (7, 1), (17, 1), (47, 1), (1528540480286511717345617518757743, 1)], hprime := hprime_4140, heq := rfl },
  { C := 125067215, D := 65691648, P := 7699925419, Q := 7329772800, lo := 650009, hi := 1300016, k := 1481533110715, N0 := 927386273658558534012576698308937285, pe := [(5, 1), (7, 1), (29, 1), (200499513459737, 1), (4557023815297999387, 1)], hprime := hprime_4141, heq := rfl },
  { C := 125067215, D := 65691648, P := 135681342107, Q := 129158836800, lo := 650128, hi := 1300253, k := 26101525370795, N0 := 287957164059419322384322966172226693205, pe := [(5, 1), (7, 1), (23, 1), (12037, 1), (29717600964254554913687245503613, 1)], hprime := hprime_4142, heq := rfl },
  { C := 125067215, D := 65691648, P := 11217568799, Q := 10678315200, lo := 650135, hi := 1300267, k := 2157941074415, N0 := 1968271979040433936204830583975597585, pe := [(5, 1), (7, 1), (1439, 1), (39080154453299591704652647353829, 1)], hprime := hprime_4143, heq := rfl },
  { C := 125067215, D := 65691648, P := 22873149659, Q := 21773586240, lo := 650183, hi := 1300362, k := 4399822117355, N0 := 8183509091880659297671922611155265045, pe := [(5, 1), (7, 1), (107, 1), (150379889117, 1), (14531083118160729031673, 1)], hprime := hprime_4144, heq := rfl },
  { C := 125067215, D := 65691648, P := 204106284583, Q := 194294439360, lo := 650192, hi := 1300381, k := 39260795684215, N0 := 651628964874134465434888396078383118985, pe := [(5, 1), (7, 1), (23, 1), (1613, 1), (170603, 1), (1294231, 1), (1971111227, 1), (1153082920039, 1)], hprime := hprime_4145, heq := rfl },
  { C := 125067215, D := 65691648, P := 68764857691, Q := 65459177280, lo := 650390, hi := 1300778, k := 13223210014315, N0 := 73964056725285845089712430622639892885, pe := [(5, 1), (7, 1), (17, 1), (29, 1), (211, 1), (577, 1), (599, 1), (2856773321, 1), (20575238929095679, 1)], hprime := hprime_4146, heq := rfl },
  { C := 125067215, D := 65691648, P := 20343131827, Q := 19365192000, lo := 650599, hi := 1301194, k := 3910652080195, N0 := 6473263004708369129906626575609679805, pe := [(5, 1), (7, 1), (67, 1), (1367, 1), (927187, 1), (2177933209141952702464961, 1)], hprime := hprime_4147, heq := rfl },
  { C := 125067215, D := 65691648, P := 10822844743, Q := 10302566400, lo := 650604, hi := 1301205, k := 2080506453655, N0 := 1832189890426211048593284864540074345, pe := [(5, 1), (7, 1), (80094631711, 1), (653580414383959835370397, 1)], hprime := hprime_4148, heq := rfl },
  { C := 125067215, D := 65691648, P := 204068778521, Q := 194258736000, lo := 650842, hi := 1301681, k := 39214400566985, N0 := 651389502449558869215831540405091273015, pe := [(5, 1), (7, 1), (19, 2), (23, 1), (709, 1), (29579269451, 1), (106881857872542231077, 1)], hprime := hprime_4149, heq := rfl },
  { C := 125067215, D := 65691648, P := 204065368879, Q := 194255490240, lo := 650901, hi := 1301799, k := 39210182829055, N0 := 651367735320411265807468330752441785345, pe := [(5, 1), (7, 1), (23, 1), (4576193, 1), (64159446187, 1), (2755912490694539719, 1)], hprime := hprime_4150, heq := rfl },
  { C := 125067215, D := 65691648, P := 175086821521, Q := 166669776000, lo := 6510121, hi := 13020239, k := 3363628161985, N0 := 479505885720887330074972079666961278015, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (89, 1), (67429, 1), (170462443, 1), (44790847068698123137, 1)], hprime := hprime_4151, heq := rfl },
  { C := 125067215, D := 65691648, P := 10822280009, Q := 10302028800, lo := 651181, hi := 1302359, k := 2078555119865, N0 := 1831998686273848943060326605898768135, pe := [(5, 1), (7, 1), (52342819607824255516009331597107661, 1)], hprime := hprime_4152, heq := rfl },
  { C := 125067215, D := 65691648, P := 204048320669, Q := 194239261440, lo := 651197, hi := 1302391, k := 39189094139405, N0 := 651258905130116875749075361919682410995, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (9349746567089353, 1), (1632608621857684451, 1)], hprime := hprime_4153, heq := rfl },
  { C := 125067215, D := 65691648, P := 90892016819, Q := 86522634240, lo := 651225, hi := 1302448, k := 17455768165955, N0 := 129222787582906984393158090357507072445, pe := [(5, 1), (7, 1), (17, 1), (192341, 1), (7071015313, 1), (159686606658654192707, 1)], hprime := hprime_4154, heq := rfl },
  { C := 125067215, D := 65691648, P := 204044911027, Q := 194236015680, lo := 651256, hi := 1302509, k := 39184876401475, N0 := 651237140183146723134081384039228148925, pe := [(5, 2), (7, 1), (23, 1), (101, 1), (1321, 1), (1439, 1), (15506723, 1), (29754313, 1), (1826494354277, 1)], hprime := hprime_4155, heq := rfl },
  { C := 125067215, D := 65691648, P := 135650528393, Q := 129129504000, lo := 651341, hi := 1302680, k := 26046974248505, N0 := 287826385899733640373395387110831831495, pe := [(5, 1), (7, 1), (8223611025706675439239868203166623757, 1)], hprime := hprime_4156, heq := rfl },
  { C := 125067215, D := 65691648, P := 204027862817, Q := 194219786880, lo := 651552, hi := 1303102, k := 39163787711825, N0 := 651128320903739587042534574067444902575, pe := [(5, 2), (7, 1), (23, 1), (101, 1), (1601693182224314831910791646436123, 1)], hprime := hprime_4157, heq := rfl },
  { C := 125067215, D := 65691648, P := 204017633891, Q := 194210049600, lo := 651730, hi := 1303457, k := 39151134498035, N0 := 651063033700450206974344951628765405965, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (9851, 1), (9516843150203, 1), (128759453207760763, 1)], hprime := hprime_4158, heq := rfl },
  { C := 125067215, D := 65691648, P := 52268977961, Q := 49756291200, lo := 651752, hi := 1303502, k := 10030113146585, N0 := 42734206172124080205202568132730501415, pe := [(5, 1), (7, 2), (197, 1), (199, 1), (11171, 1), (39098107, 1), (10186910050206691337, 1)], hprime := hprime_4159, heq := rfl },
  { C := 125067215, D := 65691648, P := 2284691011, Q := 2174860800, lo := 651834, hi := 1303666, k := 438363892435, N0 := 81647439644404343532240071760139565, pe := [(5, 1), (7, 1), (43, 1), (20287, 1), (249402641, 1), (10722281211560639939, 1)], hprime := hprime_4160, heq := rfl },
  { C := 125067215, D := 65691648, P := 135633409663, Q := 129113208000, lo := 652018, hi := 1304033, k := 26016668069455, N0 := 287753744201526116757916199434790490545, pe := [(5, 1), (7, 1), (19, 1), (1931, 1), (175349, 1), (1277949730535105444694836767, 1)], hprime := hprime_4161, heq := rfl },
  { C := 125067215, D := 65691648, P := 203997176039, Q := 194190575040, lo := 652086, hi := 1304170, k := 39125828070455, N0 := 650932469113669975408127249726284927945, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (79, 1), (431, 1), (157307, 1), (8677043, 1), (559114261, 1), (841034093, 1)], hprime := hprime_4162, heq := rfl },
  { C := 125067215, D := 65691648, P := 203993766397, Q := 194187329280, lo := 652146, hi := 1304288, k := 39121610332525, N0 := 650910709622143449776556351276318729875, pe := [(5, 3), (7, 1), (23, 1), (229, 1), (587, 1), (66400255249, 1), (3623616226085051737, 1)], hprime := hprime_4163, heq := rfl },
  { C := 125067215, D := 65691648, P := 135629985917, Q := 129109948800, lo := 652153, hi := 1304304, k := 26010606833645, N0 := 287739216962023285344490125768368910355, pe := [(5, 1), (7, 1), (163, 1), (193, 1), (7983131712341, 1), (32735034650210347087, 1)], hprime := hprime_4164, heq := rfl },
  { C := 125067215, D := 65691648, P := 203986947113, Q := 194180837760, lo := 652265, hi := 1304526, k := 39113174856665, N0 := 650867191730179123910099170262483946535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (1723, 1), (33394798537151, 1), (1080908775343118363, 1)], hprime := hprime_4165, heq := rfl },
  { C := 125067215, D := 65691648, P := 68750993459, Q := 65445979200, lo := 652547, hi := 1305092, k := 13176843096515, N0 := 73934234388090212522949959546262695485, pe := [(5, 1), (7, 2), (421, 1), (5107391, 1), (140345435636990926621056523, 1)], hprime := hprime_4166, heq := rfl },
  { C := 125067215, D := 65691648, P := 13215882859, Q := 12580565760, lo := 652756, hi := 1305509, k := 2532152177275, N0 := 2731995530972858327963659765286440325, pe := [(5, 2), (7, 1), (17, 1), (19, 1), (23, 1), (2101413788414405575035024721871, 1)], hprime := hprime_4167, heq := rfl },
  { C := 125067215, D := 65691648, P := 203952850693, Q := 194148380160, lo := 652860, hi := 1305716, k := 39070997477365, N0 := 650649624092132002511505582915262285835, pe := [(5, 1), (7, 1), (23, 1), (199, 1), (4061610063311164533921193438716953, 1)], hprime := hprime_4168, heq := rfl },
  { C := 125067215, D := 65691648, P := 10820585807, Q := 10300416000, lo := 652918, hi := 1305833, k := 2072701118495, N0 := 1831425133681085328053426143434561505, pe := [(5, 1), (7, 1), (389, 1), (2879, 1), (33637, 1), (46933, 1), (29596086543497945993, 1)], hprime := hprime_4169, heq := rfl },
  { C := 125067215, D := 65691648, P := 122260257787, Q := 116382772800, lo := 6530377, hi := 13060751, k := 2341480995595, N0 := 233807069732514159454240313814930908405, pe := [(5, 1), (7, 1), (61, 1), (149, 1), (6128209729, 1), (119933324207191172921543, 1)], hprime := hprime_4170, heq := rfl },
  { C := 125067215, D := 65691648, P := 203942621767, Q := 194138642880, lo := 653038, hi := 1306074, k := 39058344263575, N0 := 650584360892794581170377509970730270825, pe := [(5, 2), (7, 1), (13, 1), (23, 2), (43, 1), (641, 1), (971, 1), (6217, 1), (34114877, 1), (95234905255471, 1)], hprime := hprime_4171, heq := rfl },
  { C := 125067215, D := 65691648, P := 90871347407, Q := 86502958080, lo := 653058, hi := 1306114, k := 17402809270175, N0 := 129164021571629340812277528764652208225, pe := [(5, 2), (7, 1), (47, 1), (79507031, 1), (7540411993, 1), (26194194037336447, 1)], hprime := hprime_4172, heq := rfl },
  { C := 125067215, D := 65691648, P := 390029597, Q := 371280000, lo := 653235, hi := 1306468, k := 74674517645, N0 := 2379483795326995692967019187882355, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (1987, 1), (38260769, 1), (4046419191158932631, 1)], hprime := hprime_4173, heq := rfl },
  { C := 125067215, D := 65691648, P := 203925573557, Q := 194122414080, lo := 653336, hi := 1306670, k := 39037255573925, N0 := 650475596167823714913061494303827664475, pe := [(5, 2), (7, 1), (23, 1), (97, 1), (8677, 1), (9817, 1), (69067, 1), (2256227, 1), (125513839791727, 1)], hprime := hprime_4174, heq := rfl },
  { C := 125067215, D := 65691648, P := 203915344631, Q := 194112676800, lo := 653516, hi := 1307028, k := 39024602360135, N0 := 650410341697196096745410348448076551865, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (89, 1), (298811524309643, 1), (646407445503963497, 1)], hprime := hprime_4175, heq := rfl },
  { C := 125067215, D := 65691648, P := 15335514991, Q := 14598302400, lo := 653528, hi := 1307053, k := 2934801590335, N0 := 3678615127128840263771151472032585665, pe := [(5, 1), (23, 1), (50233871, 1), (77705977, 1), (8194744941439614013, 1)], hprime := hprime_4176, heq := rfl },
  { C := 125067215, D := 65691648, P := 68744061343, Q := 65439380160, lo := 653632, hi := 1307260, k := 13153659637615, N0 := 73919325474517956407880871291930685585, pe := [(5, 1), (7, 1), (47, 1), (1523, 1), (1905257, 1), (2009911, 1), (7704807571689431513, 1)], hprime := hprime_4177, heq := rfl },
  { C := 125067215, D := 65691648, P := 135582053473, Q := 129064320000, lo := 654057, hi := 1308110, k := 25925749532305, N0 := 287535874113837211394966829846000867695, pe := [(5, 1), (7, 1), (109, 1), (318085907, 1), (983737481, 1), (240865083505814059, 1)], hprime := hprime_4178, heq := rfl },
  { C := 125067215, D := 65691648, P := 10819456339, Q := 10299340800, lo := 654081, hi := 1308160, k := 2068798450915, N0 := 1831042815172845169375471096341517085, pe := [(5, 1), (7, 1), (1303, 1), (8714158875421, 1), (4607449308407646637, 1)], hprime := hprime_4179, heq := rfl },
  { C := 125067215, D := 65691648, P := 203881248211, Q := 194080219200, lo := 654113, hi := 1308223, k := 38982424980835, N0 := 650192850435359753114739873127687787165, pe := [(5, 1), (7, 1), (23, 1), (92831, 1), (486865439, 1), (17870813971218826585817, 1)], hprime := hprime_4180, heq := rfl },
  { C := 125067215, D := 65691648, P := 32255483059, Q := 30704889600, lo := 654432, hi := 1308861, k := 6164295310915, N0 := 16274015389011581393601837693423985085, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (71, 1), (823, 1), (8161, 1), (985890824195923664958283, 1)], hprime := hprime_4181, heq := rfl },
  { C := 125067215, D := 65691648, P := 8021991119, Q := 7636356000, lo := 654590, hi := 1309176, k := 1532701312415, N0 := 1006588525279845161849294280971647585, pe := [(5, 1), (7, 1), (13, 2), (37, 1), (4599339861003153511911056548727, 1)], hprime := hprime_4182, heq := rfl },
  { C := 125067215, D := 65691648, P := 90854122897, Q := 86486561280, lo := 654595, hi := 1309186, k := 17358676857025, N0 := 129115060105248347124260140391203565375, pe := [(5, 3), (7, 1), (257, 1), (1241137349063, 1), (462610920411755930779, 1)], hprime := hprime_4183, heq := rfl },
  { C := 125067215, D := 65691648, P := 135568358489, Q := 129051283200, lo := 654603, hi := 1309202, k := 25901504589065, N0 := 287477789358876698553997340293621682935, pe := [(5, 1), (7, 1), (19, 1), (432297427607333381284206526757325839, 1)], hprime := hprime_4184, heq := rfl },
  { C := 125067215, D := 65691648, P := 203843742149, Q := 194044515840, lo := 654772, hi := 1309541, k := 38936029863605, N0 := 649953652054255702893360061890018238795, pe := [(5, 1), (7, 1), (23, 1), (883, 1), (2593, 1), (5197, 1), (13999, 1), (9012043, 1), (537836537143669, 1)], hprime := hprime_4185, heq := rfl },
  { C := 125067215, D := 65691648, P := 44485907699, Q := 42347370240, lo := 654835, hi := 1309667, k := 8496402522755, N0 := 30955123013196415196601636352005643645, pe := [(5, 1), (7, 1), (19, 1), (37, 1), (94191749062973, 1), (13356611789614929013, 1)], hprime := hprime_4186, heq := rfl },
  { C := 125067215, D := 65691648, P := 203833513223, Q := 194034778560, lo := 654952, hi := 1309901, k := 38923376649815, N0 := 649888423769757494246139697300609833385, pe := [(5, 1), (7, 1), (23, 1), (859, 1), (939830980368270911931597043074223, 1)], hprime := hprime_4187, heq := rfl },
  { C := 125067215, D := 65691648, P := 135558087251, Q := 129041505600, lo := 655013, hi := 1310023, k := 25883320881635, N0 := 287434229643141670507114396670090702365, pe := [(5, 1), (7, 1), (17, 1), (5233, 1), (240571, 1), (60510883, 1), (6341529562120184143, 1)], hprime := hprime_4188, heq := rfl },
  { C := 125067215, D := 65691648, P := 203823284297, Q := 194025041280, lo := 655132, hi := 1310261, k := 38910723436025, N0 := 649823198758525461788973180369494266375, pe := [(5, 3), (7, 1), (23, 1), (41, 1), (12849409545889843, 1), (61290377235395417, 1)], hprime := hprime_4189, heq := rfl },
  { C := 125067215, D := 65691648, P := 203813055371, Q := 194015304000, lo := 655312, hi := 1310622, k := 38898070222235, N0 := 649757977020559605521860511096671537765, pe := [(5, 1), (7, 1), (23, 1), (214033, 1), (113093377387009, 1), (33345545535202609, 1)], hprime := hprime_4190, heq := rfl },
  { C := 125067215, D := 65691648, P := 203809645729, Q := 194012058240, lo := 655373, hi := 1310742, k := 38893852484305, N0 := 649736237168630137030612698596462370095, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (3301, 1), (90353, 1), (1020365250043, 1), (10737433676083, 1)], hprime := hprime_4191, heq := rfl },
  { C := 125067215, D := 65691648, P := 135547816013, Q := 129031728000, lo := 655424, hi := 1310845, k := 25865137174205, N0 := 287390673227822662389240744652919785795, pe := [(5, 1), (7, 1), (37, 1), (24291143, 1), (9135976013554588588993997707, 1)], hprime := hprime_4192, heq := rfl },
  { C := 125067215, D := 65691648, P := 68730197111, Q := 65426182080, lo := 655812, hi := 1311620, k := 13107292719815, N0 := 73889512157424564514366989350979843385, pe := [(5, 1), (7, 1), (159553, 1), (787333, 1), (16805495648020860456734039, 1)], hprime := hprime_4193, heq := rfl },
  { C := 125067215, D := 65691648, P := 203782368593, Q := 193986092160, lo := 655854, hi := 1311705, k := 38860110580865, N0 := 649562331446259093860845589227960382335, pe := [(5, 1), (7, 1), (23, 1), (14771, 1), (54627968892063481268344392233057, 1)], hprime := hprime_4194, heq := rfl },
  { C := 125067215, D := 65691648, P := 44482392277, Q := 42344023680, lo := 656177, hi := 1312350, k := 8478358550725, N0 := 30950230759619386754302473332124239675, pe := [(5, 2), (7, 2), (31, 1), (5077, 1), (3835650938839, 1), (41852351861882591, 1)], hprime := hprime_4195, heq := rfl },
  { C := 125067215, D := 65691648, P := 203748272173, Q := 193953634560, lo := 656457, hi := 1312910, k := 38817933201565, N0 := 649344982025957051799175179100261281635, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (25533163, 1), (444955564135475399048805859, 1)], hprime := hprime_4196, heq := rfl },
  { C := 125067215, D := 65691648, P := 203731223963, Q := 193937405760, lo := 656758, hi := 1313514, k := 38796844511915, N0 := 649236320954415098226897672612631891285, pe := [(5, 1), (7, 1), (23, 1), (806504746527223724505462947344884337, 1)], hprime := hprime_4197, heq := rfl },
  { C := 125067215, D := 65691648, P := 90830008583, Q := 86463605760, lo := 656759, hi := 1313514, k := 17296891478615, N0 := 129046529645286439249548136452560092585, pe := [(5, 1), (7, 1), (9222865661, 1), (933431189819, 1), (428282268479309, 1)], hprime := hprime_4198, heq := rfl },
  { C := 125067215, D := 65691648, P := 135510154807, Q := 128995876800, lo := 656935, hi := 1313867, k := 25798463580295, N0 := 287230994608545580905227959888818083705, pe := [(5, 1), (7, 1), (97441, 1), (209173, 1), (3146215098233, 1), (127975692827327, 1)], hprime := hprime_4199, heq := rfl },
  { C := 125067215, D := 65691648, P := 32251911221, Q := 30701489280, lo := 657069, hi := 1314135, k := 6138877347365, N0 := 16270411255279257452958727956028815835, pe := [(5, 1), (7, 1), (23, 1), (4049, 1), (6449, 1), (2497491829127, 1), (309926291970761, 1)], hprime := hprime_4200, heq := rfl },
  { C := 125067215, D := 65691648, P := 203707356469, Q := 193914685440, lo := 657182, hi := 1314360, k := 38767320346405, N0 := 649084210729498518779293785935317323995, pe := [(5, 1), (7, 1), (23, 2), (28463, 1), (1231676501035035746630663340791, 1)], hprime := hprime_4201, heq := rfl },
  { C := 125067215, D := 65691648, P := 135499883569, Q := 128986099200, lo := 657349, hi := 1314694, k := 25780279872865, N0 := 287187453595167999122731002034660799135, pe := [(5, 1), (7, 1), (17, 1), (86165753, 1), (66645291035581, 1), (84051281754481, 1)], hprime := hprime_4202, heq := rfl },
  { C := 125067215, D := 65691648, P := 135496459823, Q := 128982840000, lo := 657487, hi := 1314970, k := 25774218637055, N0 := 287172940657467920735011858662466162945, pe := [(5, 1), (7, 1), (3102587155890749, 1), (2644548162350111954023, 1)], hprime := hprime_4203, heq := rfl },
  { C := 125067215, D := 65691648, P := 50193383957, Q := 47780409600, lo := 6576445, hi := 13152887, k := 954550371845, N0 := 39407599101876372797140735214401436155, pe := [(5, 1), (7, 1), (19, 1), (487, 1), (121682849120366746837753733042261, 1)], hprime := hprime_4204, heq := rfl },
  { C := 125067215, D := 65691648, P := 90819673877, Q := 86453767680, lo := 657691, hi := 1315378, k := 17270412030725, N0 := 129017165017078294191997398973207399675, pe := [(5, 2), (7, 1), (41, 1), (1627, 1), (11051927728045529099922895131863, 1)], hprime := hprime_4205, heq := rfl },
  { C := 125067215, D := 65691648, P := 135489612331, Q := 128976321600, lo := 657763, hi := 1315522, k := 25762096165435, N0 := 287143915882206437269243335786863578565, pe := [(5, 1), (7, 1), (90492024529, 1), (346649860061, 1), (261535255281011, 1)], hprime := hprime_4206, heq := rfl },
  { C := 125067215, D := 65691648, P := 34568722411, Q := 32906926080, lo := 657898, hi := 1315794, k := 6571566904315, N0 := 18691935626661566448297675562486778885, pe := [(5, 1), (7, 1), (774773, 1), (1762703911, 1), (391050086790432116237, 1)], hprime := hprime_4207, heq := rfl },
  { C := 125067215, D := 65691648, P := 122249986549, Q := 116372995200, lo := 6580935, hi := 13161867, k := 2323297288165, N0 := 233767786255802286093729528165256183835, pe := [(5, 1), (7, 1), (24697, 1), (63383629, 1), (4266731530059176844622837, 1)], hprime := hprime_4208, heq := rfl },
  { C := 125067215, D := 65691648, P := 10815503201, Q := 10295577600, lo := 658188, hi := 1316373, k := 2055139114385, N0 := 1829705014681698797360493577179349615, pe := [(5, 1), (7, 1), (131, 1), (337, 1), (1184163955280377438596697123687, 1)], hprime := hprime_4209, heq := rfl },
  { C := 125067215, D := 65691648, P := 135475917347, Q := 128963284800, lo := 658316, hi := 1316629, k := 25737851222195, N0 := 287085870732238163576385345510805161805, pe := [(5, 1), (7, 1), (29, 1), (208008319, 1), (1359768800382900826279518373, 1)], hprime := hprime_4210, heq := rfl },
  { C := 125067215, D := 65691648, P := 203635753987, Q := 193846524480, lo := 658455, hi := 1316907, k := 38678747849875, N0 := 648627986981443869311574482740939676525, pe := [(5, 2), (7, 1), (23, 1), (48442453, 1), (3973588805951, 1), (837183670776767, 1)], hprime := hprime_4211, heq := rfl },
  { C := 125067215, D := 65691648, P := 31473250537, Q := 29960219520, lo := 6585024, hi := 13170046, k := 597761293465, N0 := 15494237970767919523145552638540940135, pe := [(5, 1), (7, 1), (23, 1), (1873661129, 1), (1740272449327, 1), (5902908477229, 1)], hprime := hprime_4212, heq := rfl },
  { C := 125067215, D := 65691648, P := 90809339171, Q := 86443929600, lo := 658626, hi := 1317248, k := 17243932582835, N0 := 128987803730221181267699305733322841165, pe := [(5, 1), (7, 1), (142559, 1), (25851512853369217811111651162641, 1)], hprime := hprime_4213, heq := rfl },
  { C := 125067215, D := 65691648, P := 135465646109, Q := 128953507200, lo := 658731, hi := 1317460, k := 25719667514765, N0 := 287042340720247314890586026344514757235, pe := [(5, 1), (7, 1), (113, 1), (211, 1), (2403806833, 1), (112013518469, 1), (1277459132111, 1)], hprime := hprime_4214, heq := rfl },
  { C := 125067215, D := 65691648, P := 44475361433, Q := 42337330560, lo := 658878, hi := 1317752, k := 8442270606665, N0 := 30940447412339733195621515462991780535, pe := [(5, 1), (7, 1), (179, 1), (3833, 1), (4406431, 1), (292401584021625411207353, 1)], hprime := hprime_4215, heq := rfl },
  { C := 125067215, D := 65691648, P := 203605067209, Q := 193817312640, lo := 659003, hi := 1318002, k := 38640788208505, N0 := 648432511616984519533359639103456117895, pe := [(5, 1), (7, 1), (23, 1), (479, 1), (1681641389584887043486973739554341, 1)], hprime := hprime_4216, heq := rfl },
  { C := 125067215, D := 65691648, P := 203588018999, Q := 193801083840, lo := 659307, hi := 1318611, k := 38619699518855, N0 := 648323926921653343729005244642659623545, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (3581, 1), (17300095327709787101110968948173, 1)], hprime := hprime_4217, heq := rfl },
  { C := 125067215, D := 65691648, P := 203584609357, Q := 193797838080, lo := 659368, hi := 1318733, k := 38615481780925, N0 := 648302211073675833964818981636597937475, pe := [(5, 2), (7, 1), (23, 1), (161068872316441200985048194195428059, 1)], hprime := hprime_4218, heq := rfl },
  { C := 125067215, D := 65691648, P := 10814373733, Q := 10294502400, lo := 659371, hi := 1318740, k := 2051236446805, N0 := 1829322875766426743458461470465441195, pe := [(5, 1), (7, 1), (13, 1), (263, 1), (449, 1), (9730393, 1), (21006581647, 1), (166567823677, 1)], hprime := hprime_4219, heq := rfl },
  { C := 125067215, D := 65691648, P := 24442043359, Q := 23267059200, lo := 659654, hi := 1319305, k := 4634103748015, N0 := 9344641332512045307917746933674043985, pe := [(5, 1), (7, 1), (31, 1), (43, 1), (3169, 1), (3527, 1), (47317, 1), (4138105379, 1), (91520418343, 1)], hprime := hprime_4220, heq := rfl },
  { C := 125067215, D := 65691648, P := 122246562803, Q := 116369736000, lo := 6597964, hi := 13195925, k := 2317236052355, N0 := 233754692496990777180005775527889067645, pe := [(5, 1), (7, 1), (37, 1), (4933, 1), (126845947, 1), (113178320389, 1), (2548822629329, 1)], hprime := hprime_4221, heq := rfl },
  { C := 125067215, D := 65691648, P := 175049315459, Q := 166634072640, lo := 6599758, hi := 13199513, k := 3317233044755, N0 := 479300472902165188192723181441872081645, pe := [(5, 1), (7, 1), (23, 1), (16394921, 1), (106203793, 1), (341950010352439382513, 1)], hprime := hprime_4222, heq := rfl },
  { C := 125067215, D := 65691648, P := 90792114661, Q := 86427532800, lo := 660190, hi := 1320378, k := 17199800169685, N0 := 128938875677350508912208359754555542315, pe := [(5, 1), (7, 1), (2153, 1), (15907, 1), (135277, 1), (180189277, 1), (4412966366808851, 1)], hprime := hprime_4223, heq := rfl },
  { C := 125067215, D := 65691648, P := 203536874369, Q := 193752397440, lo := 660223, hi := 1320443, k := 38556433449905, N0 := 647998227390096086150172855565150780495, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (3105863, 1), (87063168557, 1), (30689473613222617, 1)], hprime := hprime_4224, heq := rfl },
  { C := 125067215, D := 65691648, P := 44471846011, Q := 42333984000, lo := 660237, hi := 1320470, k := 8424226634635, N0 := 30935556318637108079239720613740725365, pe := [(5, 1), (7, 1), (23, 1), (189848423, 1), (12757584899737, 1), (15866699214943, 1)], hprime := hprime_4225, heq := rfl },
  { C := 125067215, D := 65691648, P := 135427984903, Q := 128917656000, lo := 660260, hi := 1320517, k := 25652993920855, N0 := 286882758913173484657512462033641599145, pe := [(5, 1), (7, 1), (4451, 1), (232363135584211, 1), (7925224652544471227, 1)], hprime := hprime_4226, heq := rfl },
  { C := 125067215, D := 65691648, P := 90788669759, Q := 86424253440, lo := 660504, hi := 1321006, k := 17190973687055, N0 := 128929091180560051818861051971958127345, pe := [(5, 1), (7, 2), (89, 1), (23873, 1), (1064153, 1), (35740902133, 1), (6512057824777, 1)], hprime := hprime_4227, heq := rfl },
  { C := 125067215, D := 65691648, P := 2477310733, Q := 2358217600, lo := 6605166, hi := 13210328, k := 46907291005, N0 := 95994862833915059604638962565220995, pe := [(5, 1), (23, 1), (263, 1), (48947111, 1), (64843633127042280919841, 1)], hprime := hprime_4228, heq := rfl },
  { C := 125067215, D := 65691648, P := 84704972827, Q := 80632903680, lo := 6607074, hi := 13214144, k := 1603405362475, N0 := 112228934260029187290177031992795187925, pe := [(5, 2), (7, 1), (167, 1), (5554065283042553, 1), (691415862301854581, 1)], hprime := hprime_4229, heq := rfl },
  { C := 125067215, D := 65691648, P := 175045905817, Q := 166630826880, lo := 6608031, hi := 13216060, k := 3313015306825, N0 := 479281801191731535178615240648150107575, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (340762021, 1), (4092238763, 1), (4494271481467379, 1)], hprime := hprime_4230, heq := rfl },
  { C := 125067215, D := 65691648, P := 135414289919, Q := 128904619200, lo := 660818, hi := 1321632, k := 25628748977615, N0 := 286824740166533370396728804608463694385, pe := [(5, 1), (7, 1), (463581201344477, 1), (17677577417763212726743, 1)], hprime := hprime_4231, heq := rfl },
  { C := 125067215, D := 65691648, P := 6818366939, Q := 6490592640, lo := 660986, hi := 1321969, k := 1290127736555, N0 := 727190764225604189420815259049197845, pe := [(5, 1), (7, 1), (23, 2), (727, 1), (599939, 1), (1361021, 1), (66163474874666471, 1)], hprime := hprime_4232, heq := rfl },
  { C := 125067215, D := 65691648, P := 203492549023, Q := 193710202560, lo := 661019, hi := 1322036, k := 38501602856815, N0 := 647716020655462470314051482121231626385, pe := [(5, 1), (7, 1), (23, 1), (37, 2), (463, 1), (1997, 1), (2161, 1), (2323421, 1), (2979107, 1), (42496921969, 1)], hprime := hprime_4233, heq := rfl },
  { C := 125067215, D := 65691648, P := 203485729739, Q := 193703711040, lo := 661142, hi := 1322281, k := 38493167380955, N0 := 647672609690193233322686657944962897445, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (42345381476965886454572517681919771, 1)], hprime := hprime_4234, heq := rfl },
  { C := 125067215, D := 65691648, P := 135386899951, Q := 128878545600, lo := 661936, hi := 1323870, k := 25580259091135, N0 := 286708720275471914829877711658694892865, pe := [(5, 1), (7, 1), (11503194193, 1), (712122005828710990944738523, 1)], hprime := hprime_4235, heq := rfl },
  { C := 125067215, D := 65691648, P := 29352964483, Q := 27941901120, lo := 661964, hi := 1323926, k := 5545768966675, N0 := 13476947990761450604166287555210847725, pe := [(5, 2), (7, 1), (31, 1), (1274041, 1), (1949882338464767534778861797, 1)], hprime := hprime_4236, heq := rfl },
  { C := 125067215, D := 65691648, P := 203420946541, Q := 193642041600, lo := 662310, hi := 1324618, k := 38413030360285, N0 := 647260278077535720784247784695901223715, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (42318422888364545327508845027518877, 1)], hprime := hprime_4237, heq := rfl },
  { C := 125067215, D := 65691648, P := 90768000347, Q := 86404577280, lo := 662394, hi := 1324786, k := 17138014791275, N0 := 128870391996303050903033375168465951125, pe := [(5, 3), (7, 1), (6109997, 1), (50532865523677, 1), (477012954339223, 1)], hprime := hprime_4238, heq := rfl },
  { C := 125067215, D := 65691648, P := 175039086533, Q := 166624335360, lo := 6624641, hi := 13249280, k := 3304579830965, N0 := 479244458861952954547083974946803772235, pe := [(5, 1), (7, 1), (23, 1), (797, 1), (1657, 1), (450796348940945277254538420563, 1)], hprime := hprime_4239, heq := rfl },
  { C := 125067215, D := 65691648, P := 34561606943, Q := 32900152320, lo := 662516, hi := 1325030, k := 6524417972975, N0 := 18684241295264909944380464839241393425, pe := [(5, 2), (7, 1), (73, 1), (152297, 1), (208795021, 1), (1384653079, 1), (33217129229, 1)], hprime := hprime_4240, heq := rfl },
  { C := 125067215, D := 65691648, P := 203403898331, Q := 193625812800, lo := 662619, hi := 1325234, k := 38391941670635, N0 := 647151791580189830681508819983889881365, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (1093, 1), (339307, 1), (52870502659275174454825823, 1)], hprime := hprime_4241, heq := rfl },
  { C := 125067215, D := 65691648, P := 10810985329, Q := 10291276800, lo := 662949, hi := 1325895, k := 2039528444065, N0 := 1828176698477901388120262404162563935, pe := [(5, 1), (7, 1), (617, 1), (4754531, 1), (11495563, 1), (1548913024132614541, 1)], hprime := hprime_4242, heq := rfl },
  { C := 125067215, D := 65691648, P := 203383440479, Q := 193606338240, lo := 662989, hi := 1325975, k := 38366635243055, N0 := 647021619785350741921752837076550011345, pe := [(5, 1), (7, 1), (23, 1), (6247, 1), (128662328309708061990849339275707, 1)], hprime := hprime_4243, heq := rfl },
  { C := 125067215, D := 65691648, P := 203380030837, Q := 193603092480, lo := 663051, hi := 1326099, k := 38362417505125, N0 := 646999925759147740091258891792440581275, pe := [(5, 2), (7, 1), (23, 1), (29, 1), (1283, 1), (7013, 1), (616041334468031810592460001, 1)], hprime := hprime_4244, heq := rfl },
  { C := 125067215, D := 65691648, P := 203373211553, Q := 193596600960, lo := 663174, hi := 1326346, k := 38353982029265, N0 := 646956538797830461826955617110319333935, pe := [(5, 1), (7, 1), (23, 1), (803672719003516101648392070944496067, 1)], hprime := hprime_4245, heq := rfl },
  { C := 125067215, D := 65691648, P := 203369801911, Q := 193593355200, lo := 663236, hi := 1326469, k := 38349764291335, N0 := 646934845862716185393146287712307516665, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (30467, 1), (179041, 1), (33140853679, 1), (75347140226459, 1)], hprime := hprime_4246, heq := rfl },
  { C := 125067215, D := 65691648, P := 90757665641, Q := 86394739200, lo := 663344, hi := 1326685, k := 17111535343385, N0 := 128841047416201098644998503125922064615, pe := [(5, 1), (7, 1), (4009151, 1), (918192600707738718211686237139, 1)], hprime := hprime_4247, heq := rfl },
  { C := 125067215, D := 65691648, P := 68681672299, Q := 65379988800, lo := 663564, hi := 1327126, k := 12945008507515, N0 := 73785212903134456421623495518640260485, pe := [(5, 1), (7, 1), (103, 1), (74481129820247, 1), (274800684242558162231, 1)], hprime := hprime_4248, heq := rfl },
  { C := 125067215, D := 65691648, P := 135345814999, Q := 128839435200, lo := 663622, hi := 1327242, k := 25507524261415, N0 := 286534734444426663866391626985509210585, pe := [(5, 1), (7, 1), (739, 1), (189271, 1), (314839271, 1), (185905320057618716369, 1)], hprime := hprime_4249, heq := rfl },
  { C := 125067215, D := 65691648, P := 203328886207, Q := 193554406080, lo := 663979, hi := 1327955, k := 38299151436175, N0 := 646674559009651728501234347974703642225, pe := [(5, 2), (7, 1), (23, 1), (117320834386926319, 1), (1369445482978734871, 1)], hprime := hprime_4250, heq := rfl },
  { C := 125067215, D := 65691648, P := 18397735373, Q := 17513314560, lo := 663987, hi := 1327970, k := 3465369493565, N0 := 5294395099742099442070885006957469635, pe := [(5, 1), (7, 1), (47303, 1), (3197861265061472659282186878487, 1)], hprime := hprime_4251, heq := rfl },
  { C := 125067215, D := 65691648, P := 15326585273, Q := 14589801600, lo := 664045, hi := 1328086, k := 2886639948905, N0 := 3674332243290388366877596377767603095, pe := [(5, 1), (23, 1), (29, 1), (179, 1), (1918769, 1), (3207796884961670792485307, 1)], hprime := hprime_4252, heq := rfl },
  { C := 125067215, D := 65691648, P := 203287970503, Q := 193515456960, lo := 664724, hi := 1329445, k := 38248538581015, N0 := 646414324528846090650183970769785182185, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (593, 1), (1657, 1), (21265809359299, 1), (573563056893349, 1)], hprime := hprime_4253, heq := rfl },
  { C := 125067215, D := 65691648, P := 10809291127, Q := 10289664000, lo := 664753, hi := 1329503, k := 2033674442695, N0 := 1827603744528364789033105076295477305, pe := [(5, 1), (7, 2), (389, 1), (401, 1), (7049236237, 1), (6783907472238299173, 1)], hprime := hprime_4254, heq := rfl },
  { C := 125067215, D := 65691648, P := 34558049209, Q := 32896765440, lo := 664850, hi := 1329698, k := 6500843507305, N0 := 18680394723555264175361355415250547095, pe := [(5, 1), (7, 1), (5323, 1), (1347161561, 1), (74428943751421146917039, 1)], hprime := hprime_4255, heq := rfl },
  { C := 125067215, D := 65691648, P := 203277741577, Q := 193505719680, lo := 664910, hi := 1329818, k := 38235885367225, N0 := 646349274091810121662555995614287663175, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (823, 1), (9949, 1), (116993, 1), (12894926907574525795649, 1)], hprime := hprime_4256, heq := rfl },
  { C := 125067215, D := 65691648, P := 175028857607, Q := 166614598080, lo := 6649716, hi := 13299429, k := 3291926617175, N0 := 479188448095006897091498616110028301225, pe := [(5, 2), (7, 1), (23, 1), (31045657169, 1), (125510185901, 1), (30553475921861, 1)], hprime := hprime_4257, heq := rfl },
  { C := 125067215, D := 65691648, P := 135311577539, Q := 128806843200, lo := 665035, hi := 1330066, k := 25446911903315, N0 := 286389786590306976084711231613366368685, pe := [(5, 1), (7, 1), (193, 1), (2251, 1), (65088773, 1), (289368060096386036584969, 1)], hprime := hprime_4258, heq := rfl },
  { C := 125067215, D := 65691648, P := 203270922293, Q := 193499228160, lo := 665035, hi := 1330067, k := 38227449891365, N0 := 646305908952267351331945038654118671835, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (49211727793, 1), (276516863080879274180381, 1)], hprime := hprime_4259, heq := rfl },
  { C := 125067215, D := 65691648, P := 203260693367, Q := 193489490880, lo := 665222, hi := 1330440, k := 38214796677575, N0 := 646240863970675009327740142929109216825, pe := [(5, 2), (7, 1), (23, 1), (5584551211, 1), (28750159202404315812450563, 1)], hprime := hprime_4260, heq := rfl },
  { C := 125067215, D := 65691648, P := 135304730047, Q := 128800324800, lo := 665318, hi := 1330633, k := 25434789431695, N0 := 286360801420037731767054208014084552305, pe := [(5, 1), (7, 1), (103, 1), (149, 1), (4073, 1), (130890347775077364952500358033, 1)], hprime := hprime_4261, heq := rfl },
  { C := 125067215, D := 65691648, P := 6817392817, Q := 6489665280, lo := 665476, hi := 1330949, k := 1281239968225, N0 := 726982988016041736449052106570438175, pe := [(5, 2), (7, 1), (23, 1), (4157, 1), (56929, 1), (907223, 1), (66185783, 1), (12710599091, 1)], hprime := hprime_4262, heq := rfl },
  { C := 125067215, D := 65691648, P := 68667808067, Q := 65366790720, lo := 665815, hi := 1331627, k := 12898641589715, N0 := 73755426646347786547855380983968483885, pe := [(5, 1), (7, 1), (149, 1), (150767, 1), (1146419, 1), (35031734057, 1), (2335760786999, 1)], hprime := hprime_4263, heq := rfl },
  { C := 125067215, D := 65691648, P := 8017173313, Q := 7631769600, lo := 665826, hi := 1331648, k := 1505931368305, N0 := 1005379798950726345204371487018903695, pe := [(5, 1), (7, 1), (13, 1), (73, 1), (633586091549, 1), (47773852336736208677, 1)], hprime := hprime_4264, heq := rfl },
  { C := 125067215, D := 65691648, P := 135291035063, Q := 128787288000, lo := 665885, hi := 1331768, k := 25410544488455, N0 := 286302835480053936370419216290667671545, pe := [(5, 1), (7, 1), (8167, 1), (32213, 1), (6499373, 1), (3820971137, 1), (1252041308197, 1)], hprime := hprime_4265, heq := rfl },
  { C := 125067215, D := 65691648, P := 90726661523, Q := 86365224960, lo := 666210, hi := 1332417, k := 17032096999715, N0 := 128753033724001434670409752435099211485, pe := [(5, 1), (7, 1), (331, 1), (45919061, 1), (4558639837, 1), (53092497189639613, 1)], hprime := hprime_4266, heq := rfl },
  { C := 125067215, D := 65691648, P := 203199319811, Q := 193431067200, lo := 666344, hi := 1332686, k := 38138877394835, N0 := 645850662819710657293641569403202093165, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (131, 1), (2699, 1), (48279658677143176938259900871, 1)], hprime := hprime_4267, heq := rfl },
  { C := 125067215, D := 65691648, P := 203185681243, Q := 193418084160, lo := 666595, hi := 1333186, k := 38122006443115, N0 := 645763967455464329326327363837987720085, pe := [(5, 1), (7, 1), (23, 1), (233, 1), (853, 1), (41928527065273, 1), (96263881667701261, 1)], hprime := hprime_4268, heq := rfl },
  { C := 125067215, D := 65691648, P := 203178861959, Q := 193411592640, lo := 666720, hi := 1333437, k := 38113570967255, N0 := 645720621955518616136039492827575759145, pe := [(5, 1), (7, 1), (23, 1), (134521801, 1), (5962880459638538404641557389, 1)], hprime := hprime_4269, heq := rfl },
  { C := 125067215, D := 65691648, P := 13204290403, Q := 12569530176, lo := 666721, hi := 1333439, k := 2476939902451, N0 := 2727204746049843227331737560915411469, pe := [(7, 1), (17, 1), (23, 1), (4021, 1), (17299, 1), (112461631127, 1), (127374794590789, 1)], hprime := hprime_4270, heq := rfl },
  { C := 125067215, D := 65691648, P := 203168633033, Q := 193401855360, lo := 666908, hi := 1333812, k := 38100917753465, N0 := 645655606433321859842319226027201849735, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (283, 1), (233007821, 1), (539083841, 1), (382419286038431, 1)], hprime := hprime_4271, heq := rfl },
  { C := 125067215, D := 65691648, P := 68660875951, Q := 65360191680, lo := 666947, hi := 1333890, k := 12875458130815, N0 := 73740535772980011779283471000489184385, pe := [(5, 1), (7, 1), (449, 1), (35671, 1), (131545688649440470231717672109, 1)], hprime := hprime_4272, heq := rfl },
  { C := 125067215, D := 65691648, P := 90716326817, Q := 86355386880, lo := 667172, hi := 1334340, k := 17005617551825, N0 := 128723702509303610945385457350427862575, pe := [(5, 2), (7, 2), (17, 1), (13370759, 1), (462293143158767926282285249, 1)], hprime := hprime_4273, heq := rfl },
  { C := 125067215, D := 65691648, P := 10807032191, Q := 10287513600, lo := 667175, hi := 1334346, k := 2025869107535, N0 := 1826839945612402293964835370545356465, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (727, 1), (1085753, 1), (221154518859849464257871, 1)], hprime := hprime_4274, heq := rfl },
  { C := 125067215, D := 65691648, P := 187320103, Q := 178315200, lo := 667318, hi := 1334633, k := 35107176055, N0 := 548853432715344014632396934807945, pe := [(5, 1), (7, 1), (31, 1), (3067, 1), (17021, 1), (17808323833, 1), (544132610507, 1)], hprime := hprime_4275, heq := rfl },
  { C := 125067215, D := 65691648, P := 203144765539, Q := 193379135040, lo := 667346, hi := 1334690, k := 38071393587955, N0 := 645503916277564558118292455497468210445, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (1531, 1), (760166258218720289617338873211, 1)], hprime := hprime_4276, heq := rfl },
  { C := 125067215, D := 65691648, P := 203097030551, Q := 193333694400, lo := 668226, hi := 1336449, k := 38012345256935, N0 := 645200589429397499107785092856783959065, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (547, 1), (77118388861757465650588408807981, 1)], hprime := hprime_4277, heq := rfl },
  { C := 125067215, D := 65691648, P := 203093620909, Q := 193330448640, lo := 668289, hi := 1336575, k := 38008127519005, N0 := 645178925953678808384460392383407687395, pe := [(5, 1), (7, 1), (23, 1), (2729, 1), (19061983, 1), (15406808314307884020426577, 1)], hprime := hprime_4278, heq := rfl },
  { C := 125067215, D := 65691648, P := 15322758251, Q := 14586158400, lo := 668660, hi := 1337317, k := 2865999245435, N0 := 3672497485316426173179296994710130565, pe := [(5, 1), (23, 1), (73, 1), (103, 1), (373, 1), (17377, 1), (1743601, 1), (375813900440754469, 1)], hprime := hprime_4279, heq := rfl },
  { C := 125067215, D := 65691648, P := 12684991271, Q := 12075194880, lo := 668664, hi := 1337324, k := 2372613444215, N0 := 2516911546123648086794746734312942985, pe := [(5, 1), (7, 3), (10303, 1), (142442677604651824459107510893, 1)], hprime := hprime_4280, heq := rfl },
  { C := 125067215, D := 65691648, P := 135219136397, Q := 128718844800, lo := 668882, hi := 1337761, k := 25283258536445, N0 := 285998610557272925134189848261564247555, pe := [(5, 1), (7, 1), (13, 1), (628568374851149286009208457717723621, 1)], hprime := hprime_4281, heq := rfl },
  { C := 125067215, D := 65691648, P := 203056114847, Q := 193294745280, lo := 668982, hi := 1337961, k := 37961732401775, N0 := 644940651724725169154950236670416180625, pe := [(5, 4), (7, 1), (13, 1), (23, 1), (32562521, 1), (392964779, 1), (38529986685708647, 1)], hprime := hprime_4282, heq := rfl },
  { C := 125067215, D := 65691648, P := 20707586239, Q := 19712125440, lo := 669005, hi := 1338008, k := 3871188595855, N0 := 6707281977986146651657426337054706545, pe := [(5, 1), (7, 2), (1289, 1), (12107, 1), (166794268241, 1), (10517436490891487, 1)], hprime := hprime_4283, heq := rfl },
  { C := 125067215, D := 65691648, P := 8015796797, Q := 7630459200, lo := 669110, hi := 1338216, k := 1498282812845, N0 := 1005034581948085316121245972169923155, pe := [(5, 1), (7, 1), (13, 1), (179, 1), (75550801, 1), (163334341041541232847079, 1)], hprime := hprime_4284, heq := rfl },
  { C := 125067215, D := 65691648, P := 203045885921, Q := 193285008000, lo := 669171, hi := 1338340, k := 37949079187985, N0 := 644875675481722527141876141769556332015, pe := [(5, 1), (7, 1), (23, 1), (1193, 1), (1739356429879, 1), (386056691769907021709, 1)], hprime := hprime_4285, heq := rfl },
  { C := 125067215, D := 65691648, P := 6794661737, Q := 6468026880, lo := 669234, hi := 1338465, k := 1269797344025, N0 := 722143137937362370550698598651014375, pe := [(5, 4), (7, 1), (23, 1), (7271111, 1), (986998791288100762095313, 1)], hprime := hprime_4286, heq := rfl },
  { C := 125067215, D := 65691648, P := 203042476279, Q := 193281762240, lo := 669235, hi := 1338466, k := 37944861450055, N0 := 644854017461447463401974520726668124345, pe := [(5, 1), (7, 1), (23, 1), (683, 1), (27539, 1), (42588923205591860821458461717, 1)], hprime := hprime_4287, heq := rfl },
  { C := 125067215, D := 65691648, P := 52206081173, Q := 49696416000, lo := 669320, hi := 1338638, k := 9755096092805, N0 := 42631419697274328277254036813843427195, pe := [(5, 1), (7, 1), (8731661537, 1), (139496996948161313299340521, 1)], hprime := hprime_4288, heq := rfl },
  { C := 125067215, D := 65691648, P := 24434758643, Q := 23260124160, lo := 669465, hi := 1338926, k := 4564832842115, N0 := 9339071794117289802417189871771881085, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (778966271, 1), (612780883645094966229679, 1)], hprime := hprime_4289, heq := rfl },
  { C := 125067215, D := 65691648, P := 203025428069, Q := 193265533440, lo := 669551, hi := 1339098, k := 37923772760405, N0 := 644745732815515771685889494942715149995, pe := [(5, 1), (7, 1), (23, 1), (167, 1), (35537, 1), (134956983548451832613498403721, 1)], hprime := hprime_4290, heq := rfl },
  { C := 125067215, D := 65691648, P := 34550933741, Q := 32889991680, lo := 669570, hi := 1339137, k := 6453694575965, N0 := 18672702768113337603202128442532547235, pe := [(5, 1), (7, 1), (13, 1), (41038907182666676050993688884686917, 1)], hprime := hprime_4291, heq := rfl },
  { C := 125067215, D := 65691648, P := 135202017667, Q := 128702548800, lo := 669600, hi := 1339197, k := 25252952357395, N0 := 285926199888186796549361073030727386605, pe := [(5, 1), (7, 1), (59, 1), (7204609, 1), (40866893, 1), (183193471, 1), (2567094569071, 1)], hprime := hprime_4292, heq := rfl },
  { C := 125067215, D := 65691648, P := 203022018427, Q := 193262287680, lo := 669614, hi := 1339224, k := 37919555022475, N0 := 644724076977418158739357105672022167925, pe := [(5, 2), (7, 1), (23, 1), (71, 1), (1112516281, 1), (1116849272531, 1), (1815719319937, 1)], hprime := hprime_4293, heq := rfl },
  { C := 125067215, D := 65691648, P := 203015199143, Q := 193255796160, lo := 669740, hi := 1339477, k := 37911119546615, N0 := 644680766392311658242976943016733816585, pe := [(5, 1), (7, 1), (23, 1), (297601, 1), (254489557001959, 1), (10574126003234083, 1)], hprime := hprime_4294, heq := rfl },
  { C := 125067215, D := 65691648, P := 135198593921, Q := 128699289600, lo := 669744, hi := 1339485, k := 25246891121585, N0 := 285911718854508244142065081853346702415, pe := [(5, 1), (7, 1), (109, 1), (257639, 1), (85344841, 1), (114448739, 1), (29780879800781, 1)], hprime := hprime_4295, heq := rfl },
  { C := 125067215, D := 65691648, P := 202991331649, Q := 193233075840, lo := 670183, hi := 1340364, k := 37881595381105, N0 := 644529190800870523170834840527249521295, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (233, 1), (480661, 1), (420535809659153934762146639, 1)], hprime := hprime_4296, heq := rfl },
  { C := 125067215, D := 65691648, P := 122226020327, Q := 116350180800, lo := 6702039, hi := 13404076, k := 2280868637495, N0 := 233676137645092436865351606785193186505, pe := [(5, 1), (7, 1), (57413, 1), (116288315809556539890344201181511, 1)], hprime := hprime_4297, heq := rfl },
  { C := 125067215, D := 65691648, P := 52202586907, Q := 49693089600, lo := 670325, hi := 1340648, k := 9739817367595, N0 := 42625712966399176304317568166145640405, pe := [(5, 1), (7, 1), (1013, 1), (5814371, 1), (206771856424835175182532121, 1)], hprime := hprime_4298, heq := rfl },
  { C := 125067215, D := 65691648, P := 68640079603, Q := 65340394560, lo := 670366, hi := 1340729, k := 12805907754115, N0 := 73695872172978928146816330185477641085, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (127, 1), (707933, 1), (18833929, 1), (1318641133098466403, 1)], hprime := hprime_4299, heq := rfl },
  { C := 125067215, D := 65691648, P := 202970873797, Q := 193213601280, lo := 670564, hi := 1341125, k := 37856288953525, N0 := 644399283049502980408755902055531948875, pe := [(5, 3), (7, 1), (23, 1), (27457, 1), (1166181307190446822500783770183, 1)], hprime := hprime_4300, heq := rfl },
  { C := 125067215, D := 65691648, P := 32234052031, Q := 30684487680, lo := 670588, hi := 1341173, k := 6011787529615, N0 := 16252396573716503704958954528217641585, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (380930424791198961794420591309449, 1)], hprime := hprime_4301, heq := rfl },
  { C := 125067215, D := 65691648, P := 8015108539, Q := 7629804000, lo := 670764, hi := 1341526, k := 1494458535115, N0 := 1004861995676282668953682428649304885, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (67, 1), (38459, 1), (50416571977697984179018147, 1)], hprime := hprime_4302, heq := rfl },
  { C := 125067215, D := 65691648, P := 10803643787, Q := 10284288000, lo := 670842, hi := 1341682, k := 2014161104795, N0 := 1825694546560072059322302379218735205, pe := [(5, 1), (7, 1), (132469, 1), (393772892754438948912533148827, 1)], hprime := hprime_4303, heq := rfl },
  { C := 125067215, D := 65691648, P := 202953825587, Q := 193197372480, lo := 670881, hi := 1341760, k := 37835200263875, N0 := 644291036591676677576632432284995422525, pe := [(5, 2), (7, 1), (23, 1), (47, 1), (22943, 1), (619677677, 1), (5533552663, 1), (43291062271, 1)], hprime := hprime_4304, heq := rfl },
  { C := 125067215, D := 65691648, P := 175004990113, Q := 166591877760, lo := 6708980, hi := 13417956, k := 3262402451665, N0 := 479057769034834559323119964162024351535, pe := [(5, 1), (7, 1), (23, 2), (59, 1), (67, 1), (4493682423941, 1), (1456582138528397953, 1)], hprime := hprime_4305, heq := rfl },
  { C := 125067215, D := 65691648, P := 202940187019, Q := 193184389440, lo := 671135, hi := 1342268, k := 37818329312155, N0 := 644204445971947987691041351785151878245, pe := [(5, 1), (7, 1), (23, 1), (599, 1), (1895538739, 1), (704803984319210120164669, 1)], hprime := hprime_4306, heq := rfl },
  { C := 125067215, D := 65691648, P := 202929958093, Q := 193174652160, lo := 671326, hi := 1342649, k := 37805676098365, N0 := 644139506825962009165244197011610864835, pe := [(5, 1), (7, 1), (23, 1), (21245557, 1), (37663088823932540366714381771, 1)], hprime := hprime_4307, heq := rfl },
  { C := 125067215, D := 65691648, P := 65174021603, Q := 62040874560, lo := 6713293, hi := 13426584, k := 1214178304115, N0 := 66440985148925766237306824327581491085, pe := [(5, 1), (7, 1), (33453483383, 1), (56744878841601947367276457, 1)], hprime := hprime_4308, heq := rfl },
  { C := 125067215, D := 65691648, P := 13200426251, Q := 12565851648, lo := 671515, hi := 1343027, k := 2458535810843, N0 := 2725608752011068276383519637323163877, pe := [(7, 1), (17, 1), (23, 1), (5819327, 1), (171125983012661138579090123, 1)], hprime := hprime_4309, heq := rfl },
  { C := 125067215, D := 65691648, P := 202919729167, Q := 193164914880, lo := 671517, hi := 1343031, k := 37793022884575, N0 := 644074570953242206829500889896362689825, pe := [(5, 2), (7, 1), (23, 1), (79, 1), (3322607, 1), (49853884159, 1), (12228275113130519, 1)], hprime := hprime_4310, heq := rfl },
  { C := 125067215, D := 65691648, P := 90668098189, Q := 86309475840, lo := 671698, hi := 1343392, k := 16882046795005, N0 := 128586867687466302879390376343818011395, pe := [(5, 1), (7, 2), (1721, 1), (390721, 1), (195030269933, 1), (4002035041116907, 1)], hprime := hprime_4311, heq := rfl },
  { C := 125067215, D := 65691648, P := 84694638121, Q := 80623065600, lo := 6717199, hi := 13434395, k := 1576925914585, N0 := 112201549939199419873693447104890149415, pe := [(5, 1), (7, 1), (16120882697, 1), (198857508608259057813007877, 1)], hprime := hprime_4312, heq := rfl },
  { C := 125067215, D := 65691648, P := 15320206903, Q := 14583729600, lo := 671774, hi := 1343545, k := 2852238776455, N0 := 3671274567890814250465791196547655545, pe := [(5, 1), (23, 1), (677, 1), (35969, 1), (4678211, 1), (16265940923, 1), (17228322647, 1)], hprime := hprime_4313, heq := rfl },
  { C := 125067215, D := 65691648, P := 34547376007, Q := 32886604800, lo := 671955, hi := 1343908, k := 6430120110295, N0 := 18668857384381056800062010893805393705, pe := [(5, 1), (7, 1), (533395925268030194287486025537296963, 1)], hprime := hprime_4314, heq := rfl },
  { C := 125067215, D := 65691648, P := 29342185501, Q := 27931639680, lo := 671966, hi := 1343929, k := 5461219335565, N0 := 13467051508150420191661765286402859635, pe := [(5, 1), (7, 1), (3613, 1), (16481, 1), (6461791725997596311756476037, 1)], hprime := hprime_4315, heq := rfl },
  { C := 125067215, D := 65691648, P := 25016358239, Q := 23813764800, lo := 672094, hi := 1344186, k := 4655198746415, N0 := 9788942539777061297619000527769061585, pe := [(5, 1), (7, 1), (139, 1), (247739, 1), (532006801, 1), (15266566373195714611, 1)], hprime := hprime_4316, heq := rfl },
  { C := 125067215, D := 65691648, P := 13009587779, Q := 12384187200, lo := 672124, hi := 1344244, k := 2420799445715, N0 := 2647370199187694294746163860178986285, pe := [(5, 1), (7, 1), (17, 1), (607, 1), (107069, 1), (497309, 1), (3068851, 1), (44858335081699, 1)], hprime := hprime_4317, heq := rfl },
  { C := 125067215, D := 65691648, P := 135136966493, Q := 128640624000, lo := 672344, hi := 1344685, k := 25137788877005, N0 := 285651122956198679461913781181335602995, pe := [(5, 1), (7, 1), (191, 1), (577, 1), (122221183414489, 1), (605915728924131559, 1)], hprime := hprime_4318, heq := rfl },
  { C := 125067215, D := 65691648, P := 20332014349, Q := 19354608000, lo := 672387, hi := 1344772, k := 3781858499965, N0 := 6466189367189161096930511413144380035, pe := [(5, 1), (7, 1), (13, 1), (14211405202613540872374750358559077, 1)], hprime := hprime_4319, heq := rfl },
  { C := 125067215, D := 65691648, P := 22858495603, Q := 21759635520, lo := 672637, hi := 1345271, k := 4250219318275, N0 := 8173026234329466603321818275590960125, pe := [(5, 3), (7, 1), (17, 1), (103, 1), (191, 1), (214213, 1), (51700514819, 1), (2521823198129, 1)], hprime := hprime_4320, heq := rfl },
  { C := 125067215, D := 65691648, P := 301188583, Q := 286709760, lo := 672676, hi := 1345349, k := 55998562615, N0 := 1418941903589264959284400929488585, pe := [(5, 1), (17, 1), (63727, 1), (193153, 1), (1356190683155576009771, 1)], hprime := hprime_4321, heq := rfl },
  { C := 125067215, D := 65691648, P := 90654318581, Q := 86296358400, lo := 673003, hi := 1346003, k := 16846740864485, N0 := 128547785389488343393545215871230591515, pe := [(5, 1), (7, 1), (19, 1), (443, 1), (23893, 1), (18262849677660988114254559909, 1)], hprime := hprime_4322, heq := rfl },
  { C := 125067215, D := 65691648, P := 135116424017, Q := 128621068800, lo := 673216, hi := 1346429, k := 25101421462145, N0 := 285564284060090317333937680474879081855, pe := [(5, 1), (7, 1), (347990327, 1), (2974222799, 1), (7883066201737856861, 1)], hprime := hprime_4323, heq := rfl },
  { C := 125067215, D := 65691648, P := 202827668833, Q := 193077279360, lo := 673241, hi := 1346479, k := 37679143960465, N0 := 643490295395741914360234270482306842735, pe := [(5, 1), (7, 1), (23, 1), (37945514961763, 1), (21066174154812991349729, 1)], hprime := hprime_4324, heq := rfl },
  { C := 125067215, D := 65691648, P := 52192104109, Q := 49683110400, lo := 673360, hi := 1346716, k := 9693981191965, N0 := 42608595065671861312353498912888312035, pe := [(5, 1), (7, 1), (1217388430447767466067242826082523201, 1)], hprime := hprime_4325, heq := rfl },
  { C := 125067215, D := 65691648, P := 32230480193, Q := 30681087360, lo := 673361, hi := 1346718, k := 5986369566065, N0 := 16248794834823726146402154894488341135, pe := [(5, 1), (7, 1), (23, 1), (109, 1), (44453, 1), (4165793147597978930386443491, 1)], hprime := hprime_4326, heq := rfl },
  { C := 125067215, D := 65691648, P := 202817439907, Q := 193067542080, lo := 673433, hi := 1346864, k := 37666490746675, N0 := 643425392255683873925029439949987051725, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (131, 1), (1908323056182727, 1), (37614924704427601, 1)], hprime := hprime_4327, heq := rfl },
  { C := 125067215, D := 65691648, P := 174994761187, Q := 166582140480, lo := 6734708, hi := 13469413, k := 3249749237875, N0 := 479001769178775755834380764186225008525, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (47, 1), (2200867, 1), (14932117, 1), (639957341, 1), (7082037881, 1)], hprime := hprime_4328, heq := rfl },
  { C := 125067215, D := 65691648, P := 90647428777, Q := 86289799680, lo := 673658, hi := 1347313, k := 16829087899225, N0 := 128528246468066718406124398461248971175, pe := [(5, 2), (7, 1), (931084277, 1), (788808425635853544029624773, 1)], hprime := hprime_4329, heq := rfl },
  { C := 125067215, D := 65691648, P := 135099305287, Q := 128604772800, lo := 673944, hi := 1347885, k := 25071115283095, N0 := 285491928397937854232597098683376620905, pe := [(5, 1), (7, 1), (5413, 1), (38961759864367, 1), (38676680902044655273, 1)], hprime := hprime_4330, heq := rfl },
  { C := 125067215, D := 65691648, P := 7666037033, Q := 7297503360, lo := 6742230, hi := 13484458, k := 142203701465, N0 := 919239860946212608794717107083261735, pe := [(5, 1), (7, 1), (839, 1), (853, 1), (207697683899, 1), (176692517435631437, 1)], hprime := hprime_4331, heq := rfl },
  { C := 125067215, D := 65691648, P := 202756066351, Q := 193009118400, lo := 674589, hi := 1349175, k := 37590571463935, N0 := 643036042153925331304931257580217912065, pe := [(5, 1), (7, 1), (23, 1), (1050503, 1), (760400052962413552938353415211, 1)], hprime := hprime_4332, heq := rfl },
  { C := 125067215, D := 65691648, P := 202749247067, Q := 193002626880, lo := 674718, hi := 1349433, k := 37582135988075, N0 := 642992788305432551436151121002005426325, pe := [(5, 2), (7, 1), (23, 1), (138461, 1), (1153752761208374080691468330593, 1)], hprime := hprime_4333, heq := rfl },
  { C := 125067215, D := 65691648, P := 15086162011, Q := 14360935680, lo := 674931, hi := 1349859, k := 2795527831915, N0 := 3559960147604079829315875313996955285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (138959, 1), (161900953, 1), (18303917656572447479, 1)], hprime := hprime_4334, heq := rfl },
  { C := 125067215, D := 65691648, P := 1563904367, Q := 1488721920, lo := 6751573, hi := 13503143, k := 28970020415, N0 := 38256691355262163663350946303349185, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (151, 1), (3518945489, 1), (2079953302340283521, 1)], hprime := hprime_4335, heq := rfl },
  { C := 125067215, D := 65691648, P := 202725379573, Q := 192979906560, lo := 675169, hi := 1350335, k := 37552611822565, N0 := 642841411292139438560609109782286660635, pe := [(5, 1), (7, 1), (23, 1), (51481, 1), (813866984603, 1), (19059326941723671349, 1)], hprime := hprime_4336, heq := rfl },
  { C := 125067215, D := 65691648, P := 174987941903, Q := 166575648960, lo := 6751972, hi := 13503941, k := 3241313762015, N0 := 478964437759884429169695657345854801185, pe := [(5, 1), (7, 1), (23, 1), (329969719, 1), (1803156001732466177754188443, 1)], hprime := hprime_4337, heq := rfl },
  { C := 125067215, D := 65691648, P := 135068491573, Q := 128575440000, lo := 675260, hi := 1350516, k := 25016564160805, N0 := 285361711308975560153249092703192639195, pe := [(5, 1), (7, 1), (199103, 1), (544500653, 1), (75205819439544752006803, 1)], hprime := hprime_4338, heq := rfl },
  { C := 125067215, D := 65691648, P := 202715150647, Q := 192970169280, lo := 675362, hi := 1350722, k := 37539958608775, N0 := 642776540884743160025942755832895253625, pe := [(5, 3), (7, 1), (23, 1), (809, 1), (15053, 1), (115455834449, 1), (22716251140240393, 1)], hprime := hprime_4339, heq := rfl },
  { C := 125067215, D := 65691648, P := 84691193219, Q := 80619786240, lo := 6754734, hi := 13509464, k := 1568099431955, N0 := 112192422574778615653366173084359166445, pe := [(5, 1), (7, 1), (11353, 1), (282348083136687887791436305279559, 1)], hprime := hprime_4340, heq := rfl },
  { C := 125067215, D := 65691648, P := 202708331363, Q := 192963677760, lo := 675491, hi := 1350980, k := 37531523132915, N0 := 642733295764960183330639546343463670285, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (12097, 1), (134047, 1), (130681940159, 1), (198303766939283, 1)], hprime := hprime_4341, heq := rfl },
  { C := 125067215, D := 65691648, P := 202704921721, Q := 192960432000, lo := 675556, hi := 1351109, k := 37527305394985, N0 := 642711673750613057681330249541796685015, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (11621, 1), (1675687191021423488484879347543, 1)], hprime := hprime_4342, heq := rfl },
  { C := 125067215, D := 65691648, P := 202698102437, Q := 192953940480, lo := 675685, hi := 1351367, k := 37518869919125, N0 := 642668430813007531779396271824560327275, pe := [(5, 2), (7, 1), (23, 1), (2725711, 1), (15064963, 1), (3888420338856573817967, 1)], hprime := hprime_4343, heq := rfl },
  { C := 125067215, D := 65691648, P := 135054796589, Q := 128562403200, lo := 675846, hi := 1351689, k := 24992319217565, N0 := 285303846581749709246232376908151054435, pe := [(5, 1), (7, 1), (31, 1), (45337, 1), (243624421, 1), (23806979055852963990443, 1)], hprime := hprime_4344, heq := rfl },
  { C := 125067215, D := 65691648, P := 202687873511, Q := 192944203200, lo := 675879, hi := 1351755, k := 37506216705335, N0 := 642603569134321056418206844963949822665, pe := [(5, 1), (7, 1), (23, 2), (29, 1), (938939, 1), (7805496781, 1), (163298987400377201, 1)], hprime := hprime_4345, heq := rfl },
  { C := 125067215, D := 65691648, P := 135047949097, Q := 128555884800, lo := 676140, hi := 1352277, k := 24980196745945, N0 := 285274916418414130412063546748203638055, pe := [(5, 1), (7, 1), (19, 1), (47, 1), (9127336951477015850649929507221361, 1)], hprime := hprime_4346, heq := rfl },
  { C := 125067215, D := 65691648, P := 135044525351, Q := 128552625600, lo := 676287, hi := 1352571, k := 24974135510135, N0 := 285260451886815677649814013602623273865, pe := [(5, 1), (7, 1), (113, 1), (138497, 1), (520780497103997255363359271699, 1)], hprime := hprime_4347, heq := rfl },
  { C := 125067215, D := 65691648, P := 52181621311, Q := 49673131200, lo := 676423, hi := 1352842, k := 9648145016335, N0 := 42591480602791757710657434694385031665, pe := [(5, 1), (7, 1), (47, 1), (257, 1), (62247707, 1), (1618453976318214379707023, 1)], hprime := hprime_4348, heq := rfl },
  { C := 125067215, D := 65691648, P := 202657186733, Q := 192914991360, lo := 676461, hi := 1352920, k := 37468257063965, N0 := 642409003737858687474961650331875339235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (470881867, 1), (477043439, 1), (273276629538210983, 1)], hprime := hprime_4349, heq := rfl },
  { C := 125067215, D := 65691648, P := 90616424659, Q := 86260285440, lo := 676621, hi := 1353240, k := 16749649555555, N0 := 128440339699100082695620263433406418845, pe := [(5, 1), (7, 1), (12111889, 1), (1819739501, 1), (2309332601, 1), (72098430403, 1)], hprime := hprime_4350, heq := rfl },
  { C := 125067215, D := 65691648, P := 15258593989, Q := 14525078400, lo := 676762, hi := 1353521, k := 2819830435765, N0 := 3641804550377746214851780325985628235, pe := [(5, 1), (7, 1), (104051558582221320424336580742446521, 1)], hprime := hprime_4351, heq := rfl },
  { C := 125067215, D := 65691648, P := 34540260539, Q := 32879831040, lo := 676779, hi := 1353556, k := 6382971178955, N0 := 18661167804893860159660767671614779445, pe := [(5, 1), (7, 1), (271, 1), (2069, 1), (950913454450547322419274495973, 1)], hprime := hprime_4352, heq := rfl },
  { C := 125067215, D := 65691648, P := 202636728881, Q := 192895516800, lo := 676850, hi := 1353697, k := 37442950636385, N0 := 642279309839881322463067425535289875615, pe := [(5, 1), (7, 1), (23, 1), (313, 1), (47819, 1), (53306875072483102610056811969, 1)], hprime := hprime_4353, heq := rfl },
  { C := 125067215, D := 65691648, P := 14294673739, Q := 13607496000, lo := 676962, hi := 1353920, k := 2640916449115, N0 := 3196215804548858871899369440071710885, pe := [(5, 1), (7, 1), (19, 1), (53, 1), (313, 1), (10267, 1), (527671, 1), (38390579, 1), (1393037448007, 1)], hprime := hprime_4354, heq := rfl },
  { C := 125067215, D := 65691648, P := 135027406621, Q := 128536329600, lo := 677023, hi := 1354042, k := 24943829331085, N0 := 285188134729516780386915167218654892915, pe := [(5, 1), (7, 1), (24391, 1), (334067173172208461419510905332359, 1)], hprime := hprime_4355, heq := rfl },
  { C := 125067215, D := 65691648, P := 202606042103, Q := 192866304960, lo := 677434, hi := 1354866, k := 37404990995015, N0 := 642084793542411596370629945777607968185, pe := [(5, 1), (7, 1), (23, 1), (303049, 1), (205624981, 1), (12799935283783344935593, 1)], hprime := hprime_4356, heq := rfl },
  { C := 125067215, D := 65691648, P := 11503270001, Q := 10950266880, lo := 6774863, hi := 13549723, k := 212355919265, N0 := 2069806036952593150049563034970083935, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (62711893257160828663825572942587, 1)], hprime := hprime_4357, heq := rfl },
  { C := 125067215, D := 65691648, P := 10797431713, Q := 10278374400, lo := 677679, hi := 1355354, k := 1992696433105, N0 := 1823595581183162062285924946533774895, pe := [(5, 1), (7, 2), (47, 1), (953, 1), (3533, 1), (1587449, 1), (29629769242944775393, 1)], hprime := hprime_4358, heq := rfl },
  { C := 125067215, D := 65691648, P := 202585584251, Q := 192846830400, lo := 677825, hi := 1355646, k := 37379684567435, N0 := 641955132377095993259274197563950888565, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (2203, 1), (21293417846593950862145972520083, 1)], hprime := hprime_4359, heq := rfl },
  { C := 125067215, D := 65691648, P := 68595020849, Q := 65297500800, lo := 677903, hi := 1355803, k := 12655215271265, N0 := 73599147455586027074229223345667416735, pe := [(5, 1), (7, 1), (281, 1), (953, 1), (105499, 1), (522603101, 1), (142424660631380203, 1)], hprime := hprime_4360, heq := rfl },
  { C := 125067215, D := 65691648, P := 202565126399, Q := 192827355840, lo := 678215, hi := 1356428, k := 37354378139855, N0 := 641825484304845094908133839983465162545, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (59, 1), (4519, 1), (1754632799, 1), (41567760185245869671, 1)], hprime := hprime_4361, heq := rfl },
  { C := 125067215, D := 65691648, P := 10796866979, Q := 10277836800, lo := 678307, hi := 1356612, k := 1990745099315, N0 := 1823404826013220218692774038840308685, pe := [(5, 1), (7, 1), (59, 1), (409, 1), (946628760757, 1), (2280657348488262673, 1)], hprime := hprime_4362, heq := rfl },
  { C := 125067215, D := 65691648, P := 52174632779, Q := 49666478400, lo := 678481, hi := 1356959, k := 9617587565915, N0 := 42580072870786806081897839123579538085, pe := [(5, 1), (7, 1), (2503, 1), (3169, 1), (5591, 1), (262321, 1), (104576166030914776903, 1)], hprime := hprime_4363, heq := rfl },
  { C := 125067215, D := 65691648, P := 134993169161, Q := 128503737600, lo := 678500, hi := 1356997, k := 24883216972985, N0 := 285043527918385818602861571170385331015, pe := [(5, 1), (7, 1), (665713, 1), (35189969, 1), (8500804619, 1), (40895656420103, 1)], hprime := hprime_4364, heq := rfl },
  { C := 125067215, D := 65691648, P := 134986321669, Q := 128497219200, lo := 678796, hi := 1357589, k := 24871094501365, N0 := 285014610956714319484729907435878170635, pe := [(5, 1), (7, 1), (1341313, 1), (3508768189, 1), (1730271558518956568173, 1)], hprime := hprime_4365, heq := rfl },
  { C := 125067215, D := 65691648, P := 202534439621, Q := 192798144000, lo := 678802, hi := 1357602, k := 37316418498485, N0 := 641631036745965068806827161049932861515, pe := [(5, 1), (7, 1), (23, 1), (797057188504304433300406411242152623, 1)], hprime := hprime_4366, heq := rfl },
  { C := 125067215, D := 65691648, P := 202531029979, Q := 192794898240, lo := 678868, hi := 1357732, k := 37312200760555, N0 := 641609433280126274901156334311925293845, pe := [(5, 1), (7, 1), (23, 2), (34653493560903390488855324564511223, 1)], hprime := hprime_4367, heq := rfl },
  { C := 125067215, D := 65691648, P := 32223336517, Q := 30674286720, lo := 678977, hi := 1357951, k := 5935533638965, N0 := 16241592554457944220331710678862674635, pe := [(5, 1), (7, 1), (23, 1), (659, 1), (30615920139601587612195611040373, 1)], hprime := hprime_4368, heq := rfl },
  { C := 125067215, D := 65691648, P := 122208901597, Q := 116333884800, lo := 6791338, hi := 13582673, k := 2250562458445, N0 := 233610685353114991941779301630157925555, pe := [(5, 1), (7, 1), (89317, 1), (67966709, 1), (20914251283, 1), (52571693643827, 1)], hprime := hprime_4369, heq := rfl },
  { C := 125067215, D := 65691648, P := 202510572127, Q := 192775423680, lo := 679260, hi := 1358517, k := 37286894332975, N0 := 641479820122714589243923685086563177425, pe := [(5, 2), (7, 1), (23, 1), (118078124921, 1), (1349732378119133590896737, 1)], hprime := hprime_4370, heq := rfl },
  { C := 125067215, D := 65691648, P := 134962355447, Q := 128474404800, lo := 679835, hi := 1359668, k := 24828665850695, N0 := 284913413142320142322801604987363333305, pe := [(5, 1), (7, 1), (10389565251503, 1), (783515290157121335849341, 1)], hprime := hprime_4371, heq := rfl },
  { C := 125067215, D := 65691648, P := 10795172777, Q := 10276224000, lo := 680201, hi := 1360399, k := 1984891097945, N0 := 1822832620367717389505295629219622055, pe := [(5, 1), (7, 1), (79, 1), (181, 1), (6876097, 1), (529701358527624871205591, 1)], hprime := hprime_4372, heq := rfl },
  { C := 125067215, D := 65691648, P := 202459427497, Q := 192726737280, lo := 680242, hi := 1360482, k := 37223628264025, N0 := 641155844511343458426784396043282558375, pe := [(5, 3), (7, 1), (23, 1), (31858675503669240170275001045628947, 1)], hprime := hprime_4373, heq := rfl },
  { C := 125067215, D := 65691648, P := 7520166413, Q := 7158654720, lo := 680345, hi := 1360686, k := 1382429107325, N0 := 884590964038239810865362873365683075, pe := [(5, 2), (7, 2), (472777639, 1), (1527388381167234934782493, 1)], hprime := hprime_4374, heq := rfl },
  { C := 125067215, D := 65691648, P := 202449198571, Q := 192717000000, lo := 680439, hi := 1360876, k := 37210975050235, N0 := 641091059208867760833518081209504949765, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (2699, 1), (1473529, 1), (22488329, 1), (468653085355634513, 1)], hprime := hprime_4375, heq := rfl },
  { C := 125067215, D := 65691648, P := 202442379287, Q := 192710508480, lo := 680571, hi := 1361139, k := 37202539574375, N0 := 641047870825698504765814897797149232025, pe := [(5, 2), (7, 1), (23, 1), (79, 1), (173, 1), (67181, 1), (262883, 1), (659845739048786346781, 1)], hprime := hprime_4376, heq := rfl },
  { C := 125067215, D := 65691648, P := 202428740719, Q := 192697525440, lo := 680834, hi := 1361664, k := 37185668622655, N0 := 640961498423714894217146994516828247745, pe := [(5, 1), (7, 1), (23, 1), (64617673055973749, 1), (12322100537273711641, 1)], hprime := hprime_4377, heq := rfl },
  { C := 125067215, D := 65691648, P := 8010978991, Q := 7625872800, lo := 680873, hi := 1361743, k := 1471512868735, N0 := 1003826789258716929184290162179803265, pe := [(5, 1), (7, 1), (13, 1), (245417, 1), (1772845891, 1), (5070744833661049589, 1)], hprime := hprime_4378, heq := rfl },
  { C := 125067215, D := 65691648, P := 122205477851, Q := 116330625600, lo := 6809487, hi := 13618971, k := 2244501222635, N0 := 233597595994858176266734604467937561365, pe := [(5, 1), (7, 1), (110501, 1), (3772572613, 1), (16010190842311165399903, 1)], hprime := hprime_4379, heq := rfl },
  { C := 125067215, D := 65691648, P := 90571640933, Q := 86217653760, lo := 680952, hi := 1361900, k := 16634905281365, N0 := 128313416345392452786572971309183089835, pe := [(5, 1), (7, 2), (401809, 1), (23168221, 1), (56259210909177708093947, 1)], hprime := hprime_4380, heq := rfl },
  { C := 125067215, D := 65691648, P := 134934965479, Q := 128448331200, lo := 681027, hi := 1362052, k := 24780175964215, N0 := 284797780500071691759707393850508707785, pe := [(5, 1), (7, 1), (317, 1), (2940381989, 1), (8729825043312406110280627, 1)], hprime := hprime_4381, heq := rfl },
  { C := 125067215, D := 65691648, P := 2951522309, Q := 2809635840, lo := 681042, hi := 1362080, k := 542021929205, N0 := 136263561607452720317622671363389195, pe := [(5, 1), (23, 1), (223, 1), (732827, 1), (7250627115426291654670133, 1)], hprime := hprime_4382, heq := rfl },
  { C := 125067215, D := 65691648, P := 1298898983, Q := 1236457920, lo := 681062, hi := 1362120, k := 238524761975, N0 := 26389936750833559809343725030668425, pe := [(5, 2), (23, 1), (1553, 1), (88169, 1), (46615213, 1), (7190439902538059, 1)], hprime := hprime_4383, heq := rfl },
  { C := 125067215, D := 65691648, P := 15312552859, Q := 14576443200, lo := 681299, hi := 1362595, k := 2810957369515, N0 := 3667607037487720273135003996664262485, pe := [(5, 1), (23, 2), (21207469, 1), (65383517371390879440725797, 1)], hprime := hprime_4384, heq := rfl },
  { C := 125067215, D := 65691648, P := 68574224501, Q := 65277703680, lo := 681442, hi := 1362882, k := 12585664894565, N0 := 73554526701070586639692880923931060635, pe := [(5, 1), (7, 1), (1039, 1), (22727, 1), (93251969, 1), (28692477221, 1), (33262711213, 1)], hprime := hprime_4385, heq := rfl },
  { C := 125067215, D := 65691648, P := 202391234657, Q := 192661822080, lo := 681558, hi := 1363113, k := 37139273505425, N0 := 640724004323199913617137197363629892975, pe := [(5, 2), (7, 1), (13, 2), (23, 1), (29, 1), (233, 1), (3671, 1), (2480035937273, 1), (15311654752061, 1)], hprime := hprime_4386, heq := rfl },
  { C := 125067215, D := 65691648, P := 90564751129, Q := 86211095040, lo := 681623, hi := 1363244, k := 16617252316105, N0 := 128293895244509665843166256509698186295, pe := [(5, 1), (7, 1), (23, 1), (241, 1), (2237, 1), (24251, 1), (60617, 1), (1409399, 1), (142681949567579, 1)], hprime := hprime_4387, heq := rfl },
  { C := 125067215, D := 65691648, P := 1570137131, Q := 1494657024, lo := 681708, hi := 1363413, k := 288060410939, N0 := 38562285287958066019227638635361221, pe := [(7, 1), (23, 1), (151, 1), (50261, 1), (2002020707, 1), (15763775808082493, 1)], hprime := hprime_4388, heq := rfl },
  { C := 125067215, D := 65691648, P := 25009087627, Q := 23806843200, lo := 681774, hi := 1363545, k := 4587771338395, N0 := 9783253154854416083518443243579957605, pe := [(5, 1), (7, 1), (256483, 1), (1089824739690841786063063298941, 1)], hprime := hprime_4389, heq := rfl },
  { C := 125067215, D := 65691648, P := 202377596089, Q := 192648839040, lo := 681822, hi := 1363640, k := 37122402553705, N0 := 640637653742990811002161611805261164695, pe := [(5, 1), (7, 1), (23, 1), (733, 1), (1085706919988460273024432243575303, 1)], hprime := hprime_4390, heq := rfl },
  { C := 125067215, D := 65691648, P := 32219764679, Q := 30670886400, lo := 681822, hi := 1363640, k := 5910115675415, N0 := 16237992012984939852818066096966308585, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (74226371, 1), (6628180983328370023712527, 1)], hprime := hprime_4391, heq := rfl },
  { C := 125067215, D := 65691648, P := 14841829153, Q := 14128329600, lo := 6820580, hi := 13641157, k := 272150842705, N0 := 3445576350593696985966917835771589295, pe := [(5, 1), (7, 1), (23, 1), (28209043, 1), (602839001, 1), (251695993917971833, 1)], hprime := hprime_4392, heq := rfl },
  { C := 125067215, D := 65691648, P := 134910999257, Q := 128425516800, lo := 682074, hi := 1364145, k := 24737747313545, N0 := 284696621190531080436220826809527950455, pe := [(5, 1), (7, 1), (47, 1), (113662451239, 1), (1522647566901032225016661, 1)], hprime := hprime_4393, heq := rfl },
  { C := 125067215, D := 65691648, P := 202346909311, Q := 192619627200, lo := 682416, hi := 1364829, k := 37084442912335, N0 := 640443386213750475353816554077834975665, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (61198603556020112312834835554499281, 1)], hprime := hprime_4394, heq := rfl },
  { C := 125067215, D := 65691648, P := 134900728019, Q := 128415739200, lo := 682524, hi := 1365045, k := 24719563606115, N0 := 284653272701421327845932545993041065885, pe := [(5, 1), (7, 1), (41, 1), (22409, 1), (8852008120226126413119310294319, 1)], hprime := hprime_4395, heq := rfl },
  { C := 125067215, D := 65691648, P := 202340090027, Q := 192613135680, lo := 682548, hi := 1365094, k := 37076007436475, N0 := 640400219652355727219805688387431513925, pe := [(5, 2), (7, 1), (23, 1), (3917, 1), (151751028589, 1), (267670415141438879749, 1)], hprime := hprime_4396, heq := rfl },
  { C := 125067215, D := 65691648, P := 202329861101, Q := 192603398400, lo := 682747, hi := 1365491, k := 37063354222685, N0 := 640335472537985418510500929567070353315, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (811, 1), (27967, 1), (1034419, 1), (788460605986410150427, 1)], hprime := hprime_4397, heq := rfl },
  { C := 125067215, D := 65691648, P := 90550971521, Q := 86197977600, lo := 682971, hi := 1365938, k := 16581946385585, N0 := 128254857497878801467356352563352558415, pe := [(5, 1), (7, 1), (3433, 1), (9182581, 1), (2289437159, 1), (50773661032711567, 1)], hprime := hprime_4398, heq := rfl },
  { C := 125067215, D := 65691648, P := 134890456781, Q := 128405961600, lo := 682974, hi := 1365946, k := 24701379898685, N0 := 284609927512727595184653556782914245315, pe := [(5, 1), (7, 1), (61226782039, 1), (132812993658063771990404231, 1)], hprime := hprime_4399, heq := rfl }]
