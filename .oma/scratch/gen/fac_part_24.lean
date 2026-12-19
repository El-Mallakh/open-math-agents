-- fac_part_24.lean (t387): gap-table entries 9600..9999 (400 entries).
-- hprime_9600.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_9600 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12730462463, 1), (272522582811779781346543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP12730462463
  · exact FacP25.primeP272522582811779781346543

private theorem hprime_9601 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5653, 1), (214211, 1), (1359859, 1), (3787391, 1), (556187589457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5653
  · exact FacP4.primeP214211
  · exact FacP6.primeP1359859
  · exact FacP7.primeP3787391
  · exact FacP15.primeP556187589457

private theorem hprime_9602 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (745753, 1), (4717303, 1), (244427431, 1), (25053762431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP5.primeP745753
  · exact FacP7.primeP4717303
  · exact FacP10.primeP244427431
  · exact FacP13.primeP25053762431

private theorem hprime_9603 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1383017639, 1), (61160102496258416748211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP11.primeP1383017639
  · exact FacP24.primeP61160102496258416748211

private theorem hprime_9604 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (1504513, 1), (600943543, 1), (6740812031637979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP569
  · exact FacP6.primeP1504513
  · exact FacP11.primeP600943543
  · exact FacP19.primeP6740812031637979

private theorem hprime_9605 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (571, 1), (738383, 1), (318501485507, 1), (25822933778009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP5.primeP738383
  · exact FacP15.primeP318501485507
  · exact FacP17.primeP25822933778009

private theorem hprime_9606 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (281, 1), (839, 1), (5431, 1), (87359919205073854225141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP0.primeP839
  · exact FacP0.primeP5431
  · exact FacP24.primeP87359919205073854225141

private theorem hprime_9607 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (149, 1), (331, 1), (641, 1), (85009, 1), (17612807, 1), (360861813439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP331
  · exact FacP0.primeP641
  · exact FacP3.primeP85009
  · exact FacP8.primeP17612807
  · exact FacP15.primeP360861813439

private theorem hprime_9608 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1879, 1), (9889799, 1), (113571878599, 1), (234679255903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1879
  · exact FacP8.primeP9889799
  · exact FacP14.primeP113571878599
  · exact FacP14.primeP234679255903

private theorem hprime_9609 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (23266948319532137765061764107241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP29.primeP23266948319532137765061764107241

private theorem hprime_9610 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (141073, 1), (17443743561241, 1), (23094355257143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP3.primeP141073
  · exact FacP17.primeP17443743561241
  · exact FacP17.primeP23094355257143

private theorem hprime_9611 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (947, 1), (27688057, 1), (10169992184464778413217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP8.primeP27688057
  · exact FacP24.primeP10169992184464778413217

private theorem hprime_9612 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (15391, 1), (32001317, 1), (413996943734978705861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP1.primeP15391
  · exact FacP9.primeP32001317
  · exact FacP23.primeP413996943734978705861

private theorem hprime_9613 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (113, 1), (6327359099, 1), (9510730561, 1), (22161521719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP12.primeP6327359099
  · exact FacP13.primeP9510730561
  · exact FacP13.primeP22161521719

private theorem hprime_9614 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1549, 1), (55897, 1), (3641139976171, 1), (10992769734503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1549
  · exact FacP2.primeP55897
  · exact FacP16.primeP3641139976171
  · exact FacP16.primeP10992769734503

private theorem hprime_9615 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (167, 1), (281, 1), (2993644359983, 1), (503400879476801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP281
  · exact FacP16.primeP2993644359983
  · exact FacP18.primeP503400879476801

private theorem hprime_9616 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (31, 1), (53, 1), (157, 1), (82727, 1), (4799089, 1), (3401279411663447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP3.primeP82727
  · exact FacP7.primeP4799089
  · exact FacP19.primeP3401279411663447

private theorem hprime_9617 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4507, 1), (9781, 1), (74441, 1), (11141649851, 1), (94755447247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4507
  · exact FacP1.primeP9781
  · exact FacP3.primeP74441
  · exact FacP13.primeP11141649851
  · exact FacP14.primeP94755447247

private theorem hprime_9618 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (619, 1), (1520879, 1), (126895719903606915391841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP619
  · exact FacP6.primeP1520879
  · exact FacP25.primeP126895719903606915391841

private theorem hprime_9619 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (506563, 1), (417602677, 1), (2339394093803643127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP506563
  · exact FacP11.primeP417602677
  · exact FacP21.primeP2339394093803643127

private theorem hprime_9620 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (141073, 1), (1888796722994678956063366691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP141073
  · exact FacP27.primeP1888796722994678956063366691

private theorem hprime_9621 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (41, 1), (53, 1), (379, 1), (227699, 1), (686981059, 1), (11975048740189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP4.primeP227699
  · exact FacP11.primeP686981059
  · exact FacP16.primeP11975048740189

private theorem hprime_9622 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (115831, 1), (884223702209, 1), (57024326217487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP3.primeP115831
  · exact FacP15.primeP884223702209
  · exact FacP17.primeP57024326217487

private theorem hprime_9623 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (26849, 1), (1553998651220862003428153777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP1.primeP26849
  · exact FacP27.primeP1553998651220862003428153777

private theorem hprime_9624 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6916489, 1), (500588892734913425082349951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6916489
  · exact FacP27.primeP500588892734913425082349951

private theorem hprime_9625 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (9781, 1), (642401197106140472068954069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP9781
  · exact FacP27.primeP642401197106140472068954069

private theorem hprime_9626 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (9907, 1), (54319, 1), (279659435780960837049401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP9907
  · exact FacP2.primeP54319
  · exact FacP25.primeP279659435780960837049401

private theorem hprime_9627 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (89, 1), (1072851495913766914868894772703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP28.primeP1072851495913766914868894772703

private theorem hprime_9628 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4231, 1), (15919, 1), (140649559723, 1), (365371593576247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4231
  · exact FacP1.primeP15919
  · exact FacP14.primeP140649559723
  · exact FacP18.primeP365371593576247

private theorem hprime_9629 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10993, 1), (314840093133753971681803356173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10993
  · exact FacP28.primeP314840093133753971681803356173

private theorem hprime_9630 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (587, 1), (26723, 1), (621941, 1), (13088571443, 1), (27103303793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP1.primeP26723
  · exact FacP5.primeP621941
  · exact FacP13.primeP13088571443
  · exact FacP13.primeP27103303793

private theorem hprime_9631 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (494368035474295076193054204771077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP494368035474295076193054204771077

private theorem hprime_9632 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (347, 1), (353, 1), (719, 1), (1051, 1), (6892292059, 1), (88921396679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP347
  · exact FacP0.primeP353
  · exact FacP0.primeP719
  · exact FacP0.primeP1051
  · exact FacP12.primeP6892292059
  · exact FacP14.primeP88921396679

private theorem hprime_9633 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (659, 1), (122111338592790301008830685847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP659
  · exact FacP28.primeP122111338592790301008830685847

private theorem hprime_9634 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 2), (53, 2), (6151, 1), (6466429, 1), (150122518558280329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP6151
  · exact FacP7.primeP6466429
  · exact FacP20.primeP150122518558280329

private theorem hprime_9635 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3459552145977373922753351507797339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3459552145977373922753351507797339

private theorem hprime_9636 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (494214420691225594977804869890727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP494214420691225594977804869890727

private theorem hprime_9637 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (191, 1), (89880342452519, 1), (346776168966761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP191
  · exact FacP17.primeP89880342452519
  · exact FacP18.primeP346776168966761

private theorem hprime_9638 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1871, 1), (1848601268425119522271652125909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1871
  · exact FacP28.primeP1848601268425119522271652125909

private theorem hprime_9639 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (431, 1), (276700296154050760788380292211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP28.primeP276700296154050760788380292211

private theorem hprime_9640 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (51616767510743337937967561057977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP51616767510743337937967561057977

private theorem hprime_9641 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3458169848220132386840417033181709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3458169848220132386840417033181709

private theorem hprime_9642 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (12761260741573, 1), (20844125024980249061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP12761260741573
  · exact FacP22.primeP20844125024980249061

private theorem hprime_9643 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (521, 1), (4651909, 1), (256678069, 1), (135556762171619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP7.primeP4651909
  · exact FacP10.primeP256678069
  · exact FacP18.primeP135556762171619

private theorem hprime_9644 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1623084028340925060174609035562959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1623084028340925060174609035562959

private theorem hprime_9645 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (497473, 1), (46019206089663685864626533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP5.primeP497473
  · exact FacP26.primeP46019206089663685864626533

private theorem hprime_9646 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (69257, 1), (363931655929, 1), (137147916719407103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP69257
  · exact FacP15.primeP363931655929
  · exact FacP20.primeP137147916719407103

private theorem hprime_9647 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (311, 1), (3659, 1), (41052083, 1), (813118878170986997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP3659
  · exact FacP9.primeP41052083
  · exact FacP21.primeP813118878170986997

private theorem hprime_9648 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 2), (53, 1), (733, 1), (10477, 1), (1990661, 1), (89467427855423017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP733
  · exact FacP1.primeP10477
  · exact FacP6.primeP1990661
  · exact FacP20.primeP89467427855423017

private theorem hprime_9649 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (71171, 1), (106243, 1), (377717, 1), (1210058430140034109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP71171
  · exact FacP3.primeP106243
  · exact FacP4.primeP377717
  · exact FacP21.primeP1210058430140034109

private theorem hprime_9650 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (17, 1), (53, 1), (6142363, 1), (195838796311579967998261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP7.primeP6142363
  · exact FacP25.primeP195838796311579967998261

private theorem hprime_9651 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2069945602243591, 1), (1669470496345671979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2069945602243591
  · exact FacP21.primeP1669470496345671979

private theorem hprime_9652 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (169143683, 1), (1201588601041940724924919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP10.primeP169143683
  · exact FacP25.primeP1201588601041940724924919

private theorem hprime_9653 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (3739, 1), (320630393, 1), (3722916709, 1), (18677174569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP3739
  · exact FacP10.primeP320630393
  · exact FacP12.primeP3722916709
  · exact FacP13.primeP18677174569

private theorem hprime_9654 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (55631, 1), (8870914909286679679565413877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP55631
  · exact FacP27.primeP8870914909286679679565413877

private theorem hprime_9655 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1289, 1), (1373, 1), (1657, 1), (4179403, 1), (281849114541136397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1289
  · exact FacP0.primeP1373
  · exact FacP0.primeP1657
  · exact FacP7.primeP4179403
  · exact FacP21.primeP281849114541136397

private theorem hprime_9656 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (9844881667, 1), (30651449827, 1), (1635229566953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP9844881667
  · exact FacP13.primeP30651449827
  · exact FacP15.primeP1635229566953

private theorem hprime_9657 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (280727529221, 1), (138226885198667942461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP15.primeP280727529221
  · exact FacP23.primeP138226885198667942461

private theorem hprime_9658 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (1049, 1), (530174335231, 1), (10687543885006201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP1049
  · exact FacP15.primeP530174335231
  · exact FacP19.primeP10687543885006201

private theorem hprime_9659 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (746209643221319, 1), (14327763999591197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP18.primeP746209643221319
  · exact FacP19.primeP14327763999591197

private theorem hprime_9660 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (383, 1), (693441136632992902799612247191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP28.primeP693441136632992902799612247191

private theorem hprime_9661 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3452285377331372038827173398862159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3452285377331372038827173398862159

private theorem hprime_9662 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (788213, 1), (1240387919, 1), (23697361629808663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP5.primeP788213
  · exact FacP11.primeP1240387919
  · exact FacP20.primeP23697361629808663

private theorem hprime_9663 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (1171669, 1), (4568989, 1), (15522113, 1), (70518994457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP6.primeP1171669
  · exact FacP7.primeP4568989
  · exact FacP8.primeP15522113
  · exact FacP14.primeP70518994457

private theorem hprime_9664 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (161591, 1), (3051144558608446931761254407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP161591
  · exact FacP27.primeP3051144558608446931761254407

private theorem hprime_9665 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (119001998132042804437209540632491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP119001998132042804437209540632491

private theorem hprime_9666 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (4051, 1), (234102791529533, 1), (279890770949021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4051
  · exact FacP18.primeP234102791529533
  · exact FacP18.primeP279890770949021

private theorem hprime_9667 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (3433, 1), (77303639388966120129350221721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3433
  · exact FacP28.primeP77303639388966120129350221721

private theorem hprime_9668 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (151, 1), (243936515173189, 1), (431602836613853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP18.primeP243936515173189
  · exact FacP18.primeP431602836613853

private theorem hprime_9669 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (467, 1), (110253714552934872370984753331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP467
  · exact FacP28.primeP110253714552934872370984753331

private theorem hprime_9670 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (23539, 1), (8248331806549, 1), (17766629031301949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP23539
  · exact FacP16.primeP8248331806549
  · exact FacP20.primeP17766629031301949

private theorem hprime_9671 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11524939, 1), (380969065699, 1), (785490065954599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP11524939
  · exact FacP15.primeP380969065699
  · exact FacP18.primeP785490065954599

private theorem hprime_9672 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (29, 1), (53, 1), (203209, 1), (1496091663625976652289289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP4.primeP203209
  · exact FacP25.primeP1496091663625976652289289

private theorem hprime_9673 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (337, 1), (973173163, 1), (244434025580405945723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP11.primeP973173163
  · exact FacP23.primeP244434025580405945723

private theorem hprime_9674 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (191, 1), (817231741, 1), (3154718617609618384067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP11.primeP817231741
  · exact FacP24.primeP3154718617609618384067

private theorem hprime_9675 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (2087, 1), (3407, 1), (64688906441, 1), (20871826985059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP0.primeP2087
  · exact FacP0.primeP3407
  · exact FacP14.primeP64688906441
  · exact FacP17.primeP20871826985059

private theorem hprime_9676 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2163873533, 1), (1592607632524202503264733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2163873533
  · exact FacP25.primeP1592607632524202503264733

private theorem hprime_9677 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1249, 1), (92694221, 1), (1046764487, 1), (2187295590911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1249
  · exact FacP9.primeP92694221
  · exact FacP11.primeP1046764487
  · exact FacP16.primeP2187295590911

private theorem hprime_9678 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (28954094157933264138000902961361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP28954094157933264138000902961361

private theorem hprime_9679 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (247393, 1), (7713032567, 1), (1805641343972420069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP247393
  · exact FacP12.primeP7713032567
  · exact FacP21.primeP1805641343972420069

private theorem hprime_9680 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3445281721967604187376986002496309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3445281721967604187376986002496309

private theorem hprime_9681 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (197, 1), (18197058896561, 1), (8816417934270313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP197
  · exact FacP17.primeP18197058896561
  · exact FacP19.primeP8816417934270313

private theorem hprime_9682 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (1013, 1), (737215669, 1), (30955501975660780603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP1013
  · exact FacP11.primeP737215669
  · exact FacP22.primeP30955501975660780603

private theorem hprime_9683 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (257, 1), (14149, 1), (55073, 1), (72251, 1), (75209941, 1), (243446557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP1.primeP14149
  · exact FacP2.primeP55073
  · exact FacP3.primeP72251
  · exact FacP9.primeP75209941
  · exact FacP10.primeP243446557

private theorem hprime_9684 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (113, 1), (1877, 1), (12440512213999, 1), (32366356294919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP1877
  · exact FacP16.primeP12440512213999
  · exact FacP17.primeP32366356294919

private theorem hprime_9685 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (1394579, 1), (5019459258347, 1), (9282161629651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1394579
  · exact FacP16.primeP5019459258347
  · exact FacP16.primeP9282161629651

private theorem hprime_9686 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (6004949, 1), (5359197196069768463990923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP7.primeP6004949
  · exact FacP26.primeP5359197196069768463990923

private theorem hprime_9687 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (256582759, 1), (5695838857, 1), (1043815091721653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP256582759
  · exact FacP12.primeP5695838857
  · exact FacP18.primeP1043815091721653

private theorem hprime_9688 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (110017, 1), (1999631, 1), (112469017, 1), (1231441687477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP3.primeP110017
  · exact FacP6.primeP1999631
  · exact FacP10.primeP112469017
  · exact FacP15.primeP1231441687477

private theorem hprime_9689 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (41, 1), (53, 1), (349, 1), (47043445530157, 1), (176363666947417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP17.primeP47043445530157
  · exact FacP18.primeP176363666947417

private theorem hprime_9690 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (491759830487409154419941329497287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP491759830487409154419941329497287

private theorem hprime_9691 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1439, 1), (5701, 1), (68567131, 1), (76558681, 1), (79922827591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1439
  · exact FacP0.primeP5701
  · exact FacP9.primeP68567131
  · exact FacP9.primeP76558681
  · exact FacP14.primeP79922827591

private theorem hprime_9692 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (883820157144103, 1), (204953934716610437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP18.primeP883820157144103
  · exact FacP20.primeP204953934716610437

private theorem hprime_9693 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (110419247, 1), (1355072339496330094584869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP10.primeP110419247
  · exact FacP25.primeP1355072339496330094584869

private theorem hprime_9694 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18037847, 1), (190762232497606059995397397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP18037847
  · exact FacP26.primeP190762232497606059995397397

private theorem hprime_9695 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1929749, 1), (46460837, 1), (38377470922198076503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1929749
  · exact FacP9.primeP46460837
  · exact FacP22.primeP38377470922198076503

private theorem hprime_9696 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (10181, 1), (1326703771, 1), (2632962151, 1), (13820332037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10181
  · exact FacP11.primeP1326703771
  · exact FacP12.primeP2632962151
  · exact FacP13.primeP13820332037

private theorem hprime_9697 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (863, 1), (1783, 1), (1720867, 1), (44671381, 1), (55188718979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP863
  · exact FacP0.primeP1783
  · exact FacP6.primeP1720867
  · exact FacP9.primeP44671381
  · exact FacP14.primeP55188718979

private theorem hprime_9698 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (157, 1), (447182380684834342527823458113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP28.primeP447182380684834342527823458113

private theorem hprime_9699 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (62143, 1), (55342564340376296261338219963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP62143
  · exact FacP28.primeP55342564340376296261338219963

private theorem hprime_9700 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1319719, 1), (2605741587198530742143238031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1319719
  · exact FacP27.primeP2605741587198530742143238031

private theorem hprime_9701 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1699, 1), (4003, 1), (3650018749379, 1), (65359300907903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1699
  · exact FacP0.primeP4003
  · exact FacP16.primeP3650018749379
  · exact FacP17.primeP65359300907903

private theorem hprime_9702 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2459, 1), (6926617, 1), (283874263, 1), (711119551939201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2459
  · exact FacP7.primeP6926617
  · exact FacP10.primeP283874263
  · exact FacP18.primeP711119551939201

private theorem hprime_9703 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (9486874372841, 1), (1582550119816169951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP16.primeP9486874372841
  · exact FacP21.primeP1582550119816169951

private theorem hprime_9704 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (109, 1), (379, 1), (1123541, 1), (1835241391, 1), (443527381519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP379
  · exact FacP6.primeP1123541
  · exact FacP12.primeP1835241391
  · exact FacP15.primeP443527381519

private theorem hprime_9705 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (14153, 1), (17959, 1), (201870081726191183977571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP1.primeP14153
  · exact FacP1.primeP17959
  · exact FacP25.primeP201870081726191183977571

private theorem hprime_9706 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (971, 1), (3007377377, 1), (1177201797282290062027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP971
  · exact FacP12.primeP3007377377
  · exact FacP23.primeP1177201797282290062027

private theorem hprime_9707 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (24600551, 1), (5502421775855662085012059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP8.primeP24600551
  · exact FacP26.primeP5502421775855662085012059

private theorem hprime_9708 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (191341, 1), (1159171787, 1), (254043399400508407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP4.primeP191341
  · exact FacP11.primeP1159171787
  · exact FacP21.primeP254043399400508407

private theorem hprime_9709 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (298440258229, 1), (11516573615184153026941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP298440258229
  · exact FacP24.primeP11516573615184153026941

private theorem hprime_9710 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (490994024225760642418561954218737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP490994024225760642418561954218737

private theorem hprime_9711 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (131, 1), (81224590613285482051399396843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP28.primeP81224590613285482051399396843

private theorem hprime_9712 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (1963243, 1), (5854593640903348991377037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP6.primeP1963243
  · exact FacP26.primeP5854593640903348991377037

private theorem hprime_9713 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (227, 1), (80953, 1), (141461, 1), (1517555137744324499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP227
  · exact FacP3.primeP80953
  · exact FacP3.primeP141461
  · exact FacP21.primeP1517555137744324499

private theorem hprime_9714 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (39079, 1), (354667, 1), (129955413899, 1), (1907512158527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP39079
  · exact FacP4.primeP354667
  · exact FacP14.primeP129955413899
  · exact FacP16.primeP1907512158527

private theorem hprime_9715 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 2), (97382081, 1), (11746290169, 1), (1828027716467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP9.primeP97382081
  · exact FacP13.primeP11746290169
  · exact FacP16.primeP1828027716467

private theorem hprime_9716 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (452269, 1), (261930424554953142277869859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP5.primeP452269
  · exact FacP27.primeP261930424554953142277869859

private theorem hprime_9717 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (39234121, 1), (127451573, 1), (2002835439601211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP39234121
  · exact FacP10.primeP127451573
  · exact FacP19.primeP2002835439601211

private theorem hprime_9718 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (14594353, 1), (446515911298063693049819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP8.primeP14594353
  · exact FacP25.primeP446515911298063693049819

private theorem hprime_9719 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (449, 1), (21151183, 1), (639878329214115658987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP449
  · exact FacP8.primeP21151183
  · exact FacP23.primeP639878329214115658987

private theorem hprime_9720 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (21059437378063657, 1), (163045275498242437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP21059437378063657
  · exact FacP20.primeP163045275498242437

private theorem hprime_9721 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (192883, 1), (272567, 1), (2011053329, 1), (32474675055331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP192883
  · exact FacP4.primeP272567
  · exact FacP12.primeP2011053329
  · exact FacP17.primeP32474675055331

private theorem hprime_9722 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3433131695776253621969879621698409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3433131695776253621969879621698409

private theorem hprime_9723 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1933, 1), (95050575891041, 1), (983401573772077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1933
  · exact FacP17.primeP95050575891041
  · exact FacP18.primeP983401573772077

private theorem hprime_9724 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (5413, 1), (12589063, 1), (4765796773, 1), (813071126419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5413
  · exact FacP8.primeP12589063
  · exact FacP12.primeP4765796773
  · exact FacP15.primeP813071126419

private theorem hprime_9725 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (743, 1), (1125039638477, 1), (2703447744881171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP15.primeP1125039638477
  · exact FacP19.primeP2703447744881171

private theorem hprime_9726 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (56197, 1), (183755623, 1), (175774078166927509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP2.primeP56197
  · exact FacP10.primeP183755623
  · exact FacP20.primeP175774078166927509

private theorem hprime_9727 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (759599, 1), (4262726668471, 1), (12770983759727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP5.primeP759599
  · exact FacP16.primeP4262726668471
  · exact FacP16.primeP12770983759727

private theorem hprime_9728 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18313, 1), (59480669, 1), (1489326121940727214997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP18313
  · exact FacP9.primeP59480669
  · exact FacP23.primeP1489326121940727214997

private theorem hprime_9729 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14831, 1), (1285279, 1), (180039479725716041940361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP14831
  · exact FacP6.primeP1285279
  · exact FacP25.primeP180039479725716041940361

private theorem hprime_9730 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (1156563192959579, 1), (7081623697472459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP19.primeP1156563192959579
  · exact FacP19.primeP7081623697472459

private theorem hprime_9731 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (751, 1), (5501, 1), (7573, 1), (122557, 1), (52646165729961997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP751
  · exact FacP0.primeP5501
  · exact FacP0.primeP7573
  · exact FacP3.primeP122557
  · exact FacP20.primeP52646165729961997

private theorem hprime_9732 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (490228814715085523594779236604187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP490228814715085523594779236604187

private theorem hprime_9733 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (238883, 1), (1678553, 1), (25393022751310328593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP4.primeP238883
  · exact FacP6.primeP1678553
  · exact FacP22.primeP25393022751310328593

private theorem hprime_9734 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2109402511, 1), (1626377067976986341476199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2109402511
  · exact FacP25.primeP1626377067976986341476199

private theorem hprime_9735 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (51637, 1), (1107203, 1), (25509409, 1), (26428332808849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP2.primeP51637
  · exact FacP6.primeP1107203
  · exact FacP8.primeP25509409
  · exact FacP17.primeP26428332808849

private theorem hprime_9736 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (19, 1), (53, 1), (229763, 1), (963882253, 1), (4823461983925621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP4.primeP229763
  · exact FacP11.primeP963882253
  · exact FacP19.primeP4823461983925621

private theorem hprime_9737 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (23333, 1), (54401, 1), (338084765713, 1), (7991159532241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP23333
  · exact FacP2.primeP54401
  · exact FacP15.primeP338084765713
  · exact FacP16.primeP7991159532241

private theorem hprime_9738 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (118236157770338669968538927773141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP118236157770338669968538927773141

private theorem hprime_9739 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7963, 1), (57120439, 1), (84469993, 1), (42220782403039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7963
  · exact FacP9.primeP57120439
  · exact FacP9.primeP84469993
  · exact FacP17.primeP42220782403039

private theorem hprime_9740 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (12315649154208318686654259341405821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP12315649154208318686654259341405821

private theorem hprime_9741 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (479, 1), (68709653, 1), (3574839173, 1), (195583805441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP479
  · exact FacP9.primeP68709653
  · exact FacP12.primeP3574839173
  · exact FacP14.primeP195583805441

private theorem hprime_9742 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1069, 1), (21491, 1), (1206125821, 1), (123732168228047551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1069
  · exact FacP1.primeP21491
  · exact FacP11.primeP1206125821
  · exact FacP20.primeP123732168228047551

private theorem hprime_9743 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2287, 1), (78892941381537549571366925113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP2287
  · exact FacP28.primeP78892941381537549571366925113

private theorem hprime_9744 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (599, 1), (49993, 1), (673643, 1), (13072007309261736203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP599
  · exact FacP2.primeP49993
  · exact FacP5.primeP673643
  · exact FacP22.primeP13072007309261736203

private theorem hprime_9745 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8518400021, 1), (402402936038967888589109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP8518400021
  · exact FacP25.primeP402402936038967888589109

private theorem hprime_9746 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (44693337107, 1), (129163111284506822867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP14.primeP44693337107
  · exact FacP23.primeP129163111284506822867

private theorem hprime_9747 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (11411, 1), (57737, 1), (8278195501, 1), (413740873723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP11411
  · exact FacP2.primeP57737
  · exact FacP13.primeP8278195501
  · exact FacP15.primeP413740873723

private theorem hprime_9748 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (42449874816149, 1), (754504989313196773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP17.primeP42449874816149
  · exact FacP21.primeP754504989313196773

private theorem hprime_9749 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (24449129, 1), (37182154237, 1), (16607033139479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP8.primeP24449129
  · exact FacP13.primeP37182154237
  · exact FacP17.primeP16607033139479

private theorem hprime_9750 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (1373, 1), (10333, 1), (14639, 1), (126257, 1), (1198981804250543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP1373
  · exact FacP1.primeP10333
  · exact FacP1.primeP14639
  · exact FacP3.primeP126257
  · exact FacP19.primeP1198981804250543

private theorem hprime_9751 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (359, 1), (1318477, 1), (249627668786012631241937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP6.primeP1318477
  · exact FacP25.primeP249627668786012631241937

private theorem hprime_9752 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (16191012931, 1), (924121018702582870991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP13.primeP16191012931
  · exact FacP23.primeP924121018702582870991

private theorem hprime_9753 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (1439, 1), (77641, 1), (344574799376851938286099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP1439
  · exact FacP3.primeP77641
  · exact FacP25.primeP344574799376851938286099

private theorem hprime_9754 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3929, 1), (105748229, 1), (8244550005247555573649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3929
  · exact FacP9.primeP105748229
  · exact FacP24.primeP8244550005247555573649

private theorem hprime_9755 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (5839, 1), (291217, 1), (106018337702006843305447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP5839
  · exact FacP4.primeP291217
  · exact FacP24.primeP106018337702006843305447

private theorem hprime_9756 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (379, 1), (6101, 1), (51077799407983655361713479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP0.primeP6101
  · exact FacP26.primeP51077799407983655361713479

private theorem hprime_9757 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (197, 1), (311, 1), (673503510685566259225496269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP197
  · exact FacP0.primeP311
  · exact FacP27.primeP673503510685566259225496269

private theorem hprime_9758 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 2), (937, 1), (5213527008241, 1), (32823094034663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP937
  · exact FacP16.primeP5213527008241
  · exact FacP17.primeP32823094034663

private theorem hprime_9759 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (109, 1), (557, 1), (147211, 1), (18268793, 1), (11025615384341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP557
  · exact FacP3.primeP147211
  · exact FacP8.primeP18268793
  · exact FacP16.primeP11025615384341

private theorem hprime_9760 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (281, 1), (2203, 1), (3481353911390985574495867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP281
  · exact FacP0.primeP2203
  · exact FacP25.primeP3481353911390985574495867

private theorem hprime_9761 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (47, 1), (1571, 1), (612220206006751758648159287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP1571
  · exact FacP27.primeP612220206006751758648159287

private theorem hprime_9762 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (67, 1), (487, 1), (883, 1), (49913401, 1), (26165235212540507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP487
  · exact FacP0.primeP883
  · exact FacP9.primeP49913401
  · exact FacP20.primeP26165235212540507

private theorem hprime_9763 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (691, 1), (1471905485249737, 1), (3366034971229267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP19.primeP1471905485249737
  · exact FacP19.primeP3366034971229267

private theorem hprime_9764 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (21517, 1), (36193619257, 1), (72056783703423751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP1.primeP21517
  · exact FacP13.primeP36193619257
  · exact FacP20.primeP72056783703423751

private theorem hprime_9765 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (64001593, 1), (88038103963, 1), (86786560196153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP64001593
  · exact FacP14.primeP88038103963
  · exact FacP17.primeP86786560196153

private theorem hprime_9766 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (31139, 1), (493686119, 1), (1333158460928270497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP2.primeP31139
  · exact FacP11.primeP493686119
  · exact FacP21.primeP1333158460928270497

private theorem hprime_9767 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12329, 1), (34213, 1), (8113754963583848214778907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12329
  · exact FacP2.primeP34213
  · exact FacP26.primeP8113754963583848214778907

private theorem hprime_9768 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (1951, 1), (3052099, 1), (3198304939, 1), (745661359259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP1951
  · exact FacP7.primeP3052099
  · exact FacP12.primeP3198304939
  · exact FacP15.primeP745661359259

private theorem hprime_9769 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (1569901, 1), (1850525623, 1), (8857323376278151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP6.primeP1569901
  · exact FacP12.primeP1850525623
  · exact FacP19.primeP8857323376278151

private theorem hprime_9770 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3422276131471648473936179864990039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3422276131471648473936179864990039

private theorem hprime_9771 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (1279, 1), (17955071769926009493847180859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP1279
  · exact FacP27.primeP17955071769926009493847180859

private theorem hprime_9772 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (331, 1), (46898471, 1), (3613333573998637291619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP331
  · exact FacP9.primeP46898471
  · exact FacP24.primeP3613333573998637291619

private theorem hprime_9773 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4099, 1), (22447, 1), (2051419, 1), (18127065645112732127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4099
  · exact FacP1.primeP22447
  · exact FacP6.primeP2051419
  · exact FacP22.primeP18127065645112732127

private theorem hprime_9774 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (101312994851, 1), (33770697141977939114159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP101312994851
  · exact FacP24.primeP33770697141977939114159

private theorem hprime_9775 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (91079, 1), (315660742988892974885012239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP3.primeP91079
  · exact FacP27.primeP315660742988892974885012239

private theorem hprime_9776 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3331, 1), (486918915819869020082857209239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3331
  · exact FacP28.primeP486918915819869020082857209239

private theorem hprime_9777 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1209622201395991, 1), (2828116260082603429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1209622201395991
  · exact FacP21.primeP2828116260082603429

private theorem hprime_9778 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5031809, 1), (97122165397505244233237743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5031809
  · exact FacP26.primeP97122165397505244233237743

private theorem hprime_9779 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (3347, 1), (5023, 1), (191297357, 1), (441879927734761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP3347
  · exact FacP0.primeP5023
  · exact FacP10.primeP191297357
  · exact FacP18.primeP441879927734761

private theorem hprime_9780 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (55163, 1), (2695797478303462266870773141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP2.primeP55163
  · exact FacP27.primeP2695797478303462266870773141

private theorem hprime_9781 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (53723419, 1), (1299242813145133518713719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP53723419
  · exact FacP25.primeP1299242813145133518713719

private theorem hprime_9782 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (1709, 1), (286689017, 1), (640380281, 1), (6161767217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP1709
  · exact FacP10.primeP286689017
  · exact FacP11.primeP640380281
  · exact FacP12.primeP6161767217

private theorem hprime_9783 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (983, 1), (2999, 1), (29179, 1), (121171, 1), (328045888994692153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP983
  · exact FacP0.primeP2999
  · exact FacP2.primeP29179
  · exact FacP3.primeP121171
  · exact FacP21.primeP328045888994692153

private theorem hprime_9784 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (61, 1), (157, 1), (7213, 1), (2315657, 1), (8945003, 1), (4056157331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP157
  · exact FacP0.primeP7213
  · exact FacP6.primeP2315657
  · exact FacP8.primeP8945003
  · exact FacP12.primeP4056157331

private theorem hprime_9785 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (1554958519992264143542358711773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP28.primeP1554958519992264143542358711773

private theorem hprime_9786 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4253, 1), (7109, 1), (306453319, 1), (370204369, 1), (996465497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4253
  · exact FacP0.primeP7109
  · exact FacP10.primeP306453319
  · exact FacP10.primeP370204369
  · exact FacP11.primeP996465497

private theorem hprime_9787 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (37021, 1), (837017, 1), (110298652731650447574637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP37021
  · exact FacP5.primeP837017
  · exact FacP25.primeP110298652731650447574637

private theorem hprime_9788 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (557, 1), (937, 1), (1039667, 1), (5503391, 1), (12857768657297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP557
  · exact FacP0.primeP937
  · exact FacP6.primeP1039667
  · exact FacP7.primeP5503391
  · exact FacP16.primeP12857768657297

private theorem hprime_9789 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18517, 1), (58391, 1), (3160378417196303967169897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP18517
  · exact FacP2.primeP58391
  · exact FacP25.primeP3160378417196303967169897

private theorem hprime_9790 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (733, 1), (1559, 1), (210631, 1), (14187202537, 1), (34496777569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP733
  · exact FacP0.primeP1559
  · exact FacP4.primeP210631
  · exact FacP13.primeP14187202537
  · exact FacP13.primeP34496777569

private theorem hprime_9791 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (29, 1), (53, 1), (67, 1), (21157, 1), (206877547831, 1), (3019741007383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP1.primeP21157
  · exact FacP14.primeP206877547831
  · exact FacP16.primeP3019741007383

private theorem hprime_9792 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83, 1), (3373, 1), (4195138957, 1), (93805167066098153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP3373
  · exact FacP12.primeP4195138957
  · exact FacP20.primeP93805167066098153

private theorem hprime_9793 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3697, 1), (923762613238542469174180075087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3697
  · exact FacP28.primeP923762613238542469174180075087

private theorem hprime_9794 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (571, 1), (1367, 1), (18154391523476066130029497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP571
  · exact FacP0.primeP1367
  · exact FacP26.primeP18154391523476066130029497

private theorem hprime_9795 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (197, 1), (439, 1), (821, 1), (34213, 1), (90095261, 1), (171459919271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP439
  · exact FacP0.primeP821
  · exact FacP2.primeP34213
  · exact FacP9.primeP90095261
  · exact FacP14.primeP171459919271

private theorem hprime_9796 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (20023, 1), (170543589300559604889626771183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP20023
  · exact FacP28.primeP170543589300559604889626771183

private theorem hprime_9797 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8647, 1), (394881455775472889593400236897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8647
  · exact FacP28.primeP394881455775472889593400236897

private theorem hprime_9798 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16361, 1), (9102661, 1), (15696006829, 1), (1460647419521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16361
  · exact FacP8.primeP9102661
  · exact FacP13.primeP15696006829
  · exact FacP15.primeP1460647419521

private theorem hprime_9799 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (43, 1), (53, 1), (113, 1), (337, 1), (449, 1), (162523, 1), (2197888136548760573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP337
  · exact FacP0.primeP449
  · exact FacP4.primeP162523
  · exact FacP21.primeP2197888136548760573

private theorem hprime_9800 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3414031295558045310255144564534659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3414031295558045310255144564534659

private theorem hprime_9801 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (54709, 1), (62390452131569324968679851771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP54709
  · exact FacP28.primeP62390452131569324968679851771

private theorem hprime_9802 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3412810684067039093565295360174739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3412810684067039093565295360174739

private theorem hprime_9803 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (8220581, 1), (13388486887338867377247469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP7.primeP8220581
  · exact FacP26.primeP13388486887338867377247469

private theorem hprime_9804 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (9962363617, 1), (762417373205467149523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP13.primeP9962363617
  · exact FacP23.primeP762417373205467149523

private theorem hprime_9805 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1579, 1), (1670751919439, 1), (1292285604976856489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1579
  · exact FacP15.primeP1670751919439
  · exact FacP21.primeP1292285604976856489

private theorem hprime_9806 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (3319, 1), (251059, 1), (3218669, 1), (4087082717379001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP3319
  · exact FacP4.primeP251059
  · exact FacP7.primeP3218669
  · exact FacP19.primeP4087082717379001

private theorem hprime_9807 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (266099, 1), (441739301323519260899600129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP4.primeP266099
  · exact FacP27.primeP441739301323519260899600129

private theorem hprime_9808 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3408540262491320707502301518987339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3408540262491320707502301518987339

private theorem hprime_9809 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (56583077504389, 1), (76153949061053741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP17.primeP56583077504389
  · exact FacP20.primeP76153949061053741

private theorem hprime_9810 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (46771, 1), (62423, 1), (403692412147, 1), (413085764137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP46771
  · exact FacP2.primeP62423
  · exact FacP15.primeP403692412147
  · exact FacP15.primeP413085764137

private theorem hprime_9811 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83945641723, 1), (40593844609907150364883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP83945641723
  · exact FacP24.primeP40593844609907150364883

private theorem hprime_9812 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (581282489483, 1), (837314981828214241819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP581282489483
  · exact FacP23.primeP837314981828214241819

private theorem hprime_9813 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (587, 1), (29723, 1), (15020593516581220790478943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP2.primeP29723
  · exact FacP26.primeP15020593516581220790478943

private theorem hprime_9814 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (193, 1), (33961, 1), (95443, 1), (187782631864424085469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP2.primeP33961
  · exact FacP3.primeP95443
  · exact FacP23.primeP187782631864424085469

private theorem hprime_9815 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (857, 1), (90379, 1), (1204084603, 1), (103471997092657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP0.primeP857
  · exact FacP3.primeP90379
  · exact FacP11.primeP1204084603
  · exact FacP17.primeP103471997092657

private theorem hprime_9816 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (25463213, 1), (74670677, 1), (1791353524866244039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP25463213
  · exact FacP9.primeP74670677
  · exact FacP21.primeP1791353524866244039

private theorem hprime_9817 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3405542398063284386573732987902909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3405542398063284386573732987902909

private theorem hprime_9818 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (149, 1), (289021099, 1), (1298304743805712371821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP10.primeP289021099
  · exact FacP23.primeP1298304743805712371821

private theorem hprime_9819 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2207, 1), (33997, 1), (45381471879455165849630371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2207
  · exact FacP2.primeP33997
  · exact FacP26.primeP45381471879455165849630371

private theorem hprime_9820 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (665387, 1), (773803, 1), (10004213030299969379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP5.primeP665387
  · exact FacP5.primeP773803
  · exact FacP22.primeP10004213030299969379

private theorem hprime_9821 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (367, 1), (16279621, 1), (1763894328093306259399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP8.primeP16279621
  · exact FacP23.primeP1763894328093306259399

private theorem hprime_9822 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8233, 1), (9551, 1), (12101, 1), (39989, 1), (35950171, 1), (2487965957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8233
  · exact FacP1.primeP9551
  · exact FacP1.primeP12101
  · exact FacP2.primeP39989
  · exact FacP9.primeP35950171
  · exact FacP12.primeP2487965957

private theorem hprime_9823 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (89, 1), (439, 1), (6829129, 1), (296624090212555975607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP439
  · exact FacP7.primeP6829129
  · exact FacP23.primeP296624090212555975607

private theorem hprime_9824 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (565589, 1), (779329, 1), (13018857351558167633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP5.primeP565589
  · exact FacP5.primeP779329
  · exact FacP22.primeP13018857351558167633

private theorem hprime_9825 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (23, 1), (53, 1), (3019298106920870286057284508817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP3019298106920870286057284508817

private theorem hprime_9826 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (911, 1), (17295050477, 1), (102901588874331486587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP911
  · exact FacP13.primeP17295050477
  · exact FacP23.primeP102901588874331486587

private theorem hprime_9827 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (5307312512394630641801421608449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP641
  · exact FacP29.primeP5307312512394630641801421608449

private theorem hprime_9828 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (744661, 1), (4568163845523192517865073619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP744661
  · exact FacP27.primeP4568163845523192517865073619

private theorem hprime_9829 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (25541, 1), (247067, 1), (538904128873706998408987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP25541
  · exact FacP4.primeP247067
  · exact FacP25.primeP538904128873706998408987

private theorem hprime_9830 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (277, 1), (946388600243, 1), (1853149076537735707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP15.primeP946388600243
  · exact FacP21.primeP1853149076537735707

private theorem hprime_9831 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (171253, 1), (19854599439039639715395617813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP171253
  · exact FacP27.primeP19854599439039639715395617813

private theorem hprime_9832 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (107, 1), (331, 1), (1573688640317714805584476297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP107
  · exact FacP0.primeP331
  · exact FacP27.primeP1573688640317714805584476297

private theorem hprime_9833 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (667241, 1), (1134961, 1), (204680477, 1), (57866771323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP5.primeP667241
  · exact FacP6.primeP1134961
  · exact FacP10.primeP204680477
  · exact FacP14.primeP57866771323

private theorem hprime_9834 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (21212766758737, 1), (5169280295533041697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP17.primeP21212766758737
  · exact FacP22.primeP5169280295533041697

private theorem hprime_9835 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 1), (1057181, 1), (1901413978838696145491359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP6.primeP1057181
  · exact FacP25.primeP1901413978838696145491359

private theorem hprime_9836 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3823, 1), (889116882793028685294252572393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3823
  · exact FacP28.primeP889116882793028685294252572393

private theorem hprime_9837 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2203, 1), (3271, 1), (9059, 1), (347411, 1), (149873494990515557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2203
  · exact FacP0.primeP3271
  · exact FacP0.primeP9059
  · exact FacP4.primeP347411
  · exact FacP20.primeP149873494990515557

private theorem hprime_9838 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (81228769, 1), (1399250417, 1), (1759016888333099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP9.primeP81228769
  · exact FacP11.primeP1399250417
  · exact FacP19.primeP1759016888333099

private theorem hprime_9839 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (4231, 1), (1733549, 1), (105716623, 1), (2255779229299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP4231
  · exact FacP6.primeP1733549
  · exact FacP9.primeP105716623
  · exact FacP16.primeP2255779229299

private theorem hprime_9840 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2683, 1), (66661050452610613197302522867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP2683
  · exact FacP28.primeP66661050452610613197302522867

private theorem hprime_9841 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3398028135191914457668936495333109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3398028135191914457668936495333109

private theorem hprime_9842 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (12637, 1), (38406710841957324805575587351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12637
  · exact FacP28.primeP38406710841957324805575587351

private theorem hprime_9843 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10889, 1), (675187, 1), (462087371085037980840923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10889
  · exact FacP5.primeP675187
  · exact FacP25.primeP462087371085037980840923

private theorem hprime_9844 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (131, 1), (387018471369520539943863326807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP131
  · exact FacP28.primeP387018471369520539943863326807

private theorem hprime_9845 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (26371, 1), (777661757, 1), (165628284578433726097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP26371
  · exact FacP11.primeP777661757
  · exact FacP23.primeP165628284578433726097

private theorem hprime_9846 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (25927526606366814262133558575939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP29.primeP25927526606366814262133558575939

private theorem hprime_9847 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (135320531153737, 1), (275808621160613417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP135320531153737
  · exact FacP21.primeP275808621160613417

private theorem hprime_9848 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107207912377, 1), (31677700471217722856257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP107207912377
  · exact FacP24.primeP31677700471217722856257

private theorem hprime_9849 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (167, 1), (2617, 1), (1109951150247446261726001383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP2617
  · exact FacP27.primeP1109951150247446261726001383

private theorem hprime_9850 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (19, 1), (53, 1), (407701184203091, 1), (8945096498318209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP18.primeP407701184203091
  · exact FacP19.primeP8945096498318209

private theorem hprime_9851 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (69861919, 1), (5097441264504479747352109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP9.primeP69861919
  · exact FacP26.primeP5097441264504479747352109

private theorem hprime_9852 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (109, 1), (869697223261, 1), (2754902981812114747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP15.primeP869697223261
  · exact FacP21.primeP2754902981812114747

private theorem hprime_9853 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3394984176676747103682968227370909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3394984176676747103682968227370909

private theorem hprime_9854 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9311, 1), (272141, 1), (26736993973, 1), (50107464888133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9311
  · exact FacP4.primeP272141
  · exact FacP13.primeP26736993973
  · exact FacP17.primeP50107464888133

private theorem hprime_9855 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (31, 1), (53, 1), (67401500029, 1), (10090872388764631151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP14.primeP67401500029
  · exact FacP22.primeP10090872388764631151

private theorem hprime_9856 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (157, 1), (1367, 1), (367826262650694453794889067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP1367
  · exact FacP27.primeP367826262650694453794889067

private theorem hprime_9857 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (467, 1), (9803, 1), (57034896111844795623658793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP1.primeP9803
  · exact FacP26.primeP57034896111844795623658793

private theorem hprime_9858 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1217, 1), (398346451346166399586697529581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1217
  · exact FacP28.primeP398346451346166399586697529581

private theorem hprime_9859 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (751, 1), (4889, 1), (193073, 1), (139152337, 1), (17705094817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP751
  · exact FacP0.primeP4889
  · exact FacP4.primeP193073
  · exact FacP10.primeP139152337
  · exact FacP13.primeP17705094817

private theorem hprime_9860 : ∀ q e, (q, e) ∈ [(7, 1), (13, 1), (223, 1), (5641, 1), (942124514442157862077139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP223
  · exact FacP0.primeP5641
  · exact FacP25.primeP942124514442157862077139

private theorem hprime_9861 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (130639, 1), (25974713377317289799049298301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP130639
  · exact FacP28.primeP25974713377317289799049298301

private theorem hprime_9862 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5385168526393, 1), (630102688055735145463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP5385168526393
  · exact FacP23.primeP630102688055735145463

private theorem hprime_9863 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (261004387828928435203729259457253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP261004387828928435203729259457253

private theorem hprime_9864 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (139, 1), (911, 1), (29042768547566072422517267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP139
  · exact FacP0.primeP911
  · exact FacP26.primeP29042768547566072422517267

private theorem hprime_9865 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (53, 1), (3851, 1), (1263996646730407413824601287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP3851
  · exact FacP27.primeP1263996646730407413824601287

private theorem hprime_9866 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6277, 1), (570446179, 1), (947499356905335901973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6277
  · exact FacP11.primeP570446179
  · exact FacP23.primeP947499356905335901973

private theorem hprime_9867 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (601, 1), (2430047, 1), (5389721579617700539087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP0.primeP601
  · exact FacP6.primeP2430047
  · exact FacP24.primeP5389721579617700539087

private theorem hprime_9868 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 2), (100103, 1), (91346575736611730040122293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP100103
  · exact FacP26.primeP91346575736611730040122293

private theorem hprime_9869 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (157, 1), (42283, 1), (3376129199, 1), (6580743618753047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP2.primeP42283
  · exact FacP12.primeP3376129199
  · exact FacP19.primeP6580743618753047

private theorem hprime_9870 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14929, 1), (781705129, 1), (290644227456374214649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP14929
  · exact FacP11.primeP781705129
  · exact FacP23.primeP290644227456374214649

private theorem hprime_9871 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12487, 1), (242377, 1), (1120674196541676245993561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12487
  · exact FacP4.primeP242377
  · exact FacP25.primeP1120674196541676245993561

private theorem hprime_9872 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8429, 1), (58313, 1), (6900093779759483253730657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8429
  · exact FacP2.primeP58313
  · exact FacP26.primeP6900093779759483253730657

private theorem hprime_9873 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3391333226941483145172783650082509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3391333226941483145172783650082509

private theorem hprime_9874 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (359680403, 1), (35799713203, 1), (9081480768419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP10.primeP359680403
  · exact FacP13.primeP35799713203
  · exact FacP16.primeP9081480768419

private theorem hprime_9875 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (8000460799, 1), (3561800166165691447369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP12.primeP8000460799
  · exact FacP24.primeP3561800166165691447369

private theorem hprime_9876 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (21817801, 1), (155410938356218880074329389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP21817801
  · exact FacP26.primeP155410938356218880074329389

private theorem hprime_9877 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1974304752214211, 1), (132097944570721663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1974304752214211
  · exact FacP20.primeP132097944570721663

private theorem hprime_9878 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (953, 1), (347244197, 1), (73106552632233330037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP953
  · exact FacP10.primeP347244197
  · exact FacP22.primeP73106552632233330037

private theorem hprime_9879 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (24793, 1), (55262671, 1), (2474418606170442494813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP24793
  · exact FacP9.primeP55262671
  · exact FacP23.primeP2474418606170442494813

private theorem hprime_9880 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (40843557965436180379825778637683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP29.primeP40843557965436180379825778637683

private theorem hprime_9881 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (9013, 1), (1077577268739698457248874607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP0.primeP9013
  · exact FacP27.primeP1077577268739698457248874607

private theorem hprime_9882 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (109, 1), (1123, 1), (803669, 1), (1813425231807510463357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP1123
  · exact FacP5.primeP803669
  · exact FacP23.primeP1813425231807510463357

private theorem hprime_9883 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17601457, 1), (172206623, 1), (1118214885712470719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP17601457
  · exact FacP10.primeP172206623
  · exact FacP21.primeP1118214885712470719

private theorem hprime_9884 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1432325218213, 1), (338037264611877749329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP1432325218213
  · exact FacP23.primeP338037264611877749329

private theorem hprime_9885 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1289, 1), (261241, 1), (39654338441, 1), (121384896149201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1289
  · exact FacP4.primeP261241
  · exact FacP13.primeP39654338441
  · exact FacP18.primeP121384896149201

private theorem hprime_9886 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (814866761, 1), (594119977443437194510867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP814866761
  · exact FacP25.primeP594119977443437194510867

private theorem hprime_9887 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1289, 1), (358417, 1), (7335070504271027811040193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1289
  · exact FacP4.primeP358417
  · exact FacP26.primeP7335070504271027811040193

private theorem hprime_9888 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (30727, 1), (110277441901572036497980206907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP30727
  · exact FacP28.primeP110277441901572036497980206907

private theorem hprime_9889 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (691, 1), (446197197431, 1), (49728251569893779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP15.primeP446197197431
  · exact FacP20.primeP49728251569893779

private theorem hprime_9890 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (28901, 1), (16747769120521538608272412427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP28901
  · exact FacP27.primeP16747769120521538608272412427

private theorem hprime_9891 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3387734908274013046699729053911239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3387734908274013046699729053911239

private theorem hprime_9892 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16057, 1), (210962876784568450826265766627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16057
  · exact FacP28.primeP210962876784568450826265766627

private theorem hprime_9893 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7723, 1), (2088431, 1), (1276747333, 1), (164490126305621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7723
  · exact FacP6.primeP2088431
  · exact FacP11.primeP1276747333
  · exact FacP18.primeP164490126305621

private theorem hprime_9894 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (599, 1), (719, 1), (21961, 1), (358126648859616158029379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP599
  · exact FacP0.primeP719
  · exact FacP1.primeP21961
  · exact FacP25.primeP358126648859616158029379

private theorem hprime_9895 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (95390364227, 1), (414421683114659799487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP14.primeP95390364227
  · exact FacP23.primeP414421683114659799487

private theorem hprime_9896 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (6397, 1), (59377, 1), (107431785448397945961457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP6397
  · exact FacP2.primeP59377
  · exact FacP25.primeP107431785448397945961457

private theorem hprime_9897 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (200386325588851, 1), (83257215028931353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP18.primeP200386325588851
  · exact FacP20.primeP83257215028931353

private theorem hprime_9898 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (277, 1), (1277, 1), (8219, 1), (25603, 1), (1109658023604839183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP1277
  · exact FacP0.primeP8219
  · exact FacP1.primeP25603
  · exact FacP21.primeP1109658023604839183

private theorem hprime_9899 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (229, 1), (232387553, 1), (4895029612099082038669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP10.primeP232387553
  · exact FacP24.primeP4895029612099082038669

private theorem hprime_9900 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16097, 1), (301754884064537, 1), (314022730540801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16097
  · exact FacP18.primeP301754884064537
  · exact FacP18.primeP314022730540801

private theorem hprime_9901 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12611, 1), (268512811510050620700737119049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12611
  · exact FacP28.primeP268512811510050620700737119049

private theorem hprime_9902 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (235349, 1), (14387842779936789955448878861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP235349
  · exact FacP27.primeP14387842779936789955448878861

private theorem hprime_9903 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1487, 1), (3691, 1), (616880512486729555680595277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1487
  · exact FacP0.primeP3691
  · exact FacP27.primeP616880512486729555680595277

private theorem hprime_9904 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (1255183, 1), (117261705214131876288531301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP6.primeP1255183
  · exact FacP26.primeP117261705214131876288531301

private theorem hprime_9905 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (4273, 1), (12559759, 1), (941375955138470605781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP4273
  · exact FacP8.primeP12559759
  · exact FacP23.primeP941375955138470605781

private theorem hprime_9906 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11839, 1), (188634239, 1), (1515439414682201833129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11839
  · exact FacP10.primeP188634239
  · exact FacP23.primeP1515439414682201833129

private theorem hprime_9907 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (4043706615891739, 1), (36385986606034547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP19.primeP4043706615891739
  · exact FacP20.primeP36385986606034547

private theorem hprime_9908 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3169858722911, 1), (152505036508402637057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP3169858722911
  · exact FacP23.primeP152505036508402637057

private theorem hprime_9909 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (887, 1), (25603877812703005441433643653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP887
  · exact FacP28.primeP25603877812703005441433643653

private theorem hprime_9910 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1277, 1), (964797550193, 1), (2746104455472592069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1277
  · exact FacP15.primeP964797550193
  · exact FacP21.primeP2746104455472592069

private theorem hprime_9911 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (6197, 1), (84732849961, 1), (17090311668906871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP6197
  · exact FacP14.primeP84732849961
  · exact FacP20.primeP17090311668906871

private theorem hprime_9912 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (9862602370756629786039749944273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP9862602370756629786039749944273

private theorem hprime_9913 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (158166511, 1), (21383884770761239783905419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP158166511
  · exact FacP26.primeP21383884770761239783905419

private theorem hprime_9914 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (294691646173429, 1), (11476786800378299341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP294691646173429
  · exact FacP22.primeP11476786800378299341

private theorem hprime_9915 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (46889, 1), (85970352321112272464526329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP839
  · exact FacP2.primeP46889
  · exact FacP26.primeP85970352321112272464526329

private theorem hprime_9916 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (347, 1), (636241, 1), (4350391, 1), (26473909139844389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP5.primeP636241
  · exact FacP7.primeP4350391
  · exact FacP20.primeP26473909139844389

private theorem hprime_9917 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (11234070104705089887724332968459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP11234070104705089887724332968459

private theorem hprime_9918 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (209639, 1), (16129412285168977463745870701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP209639
  · exact FacP27.primeP16129412285168977463745870701

private theorem hprime_9919 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (26489, 1), (8250622973, 1), (1190078092513738669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP26489
  · exact FacP13.primeP8250622973
  · exact FacP21.primeP1190078092513738669

private theorem hprime_9920 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4361372413, 1), (411265798919, 1), (1884976090397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP4361372413
  · exact FacP15.primeP411265798919
  · exact FacP16.primeP1884976090397

private theorem hprime_9921 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (479, 1), (677, 1), (18325001, 1), (43759772109748985821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP0.primeP677
  · exact FacP8.primeP18325001
  · exact FacP22.primeP43759772109748985821

private theorem hprime_9922 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (55837, 1), (10687613, 1), (18448768923117141577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP2.primeP55837
  · exact FacP8.primeP10687613
  · exact FacP22.primeP18448768923117141577

private theorem hprime_9923 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2812814011275617, 1), (70681477451646751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP19.primeP2812814011275617
  · exact FacP20.primeP70681477451646751

private theorem hprime_9924 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (64609, 1), (7472828044025928455171171143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP64609
  · exact FacP27.primeP7472828044025928455171171143

private theorem hprime_9925 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3379633023014140074692139197909639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3379633023014140074692139197909639

private theorem hprime_9926 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (284951197, 1), (408874947748664983885493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP10.primeP284951197
  · exact FacP25.primeP408874947748664983885493

private theorem hprime_9927 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (3590603, 1), (2038648135487, 1), (2126343770497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP7.primeP3590603
  · exact FacP16.primeP2038648135487
  · exact FacP16.primeP2126343770497

private theorem hprime_9928 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (5701, 1), (131844967, 1), (2239078433, 1), (9080038039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP5701
  · exact FacP10.primeP131844967
  · exact FacP12.primeP2239078433
  · exact FacP13.primeP9080038039

private theorem hprime_9929 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157103, 1), (661516481, 1), (32491790319520074563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP157103
  · exact FacP11.primeP661516481
  · exact FacP22.primeP32491790319520074563

private theorem hprime_9930 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (293941, 1), (11486297662123980851696572679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP293941
  · exact FacP27.primeP11486297662123980851696572679

private theorem hprime_9931 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (8179, 1), (2400929, 1), (599044786048475627177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP8179
  · exact FacP6.primeP2400929
  · exact FacP23.primeP599044786048475627177

private theorem hprime_9932 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (418811, 1), (17306921, 1), (1146202669, 1), (406339344181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP418811
  · exact FacP8.primeP17306921
  · exact FacP11.primeP1146202669
  · exact FacP15.primeP406339344181

private theorem hprime_9933 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (149, 1), (1279, 1), (571413050171315722431173009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP1279
  · exact FacP27.primeP571413050171315722431173009

private theorem hprime_9934 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (892134923, 1), (3783716600144202610931093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP892134923
  · exact FacP25.primeP3783716600144202610931093

private theorem hprime_9935 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (3541691179309959295260368443753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP29.primeP3541691179309959295260368443753

private theorem hprime_9936 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (3268453, 1), (91753931, 1), (184498915083821783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP7.primeP3268453
  · exact FacP9.primeP91753931
  · exact FacP20.primeP184498915083821783

private theorem hprime_9937 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (216841, 1), (2167889, 1), (7179473717188793776391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP216841
  · exact FacP6.primeP2167889
  · exact FacP24.primeP7179473717188793776391

private theorem hprime_9938 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (182659, 1), (1421153767850103658363010927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP182659
  · exact FacP27.primeP1421153767850103658363010927

private theorem hprime_9939 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3374473133882562470681139737538059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3374473133882562470681139737538059

private theorem hprime_9940 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (5781271, 1), (158440782919439624815811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP7.primeP5781271
  · exact FacP25.primeP158440782919439624815811

private theorem hprime_9941 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (569, 1), (32363, 1), (60679, 1), (812856427, 1), (44760513433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP569
  · exact FacP2.primeP32363
  · exact FacP2.primeP60679
  · exact FacP11.primeP812856427
  · exact FacP14.primeP44760513433

private theorem hprime_9942 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1877, 1), (4421, 1), (1809955184753, 1), (32091997591327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1877
  · exact FacP0.primeP4421
  · exact FacP15.primeP1809955184753
  · exact FacP17.primeP32091997591327

private theorem hprime_9943 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (3079, 1), (4166289264160329184662985007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP0.primeP3079
  · exact FacP27.primeP4166289264160329184662985007

private theorem hprime_9944 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3373714659132872789147376442131509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3373714659132872789147376442131509

private theorem hprime_9945 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (19531, 1), (25301, 1), (3859213648038808666601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP1.primeP19531
  · exact FacP1.primeP25301
  · exact FacP24.primeP3859213648038808666601

private theorem hprime_9946 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 2), (53, 1), (1795223, 1), (1080776713, 1), (225528096387547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP6.primeP1795223
  · exact FacP11.primeP1080776713
  · exact FacP18.primeP225528096387547

private theorem hprime_9947 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (17, 1), (53, 1), (109, 1), (38281, 1), (1421461, 1), (3913907, 1), (174425704781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP2.primeP38281
  · exact FacP6.primeP1421461
  · exact FacP7.primeP3913907
  · exact FacP14.primeP174425704781

private theorem hprime_9948 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 2), (53, 1), (593, 1), (149059, 1), (302567, 1), (131232030299500111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP3.primeP149059
  · exact FacP4.primeP302567
  · exact FacP20.primeP131232030299500111

private theorem hprime_9949 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (11717, 1), (9959012801, 1), (4128466945112680081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11717
  · exact FacP13.primeP9959012801
  · exact FacP21.primeP4128466945112680081

private theorem hprime_9950 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (347, 1), (511481566113136750278254835913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP28.primeP511481566113136750278254835913

private theorem hprime_9951 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (416824157, 1), (754067101, 1), (10727489652723377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP416824157
  · exact FacP11.primeP754067101
  · exact FacP19.primeP10727489652723377

private theorem hprime_9952 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (587, 1), (661, 1), (883, 1), (12101, 1), (1140472490704717813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP0.primeP661
  · exact FacP0.primeP883
  · exact FacP1.primeP12101
  · exact FacP21.primeP1140472490704717813

private theorem hprime_9953 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (331, 1), (305267, 1), (127875793, 1), (37272507810670967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP4.primeP305267
  · exact FacP10.primeP127875793
  · exact FacP20.primeP37272507810670967

private theorem hprime_9954 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3370428920330268818222815692148459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3370428920330268818222815692148459

private theorem hprime_9955 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (4425594847, 1), (804150789348649730671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP12.primeP4425594847
  · exact FacP23.primeP804150789348649730671

private theorem hprime_9956 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1099223, 1), (30136243, 1), (101707728499191470351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1099223
  · exact FacP9.primeP30136243
  · exact FacP23.primeP101707728499191470351

private theorem hprime_9957 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (45077, 1), (900470979501447589228951229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP2.primeP45077
  · exact FacP27.primeP900470979501447589228951229

private theorem hprime_9958 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1439, 1), (104455816379507, 1), (22411804691415493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1439
  · exact FacP17.primeP104455816379507
  · exact FacP20.primeP22411804691415493

private theorem hprime_9959 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (72253, 1), (46620323660424154871507643913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP72253
  · exact FacP28.primeP46620323660424154871507643913

private theorem hprime_9960 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (157, 1), (10253, 1), (48663751869422447670462553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP1.primeP10253
  · exact FacP26.primeP48663751869422447670462553

private theorem hprime_9961 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (229, 1), (7116509, 1), (2251623107, 1), (17319588714089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP7.primeP7116509
  · exact FacP12.primeP2251623107
  · exact FacP17.primeP17319588714089

private theorem hprime_9962 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (52859, 1), (63721526277818574323963261671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP52859
  · exact FacP28.primeP63721526277818574323963261671

private theorem hprime_9963 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2207, 1), (398849701, 1), (123429447878698804277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP2207
  · exact FacP10.primeP398849701
  · exact FacP23.primeP123429447878698804277

private theorem hprime_9964 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (42533, 1), (19228369, 1), (37378120042140171289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP42533
  · exact FacP8.primeP19228369
  · exact FacP22.primeP37378120042140171289

private theorem hprime_9965 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (67, 1), (30167147, 1), (34006929345915601298939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP9.primeP30167147
  · exact FacP24.primeP34006929345915601298939

private theorem hprime_9966 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (8613303022685589976669081642949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP8613303022685589976669081642949

private theorem hprime_9967 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (61, 1), (379, 1), (1167011, 1), (505304793478680150233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP379
  · exact FacP6.primeP1167011
  · exact FacP23.primeP505304793478680150233

private theorem hprime_9968 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1699, 1), (8467, 1), (10093, 1), (4432667, 1), (5231985149143043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1699
  · exact FacP0.primeP8467
  · exact FacP1.primeP10093
  · exact FacP7.primeP4432667
  · exact FacP19.primeP5231985149143043

private theorem hprime_9969 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (116104957149020679090491546681521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP116104957149020679090491546681521

private theorem hprime_9970 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (54582330614117, 1), (61673550398975218027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP54582330614117
  · exact FacP22.primeP61673550398975218027

private theorem hprime_9971 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (19, 1), (23, 2), (73280741159, 1), (1164256301955273697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP14.primeP73280741159
  · exact FacP21.primeP1164256301955273697

private theorem hprime_9972 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3366185105891284122638264827339939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3366185105891284122638264827339939

private theorem hprime_9973 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (65116217, 1), (121054756892723367761501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP9.primeP65116217
  · exact FacP25.primeP121054756892723367761501

private theorem hprime_9974 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (2315129, 1), (7377915135585168635886653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP6.primeP2315129
  · exact FacP26.primeP7377915135585168635886653

private theorem hprime_9975 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3364215672239666424155891978778589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3364215672239666424155891978778589

private theorem hprime_9976 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (241, 1), (263, 1), (631, 1), (941, 1), (218507434409589701209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP241
  · exact FacP0.primeP263
  · exact FacP0.primeP631
  · exact FacP0.primeP941
  · exact FacP23.primeP218507434409589701209

private theorem hprime_9977 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (11351, 1), (155581, 1), (7536827, 1), (627049432708549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP11351
  · exact FacP3.primeP155581
  · exact FacP7.primeP7536827
  · exact FacP18.primeP627049432708549

private theorem hprime_9978 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (285454719541, 1), (1683233119413888444047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP285454719541
  · exact FacP23.primeP1683233119413888444047

private theorem hprime_9979 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (263, 1), (2022421, 1), (208514459, 1), (1318425562464749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP6.primeP2022421
  · exact FacP10.primeP208514459
  · exact FacP19.primeP1318425562464749

private theorem hprime_9980 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (499, 1), (25799, 1), (22699903, 1), (129307285808778827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP499
  · exact FacP1.primeP25799
  · exact FacP8.primeP22699903
  · exact FacP20.primeP129307285808778827

private theorem hprime_9981 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1153, 1), (3167, 1), (12379, 1), (51151, 1), (1454226612921024191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1153
  · exact FacP0.primeP3167
  · exact FacP1.primeP12379
  · exact FacP2.primeP51151
  · exact FacP21.primeP1454226612921024191

private theorem hprime_9982 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2417, 1), (3361, 1), (425813812393, 1), (138860806350757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2417
  · exact FacP0.primeP3361
  · exact FacP15.primeP425813812393
  · exact FacP18.primeP138860806350757

private theorem hprime_9983 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2179, 1), (4639, 1), (12042255460561, 1), (27615657597449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2179
  · exact FacP0.primeP4639
  · exact FacP16.primeP12042255460561
  · exact FacP17.primeP27615657597449

private theorem hprime_9984 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (923809, 1), (19472469246793, 1), (186862455140447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP923809
  · exact FacP17.primeP19472469246793
  · exact FacP18.primeP186862455140447

private theorem hprime_9985 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (257, 1), (2131, 1), (5303, 1), (39907678434297625559141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP0.primeP2131
  · exact FacP0.primeP5303
  · exact FacP24.primeP39907678434297625559141

private theorem hprime_9986 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (149, 1), (1187100754782753563482058999119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP28.primeP1187100754782753563482058999119

private theorem hprime_9987 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (741967, 1), (5385273139034397392078387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP5.primeP741967
  · exact FacP26.primeP5385273139034397392078387

private theorem hprime_9988 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (1459, 1), (8288647, 1), (468556624718095553351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP0.primeP1459
  · exact FacP7.primeP8288647
  · exact FacP23.primeP468556624718095553351

private theorem hprime_9989 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (70163, 1), (321577, 1), (27704629, 1), (5375151105704771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP70163
  · exact FacP4.primeP321577
  · exact FacP8.primeP27704629
  · exact FacP19.primeP5375151105704771

private theorem hprime_9990 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (95703929, 1), (35107496094468770231425891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP95703929
  · exact FacP26.primeP35107496094468770231425891

private theorem hprime_9991 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (935623133, 1), (3782389001, 1), (949300652485373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP935623133
  · exact FacP12.primeP3782389001
  · exact FacP18.primeP949300652485373

private theorem hprime_9992 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (907, 1), (1153, 1), (1457997143209, 1), (7952075072003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP907
  · exact FacP0.primeP1153
  · exact FacP15.primeP1457997143209
  · exact FacP16.primeP7952075072003

private theorem hprime_9993 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (499, 1), (23820210706249, 1), (40364193212553037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP17.primeP23820210706249
  · exact FacP20.primeP40364193212553037

private theorem hprime_9994 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4253, 1), (1220476373, 1), (647007296078412004031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4253
  · exact FacP11.primeP1220476373
  · exact FacP23.primeP647007296078412004031

private theorem hprime_9995 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (579321049, 1), (95028128236257016872601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP11.primeP579321049
  · exact FacP24.primeP95028128236257016872601

private theorem hprime_9996 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (193, 1), (821, 1), (2644518745313, 1), (119602499495503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP193
  · exact FacP0.primeP821
  · exact FacP16.primeP2644518745313
  · exact FacP18.primeP119602499495503

private theorem hprime_9997 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4173531961787, 1), (804511642954930655947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP4173531961787
  · exact FacP23.primeP804511642954930655947

private theorem hprime_9998 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (6373, 1), (13395814669, 1), (300178761856965737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP6373
  · exact FacP13.primeP13395814669
  · exact FacP21.primeP300178761856965737

private theorem hprime_9999 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (47689093211531, 1), (67874674441989487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP17.primeP47689093211531
  · exact FacP20.primeP67874674441989487

def facTablePart_24 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 2705981386369, Q := 2506280824320, lo := 527429, hi := 1054856, k := 17342167953565, N0 := 83663098188066710738283587176046088035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12730462463, 1), (272522582811779781346543, 1)], hprime := hprime_9600, heq := rfl },
  { C := 3380195, D := 1824768, P := 2705761430963, Q := 2506077100800, lo := 527513, hi := 1055023, k := 17338011251015, N0 := 83649497623845059581136573524930956985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5653, 1), (214211, 1), (1359859, 1), (3787391, 1), (556187589457, 1)], hprime := hprime_9601, heq := rfl },
  { C := 3380195, D := 1824768, P := 2705641455287, Q := 2505965978880, lo := 527559, hi := 1055114, k := 17335743958715, N0 := 83642079600252556919039299934403932485, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (745753, 1), (4717303, 1), (244427431, 1), (25053762431, 1)], hprime := hprime_9602, heq := rfl },
  { C := 3380195, D := 1824768, P := 2705461491773, Q := 2505799296000, lo := 527627, hi := 1055251, k := 17332343020265, N0 := 83630953181605933927742435694309139735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1383017639, 1), (61160102496258416748211, 1)], hprime := hprime_9603, heq := rfl },
  { C := 3380195, D := 1824768, P := 2705381507989, Q := 2505725214720, lo := 527657, hi := 1055312, k := 17330831492065, N0 := 83626008344211811206396795288164629535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (1504513, 1), (600943543, 1), (6740812031637979, 1)], hprime := hprime_9604, heq := rfl },
  { C := 3380195, D := 1824768, P := 2705321520151, Q := 2505669653760, lo := 527680, hi := 1055358, k := 17329697845915, N0 := 83622299812103883987897416606220029285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (571, 1), (738383, 1), (318501485507, 1), (25822933778009, 1)], hprime := hprime_9605, heq := rfl },
  { C := 3380195, D := 1824768, P := 2705281528259, Q := 2505632613120, lo := 527696, hi := 1055388, k := 17328942081815, N0 := 83619827503049868138664426829049239785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (281, 1), (839, 1), (5431, 1), (87359919205073854225141, 1)], hprime := hprime_9606, heq := rfl },
  { C := 3380195, D := 1824768, P := 2705221540421, Q := 2505577052160, lo := 527718, hi := 1055434, k := 17327808435665, N0 := 83616119107995747809464836179481471535, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (149, 1), (331, 1), (641, 1), (85009, 1), (17612807, 1), (360861813439, 1)], hprime := hprime_9607, heq := rfl },
  { C := 3380195, D := 1824768, P := 2705081568799, Q := 2505447409920, lo := 527772, hi := 1055540, k := 17325163261315, N0 := 83607466505995016449698630072702620285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1879, 1), (9889799, 1), (113571878599, 1), (234679255903, 1)], hprime := hprime_9608, heq := rfl },
  { C := 3380195, D := 1824768, P := 2704981589069, Q := 2505354808320, lo := 527810, hi := 1055616, k := 17323273851065, N0 := 83601286350102107828465201775471390535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (23266948319532137765061764107241, 1)], hprime := hprime_9609, heq := rfl },
  { C := 3380195, D := 1824768, P := 2704961593123, Q := 2505336288000, lo := 527817, hi := 1055632, k := 17322895969015, N0 := 83600050346334287482078473722500510985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (141073, 1), (17443743561241, 1), (23094355257143, 1)], hprime := hprime_9610, heq := rfl },
  { C := 3380195, D := 1824768, P := 2704921601231, Q := 2505299247360, lo := 527832, hi := 1055662, k := 17322140204915, N0 := 83597578366209408167164975223034118285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (947, 1), (27688057, 1), (10169992184464778413217, 1)], hprime := hprime_9611, heq := rfl },
  { C := 3380195, D := 1824768, P := 2704841617447, Q := 2505225166080, lo := 527863, hi := 1055723, k := 17320628676715, N0 := 83592634515602695048777808650002798485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (15391, 1), (32001317, 1), (413996943734978705861, 1)], hprime := hprime_9612, heq := rfl },
  { C := 3380195, D := 1824768, P := 2704721641771, Q := 2505114044160, lo := 527909, hi := 1055814, k := 17318361384415, N0 := 83585219013800239149796634855209482785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (113, 1), (6327359099, 1), (9510730561, 1), (22161521719, 1)], hprime := hprime_9613, heq := rfl },
  { C := 3380195, D := 1824768, P := 2704541678257, Q := 2504947361280, lo := 527977, hi := 1055951, k := 17314960445965, N0 := 83574096377838686303173920308715253235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1549, 1), (55897, 1), (3641139976171, 1), (10992769734503, 1)], hprime := hprime_9614, heq := rfl },
  { C := 3380195, D := 1824768, P := 2704381710689, Q := 2504799198720, lo := 528038, hi := 1056073, k := 17311937389565, N0 := 83564210211627897226557213125273132035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (167, 1), (281, 1), (2993644359983, 1), (503400879476801, 1)], hprime := hprime_9615, heq := rfl },
  { C := 3380195, D := 1824768, P := 1850994727301, Q := 1714388981760, lo := 5281330, hi := 10562658, k := 1184687259665, N0 := 39146591640747994105302689534856855535, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (31, 1), (53, 1), (157, 1), (82727, 1), (4799089, 1), (3401279411663447, 1)], hprime := hprime_9616, heq := rfl },
  { C := 3380195, D := 1824768, P := 2704081771499, Q := 2504521393920, lo := 528153, hi := 1056302, k := 17306269158815, N0 := 83545675226101446934848449528652722785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4507, 1), (9781, 1), (74441, 1), (11141649851, 1), (94755447247, 1)], hprime := hprime_9617, heq := rfl },
  { C := 3380195, D := 1824768, P := 2704061775553, Q := 2504502873600, lo := 528160, hi := 1056317, k := 17305891276765, N0 := 83544439633495047256361085572812339235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (619, 1), (1520879, 1), (126895719903606915391841, 1)], hprime := hprime_9618, heq := rfl },
  { C := 3380195, D := 1824768, P := 2703961795823, Q := 2504410272000, lo := 528198, hi := 1056394, k := 17304001866515, N0 := 83538261807516855753224053825987253485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (506563, 1), (417602677, 1), (2339394093803643127, 1)], hprime := hprime_9619, heq := rfl },
  { C := 3380195, D := 1824768, P := 2703881812039, Q := 2504336190720, lo := 528229, hi := 1056455, k := 17302490338315, N0 := 83533319711198870817874174067379383285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (141073, 1), (1888796722994678956063366691, 1)], hprime := hprime_9620, heq := rfl },
  { C := 3380195, D := 1824768, P := 2703821824201, Q := 2504280629760, lo := 528252, hi := 1056500, k := 17301356692165, N0 := 83529613234898046938871615871087263035, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (41, 1), (53, 1), (379, 1), (227699, 1), (686981059, 1), (11975048740189, 1)], hprime := hprime_9621, heq := rfl },
  { C := 3380195, D := 1824768, P := 2703661856633, Q := 2504132467200, lo := 528313, hi := 1056623, k := 17298333635765, N0 := 83519729700120350136810838909280316235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (115831, 1), (884223702209, 1), (57024326217487, 1)], hprime := hprime_9622, heq := rfl },
  { C := 3380195, D := 1824768, P := 2703521885011, Q := 2504002824960, lo := 528366, hi := 1056729, k := 17295688461415, N0 := 83511082086878189547556917181018149785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (26849, 1), (1553998651220862003428153777, 1)], hprime := hprime_9623, heq := rfl },
  { C := 3380195, D := 1824768, P := 2703241941767, Q := 2503743540480, lo := 528473, hi := 1056943, k := 17290398112715, N0 := 83493788203521175884186996441786770485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6916489, 1), (500588892734913425082349951, 1)], hprime := hprime_9624, heq := rfl },
  { C := 3380195, D := 1824768, P := 2703161957983, Q := 2503669459200, lo := 528504, hi := 1057004, k := 17288886584515, N0 := 83488847422919737086115081793996487485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (9781, 1), (642401197106140472068954069, 1)], hprime := hprime_9625, heq := rfl },
  { C := 3380195, D := 1824768, P := 2702882014739, Q := 2503410174720, lo := 528611, hi := 1057218, k := 17283596235815, N0 := 83471555842066679162981599998695885785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (9907, 1), (54319, 1), (279659435780960837049401, 1)], hprime := hprime_9626, heq := rfl },
  { C := 3380195, D := 1824768, P := 1850934739463, Q := 1714333420800, lo := 5286218, hi := 10572433, k := 1183553613515, N0 := 39144054315652220087071920332367794485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (89, 1), (1072851495913766914868894772703, 1)], hprime := hprime_9627, heq := rfl },
  { C := 3380195, D := 1824768, P := 2702822026901, Q := 2503354613760, lo := 528634, hi := 1057264, k := 17282462589665, N0 := 83467850736303924176976922126172085535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4231, 1), (15919, 1), (140649559723, 1), (365371593576247, 1)], hprime := hprime_9628, heq := rfl },
  { C := 3380195, D := 1824768, P := 2702742043117, Q := 2503280532480, lo := 528664, hi := 1057326, k := 17280951061465, N0 := 83462910723203803958983820459692061735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10993, 1), (314840093133753971681803356173, 1)], hprime := hprime_9629, heq := rfl },
  { C := 3380195, D := 1824768, P := 2702682055279, Q := 2503224971520, lo := 528687, hi := 1057371, k := 17279817415315, N0 := 83459205809316378617998845832495826285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (587, 1), (26723, 1), (621941, 1), (13088571443, 1), (27103303793, 1)], hprime := hprime_9630, heq := rfl },
  { C := 3380195, D := 1824768, P := 2702562079603, Q := 2503113849600, lo := 528733, hi := 1057463, k := 17277550123015, N0 := 83451796228238380336768515036381652985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (494368035474295076193054204771077, 1)], hprime := hprime_9631, heq := rfl },
  { C := 3380195, D := 1824768, P := 2702522087711, Q := 2503076808960, lo := 528748, hi := 1057494, k := 17276794358915, N0 := 83449326440974411250651625054944572285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (347, 1), (353, 1), (719, 1), (1051, 1), (6892292059, 1), (88921396679, 1)], hprime := hprime_9632, heq := rfl },
  { C := 3380195, D := 1824768, P := 2702442103927, Q := 2503002727680, lo := 528779, hi := 1057555, k := 17275282830715, N0 := 83444386976089518589857675517971876485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (659, 1), (122111338592790301008830685847, 1)], hprime := hprime_9633, heq := rfl },
  { C := 3380195, D := 1824768, P := 2702322128251, Q := 2502891605760, lo := 528825, hi := 1057647, k := 17273015538415, N0 := 83436978052869793377266327277266496785, pe := [(5, 1), (7, 1), (13, 2), (29, 2), (53, 2), (6151, 1), (6466429, 1), (150122518558280329, 1)], hprime := hprime_9634, heq := rfl },
  { C := 3380195, D := 1824768, P := 2702162160683, Q := 2502743443200, lo := 528886, hi := 1057769, k := 17269992482015, N0 := 83427100000244372147197071610532829985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3459552145977373922753351507797339, 1)], hprime := hprime_9635, heq := rfl },
  { C := 3380195, D := 1824768, P := 2702142164737, Q := 2502724922880, lo := 528894, hi := 1057785, k := 17269614599965, N0 := 83425865284782336560228351061904171235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (494214420691225594977804869890727, 1)], hprime := hprime_9636, heq := rfl },
  { C := 3380195, D := 1824768, P := 2701862221493, Q := 2502465638400, lo := 529001, hi := 1057999, k := 17264324251265, N0 := 83408580227690486567764779607740772735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (191, 1), (89880342452519, 1), (346776168966761, 1)], hprime := hprime_9637, heq := rfl },
  { C := 3380195, D := 1824768, P := 2701842225547, Q := 2502447118080, lo := 529009, hi := 1058015, k := 17263946369215, N0 := 83407345649282257870095847091488945985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1871, 1), (1848601268425119522271652125909, 1)], hprime := hprime_9638, heq := rfl },
  { C := 3380195, D := 1824768, P := 2701742245817, Q := 2502354516480, lo := 529047, hi := 1058091, k := 17262056958965, N0 := 83401172894294921271050972542606644235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (431, 1), (276700296154050760788380292211, 1)], hprime := hprime_9639, heq := rfl },
  { C := 3380195, D := 1824768, P := 2701682257979, Q := 2502298955520, lo := 529070, hi := 1058137, k := 17260923312815, N0 := 83397469350945564823063878239178728785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (51616767510743337937967561057977, 1)], hprime := hprime_9640, heq := rfl },
  { C := 3380195, D := 1824768, P := 2701622270141, Q := 2502243394560, lo := 529093, hi := 1058183, k := 17259789666665, N0 := 83393765889828492508656656755176912535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3458169848220132386840417033181709, 1)], hprime := hprime_9641, heq := rfl },
  { C := 3380195, D := 1824768, P := 2701542286357, Q := 2502169313280, lo := 529124, hi := 1058245, k := 17258278138465, N0 := 83388828069589282519460163606726200735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (12761260741573, 1), (20844125024980249061, 1)], hprime := hprime_9642, heq := rfl },
  { C := 3380195, D := 1824768, P := 2701362322843, Q := 2502002630400, lo := 529193, hi := 1058383, k := 17254877200015, N0 := 83377718508560906912037227348981743985, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (521, 1), (4651909, 1), (256678069, 1), (135556762171619, 1)], hprime := hprime_9643, heq := rfl },
  { C := 3380195, D := 1824768, P := 1850854755679, Q := 1714259339520, lo := 5292749, hi := 10585494, k := 1182042085315, N0 := 39140671343441407826110696892600756285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1623084028340925060174609035562959, 1)], hprime := hprime_9644, heq := rfl },
  { C := 3380195, D := 1824768, P := 2701122371491, Q := 2501780386560, lo := 529285, hi := 1058567, k := 17250342615415, N0 := 83362906911775050638924865143954523785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (497473, 1), (46019206089663685864626533, 1)], hprime := hprime_9645, heq := rfl },
  { C := 3380195, D := 1824768, P := 2701082379599, Q := 2501743345920, lo := 529300, hi := 1058598, k := 17249586851315, N0 := 83360438440227627690085940273335030285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (69257, 1), (363931655929, 1), (137147916719407103, 1)], hprime := hprime_9646, heq := rfl },
  { C := 3380195, D := 1824768, P := 2701022391761, Q := 2501687784960, lo := 529323, hi := 1058644, k := 17248453205165, N0 := 83356735801433396711477446983594206035, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (311, 1), (3659, 1), (41052083, 1), (813118878170986997, 1)], hprime := hprime_9647, heq := rfl },
  { C := 3380195, D := 1824768, P := 2700882420139, Q := 2501558142720, lo := 529377, hi := 1058751, k := 17245808030815, N0 := 83348096630705740503090468049744890785, pe := [(5, 1), (7, 2), (13, 1), (19, 2), (53, 1), (733, 1), (10477, 1), (1990661, 1), (89467427855423017, 1)], hprime := hprime_9648, heq := rfl },
  { C := 3380195, D := 1824768, P := 2700782440409, Q := 2501465541120, lo := 529415, hi := 1058828, k := 17243918620565, N0 := 83341926068579314132842202018891901035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (71171, 1), (106243, 1), (377717, 1), (1210058430140034109, 1)], hprime := hprime_9649, heq := rfl },
  { C := 3380195, D := 1824768, P := 2700762444463, Q := 2501447020800, lo := 529423, hi := 1058843, k := 17243540738515, N0 := 83340691983564790236652506419196669485, pe := [(5, 1), (7, 1), (13, 3), (17, 1), (53, 1), (6142363, 1), (195838796311579967998261, 1)], hprime := hprime_9650, heq := rfl },
  { C := 3380195, D := 1824768, P := 2700662464733, Q := 2501354419200, lo := 529462, hi := 1058920, k := 17241651328265, N0 := 83334521695545977645003816453097343735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2069945602243591, 1), (1669470496345671979, 1)], hprime := hprime_9651, heq := rfl },
  { C := 3380195, D := 1824768, P := 2700422513381, Q := 2501132175360, lo := 529554, hi := 1059105, k := 17237116743665, N0 := 83319713936266714272285519154621419535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (169143683, 1), (1201588601041940724924919, 1)], hprime := hprime_9652, heq := rfl },
  { C := 3380195, D := 1824768, P := 57615702107, Q := 53363681280, lo := 529593, hi := 1059184, k := 367740315215, N0 := 37928533161103763589484714126743985, pe := [(5, 1), (7, 1), (13, 1), (3739, 1), (320630393, 1), (3722916709, 1), (18677174569, 1)], hprime := hprime_9653, heq := rfl },
  { C := 3380195, D := 1824768, P := 2700182562029, Q := 2500909931520, lo := 529646, hi := 1059289, k := 17232582159065, N0 := 83304907492703997036845186966963082535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (55631, 1), (8870914909286679679565413877, 1)], hprime := hprime_9654, heq := rfl },
  { C := 3380195, D := 1824768, P := 2700162566083, Q := 2500891411200, lo := 529654, hi := 1059305, k := 17232204277015, N0 := 83303673681797086919255067432021514985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1289, 1), (1373, 1), (1657, 1), (4179403, 1), (281849114541136397, 1)], hprime := hprime_9655, heq := rfl },
  { C := 3380195, D := 1824768, P := 2700042590407, Q := 2500780289280, lo := 529700, hi := 1059397, k := 17229936984715, N0 := 83296271008230955858734053467699674485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (9844881667, 1), (30651449827, 1), (1635229566953, 1)], hprime := hprime_9656, heq := rfl },
  { C := 3380195, D := 1824768, P := 2699822635001, Q := 2500576565760, lo := 529785, hi := 1059566, k := 17225780282165, N0 := 83282700294328445191080873268258553035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (280727529221, 1), (138226885198667942461, 1)], hprime := hprime_9657, heq := rfl },
  { C := 3380195, D := 1824768, P := 2699762647163, Q := 2500521004800, lo := 529808, hi := 1059612, k := 17224646636015, N0 := 83278999382412181017649709186465811985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (1049, 1), (530174335231, 1), (10687543885006201, 1)], hprime := hprime_9658, heq := rfl },
  { C := 3380195, D := 1824768, P := 2699742651217, Q := 2500502484480, lo := 529815, hi := 1059628, k := 17224268753965, N0 := 83277765763380600545079292896851809235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (746209643221319, 1), (14327763999591197, 1)], hprime := hprime_9659, heq := rfl },
  { C := 3380195, D := 1824768, P := 2699462707973, Q := 2500243200000, lo := 529923, hi := 1059843, k := 17218978405265, N0 := 83260496056315122154191981068893594735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (383, 1), (693441136632992902799612247191, 1)], hprime := hprime_9660, heq := rfl },
  { C := 3380195, D := 1824768, P := 2699322736351, Q := 2500113557760, lo := 529977, hi := 1059951, k := 17216333230915, N0 := 83251861874346036716317286513560964285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3452285377331372038827173398862159, 1)], hprime := hprime_9661, heq := rfl },
  { C := 3380195, D := 1824768, P := 2699262748513, Q := 2500057996800, lo := 530000, hi := 1059998, k := 17215199584765, N0 := 83248161647698806989385062593652383235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (788213, 1), (1240387919, 1), (23697361629808663, 1)], hprime := hprime_9662, heq := rfl },
  { C := 3380195, D := 1824768, P := 2698982805269, Q := 2499798712320, lo := 530108, hi := 1060213, k := 17209909236065, N0 := 83230895010638602918813002690935205535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (1171669, 1), (4568989, 1), (15522113, 1), (70518994457, 1)], hprime := hprime_9663, heq := rfl },
  { C := 3380195, D := 1824768, P := 2698922817431, Q := 2499743151360, lo := 530131, hi := 1060260, k := 17208775589915, N0 := 83227195249974316615500058081107853285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (161591, 1), (3051144558608446931761254407, 1)], hprime := hprime_9664, heq := rfl },
  { C := 3380195, D := 1824768, P := 2698842833647, Q := 2499669070080, lo := 530162, hi := 1060321, k := 17207264061715, N0 := 83222262363672154641095934098223093485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (119001998132042804437209540632491, 1)], hprime := hprime_9665, heq := rfl },
  { C := 3380195, D := 1824768, P := 2698682866079, Q := 2499520907520, lo := 530224, hi := 1060445, k := 17204241005315, N0 := 83212397029640012738047007836059436285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (4051, 1), (234102791529533, 1), (279890770949021, 1)], hprime := hprime_9666, heq := rfl },
  { C := 3380195, D := 1824768, P := 2698422918781, Q := 2499280143360, lo := 530324, hi := 1060646, k := 17199328538665, N0 := 83196367109027424838220573754672664535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (3433, 1), (77303639388966120129350221721, 1)], hprime := hprime_9667, heq := rfl },
  { C := 3380195, D := 1824768, P := 2698362930943, Q := 2499224582400, lo := 530347, hi := 1060692, k := 17198194892515, N0 := 83192668115864457114986442126155571485, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (151, 1), (243936515173189, 1), (431602836613853, 1)], hprime := hprime_9668, heq := rfl },
  { C := 3380195, D := 1824768, P := 2698322939051, Q := 2499187541760, lo := 530363, hi := 1060723, k := 17197439128415, N0 := 83190202166107080929263617051269786785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (467, 1), (110253714552934872370984753331, 1)], hprime := hprime_9669, heq := rfl },
  { C := 3380195, D := 1824768, P := 2698242955267, Q := 2499113460480, lo := 530394, hi := 1060785, k := 17195927600215, N0 := 83185270376235374069257797327399682985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (23539, 1), (8248331806549, 1), (17766629031301949, 1)], hprime := hprime_9670, heq := rfl },
  { C := 3380195, D := 1824768, P := 2697963012023, Q := 2498854176000, lo := 530502, hi := 1061001, k := 17190637251515, N0 := 83168010262936377929355647765819708485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11524939, 1), (380969065699, 1), (785490065954599, 1)], hprime := hprime_9671, heq := rfl },
  { C := 3380195, D := 1824768, P := 2697363133643, Q := 2498298566400, lo := 530734, hi := 1061465, k := 17179300790015, N0 := 83131030336234603615898857844157513985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (29, 1), (53, 1), (203209, 1), (1496091663625976652289289, 1)], hprime := hprime_9672, heq := rfl },
  { C := 3380195, D := 1824768, P := 2697283149859, Q := 2498224485120, lo := 530765, hi := 1061527, k := 17177789261815, N0 := 83126100300651624938930324934710859785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (337, 1), (973173163, 1), (244434025580405945723, 1)], hprime := hprime_9673, heq := rfl },
  { C := 3380195, D := 1824768, P := 2697243157967, Q := 2498187444480, lo := 530780, hi := 1061558, k := 17177033497715, N0 := 83123635337681658356165973692938265485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (191, 1), (817231741, 1), (3154718617609618384067, 1)], hprime := hprime_9674, heq := rfl },
  { C := 3380195, D := 1824768, P := 2697063194453, Q := 2498020761600, lo := 530850, hi := 1061697, k := 17173632559265, N0 := 83112543456594371468415693611805136735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (2087, 1), (3407, 1), (64688906441, 1), (20871826985059, 1)], hprime := hprime_9675, heq := rfl },
  { C := 3380195, D := 1824768, P := 2696943218777, Q := 2497909639680, lo := 530897, hi := 1061790, k := 17171365266965, N0 := 83105149280364267544481537654846880235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2163873533, 1), (1592607632524202503264733, 1)], hprime := hprime_9676, heq := rfl },
  { C := 3380195, D := 1824768, P := 2696863234993, Q := 2497835558400, lo := 530928, hi := 1061852, k := 17169853738765, N0 := 83100220012282607447591817726710485235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1249, 1), (92694221, 1), (1046764487, 1), (2187295590911, 1)], hprime := hprime_9677, heq := rfl },
  { C := 3380195, D := 1824768, P := 2696683271479, Q := 2497668875520, lo := 530997, hi := 1061992, k := 17166452800315, N0 := 83089129693608719097859121214673241285, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (28954094157933264138000902961361, 1)], hprime := hprime_9678, heq := rfl },
  { C := 3380195, D := 1824768, P := 2696643279587, Q := 2497631834880, lo := 531013, hi := 1062023, k := 17165697036215, N0 := 83086665278853980072293922102407974985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (247393, 1), (7713032567, 1), (1805641343972420069, 1)], hprime := hprime_9679, heq := rfl },
  { C := 3380195, D := 1824768, P := 2696583291749, Q := 2497576273920, lo := 531036, hi := 1062069, k := 17164563390065, N0 := 83082968725248774978596017450198491535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3445281721967604187376986002496309, 1)], hprime := hprime_9680, heq := rfl },
  { C := 3380195, D := 1824768, P := 2696463316073, Q := 2497465152000, lo := 531083, hi := 1062162, k := 17162296097765, N0 := 83075575864735217191939826604057822235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (197, 1), (18197058896561, 1), (8816417934270313, 1)], hprime := hprime_9681, heq := rfl },
  { C := 3380195, D := 1824768, P := 2696283352559, Q := 2497298469120, lo := 531152, hi := 1062302, k := 17158895159315, N0 := 83064487190707011513804586480542562285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (1013, 1), (737215669, 1), (30955501975660780603, 1)], hprime := hprime_9682, heq := rfl },
  { C := 3380195, D := 1824768, P := 2696083393099, Q := 2497113265920, lo := 531230, hi := 1062457, k := 17155116338815, N0 := 83052167309794226614775199437245542785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (257, 1), (14149, 1), (55073, 1), (72251, 1), (75209941, 1), (243446557, 1)], hprime := hprime_9683, heq := rfl },
  { C := 3380195, D := 1824768, P := 1850614804327, Q := 1714037095680, lo := 5312442, hi := 10624882, k := 1177507500715, N0 := 39130523303953335134745669980511366485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (113, 1), (1877, 1), (12440512213999, 1), (32366356294919, 1)], hprime := hprime_9684, heq := rfl },
  { C := 3380195, D := 1824768, P := 2695963417423, Q := 2497002144000, lo := 531277, hi := 1062550, k := 17152849046515, N0 := 83044775819818737721116888914873193485, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (1394579, 1), (5019459258347, 1), (9282161629651, 1)], hprime := hprime_9685, heq := rfl },
  { C := 3380195, D := 1824768, P := 2695863437693, Q := 2496909542400, lo := 531315, hi := 1062628, k := 17150959636265, N0 := 83038616496104476273451241538920427735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (6004949, 1), (5359197196069768463990923, 1)], hprime := hprime_9686, heq := rfl },
  { C := 3380195, D := 1824768, P := 1794346212283, Q := 1661920915200, lo := 53135154, hi := 106270304, k := 114147412015, N0 := 36787138102665936330298735907323819985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (256582759, 1), (5695838857, 1), (1043815091721653, 1)], hprime := hprime_9687, heq := rfl },
  { C := 3380195, D := 1824768, P := 2695683474179, Q := 2496742859520, lo := 531385, hi := 1062768, k := 17147558697815, N0 := 83027530289044794602712185998188143785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (110017, 1), (1999631, 1), (112469017, 1), (1231441687477, 1)], hprime := hprime_9688, heq := rfl },
  { C := 3380195, D := 1824768, P := 2695623486341, Q := 2496687298560, lo := 531409, hi := 1062814, k := 17146425051665, N0 := 83023835051156135646292246456796247535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (41, 1), (53, 1), (349, 1), (47043445530157, 1), (176363666947417, 1)], hprime := hprime_9689, heq := rfl },
  { C := 3380195, D := 1824768, P := 2695423526881, Q := 2496502095360, lo := 531486, hi := 1062970, k := 17142646231165, N0 := 83011518185427102311858196125789532035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (491759830487409154419941329497287, 1)], hprime := hprime_9690, heq := rfl },
  { C := 3380195, D := 1824768, P := 2695243563367, Q := 2496335412480, lo := 531556, hi := 1063110, k := 17139245292715, N0 := 83000433787477671579876342612431430485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1439, 1), (5701, 1), (68567131, 1), (76558681, 1), (79922827591, 1)], hprime := hprime_9691, heq := rfl },
  { C := 3380195, D := 1824768, P := 2695183575529, Q := 2496279851520, lo := 531580, hi := 1063156, k := 17138111646565, N0 := 82996739152625762936375470413497595035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (883820157144103, 1), (204953934716610437, 1)], hprime := hprime_9692, heq := rfl },
  { C := 3380195, D := 1824768, P := 2695063599853, Q := 2496168729600, lo := 531626, hi := 1063250, k := 17135844354265, N0 := 82989350129618798050113344473908221735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (110419247, 1), (1355072339496330094584869, 1)], hprime := hprime_9693, heq := rfl },
  { C := 3380195, D := 1824768, P := 2694883636339, Q := 2496002046720, lo := 531696, hi := 1063390, k := 17132443415815, N0 := 82978267211850481722569201710219905785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18037847, 1), (190762232497606059995397397, 1)], hprime := hprime_9694, heq := rfl },
  { C := 3380195, D := 1824768, P := 2694843644447, Q := 2495965006080, lo := 531712, hi := 1063421, k := 17131687651715, N0 := 82975804441741425368601458986476623485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1929749, 1), (46460837, 1), (38377470922198076503, 1)], hprime := hprime_9695, heq := rfl },
  { C := 3380195, D := 1824768, P := 2694723668771, Q := 2495853884160, lo := 531759, hi := 1063514, k := 17129420359415, N0 := 82968416350700347329577891667049707785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (10181, 1), (1326703771, 1), (2632962151, 1), (13820332037, 1)], hprime := hprime_9696, heq := rfl },
  { C := 3380195, D := 1824768, P := 2694643684987, Q := 2495779802880, lo := 531790, hi := 1063577, k := 17127908831215, N0 := 82963491139411371155961897497267539985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (863, 1), (1783, 1), (1720867, 1), (44671381, 1), (55188718979, 1)], hprime := hprime_9697, heq := rfl },
  { C := 3380195, D := 1824768, P := 2694583697149, Q := 2495724241920, lo := 531813, hi := 1063623, k := 17126775185065, N0 := 82959797326882303848259753492594696535, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (157, 1), (447182380684834342527823458113, 1)], hprime := hprime_9698, heq := rfl },
  { C := 3380195, D := 1824768, P := 2694183778229, Q := 2495353835520, lo := 531969, hi := 1063935, k := 17119217544065, N0 := 82935174011513560766175543291220497535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (62143, 1), (55342564340376296261338219963, 1)], hprime := hprime_9699, heq := rfl },
  { C := 3380195, D := 1824768, P := 2694063802553, Q := 2495242713600, lo := 532016, hi := 1064028, k := 17116950251765, N0 := 82927787729582733665909177999167764235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1319719, 1), (2605741587198530742143238031, 1)], hprime := hprime_9700, heq := rfl },
  { C := 3380195, D := 1824768, P := 1850514824597, Q := 1713944494080, lo := 5320693, hi := 10641383, k := 1175618090465, N0 := 39126295342485757699692974858875144735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1699, 1), (4003, 1), (3650018749379, 1), (65359300907903, 1)], hprime := hprime_9701, heq := rfl },
  { C := 3380195, D := 1824768, P := 2693863843093, Q := 2495057510400, lo := 532094, hi := 1064184, k := 17113171431265, N0 := 82915477990651658575064105351756312735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2459, 1), (6926617, 1), (283874263, 1), (711119551939201, 1)], hprime := hprime_9702, heq := rfl },
  { C := 3380195, D := 1824768, P := 2693763863363, Q := 2494964908800, lo := 532133, hi := 1064262, k := 17111282021015, N0 := 82909323463820638252891039108992666985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (9486874372841, 1), (1582550119816169951, 1)], hprime := hprime_9703, heq := rfl },
  { C := 3380195, D := 1824768, P := 2693743867417, Q := 2494946388480, lo := 532141, hi := 1064278, k := 17110904138965, N0 := 82908092585865195566316383466915304235, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (109, 1), (379, 1), (1123541, 1), (1835241391, 1), (443527381519, 1)], hprime := hprime_9704, heq := rfl },
  { C := 3380195, D := 1824768, P := 2693643887687, Q := 2494853786880, lo := 532180, hi := 1064356, k := 17109014728715, N0 := 82901938333141789022742893288905322485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (14153, 1), (17959, 1), (201870081726191183977571, 1)], hprime := hprime_9705, heq := rfl },
  { C := 3380195, D := 1824768, P := 2693583899849, Q := 2494798225920, lo := 532203, hi := 1064403, k := 17107881082565, N0 := 82898245891150790608038629608000799035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (971, 1), (3007377377, 1), (1177201797282290062027, 1)], hprime := hprime_9706, heq := rfl },
  { C := 3380195, D := 1824768, P := 194250395279, Q := 179914775040, lo := 532281, hi := 1064559, k := 1233570282035, N0 := 431129904952626191279120995346761165, pe := [(5, 1), (7, 2), (13, 1), (24600551, 1), (5502421775855662085012059, 1)], hprime := hprime_9707, heq := rfl },
  { C := 3380195, D := 1824768, P := 2693383940389, Q := 2494613022720, lo := 532281, hi := 1064559, k := 17104102262065, N0 := 82885938345080625745990165478618659535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (191341, 1), (1159171787, 1), (254043399400508407, 1)], hprime := hprime_9708, heq := rfl },
  { C := 3380195, D := 1824768, P := 2693343948497, Q := 2494575982080, lo := 532297, hi := 1064590, k := 17103346497965, N0 := 82883476945509638285020303078643697235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (298440258229, 1), (11516573615184153026941, 1)], hprime := hprime_9709, heq := rfl },
  { C := 3380195, D := 1824768, P := 2693323952551, Q := 2494557461760, lo := 532304, hi := 1064606, k := 17102968615915, N0 := 82882246259429525243465350681893899285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (490994024225760642418561954218737, 1)], hprime := hprime_9710, heq := rfl },
  { C := 3380195, D := 1824768, P := 2693283960659, Q := 2494520421120, lo := 532320, hi := 1064637, k := 17102212851815, N0 := 82879784914680060538215403494869669785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (131, 1), (81224590613285482051399396843, 1)], hprime := hprime_9711, heq := rfl },
  { C := 3380195, D := 1824768, P := 2693223972821, Q := 2494464860160, lo := 532343, hi := 1064684, k := 17101079205665, N0 := 82876092966082766924990376730521741535, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (1963243, 1), (5854593640903348991377037, 1)], hprime := hprime_9712, heq := rfl },
  { C := 3380195, D := 1824768, P := 2692964025523, Q := 2494224096000, lo := 532445, hi := 1064887, k := 17096166739015, N0 := 82860095472400889033493791109493420985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (227, 1), (80953, 1), (141461, 1), (1517555137744324499, 1)], hprime := hprime_9713, heq := rfl },
  { C := 3380195, D := 1824768, P := 2692864045793, Q := 2494131494400, lo := 532484, hi := 1064965, k := 17094277328765, N0 := 82853943001376972050817545352382255235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (39079, 1), (354667, 1), (129955413899, 1), (1907512158527, 1)], hprime := hprime_9714, heq := rfl },
  { C := 3380195, D := 1824768, P := 2692784062009, Q := 2494057413120, lo := 532515, hi := 1065028, k := 17092765800565, N0 := 82849021189022406731836294385545521035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 2), (97382081, 1), (11746290169, 1), (1828027716467, 1)], hprime := hprime_9715, heq := rfl },
  { C := 3380195, D := 1824768, P := 2692724074171, Q := 2494001852160, lo := 532539, hi := 1065075, k := 17091632154415, N0 := 82845329925694147565110207783081752785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (452269, 1), (261930424554953142277869859, 1)], hprime := hprime_9716, heq := rfl },
  { C := 3380195, D := 1824768, P := 2692624094441, Q := 2493909250560, lo := 532578, hi := 1065153, k := 17089742744165, N0 := 82839178002885458139633114155477915035, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (39234121, 1), (127451573, 1), (2002835439601211, 1)], hprime := hprime_9717, heq := rfl },
  { C := 3380195, D := 1824768, P := 2692264167413, Q := 2493575884800, lo := 532719, hi := 1065435, k := 17082940867265, N0 := 82817032972116711280252651942904380735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (14594353, 1), (446515911298063693049819, 1)], hprime := hprime_9718, heq := rfl },
  { C := 3380195, D := 1824768, P := 135684178129, Q := 125670726720, lo := 532795, hi := 1065586, k := 860820046765, N0 := 210350109231227921982498738603850835, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (449, 1), (21151183, 1), (639878329214115658987, 1)], hprime := hprime_9719, heq := rfl },
  { C := 3380195, D := 1824768, P := 2692024216061, Q := 2493353640960, lo := 532813, hi := 1065622, k := 17078406282665, N0 := 82802271262916562712263133523044008535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (21059437378063657, 1), (163045275498242437, 1)], hprime := hprime_9720, heq := rfl },
  { C := 3380195, D := 1824768, P := 2691964228223, Q := 2493298080000, lo := 532836, hi := 1065669, k := 17077272636515, N0 := 82798581041197235904215435966644163485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (192883, 1), (272567, 1), (2011053329, 1), (32474675055331, 1)], hprime := hprime_9721, heq := rfl },
  { C := 3380195, D := 1824768, P := 2691824256601, Q := 2493168437760, lo := 532891, hi := 1065779, k := 17074627462165, N0 := 82789970843644356093803647077257133035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3433131695776253621969879621698409, 1)], hprime := hprime_9722, heq := rfl },
  { C := 3380195, D := 1824768, P := 2691764268763, Q := 2493112876800, lo := 532915, hi := 1065826, k := 17073493816015, N0 := 82786280896032643064355525585610951985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1933, 1), (95050575891041, 1), (983401573772077, 1)], hprime := hprime_9723, heq := rfl },
  { C := 3380195, D := 1824768, P := 2691664289033, Q := 2493020275200, lo := 532954, hi := 1065905, k := 17071604405765, N0 := 82780131166084863867675040476036426235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (5413, 1), (12589063, 1), (4765796773, 1), (813071126419, 1)], hprime := hprime_9724, heq := rfl },
  { C := 3380195, D := 1824768, P := 2691644293087, Q := 2493001754880, lo := 532962, hi := 1065920, k := 17071226523715, N0 := 82778901247506069406198901060596887485, pe := [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (743, 1), (1125039638477, 1), (2703447744881171, 1)], hprime := hprime_9725, heq := rfl },
  { C := 3380195, D := 1824768, P := 2691544313357, Q := 2492909153280, lo := 533001, hi := 1065999, k := 17069337113465, N0 := 82772751791665903988117992015776025735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (56197, 1), (183755623, 1), (175774078166927509, 1)], hprime := hprime_9726, heq := rfl },
  { C := 3380195, D := 1824768, P := 2691464329573, Q := 2492835072000, lo := 533032, hi := 1066061, k := 17067825585265, N0 := 82767832391458339920813010418771534735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (759599, 1), (4262726668471, 1), (12770983759727, 1)], hprime := hprime_9727, heq := rfl },
  { C := 3380195, D := 1824768, P := 1850394848921, Q := 1713833372160, lo := 5330628, hi := 10661254, k := 1173350798165, N0 := 39121222090243039934089274384140709035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18313, 1), (59480669, 1), (1489326121940727214997, 1)], hprime := hprime_9728, heq := rfl },
  { C := 3380195, D := 1824768, P := 2691344353897, Q := 2492723950080, lo := 533079, hi := 1066155, k := 17065558292965, N0 := 82760453565254607598455114088018462235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14831, 1), (1285279, 1), (180039479725716041940361, 1)], hprime := hprime_9729, heq := rfl },
  { C := 3380195, D := 1824768, P := 2691284366059, Q := 2492668389120, lo := 533103, hi := 1066202, k := 17064424646815, N0 := 82756764275501167637645975151781074785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (1156563192959579, 1), (7081623697472459, 1)], hprime := hprime_9730, heq := rfl },
  { C := 3380195, D := 1824768, P := 2691244374167, Q := 2492631348480, lo := 533118, hi := 1066234, k := 17063668882715, N0 := 82754304794683476626873145205081760485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (751, 1), (5501, 1), (7573, 1), (122557, 1), (52646165729961997, 1)], hprime := hprime_9731, heq := rfl },
  { C := 3380195, D := 1824768, P := 2691224378221, Q := 2492612828160, lo := 533126, hi := 1066250, k := 17063291000665, N0 := 82753075067980011810416709034969786535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (490228814715085523594779236604187, 1)], hprime := hprime_9732, heq := rfl },
  { C := 3380195, D := 1824768, P := 2691124398491, Q := 2492520226560, lo := 533166, hi := 1066328, k := 17061401590415, N0 := 82746926571516494617434316216786748785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (238883, 1), (1678553, 1), (25393022751310328593, 1)], hprime := hprime_9733, heq := rfl },
  { C := 3380195, D := 1824768, P := 2690864451193, Q := 2492279462400, lo := 533268, hi := 1066532, k := 17056489123765, N0 := 82730941549731043652218441542050140235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2109402511, 1), (1626377067976986341476199, 1)], hprime := hprime_9734, heq := rfl },
  { C := 3380195, D := 1824768, P := 2690764471463, Q := 2492186860800, lo := 533307, hi := 1066611, k := 17054599713515, N0 := 82724793875590367795034776918128094485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (51637, 1), (1107203, 1), (25509409, 1), (26428332808849, 1)], hprime := hprime_9735, heq := rfl },
  { C := 3380195, D := 1824768, P := 2690624499841, Q := 2492057218560, lo := 533362, hi := 1066721, k := 17051954539165, N0 := 82716187515544080885017052935292360035, pe := [(5, 1), (7, 1), (13, 3), (19, 1), (53, 1), (229763, 1), (963882253, 1), (4823461983925621, 1)], hprime := hprime_9736, heq := rfl },
  { C := 3380195, D := 1824768, P := 2690344556597, Q := 2491797934080, lo := 533472, hi := 1066941, k := 17046664190465, N0 := 82698976138578814580119527686913844735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (23333, 1), (54401, 1), (338084765713, 1), (7991159532241, 1)], hprime := hprime_9737, heq := rfl },
  { C := 3380195, D := 1824768, P := 2690144597137, Q := 2491612730880, lo := 533550, hi := 1067098, k := 17042885369965, N0 := 82686683394319793762448171054229561235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (118236157770338669968538927773141, 1)], hprime := hprime_9738, heq := rfl },
  { C := 3380195, D := 1824768, P := 1850334861083, Q := 1713777811200, lo := 5335611, hi := 10671218, k := 1172217152015, N0 := 39118685587470107251657233375912639985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7963, 1), (57120439, 1), (84469993, 1), (42220782403039, 1)], hprime := hprime_9739, heq := rfl },
  { C := 3380195, D := 1824768, P := 194231880253, Q := 179897625600, lo := 533571, hi := 1067140, k := 1230469932265, N0 := 431047720397291154032899076949203735, pe := [(5, 1), (7, 1), (12315649154208318686654259341405821, 1)], hprime := hprime_9740, heq := rfl },
  { C := 3380195, D := 1824768, P := 2690084609299, Q := 2491557169920, lo := 533574, hi := 1067145, k := 17041751723815, N0 := 82682995749212036473236488506514157785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (479, 1), (68709653, 1), (3574839173, 1), (195583805441, 1)], hprime := hprime_9741, heq := rfl },
  { C := 3380195, D := 1824768, P := 2690024621461, Q := 2491501608960, lo := 533598, hi := 1067192, k := 17040618077665, N0 := 82679308186336563317604678778224853535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1069, 1), (21491, 1), (1206125821, 1), (123732168228047551, 1)], hprime := hprime_9742, heq := rfl },
  { C := 3380195, D := 1824768, P := 2689864653893, Q := 2491353446400, lo := 533661, hi := 1067318, k := 17037595021265, N0 := 82669475087359801777865897731092082735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2287, 1), (78892941381537549571366925113, 1)], hprime := hprime_9743, heq := rfl },
  { C := 3380195, D := 1824768, P := 2689844657947, Q := 2491334926080, lo := 533668, hi := 1067334, k := 17037217139215, N0 := 82668245991103848652188486509913535985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (599, 1), (49993, 1), (673643, 1), (13072007309261736203, 1)], hprime := hprime_9744, heq := rfl },
  { C := 3380195, D := 1824768, P := 2689744678217, Q := 2491242324480, lo := 533708, hi := 1067413, k := 17035327728965, N0 := 82662100646877889913101218436397634235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8518400021, 1), (402402936038967888589109, 1)], hprime := hprime_9745, heq := rfl },
  { C := 3380195, D := 1824768, P := 1850314865137, Q := 1713759290880, lo := 5337274, hi := 10674544, k := 1171839269965, N0 := 39117840104819637276086524777486861235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (44693337107, 1), (129163111284506822867, 1)], hprime := hprime_9746, heq := rfl },
  { C := 3380195, D := 1824768, P := 2689684690379, Q := 2491186763520, lo := 533731, hi := 1067460, k := 17034194082815, N0 := 82658413549985360181088688018189558785, pe := [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (11411, 1), (57737, 1), (8278195501, 1), (413740873723, 1)], hprime := hprime_9747, heq := rfl },
  { C := 3380195, D := 1824768, P := 2689444739027, Q := 2490964519680, lo := 533826, hi := 1067649, k := 17029659498215, N0 := 82643665984738082588837294539618248985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (42449874816149, 1), (754504989313196773, 1)], hprime := hprime_9748, heq := rfl },
  { C := 3380195, D := 1824768, P := 2689424743081, Q := 2490945999360, lo := 533834, hi := 1067665, k := 17029281616165, N0 := 82642437080357459108179586563767267035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (24449129, 1), (37182154237, 1), (16607033139479, 1)], hprime := hprime_9749, heq := rfl },
  { C := 3380195, D := 1824768, P := 2689384751189, Q := 2490908958720, lo := 533850, hi := 1067696, k := 17028525852065, N0 := 82639979299006973524724128218540669535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (1373, 1), (10333, 1), (14639, 1), (126257, 1), (1198981804250543, 1)], hprime := hprime_9750, heq := rfl },
  { C := 3380195, D := 1824768, P := 2689244779567, Q := 2490779316480, lo := 533905, hi := 1067806, k := 17025880677715, N0 := 82631377352093268450159578878238925485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (359, 1), (1318477, 1), (249627668786012631241937, 1)], hprime := hprime_9751, heq := rfl },
  { C := 3380195, D := 1824768, P := 2689184791729, Q := 2490723755520, lo := 533928, hi := 1067854, k := 17024747031565, N0 := 82627690940469773164645988621915010035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (16191012931, 1), (924121018702582870991, 1)], hprime := hprime_9752, heq := rfl },
  { C := 3380195, D := 1824768, P := 2689144799837, Q := 2490686714880, lo := 533944, hi := 1067885, k := 17023991267465, N0 := 82625233378405378604070191128491343735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (1439, 1), (77641, 1), (344574799376851938286099, 1)], hprime := hprime_9753, heq := rfl },
  { C := 3380195, D := 1824768, P := 2688824864701, Q := 2490390389760, lo := 534070, hi := 1068137, k := 17017945154665, N0 := 82605574197606768256741776291919600535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3929, 1), (105748229, 1), (8244550005247555573649, 1)], hprime := hprime_9754, heq := rfl },
  { C := 3380195, D := 1824768, P := 2688724884971, Q := 2490297788160, lo := 534110, hi := 1068216, k := 17016055744415, N0 := 82599431183295526635750904768809842785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (5839, 1), (291217, 1), (106018337702006843305447, 1)], hprime := hprime_9755, heq := rfl },
  { C := 3380195, D := 1824768, P := 2688664897133, Q := 2490242227200, lo := 534133, hi := 1068264, k := 17014922098265, N0 := 82595745484351827174596212280845453735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (379, 1), (6101, 1), (51077799407983655361713479, 1)], hprime := hprime_9756, heq := rfl },
  { C := 3380195, D := 1824768, P := 2688584913349, Q := 2490168145920, lo := 534165, hi := 1068327, k := 17013410570065, N0 := 82590831347010447656403091127111311535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (197, 1), (311, 1), (673503510685566259225496269, 1)], hprime := hprime_9757, heq := rfl },
  { C := 3380195, D := 1824768, P := 2688544921457, Q := 2490131105280, lo := 534181, hi := 1068358, k := 17012654805965, N0 := 82588374333161280653026445763194973235, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 2), (937, 1), (5213527008241, 1), (32823094034663, 1)], hprime := hprime_9758, heq := rfl },
  { C := 3380195, D := 1824768, P := 1850254877299, Q := 1713703729920, lo := 5342269, hi := 10684534, k := 1170705623815, N0 := 39115303711689750105094314195160257785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (109, 1), (557, 1), (147211, 1), (18268793, 1), (11025615384341, 1)], hprime := hprime_9759, heq := rfl },
  { C := 3380195, D := 1824768, P := 2688424945781, Q := 2490019983360, lo := 534228, hi := 1068453, k := 17010387513665, N0 := 82581003510899870665776170523248889535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (281, 1), (2203, 1), (3481353911390985574495867, 1)], hprime := hprime_9760, heq := rfl },
  { C := 3380195, D := 1824768, P := 76907604799, Q := 71231846400, lo := 534267, hi := 1068531, k := 486579714595, N0 := 67580732509626191756939685224957405, pe := [(5, 1), (13, 1), (23, 1), (47, 1), (1571, 1), (612220206006751758648159287, 1)], hprime := hprime_9761, heq := rfl },
  { C := 3380195, D := 1824768, P := 2688284974159, Q := 2489890341120, lo := 534283, hi := 1068564, k := 17007742339315, N0 := 82572404633991439911526873108188182285, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (67, 1), (487, 1), (883, 1), (49913401, 1), (26165235212540507, 1)], hprime := hprime_9762, heq := rfl },
  { C := 3380195, D := 1824768, P := 2688065018753, Q := 2489686617600, lo := 534370, hi := 1068737, k := 17003585636765, N0 := 82558893017690459909942292469637019235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (691, 1), (1471905485249737, 1), (3366034971229267, 1)], hprime := hprime_9763, heq := rfl },
  { C := 3380195, D := 1824768, P := 2687885055239, Q := 2489519934720, lo := 534441, hi := 1068880, k := 17000184698315, N0 := 82547838881221590335353636505083423285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (21517, 1), (36193619257, 1), (72056783703423751, 1)], hprime := hprime_9764, heq := rfl },
  { C := 3380195, D := 1824768, P := 2687865059293, Q := 2489501414400, lo := 534449, hi := 1068895, k := 16999806816265, N0 := 82546610689520762679054826297591967735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (64001593, 1), (88038103963, 1), (86786560196153, 1)], hprime := hprime_9765, heq := rfl },
  { C := 3380195, D := 1824768, P := 2687685095779, Q := 2489334731520, lo := 534520, hi := 1069038, k := 16996405877815, N0 := 82535557375374734440264898527299363785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (31139, 1), (493686119, 1), (1333158460928270497, 1)], hprime := hprime_9766, heq := rfl },
  { C := 3380195, D := 1824768, P := 2687645103887, Q := 2489297690880, lo := 534536, hi := 1069069, k := 16995650113715, N0 := 82533101183848408772686981357644017485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12329, 1), (34213, 1), (8113754963583848214778907, 1)], hprime := hprime_9767, heq := rfl },
  { C := 3380195, D := 1824768, P := 2687625107941, Q := 2489279170560, lo := 534544, hi := 1069085, k := 16995272231665, N0 := 82531873101790626627828001576054027535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (1951, 1), (3052099, 1), (3198304939, 1), (745661359259, 1)], hprime := hprime_9768, heq := rfl },
  { C := 3380195, D := 1824768, P := 2687585116049, Q := 2489242129920, lo := 534560, hi := 1069117, k := 16994516467565, N0 := 82529416965085823715969999619349414035, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (1569901, 1), (1850525623, 1), (8857323376278151, 1)], hprime := hprime_9769, heq := rfl },
  { C := 3380195, D := 1824768, P := 2687565120103, Q := 2489223609600, lo := 534568, hi := 1069133, k := 16994138585515, N0 := 82528188910438802948970977444234790485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3422276131471648473936179864990039, 1)], hprime := hprime_9770, heq := rfl },
  { C := 3380195, D := 1824768, P := 2687345164697, Q := 2489019886080, lo := 534655, hi := 1069307, k := 16989981882965, N0 := 82514680912358324824900800860431992235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (1279, 1), (17955071769926009493847180859, 1)], hprime := hprime_9771, heq := rfl },
  { C := 3380195, D := 1824768, P := 2687285176859, Q := 2488964325120, lo := 534679, hi := 1069354, k := 16988848236815, N0 := 82510997104757160436083183219267884785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (331, 1), (46898471, 1), (3613333573998637291619, 1)], hprime := hprime_9772, heq := rfl },
  { C := 3380195, D := 1824768, P := 2687265180913, Q := 2488945804800, lo := 534687, hi := 1069370, k := 16988470354765, N0 := 82509769187163946558383949076530093235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4099, 1), (22447, 1), (2051419, 1), (18127065645112732127, 1)], hprime := hprime_9773, heq := rfl },
  { C := 3380195, D := 1824768, P := 2687225189021, Q := 2488908764160, lo := 534702, hi := 1069402, k := 16987714590665, N0 := 82507313379388280180845438397529876535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (101312994851, 1), (33770697141977939114159, 1)], hprime := hprime_9774, heq := rfl },
  { C := 3380195, D := 1824768, P := 2687165201183, Q := 2488853203200, lo := 534726, hi := 1069449, k := 16986580944515, N0 := 82503629736251684059187566395217967485, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (91079, 1), (315660742988892974885012239, 1)], hprime := hprime_9775, heq := rfl },
  { C := 3380195, D := 1824768, P := 1850194889461, Q := 1713648168960, lo := 5347274, hi := 10694544, k := 1169571977665, N0 := 39112767400792147067681976432259753535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3331, 1), (486918915819869020082857209239, 1)], hprime := hprime_9776, heq := rfl },
  { C := 3380195, D := 1824768, P := 2687045225507, Q := 2488742081280, lo := 534774, hi := 1069544, k := 16984313652215, N0 := 82496262696675344216611440848872446985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1209622201395991, 1), (2828116260082603429, 1)], hprime := hprime_9777, heq := rfl },
  { C := 3380195, D := 1824768, P := 2687025229561, Q := 2488723560960, lo := 534782, hi := 1069560, k := 16983935770165, N0 := 82495034888725175850352037132036121035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5031809, 1), (97122165397505244233237743, 1)], hprime := hprime_9778, heq := rfl },
  { C := 3380195, D := 1824768, P := 2686925249831, Q := 2488630959360, lo := 534821, hi := 1069639, k := 16982046359915, N0 := 82488895986028140908354806580231323285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (3347, 1), (5023, 1), (191297357, 1), (441879927734761, 1)], hprime := hprime_9779, heq := rfl },
  { C := 3380195, D := 1824768, P := 2686785278209, Q := 2488501317120, lo := 534877, hi := 1069750, k := 16979401185565, N0 := 82480301906002951279598090298359736035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (55163, 1), (2695797478303462266870773141, 1)], hprime := hprime_9780, heq := rfl },
  { C := 3380195, D := 1824768, P := 2686745286317, Q := 2488464276480, lo := 534892, hi := 1069782, k := 16978645421465, N0 := 82477846536799466947818901322965381735, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (53723419, 1), (1299242813145133518713719, 1)], hprime := hprime_9781, heq := rfl },
  { C := 3380195, D := 1824768, P := 2686665302533, Q := 2488390195200, lo := 534924, hi := 1069845, k := 16977133893265, N0 := 82472935908035543795700353798078138735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (1709, 1), (286689017, 1), (640380281, 1), (6161767217, 1)], hprime := hprime_9782, heq := rfl },
  { C := 3380195, D := 1824768, P := 2686385359289, Q := 2488130910720, lo := 535035, hi := 1070067, k := 16971843544565, N0 := 82455749858613790633403656932938177035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (983, 1), (2999, 1), (29179, 1), (121171, 1), (328045888994692153, 1)], hprime := hprime_9783, heq := rfl },
  { C := 3380195, D := 1824768, P := 2686065424153, Q := 2487834585600, lo := 535162, hi := 1070321, k := 16965797431765, N0 := 82436110852135554391004040462236104235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (61, 1), (157, 1), (7213, 1), (2315657, 1), (8945003, 1), (4056157331, 1)], hprime := hprime_9784, heq := rfl },
  { C := 3380195, D := 1824768, P := 1850134901623, Q := 1713592608000, lo := 5352288, hi := 10704573, k := 1168438331515, N0 := 39110231172126828163849511488785348485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (1554958519992264143542358711773, 1)], hprime := hprime_9785, heq := rfl },
  { C := 3380195, D := 1824768, P := 2685885460639, Q := 2487667902720, lo := 535233, hi := 1070464, k := 16962396493315, N0 := 82425064938895098174402666440292428285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4253, 1), (7109, 1), (306453319, 1), (370204369, 1), (996465497, 1)], hprime := hprime_9786, heq := rfl },
  { C := 3380195, D := 1824768, P := 2685825472801, Q := 2487612341760, lo := 535257, hi := 1070512, k := 16961262847165, N0 := 82421383132279514369361954071830068035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (37021, 1), (837017, 1), (110298652731650447574637, 1)], hprime := hprime_9787, heq := rfl },
  { C := 3380195, D := 1824768, P := 2685585521449, Q := 2487390097920, lo := 535353, hi := 1070702, k := 16956728262565, N0 := 82406656728140020484997832792241619035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (557, 1), (937, 1), (1039667, 1), (5503391, 1), (12857768657297, 1)], hprime := hprime_9788, heq := rfl },
  { C := 3380195, D := 1824768, P := 2685525533611, Q := 2487334536960, lo := 535376, hi := 1070750, k := 16955594616415, N0 := 82402975332685857347856484520909754785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18517, 1), (58391, 1), (3160378417196303967169897, 1)], hprime := hprime_9789, heq := rfl },
  { C := 3380195, D := 1824768, P := 2685185602529, Q := 2487019691520, lo := 535512, hi := 1071020, k := 16949170621565, N0 := 82382115645055410982786442016966620035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (733, 1), (1559, 1), (210631, 1), (14187202537, 1), (34496777569, 1)], hprime := hprime_9790, heq := rfl },
  { C := 3380195, D := 1824768, P := 2684925655231, Q := 2486778927360, lo := 535615, hi := 1071227, k := 16944258154915, N0 := 82366165900919853323336006876026568285, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (29, 1), (53, 1), (67, 1), (21157, 1), (206877547831, 1), (3019741007383, 1)], hprime := hprime_9791, heq := rfl },
  { C := 3380195, D := 1824768, P := 2684825675501, Q := 2486686325760, lo := 535655, hi := 1071306, k := 16942368744665, N0 := 82360031795106059506831357457410890535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83, 1), (3373, 1), (4195138957, 1), (93805167066098153, 1)], hprime := hprime_9792, heq := rfl },
  { C := 3380195, D := 1824768, P := 2684765687663, Q := 2486630764800, lo := 535679, hi := 1071354, k := 16941235098515, N0 := 82356351441260828728368398232142949485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3697, 1), (923762613238542469174180075087, 1)], hprime := hprime_9793, heq := rfl },
  { C := 3380195, D := 1824768, P := 2684745691717, Q := 2486612244480, lo := 535687, hi := 1071370, k := 16940857216465, N0 := 82355124674919592720787383561370546735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (571, 1), (1367, 1), (18154391523476066130029497, 1)], hprime := hprime_9794, heq := rfl },
  { C := 3380195, D := 1824768, P := 2684645711987, Q := 2486519642880, lo := 535726, hi := 1071450, k := 16938967806215, N0 := 82348990980267219572182098239885364985, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (197, 1), (439, 1), (821, 1), (34213, 1), (90095261, 1), (171459919271, 1)], hprime := hprime_9795, heq := rfl },
  { C := 3380195, D := 1824768, P := 2684625716041, Q := 2486501122560, lo := 535734, hi := 1071466, k := 16938589924165, N0 := 82347764268747506320320998782063695035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (20023, 1), (170543589300559604889626771183, 1)], hprime := hprime_9796, heq := rfl },
  { C := 3380195, D := 1824768, P := 2684525736311, Q := 2486408520960, lo := 535774, hi := 1071545, k := 16936700513915, N0 := 82341630848202746950315289525332177285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8647, 1), (394881455775472889593400236897, 1)], hprime := hprime_9797, heq := rfl },
  { C := 3380195, D := 1824768, P := 2684465748473, Q := 2486352960000, lo := 535798, hi := 1071593, k := 16935566867765, N0 := 82337950905518936839751694397194732235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16361, 1), (9102661, 1), (15696006829, 1), (1460647419521, 1)], hprime := hprime_9798, heq := rfl },
  { C := 3380195, D := 1824768, P := 2684385764689, Q := 2486278878720, lo := 535830, hi := 1071657, k := 16934055339565, N0 := 82333044443190743122346703056563182035, pe := [(5, 1), (7, 1), (13, 2), (43, 1), (53, 1), (113, 1), (337, 1), (449, 1), (162523, 1), (2197888136548760573, 1)], hprime := hprime_9799, heq := rfl },
  { C := 3380195, D := 1824768, P := 2684325776851, Q := 2486223317760, lo := 535854, hi := 1071705, k := 16932921693415, N0 := 82329364692382262656802811173753301785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3414031295558045310255144564534659, 1)], hprime := hprime_9800, heq := rfl },
  { C := 3380195, D := 1824768, P := 2684045833607, Q := 2485964033280, lo := 535965, hi := 1071928, k := 16927631344715, N0 := 82312193609236221806042967444163394485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (54709, 1), (62390452131569324968679851771, 1)], hprime := hprime_9801, heq := rfl },
  { C := 3380195, D := 1824768, P := 2683845874147, Q := 2485778830080, lo := 536045, hi := 1072087, k := 16923852524215, N0 := 82299929646276647741327097610613830985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3412810684067039093565295360174739, 1)], hprime := hprime_9802, heq := rfl },
  { C := 3380195, D := 1824768, P := 2683485947119, Q := 2485445464320, lo := 536189, hi := 1072374, k := 16917050647315, N0 := 82277856815453370165074970854155394285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (8220581, 1), (13388486887338867377247469, 1)], hprime := hprime_9803, heq := rfl },
  { C := 3380195, D := 1824768, P := 2682886068739, Q := 2484889854720, lo := 536428, hi := 1072854, k := 16905714185815, N0 := 82241075342663971557711251814145935785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (9962363617, 1), (762417373205467149523, 1)], hprime := hprime_9804, heq := rfl },
  { C := 3380195, D := 1824768, P := 2682426161981, Q := 2484463887360, lo := 536612, hi := 1073221, k := 16897022898665, N0 := 82212881782478452560613787599050624535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1579, 1), (1670751919439, 1), (1292285604976856489, 1)], hprime := hprime_9805, heq := rfl },
  { C := 3380195, D := 1824768, P := 2682366174143, Q := 2484408326400, lo := 536636, hi := 1073269, k := 16895889252515, N0 := 82209204717924587125345741150826651485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (3319, 1), (251059, 1), (3218669, 1), (4087082717379001, 1)], hprime := hprime_9806, heq := rfl },
  { C := 3380195, D := 1824768, P := 2682286190359, Q := 2484334245120, lo := 536668, hi := 1073333, k := 16894377724315, N0 := 82204302093102986308334814716746397285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (266099, 1), (441739301323519260899600129, 1)], hprime := hprime_9807, heq := rfl },
  { C := 3380195, D := 1824768, P := 2682166214683, Q := 2484223123200, lo := 536716, hi := 1073430, k := 16892110432015, N0 := 82196948429978198861418001130379679985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3408540262491320707502301518987339, 1)], hprime := hprime_9808, heq := rfl },
  { C := 3380195, D := 1824768, P := 2682126222791, Q := 2484186082560, lo := 536732, hi := 1073462, k := 16891354667915, N0 := 82194497282031966720072283552191751285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (56583077504389, 1), (76153949061053741, 1)], hprime := hprime_9809, heq := rfl },
  { C := 3380195, D := 1824768, P := 2681986251169, Q := 2484056440320, lo := 536788, hi := 1073574, k := 16888709493565, N0 := 82185918552033148692891826896525348035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (46771, 1), (62423, 1), (403692412147, 1), (413085764137, 1)], hprime := hprime_9810, heq := rfl },
  { C := 3380195, D := 1824768, P := 2681826283601, Q := 2483908277760, lo := 536852, hi := 1073702, k := 16885686437165, N0 := 82176114837392584219027599990985358035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83945641723, 1), (40593844609907150364883, 1)], hprime := hprime_9811, heq := rfl },
  { C := 3380195, D := 1824768, P := 2681566336303, Q := 2483667513600, lo := 536957, hi := 1073910, k := 16880773970515, N0 := 82160185048291309641626302364112045485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (581282489483, 1), (837314981828214241819, 1)], hprime := hprime_9812, heq := rfl },
  { C := 3380195, D := 1824768, P := 2681526344411, Q := 2483630472960, lo := 536973, hi := 1073942, k := 16880018206415, N0 := 82157734448560305057479736915431444785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (587, 1), (29723, 1), (15020593516581220790478943, 1)], hprime := hprime_9813, heq := rfl },
  { C := 3380195, D := 1824768, P := 2681446360627, Q := 2483556391680, lo := 537005, hi := 1074006, k := 16878506678215, N0 := 82152833358741341400626436443971708985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (193, 1), (33961, 1), (95443, 1), (187782631864424085469, 1)], hprime := hprime_9814, heq := rfl },
  { C := 3380195, D := 1824768, P := 2681346380897, Q := 2483463790080, lo := 537045, hi := 1074087, k := 16876617267965, N0 := 82146707202048347163509492903212287235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (857, 1), (90379, 1), (1204084603, 1), (103471997092657, 1)], hprime := hprime_9815, heq := rfl },
  { C := 3380195, D := 1824768, P := 2681166417383, Q := 2483297107200, lo := 537117, hi := 1074231, k := 16873216329515, N0 := 82135680695626946471758104265828022485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (25463213, 1), (74670677, 1), (1791353524866244039, 1)], hprime := hprime_9816, heq := rfl },
  { C := 3380195, D := 1824768, P := 2680986453869, Q := 2483130424320, lo := 537189, hi := 1074375, k := 16869815391065, N0 := 82124654929296102982225571003278650535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3405542398063284386573732987902909, 1)], hprime := hprime_9817, heq := rfl },
  { C := 3380195, D := 1824768, P := 1849894950271, Q := 1713370364160, lo := 5372444, hi := 10744884, k := 1163903746915, N0 := 39100087079788393884318379909148720285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (149, 1), (289021099, 1), (1298304743805712371821, 1)], hprime := hprime_9818, heq := rfl },
  { C := 3380195, D := 1824768, P := 2680786494409, Q := 2482945221120, lo := 537269, hi := 1074536, k := 16866036570565, N0 := 82112404945824831626088080472165951035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2207, 1), (33997, 1), (45381471879455165849630371, 1)], hprime := hprime_9819, heq := rfl },
  { C := 3380195, D := 1824768, P := 2680686514679, Q := 2482852619520, lo := 537310, hi := 1074616, k := 16864147160315, N0 := 82106280296723713171268805287551681285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (665387, 1), (773803, 1), (10004213030299969379, 1)], hprime := hprime_9820, heq := rfl },
  { C := 3380195, D := 1824768, P := 2680366579543, Q := 2482556294400, lo := 537438, hi := 1074873, k := 16858101047515, N0 := 82086682954602771276004750659406536485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (367, 1), (16279621, 1), (1763894328093306259399, 1)], hprime := hprime_9821, heq := rfl },
  { C := 3380195, D := 1824768, P := 2680146624137, Q := 2482352570880, lo := 537527, hi := 1075050, k := 16853944344965, N0 := 82073211138727311927078614623087386235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8233, 1), (9551, 1), (12101, 1), (39989, 1), (35950171, 1), (2487965957, 1)], hprime := hprime_9822, heq := rfl },
  { C := 3380195, D := 1824768, P := 2680086636299, Q := 2482297009920, lo := 537551, hi := 1075098, k := 16852810698815, N0 := 82069537199000243567845735313055182785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (89, 1), (439, 1), (6829129, 1), (296624090212555975607, 1)], hprime := hprime_9823, heq := rfl },
  { C := 3380195, D := 1824768, P := 2679946664677, Q := 2482167367680, lo := 537607, hi := 1075211, k := 16850165524465, N0 := 82060964992762633471335188998525982735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (565589, 1), (779329, 1), (13018857351558167633, 1)], hprime := hprime_9824, heq := rfl },
  { C := 3380195, D := 1824768, P := 2679886676839, Q := 2482111806720, lo := 537631, hi := 1075259, k := 16849031878315, N0 := 82057291327143178890701885753247443285, pe := [(5, 1), (7, 3), (13, 1), (23, 1), (53, 1), (3019298106920870286057284508817, 1)], hprime := hprime_9825, heq := rfl },
  { C := 3380195, D := 1824768, P := 1849834962433, Q := 1713314803200, lo := 5377507, hi := 10755011, k := 1162770100765, N0 := 39097551262284495648385279062804811235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (911, 1), (17295050477, 1), (102901588874331486587, 1)], hprime := hprime_9826, heq := rfl },
  { C := 3380195, D := 1824768, P := 2679586737649, Q := 2481834001920, lo := 537752, hi := 1075501, k := 16843363647565, N0 := 82038924232530167991233461818246234035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (5307312512394630641801421608449, 1)], hprime := hprime_9827, heq := rfl },
  { C := 3380195, D := 1824768, P := 2679486757919, Q := 2481741400320, lo := 537792, hi := 1075581, k := 16841474237315, N0 := 82032802324505187322409947281168604285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (744661, 1), (4568163845523192517865073619, 1)], hprime := hprime_9828, heq := rfl },
  { C := 3380195, D := 1824768, P := 2679066843053, Q := 2481352473600, lo := 537961, hi := 1075920, k := 16833538714265, N0 := 82007092805179553898607328414700901735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (25541, 1), (247067, 1), (538904128873706998408987, 1)], hprime := hprime_9829, heq := rfl },
  { C := 3380195, D := 1824768, P := 2679046847107, Q := 2481333953280, lo := 537969, hi := 1075936, k := 16833160832215, N0 := 82005868642860648787722286359088306985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (277, 1), (946388600243, 1), (1853149076537735707, 1)], hprime := hprime_9830, heq := rfl },
  { C := 3380195, D := 1824768, P := 2678866883593, Q := 2481167270400, lo := 538042, hi := 1076081, k := 16829759893765, N0 := 81994851593151923457656271955705450235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (171253, 1), (19854599439039639715395617813, 1)], hprime := hprime_9831, heq := rfl },
  { C := 3380195, D := 1824768, P := 2678746907917, Q := 2481056148480, lo := 538090, hi := 1076178, k := 16827492601465, N0 := 81987507304507527238844959783914041735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (107, 1), (331, 1), (1573688640317714805584476297, 1)], hprime := hprime_9832, heq := rfl },
  { C := 3380195, D := 1824768, P := 2678586940349, Q := 2480907985920, lo := 538155, hi := 1076307, k := 16824469545065, N0 := 81977715431315878000482418875732336535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (667241, 1), (1134961, 1), (204680477, 1), (57866771323, 1)], hprime := hprime_9833, heq := rfl },
  { C := 3380195, D := 1824768, P := 2678526952511, Q := 2480852424960, lo := 538179, hi := 1076355, k := 16823335898915, N0 := 81974043629628197114326232870778712285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (21212766758737, 1), (5169280295533041697, 1)], hprime := hprime_9834, heq := rfl },
  { C := 3380195, D := 1824768, P := 2678466964673, Q := 2480796864000, lo := 538203, hi := 1076404, k := 16822202252765, N0 := 81970371910172800361749919685251187235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 1), (1057181, 1), (1901413978838696145491359, 1)], hprime := hprime_9835, heq := rfl },
  { C := 3380195, D := 1824768, P := 2678446968727, Q := 2480778343680, lo := 538211, hi := 1076420, k := 16821824370715, N0 := 81969148021961509029464453694392256485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3823, 1), (889116882793028685294252572393, 1)], hprime := hprime_9836, heq := rfl },
  { C := 3380195, D := 1824768, P := 2678386980889, Q := 2480722782720, lo := 538236, hi := 1076468, k := 16820690724565, N0 := 81965476412149157788327970934766197035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2203, 1), (3271, 1), (9059, 1), (347411, 1), (149873494990515557, 1)], hprime := hprime_9837, heq := rfl },
  { C := 3380195, D := 1824768, P := 2678326993051, Q := 2480667221760, lo := 538260, hi := 1076517, k := 16819557078415, N0 := 81961804884569090680771360994566236785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (81228769, 1), (1399250417, 1), (1759016888333099, 1)], hprime := hprime_9838, heq := rfl },
  { C := 3380195, D := 1824768, P := 2678227013321, Q := 2480574620160, lo := 538300, hi := 1076598, k := 16817667668165, N0 := 81955685854674054687243395137402079035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (4231, 1), (1733549, 1), (105716623, 1), (2255779229299, 1)], hprime := hprime_9839, heq := rfl },
  { C := 3380195, D := 1824768, P := 2678087041699, Q := 2480444977920, lo := 538357, hi := 1076711, k := 16815022493815, N0 := 81947119596571663586343649428027387785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2683, 1), (66661050452610613197302522867, 1)], hprime := hprime_9840, heq := rfl },
  { C := 3380195, D := 1824768, P := 2678027053861, Q := 2480389416960, lo := 538381, hi := 1076759, k := 16813888847665, N0 := 81943448480153017146686403584957923535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3398028135191914457668936495333109, 1)], hprime := hprime_9841, heq := rfl },
  { C := 3380195, D := 1824768, P := 2677787102509, Q := 2480167173120, lo := 538478, hi := 1076953, k := 16809354263065, N0 := 81928764836801272723856148406941058535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (12637, 1), (38406710841957324805575587351, 1)], hprime := hprime_9842, heq := rfl },
  { C := 3380195, D := 1824768, P := 2677747110617, Q := 2480130132480, lo := 538494, hi := 1076985, k := 16808598498965, N0 := 81926317690826201750064241374156624235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10889, 1), (675187, 1), (462087371085037980840923, 1)], hprime := hprime_9843, heq := rfl },
  { C := 3380195, D := 1824768, P := 2677567147103, Q := 2479963449600, lo := 538567, hi := 1077131, k := 16805197560515, N0 := 81915305986215945102689960233470215485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (131, 1), (387018471369520539943863326807, 1)], hprime := hprime_9844, heq := rfl },
  { C := 3380195, D := 1824768, P := 2677487163319, Q := 2479889368320, lo := 538599, hi := 1077196, k := 16803686032315, N0 := 81910412132837985200865467871507209285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (26371, 1), (777661757, 1), (165628284578433726097, 1)], hprime := hprime_9845, heq := rfl },
  { C := 3380195, D := 1824768, P := 2677427175481, Q := 2479833807360, lo := 538624, hi := 1077244, k := 16802552386165, N0 := 81906741838742180097006950222698737035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (25927526606366814262133558575939, 1)], hprime := hprime_9846, heq := rfl },
  { C := 3380195, D := 1824768, P := 2677367187643, Q := 2479778246400, lo := 538648, hi := 1077293, k := 16801418740015, N0 := 81903071626878659126728305393316363985, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (135320531153737, 1), (275808621160613417, 1)], hprime := hprime_9847, heq := rfl },
  { C := 3380195, D := 1824768, P := 2677267207913, Q := 2479685644800, lo := 538688, hi := 1077374, k := 16799529329765, N0 := 81896954789844533361996948054181518235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107207912377, 1), (31677700471217722856257, 1)], hprime := hprime_9848, heq := rfl },
  { C := 3380195, D := 1824768, P := 2677087244399, Q := 2479518961920, lo := 538761, hi := 1077519, k := 16796128391315, N0 := 81885945058809095920539614579721490285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (167, 1), (2617, 1), (1109951150247446261726001383, 1)], hprime := hprime_9849, heq := rfl },
  { C := 3380195, D := 1824768, P := 2676947272777, Q := 2479389319680, lo := 538818, hi := 1077633, k := 16793483216965, N0 := 81877382446337968075014230531570530235, pe := [(5, 1), (7, 3), (13, 1), (19, 1), (53, 1), (407701184203091, 1), (8945096498318209, 1)], hprime := hprime_9850, heq := rfl },
  { C := 3380195, D := 1824768, P := 59869155587, Q := 55450828800, lo := 538840, hi := 1077677, k := 375566037335, N0 := 40953458303727997013365152895274665, pe := [(5, 1), (23, 1), (69861919, 1), (5097441264504479747352109, 1)], hprime := hprime_9851, heq := rfl },
  { C := 3380195, D := 1824768, P := 2676847293047, Q := 2479296718080, lo := 538858, hi := 1077714, k := 16791593806715, N0 := 81871266568680490535381389419073508485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (109, 1), (869697223261, 1), (2754902981812114747, 1)], hprime := hprime_9852, heq := rfl },
  { C := 3380195, D := 1824768, P := 2676827297101, Q := 2479278197760, lo := 538866, hi := 1077730, k := 16791215924665, N0 := 81870043420559756405314778803049470535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3394984176676747103682968227370909, 1)], hprime := hprime_9853, heq := rfl },
  { C := 3380195, D := 1824768, P := 2676727317371, Q := 2479185596160, lo := 538907, hi := 1077811, k := 16789326514415, N0 := 81863927817009892644281513755306112785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9311, 1), (272141, 1), (26736993973, 1), (50107464888133, 1)], hprime := hprime_9854, heq := rfl },
  { C := 3380195, D := 1824768, P := 2676667329533, Q := 2479130035200, lo := 538931, hi := 1077860, k := 16788192868265, N0 := 81860258564523019899101385152561563735, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (31, 1), (53, 1), (67401500029, 1), (10090872388764631151, 1)], hprime := hprime_9855, heq := rfl },
  { C := 3380195, D := 1824768, P := 2676647333587, Q := 2479111514880, lo := 538939, hi := 1077876, k := 16787814986215, N0 := 81859035498634569902614647355963624985, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (157, 1), (1367, 1), (367826262650694453794889067, 1)], hprime := hprime_9856, heq := rfl },
  { C := 3380195, D := 1824768, P := 2676587345749, Q := 2479055953920, lo := 538964, hi := 1077924, k := 16786681340065, N0 := 81855366355790742668874349179120541535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (467, 1), (9803, 1), (57034896111844795623658793, 1)], hprime := hprime_9857, heq := rfl },
  { C := 3380195, D := 1824768, P := 2676247414667, Q := 2478741108480, lo := 539102, hi := 1078200, k := 16780257345215, N0 := 81834576099618866423076923877280497985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1217, 1), (398346451346166399586697529581, 1)], hprime := hprime_9858, heq := rfl },
  { C := 3380195, D := 1824768, P := 2676227418721, Q := 2478722588160, lo := 539110, hi := 1078216, k := 16779879463165, N0 := 81833353225605746071609889326010124035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (751, 1), (4889, 1), (193073, 1), (139152337, 1), (17705094817, 1)], hprime := hprime_9859, heq := rfl },
  { C := 3380195, D := 1824768, P := 3072299389, Q := 2845559808, lo := 5391296, hi := 10782589, k := 1926248233, N0 := 107847643364452936262036124322007, pe := [(7, 1), (13, 1), (223, 1), (5641, 1), (942124514442157862077139, 1)], hprime := hprime_9860, heq := rfl },
  { C := 3380195, D := 1824768, P := 2676167430883, Q := 2478667027200, lo := 539134, hi := 1078265, k := 16778745817015, N0 := 81829684658387907772928700885149734985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (130639, 1), (25974713377317289799049298301, 1)], hprime := hprime_9861, heq := rfl },
  { C := 3380195, D := 1824768, P := 2676127438991, Q := 2478629986560, lo := 539150, hi := 1078298, k := 16777990052915, N0 := 81827238992593951203574504602035086285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5385168526393, 1), (630102688055735145463, 1)], hprime := hprime_9862, heq := rfl },
  { C := 3380195, D := 1824768, P := 2676067451153, Q := 2478574425600, lo := 539175, hi := 1078346, k := 16776856406765, N0 := 81823570562429919794193104193551529235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (261004387828928435203729259457253, 1)], hprime := hprime_9863, heq := rfl },
  { C := 3380195, D := 1824768, P := 135634619167, Q := 125624822400, lo := 539185, hi := 1078367, k := 850307208835, N0 := 210196470883808928881726118713207165, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (139, 1), (911, 1), (29042768547566072422517267, 1)], hprime := hprime_9864, heq := rfl },
  { C := 3380195, D := 1824768, P := 2675947475477, Q := 2478463303680, lo := 539223, hi := 1078444, k := 16774589114465, N0 := 81816233948798709376169921834862712735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (53, 1), (3851, 1), (1263996646730407413824601287, 1)], hprime := hprime_9865, heq := rfl },
  { C := 3380195, D := 1824768, P := 2675927479531, Q := 2478444783360, lo := 539231, hi := 1078460, k := 16774211232415, N0 := 81815011211839395914002675315969170785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6277, 1), (570446179, 1), (947499356905335901973, 1)], hprime := hprime_9866, heq := rfl },
  { C := 3380195, D := 1824768, P := 2675887487639, Q := 2478407742720, lo := 539248, hi := 1078492, k := 16773455468315, N0 := 81812565765331530367528139884657453285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (601, 1), (2430047, 1), (5389721579617700539087, 1)], hprime := hprime_9867, heq := rfl },
  { C := 3380195, D := 1824768, P := 2675827499801, Q := 2478352181760, lo := 539272, hi := 1078541, k := 16772321822165, N0 := 81808897664096635492466230753878293035, pe := [(5, 1), (7, 2), (13, 1), (53, 2), (100103, 1), (91346575736611730040122293, 1)], hprime := hprime_9868, heq := rfl },
  { C := 3380195, D := 1824768, P := 2675747516017, Q := 2478278100480, lo := 539305, hi := 1078606, k := 16770810293965, N0 := 81804006990366995422396820743057789235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (157, 1), (42283, 1), (3376129199, 1), (6580743618753047, 1)], hprime := hprime_9869, heq := rfl },
  { C := 3380195, D := 1824768, P := 2675587548449, Q := 2478129937920, lo := 539369, hi := 1078736, k := 16767787237565, N0 := 81794226081479897328017322425022644035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14929, 1), (781705129, 1), (290644227456374214649, 1)], hprime := hprime_9870, heq := rfl },
  { C := 3380195, D := 1824768, P := 2675567552503, Q := 2478111417600, lo := 539378, hi := 1078752, k := 16767409355515, N0 := 81793003508985152133009821544981300485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12487, 1), (242377, 1), (1120674196541676245993561, 1)], hprime := hprime_9871, heq := rfl },
  { C := 3380195, D := 1824768, P := 2675467572773, Q := 2478018816000, lo := 539418, hi := 1078833, k := 16765519945265, N0 := 81786890783565233047272105177151414735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8429, 1), (58313, 1), (6900093779759483253730657, 1)], hprime := hprime_9872, heq := rfl },
  { C := 3380195, D := 1824768, P := 2675387588989, Q := 2477944734720, lo := 539451, hi := 1078898, k := 16764008417065, N0 := 81782000767693866045841677721739704535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3391333226941483145172783650082509, 1)], hprime := hprime_9873, heq := rfl },
  { C := 3380195, D := 1824768, P := 2675327601151, Q := 2477889173760, lo := 539475, hi := 1078947, k := 16762874770915, N0 := 81778333351728005617278708752844704285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (359680403, 1), (35799713203, 1), (9081480768419, 1)], hprime := hprime_9874, heq := rfl },
  { C := 3380195, D := 1824768, P := 2675267613313, Q := 2477833612800, lo := 539500, hi := 1078996, k := 16761741124765, N0 := 81774666017994429322295612603375803235, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (8000460799, 1), (3561800166165691447369, 1)], hprime := hprime_9875, heq := rfl },
  { C := 3380195, D := 1824768, P := 2675147637637, Q := 2477722490880, lo := 539548, hi := 1079094, k := 16759473832465, N0 := 81767331597224129133069038762716298735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (21817801, 1), (155410938356218880074329389, 1)], hprime := hprime_9876, heq := rfl },
  { C := 3380195, D := 1824768, P := 2675027661961, Q := 2477611368960, lo := 539597, hi := 1079191, k := 16757206540165, N0 := 81759997505382965478161956199761191035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1974304752214211, 1), (132097944570721663, 1)], hprime := hprime_9877, heq := rfl },
  { C := 3380195, D := 1824768, P := 1849615007027, Q := 1713111079680, lo := 5396158, hi := 10792313, k := 1158613398215, N0 := 39088253968313077481702821192411548985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (953, 1), (347244197, 1), (73106552632233330037, 1)], hprime := hprime_9878, heq := rfl },
  { C := 3380195, D := 1824768, P := 2674967674123, Q := 2477555808000, lo := 539622, hi := 1079240, k := 16756072894015, N0 := 81756330582810809851078224147422785985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (24793, 1), (55262671, 1), (2474418606170442494813, 1)], hprime := hprime_9879, heq := rfl },
  { C := 3380195, D := 1824768, P := 2674867694393, Q := 2477463206400, lo := 539662, hi := 1079321, k := 16754183483765, N0 := 81750219227928959658338388103361220235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (40843557965436180379825778637683, 1)], hprime := hprime_9880, heq := rfl },
  { C := 3380195, D := 1824768, P := 2674687730879, Q := 2477296523520, lo := 539735, hi := 1079468, k := 16750782545315, N0 := 81739219364767618246465792960033096285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (9013, 1), (1077577268739698457248874607, 1)], hprime := hprime_9881, heq := rfl },
  { C := 3380195, D := 1824768, P := 2674667734933, Q := 2477278003200, lo := 539744, hi := 1079484, k := 16750404663265, N0 := 81737997203434293719357656177122248735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (109, 1), (1123, 1), (803669, 1), (1813425231807510463357, 1)], hprime := hprime_9882, heq := rfl },
  { C := 3380195, D := 1824768, P := 2674627743041, Q := 2477240962560, lo := 539760, hi := 1079517, k := 16749648899165, N0 := 81735552908178406043001340217775920035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17601457, 1), (172206623, 1), (1118214885712470719, 1)], hprime := hprime_9883, heq := rfl },
  { C := 3380195, D := 1824768, P := 2674567755203, Q := 2477185401600, lo := 539784, hi := 1079566, k := 16748515253015, N0 := 81731886533821477973116760294944842985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1432325218213, 1), (338037264611877749329, 1)], hprime := hprime_9884, heq := rfl },
  { C := 3380195, D := 1824768, P := 1849595011081, Q := 1713092559360, lo := 5397860, hi := 10795718, k := 1158235516165, N0 := 39087408814591744040451603871690167035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1289, 1), (261241, 1), (39654338441, 1), (121384896149201, 1)], hprime := hprime_9885, heq := rfl },
  { C := 3380195, D := 1824768, P := 2674427783581, Q := 2477055759360, lo := 539841, hi := 1079680, k := 16745870078665, N0 := 81723331980114195218418912550551604535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (814866761, 1), (594119977443437194510867, 1)], hprime := hprime_9886, heq := rfl },
  { C := 3380195, D := 1824768, P := 2674387791689, Q := 2477018718720, lo := 539858, hi := 1079712, k := 16745114314565, N0 := 81720887904144398564942257443008207035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1289, 1), (358417, 1), (7335070504271027811040193, 1)], hprime := hprime_9887, heq := rfl },
  { C := 3380195, D := 1824768, P := 2674267816013, Q := 2476907596800, lo := 539906, hi := 1079810, k := 16742847022265, N0 := 81713555895521099627391952972180945735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (30727, 1), (110277441901572036497980206907, 1)], hprime := hprime_9888, heq := rfl },
  { C := 3380195, D := 1824768, P := 2674247820067, Q := 2476889076480, lo := 539915, hi := 1079826, k := 16742469140215, N0 := 81712333926063104745303519434597662985, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (691, 1), (446197197431, 1), (49728251569893779, 1)], hprime := hprime_9889, heq := rfl },
  { C := 3380195, D := 1824768, P := 2674147840337, Q := 2476796474880, lo := 539955, hi := 1079908, k := 16740579729965, N0 := 81706224215826937224161139779058081235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (28901, 1), (16747769120521538608272412427, 1)], hprime := hprime_9890, heq := rfl },
  { C := 3380195, D := 1824768, P := 2673967876823, Q := 2476629792000, lo := 540029, hi := 1080055, k := 16737178791515, N0 := 81695227313027824621163966135069528485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3387734908274013046699729053911239, 1)], hprime := hprime_9891, heq := rfl },
  { C := 3380195, D := 1824768, P := 2673847901147, Q := 2476518670080, lo := 540078, hi := 1080152, k := 16734911499215, N0 := 81687896455656503553731881136207655985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16057, 1), (210962876784568450826265766627, 1)], hprime := hprime_9892, heq := rfl },
  { C := 3380195, D := 1824768, P := 2673787913309, Q := 2476463109120, lo := 540102, hi := 1080201, k := 16733777853065, N0 := 81684231150319269220385647865915868535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7723, 1), (2088431, 1), (1276747333, 1), (164490126305621, 1)], hprime := hprime_9893, heq := rfl },
  { C := 3380195, D := 1824768, P := 2673767917363, Q := 2476444588800, lo := 540110, hi := 1080218, k := 16733399971015, N0 := 81683009400147365361176875180135516985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (599, 1), (719, 1), (21961, 1), (358126648859616158029379, 1)], hprime := hprime_9894, heq := rfl },
  { C := 3380195, D := 1824768, P := 1849555019189, Q := 1713055518720, lo := 5401268, hi := 10802533, k := 1157479752065, N0 := 39085718534559838535809126836722769535, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (95390364227, 1), (414421683114659799487, 1)], hprime := hprime_9895, heq := rfl },
  { C := 3380195, D := 1824768, P := 2673647941687, Q := 2476333466880, lo := 540159, hi := 1080316, k := 16731132678715, N0 := 81675679090991271850943942310780972485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (6397, 1), (59377, 1), (107431785448397945961457, 1)], hprime := hprime_9896, heq := rfl },
  { C := 3380195, D := 1824768, P := 2673587953849, Q := 2476277905920, lo := 540184, hi := 1080365, k := 16729999032565, N0 := 81672014059761651296197285105242849035, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (200386325588851, 1), (83257215028931353, 1)], hprime := hprime_9897, heq := rfl },
  { C := 3380195, D := 1824768, P := 2673487974119, Q := 2476185304320, lo := 540225, hi := 1080446, k := 16728109622315, N0 := 81665905857117359557352573805848419285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (277, 1), (1277, 1), (8219, 1), (25603, 1), (1109658023604839183, 1)], hprime := hprime_9898, heq := rfl },
  { C := 3380195, D := 1824768, P := 2673467978173, Q := 2476166784000, lo := 540233, hi := 1080462, k := 16727731740265, N0 := 81664684243999262587443589152444899735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (229, 1), (232387553, 1), (4895029612099082038669, 1)], hprime := hprime_9899, heq := rfl },
  { C := 3380195, D := 1824768, P := 1794246232553, Q := 1661828313600, lo := 54026459, hi := 108052915, k := 112258001765, N0 := 36783038697669221058447215155156014235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16097, 1), (301754884064537, 1), (314022730540801, 1)], hprime := hprime_9900, heq := rfl },
  { C := 3380195, D := 1824768, P := 2673367998443, Q := 2476074182400, lo := 540274, hi := 1080544, k := 16725842330015, N0 := 81658576315462584627198453917804133985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12611, 1), (268512811510050620700737119049, 1)], hprime := hprime_9901, heq := rfl },
  { C := 3380195, D := 1824768, P := 2673348002497, Q := 2476055662080, lo := 540282, hi := 1080560, k := 16725464447965, N0 := 81657354757166010413009384477351347235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (235349, 1), (14387842779936789955448878861, 1)], hprime := hprime_9902, heq := rfl },
  { C := 3380195, D := 1824768, P := 2673188034929, Q := 2475907499520, lo := 540347, hi := 1080691, k := 16722441391565, N0 := 81647582619722553233816320231433450035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1487, 1), (3691, 1), (616880512486729555680595277, 1)], hprime := hprime_9903, heq := rfl },
  { C := 3380195, D := 1824768, P := 2672988075469, Q := 2475722296320, lo := 540429, hi := 1080855, k := 16718662571065, N0 := 81635368270241073095623718118297070535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (1255183, 1), (117261705214131876288531301, 1)], hprime := hprime_9904, heq := rfl },
  { C := 3380195, D := 1824768, P := 2672868099793, Q := 2475611174400, lo := 540478, hi := 1080953, k := 16716395278765, N0 := 81628040099124367058467478554021105235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (4273, 1), (12559759, 1), (941375955138470605781, 1)], hprime := hprime_9905, heq := rfl },
  { C := 3380195, D := 1824768, P := 2672628148441, Q := 2475388930560, lo := 540576, hi := 1081149, k := 16711860694165, N0 := 81613384743678364587113473258582365035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11839, 1), (188634239, 1), (1515439414682201833129, 1)], hprime := hprime_9906, heq := rfl },
  { C := 3380195, D := 1824768, P := 2672528168711, Q := 2475296328960, lo := 540617, hi := 1081231, k := 16709971283915, N0 := 81607278733894983077065370477217247285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (4043706615891739, 1), (36385986606034547, 1)], hprime := hprime_9907, heq := rfl },
  { C := 3380195, D := 1824768, P := 2672468180873, Q := 2475240768000, lo := 540641, hi := 1081280, k := 16708837637765, N0 := 81603615237667999682476339234299642235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3169858722911, 1), (152505036508402637057, 1)], hprime := hprime_9908, heq := rfl },
  { C := 3380195, D := 1824768, P := 2672448184927, Q := 2475222247680, lo := 540650, hi := 1081296, k := 16708459755715, N0 := 81602394090532846136186633890977351485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (887, 1), (25603877812703005441433643653, 1)], hprime := hprime_9909, heq := rfl },
  { C := 3380195, D := 1824768, P := 2672228229521, Q := 2475018524160, lo := 540740, hi := 1081476, k := 16704303053165, N0 := 81588962075082907439918942456890214035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1277, 1), (964797550193, 1), (2746104455472592069, 1)], hprime := hprime_9910, heq := rfl },
  { C := 3380195, D := 1824768, P := 2672168241683, Q := 2474962963200, lo := 540764, hi := 1081525, k := 16703169407015, N0 := 81585298990017344713229275311103104985, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (6197, 1), (84732849961, 1), (17090311668906871, 1)], hprime := hprime_9911, heq := rfl },
  { C := 3380195, D := 1824768, P := 2672048266007, Q := 2474851841280, lo := 540813, hi := 1081624, k := 16700902114715, N0 := 81577973066583071660589559477807184485, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (9862602370756629786039749944273, 1)], hprime := hprime_9912, heq := rfl },
  { C := 3380195, D := 1824768, P := 2671788318709, Q := 2474611077120, lo := 540920, hi := 1081837, k := 16695989648065, N0 := 81562101360885156768438429972235273535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (158166511, 1), (21383884770761239783905419, 1)], hprime := hprime_9913, heq := rfl },
  { C := 3380195, D := 1824768, P := 2671748326817, Q := 2474574036480, lo := 540936, hi := 1081869, k := 16695233883965, N0 := 81559659697062361366638044234524119235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (294691646173429, 1), (11476786800378299341, 1)], hprime := hprime_9914, heq := rfl },
  { C := 3380195, D := 1824768, P := 2671728330871, Q := 2474555516160, lo := 540944, hi := 1081886, k := 16694856001915, N0 := 81558438878856344354667830168906225285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (46889, 1), (85970352321112272464526329, 1)], hprime := hprime_9915, heq := rfl },
  { C := 3380195, D := 1824768, P := 2671628351141, Q := 2474462914560, lo := 540985, hi := 1081968, k := 16692966591665, N0 := 81552334924880066184116547873193587535, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (347, 1), (636241, 1), (4350391, 1), (26473909139844389, 1)], hprime := hprime_9916, heq := rfl },
  { C := 3380195, D := 1824768, P := 2671488379519, Q := 2474333272320, lo := 541043, hi := 1082082, k := 16690321417315, N0 := 81543789773063936035384159149851024285, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (11234070104705089887724332968459, 1)], hprime := hprime_9917, heq := rfl },
  { C := 3380195, D := 1824768, P := 2671448387627, Q := 2474296231680, lo := 541059, hi := 1082115, k := 16689565653215, N0 := 81541348383348754412183349476893533985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (209639, 1), (16129412285168977463745870701, 1)], hprime := hprime_9918, heq := rfl },
  { C := 3380195, D := 1824768, P := 2671388399789, Q := 2474240670720, lo := 541084, hi := 1082164, k := 16688432007065, N0 := 81537686367302885422032028983645714535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (26489, 1), (8250622973, 1), (1190078092513738669, 1)], hprime := hprime_9919, heq := rfl },
  { C := 3380195, D := 1824768, P := 2671328411951, Q := 2474185109760, lo := 541108, hi := 1082214, k := 16687298360915, N0 := 81534024433489300565460581309823994285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4361372413, 1), (411265798919, 1), (1884976090397, 1)], hprime := hprime_9920, heq := rfl },
  { C := 3380195, D := 1824768, P := 2671128452491, Q := 2473999906560, lo := 541190, hi := 1082378, k := 16683519540415, N0 := 81521818581343847563854837204051198785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (479, 1), (677, 1), (18325001, 1), (43759772109748985821, 1)], hprime := hprime_9921, heq := rfl },
  { C := 3380195, D := 1824768, P := 2670888501139, Q := 2473777662720, lo := 541289, hi := 1082575, k := 16678984955815, N0 := 81507172764842804587766078962039965785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (55837, 1), (10687613, 1), (18448768923117141577, 1)], hprime := hprime_9922, heq := rfl },
  { C := 3380195, D := 1824768, P := 2670848509247, Q := 2473740622080, lo := 541305, hi := 1082608, k := 16678229191715, N0 := 81504731923342850521764421418589803485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2812814011275617, 1), (70681477451646751, 1)], hprime := hprime_9923, heq := rfl },
  { C := 3380195, D := 1824768, P := 2670788521409, Q := 2473685061120, lo := 541330, hi := 1082657, k := 16677095545565, N0 := 81501070729619822867411829119602976035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (64609, 1), (7472828044025928455171171143, 1)], hprime := hprime_9924, heq := rfl },
  { C := 3380195, D := 1824768, P := 2670768525463, Q := 2473666540800, lo := 541338, hi := 1082673, k := 16676717663515, N0 := 81499850349985987901200936757590944485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3379633023014140074692139197909639, 1)], hprime := hprime_9925, heq := rfl },
  { C := 3380195, D := 1824768, P := 2670428594381, Q := 2473351695360, lo := 541478, hi := 1082953, k := 16670293668665, N0 := 81479105294159623746473604533630094535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (284951197, 1), (408874947748664983885493, 1)], hprime := hprime_9926, heq := rfl },
  { C := 3380195, D := 1824768, P := 2669948691677, Q := 2472907207680, lo := 541675, hi := 1083347, k := 16661224499465, N0 := 81449822651887269732362182973527807735, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (3590603, 1), (2038648135487, 1), (2126343770497, 1)], hprime := hprime_9927, heq := rfl },
  { C := 3380195, D := 1824768, P := 2669828716001, Q := 2472796085760, lo := 541725, hi := 1083446, k := 16658957207165, N0 := 81442502813642022564633055777763228035, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (5701, 1), (131844967, 1), (2239078433, 1), (9080038039, 1)], hprime := hprime_9928, heq := rfl },
  { C := 3380195, D := 1824768, P := 2669628756541, Q := 2472610882560, lo := 541807, hi := 1083611, k := 16655178386665, N0 := 81430303814186914028016713290832032535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157103, 1), (661516481, 1), (32491790319520074563, 1)], hprime := hprime_9929, heq := rfl },
  { C := 3380195, D := 1824768, P := 2669448793027, Q := 2472444199680, lo := 541881, hi := 1083759, k := 16651777448215, N0 := 81419325495884015614070796837141898985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (293941, 1), (11486297662123980851696572679, 1)], hprime := hprime_9930, heq := rfl },
  { C := 3380195, D := 1824768, P := 2669388805189, Q := 2472388638720, lo := 541906, hi := 1083809, k := 16650643802065, N0 := 81415666220914284409915236991430719535, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (8179, 1), (2400929, 1), (599044786048475627177, 1)], hprime := hprime_9931, heq := rfl },
  { C := 3380195, D := 1824768, P := 2669288825459, Q := 2472296037120, lo := 541947, hi := 1083891, k := 16648754391815, N0 := 81409567612036474922055687958414529785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (418811, 1), (17306921, 1), (1146202669, 1), (406339344181, 1)], hprime := hprime_9932, heq := rfl },
  { C := 3380195, D := 1824768, P := 2669228837621, Q := 2472240476160, lo := 541972, hi := 1083940, k := 16647620745665, N0 := 81405908556352834740779788964506281535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (149, 1), (1279, 1), (571413050171315722431173009, 1)], hprime := hprime_9933, heq := rfl },
  { C := 3380195, D := 1824768, P := 2669168849783, Q := 2472184915200, lo := 541996, hi := 1083990, k := 16646487099515, N0 := 81402249582901478693083762790024132485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (892134923, 1), (3783716600144202610931093, 1)], hprime := hprime_9934, heq := rfl },
  { C := 3380195, D := 1824768, P := 2669028878161, Q := 2472055272960, lo := 542054, hi := 1084105, k := 16643841925165, N0 := 81393712297973863990159207125111726035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (3541691179309959295260368443753, 1)], hprime := hprime_9935, heq := rfl },
  { C := 3380195, D := 1824768, P := 2668988886269, Q := 2472018232320, lo := 542071, hi := 1084138, k := 16643086161065, N0 := 81391273155941115351474921183134280535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (3268453, 1), (91753931, 1), (184498915083821783, 1)], hprime := hprime_9936, heq := rfl },
  { C := 3380195, D := 1824768, P := 2668928898431, Q := 2471962671360, lo := 542095, hi := 1084188, k := 16641952514915, N0 := 81387614511418895838098386286356528285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (216841, 1), (2167889, 1), (7179473717188793776391, 1)], hprime := hprime_9937, heq := rfl },
  { C := 3380195, D := 1824768, P := 2668788926809, Q := 2471833029120, lo := 542153, hi := 1084303, k := 16639307340565, N0 := 81379077993992599715252643602754381035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (182659, 1), (1421153767850103658363010927, 1)], hprime := hprime_9938, heq := rfl },
  { C := 3380195, D := 1824768, P := 2668728938971, Q := 2471777468160, lo := 542178, hi := 1084353, k := 16638173694415, N0 := 81375419623577993980475684770730292785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3374473133882562470681139737538059, 1)], hprime := hprime_9939, heq := rfl },
  { C := 3380195, D := 1824768, P := 1849315067837, Q := 1712833274880, lo := 5421808, hi := 10843613, k := 1152945167465, N0 := 39075577621869724088033077608228643735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (5781271, 1), (158440782919439624815811, 1)], hprime := hprime_9940, heq := rfl },
  { C := 3380195, D := 1824768, P := 2668668951133, Q := 2471721907200, lo := 542203, hi := 1084402, k := 16637040048265, N0 := 81371761335395672379278598758132303735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (569, 1), (32363, 1), (60679, 1), (812856427, 1), (44760513433, 1)], hprime := hprime_9941, heq := rfl },
  { C := 3380195, D := 1824768, P := 2668548975457, Q := 2471610785280, lo := 542252, hi := 1084501, k := 16634772755965, N0 := 81364445005727881577624045191214623235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1877, 1), (4421, 1), (1809955184753, 1), (32091997591327, 1)], hprime := hprime_9942, heq := rfl },
  { C := 3380195, D := 1824768, P := 2668448995727, Q := 2471518183680, lo := 542293, hi := 1084584, k := 16632883345715, N0 := 81358348315603368539961528611474081485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (3079, 1), (4166289264160329184662985007, 1)], hprime := hprime_9943, heq := rfl },
  { C := 3380195, D := 1824768, P := 2668428999781, Q := 2471499663360, lo := 542302, hi := 1084600, k := 16632505463665, N0 := 81357129004989227310288982902001339535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3373714659132872789147376442131509, 1)], hprime := hprime_9944, heq := rfl },
  { C := 3380195, D := 1824768, P := 2668369011943, Q := 2471444102400, lo := 542326, hi := 1084650, k := 16631371817515, N0 := 81353471127968326376991260986533846485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (19531, 1), (25301, 1), (3859213648038808666601, 1)], hprime := hprime_9945, heq := rfl },
  { C := 3380195, D := 1824768, P := 1849295071891, Q := 1712814754560, lo := 5423527, hi := 10847051, k := 1152567285415, N0 := 39074732605202197536081648319884093785, pe := [(5, 1), (7, 2), (13, 1), (23, 2), (53, 1), (1795223, 1), (1080776713, 1), (225528096387547, 1)], hprime := hprime_9946, heq := rfl },
  { C := 3380195, D := 1824768, P := 2668129060591, Q := 2471221858560, lo := 542426, hi := 1084848, k := 16626837232915, N0 := 81338840442207563979599101518924866285, pe := [(5, 1), (7, 3), (13, 1), (17, 1), (53, 1), (109, 1), (38281, 1), (1421461, 1), (3913907, 1), (174425704781, 1)], hprime := hprime_9947, heq := rfl },
  { C := 3380195, D := 1824768, P := 2668089068699, Q := 2471184817920, lo := 542442, hi := 1084881, k := 16626081468815, N0 := 81336402122497656676713543771208412785, pe := [(5, 1), (7, 1), (13, 1), (31, 2), (53, 1), (593, 1), (149059, 1), (302567, 1), (131232030299500111, 1)], hprime := hprime_9948, heq := rfl },
  { C := 3380195, D := 1824768, P := 2667849117347, Q := 2470962574080, lo := 542541, hi := 1085080, k := 16621546884215, N0 := 81321772971739531439479010266219950985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (11717, 1), (9959012801, 1), (4128466945112680081, 1)], hprime := hprime_9949, heq := rfl },
  { C := 3380195, D := 1824768, P := 2667829121401, Q := 2470944053760, lo := 542550, hi := 1085096, k := 16621169002165, N0 := 81320553935233003988406040621500873035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (347, 1), (511481566113136750278254835913, 1)], hprime := hprime_9950, heq := rfl },
  { C := 3380195, D := 1824768, P := 2667669153833, Q := 2470795891200, lo := 542616, hi := 1085228, k := 16618145945765, N0 := 81310801972109920914141774741452646235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (416824157, 1), (754067101, 1), (10727489652723377, 1)], hprime := hprime_9951, heq := rfl },
  { C := 3380195, D := 1824768, P := 2667469194373, Q := 2470610688000, lo := 542698, hi := 1085394, k := 16614367125265, N0 := 81298612840528908407110170585653354735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (587, 1), (661, 1), (883, 1), (12101, 1), (1140472490704717813, 1)], hprime := hprime_9952, heq := rfl },
  { C := 3380195, D := 1824768, P := 2667429202481, Q := 2470573647360, lo := 542715, hi := 1085427, k := 16613611361165, N0 := 81296175123855751417143680180394962035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (331, 1), (305267, 1), (127875793, 1), (37272507810670967, 1)], hprime := hprime_9953, heq := rfl },
  { C := 3380195, D := 1824768, P := 2667129263291, Q := 2470295842560, lo := 542839, hi := 1085675, k := 16607943130415, N0 := 81277893413764432551443200416160088785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3370428920330268818222815692148459, 1)], hprime := hprime_9954, heq := rfl },
  { C := 3380195, D := 1824768, P := 2667049279507, Q := 2470221761280, lo := 542872, hi := 1085742, k := 16606431602215, N0 := 81273018638276391640149202161052096985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (4425594847, 1), (804150789348649730671, 1)], hprime := hprime_9955, heq := rfl },
  { C := 3380195, D := 1824768, P := 2666649360587, Q := 2469851354880, lo := 543038, hi := 1086073, k := 16598873961215, N0 := 81248646953697097312475819403541449985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1099223, 1), (30136243, 1), (101707728499191470351, 1)], hprime := hprime_9956, heq := rfl },
  { C := 3380195, D := 1824768, P := 2666569376803, Q := 2469777273600, lo := 543071, hi := 1086139, k := 16597362433015, N0 := 81243773055353420492700464555645182985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (45077, 1), (900470979501447589228951229, 1)], hprime := hprime_9957, heq := rfl },
  { C := 3380195, D := 1824768, P := 2666469397073, Q := 2469684672000, lo := 543113, hi := 1086222, k := 16595473022765, N0 := 81237680888004534801930953044340097235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1439, 1), (104455816379507, 1), (22411804691415493, 1)], hprime := hprime_9958, heq := rfl },
  { C := 3380195, D := 1824768, P := 2666349421397, Q := 2469573550080, lo := 543162, hi := 1086322, k := 16593205730465, N0 := 81230370588704247129467072902003024735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (72253, 1), (46620323660424154871507643913, 1)], hprime := hprime_9959, heq := rfl },
  { C := 3380195, D := 1824768, P := 2666329425451, Q := 2469555029760, lo := 543171, hi := 1086338, k := 16592827848415, N0 := 81229152237466754124893043419168106785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (157, 1), (10253, 1), (48663751869422447670462553, 1)], hprime := hprime_9960, heq := rfl },
  { C := 3380195, D := 1824768, P := 2666289433559, Q := 2469517989120, lo := 543187, hi := 1086372, k := 16592072084315, N0 := 81226715562402529493604942059973637285, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (229, 1), (7116509, 1), (2251623107, 1), (17319588714089, 1)], hprime := hprime_9961, heq := rfl },
  { C := 3380195, D := 1824768, P := 2666269437613, Q := 2469499468800, lo := 543196, hi := 1086388, k := 16591694202265, N0 := 81225497238575797866890870183614085735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (52859, 1), (63721526277818574323963261671, 1)], hprime := hprime_9962, heq := rfl },
  { C := 3380195, D := 1824768, P := 2666229445721, Q := 2469462428160, lo := 543212, hi := 1086421, k := 16590938438165, N0 := 81223060618333095991322684037370349035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2207, 1), (398849701, 1), (123429447878698804277, 1)], hprime := hprime_9963, heq := rfl },
  { C := 3380195, D := 1824768, P := 1849195092161, Q := 1712722152960, lo := 5432139, hi := 10864274, k := 1150677875165, N0 := 39070507658918371665624289910538176035, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (42533, 1), (19228369, 1), (37378120042140171289, 1)], hprime := hprime_9964, heq := rfl },
  { C := 3380195, D := 1824768, P := 2666169457883, Q := 2469406867200, lo := 543237, hi := 1086471, k := 16589804792015, N0 := 81219405756495946622620298834193159985, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (67, 1), (30167147, 1), (34006929345915601298939, 1)], hprime := hprime_9965, heq := rfl },
  { C := 3380195, D := 1824768, P := 2666089474099, Q := 2469332785920, lo := 543270, hi := 1086538, k := 16588293263815, N0 := 81214532735296633894363587393508617785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (8613303022685589976669081642949, 1)], hprime := hprime_9966, heq := rfl },
  { C := 3380195, D := 1824768, P := 2665929506531, Q := 2469184623360, lo := 543337, hi := 1086670, k := 16585270207415, N0 := 81204787131470190483609486215745395785, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (61, 1), (379, 1), (1167011, 1), (505304793478680150233, 1)], hprime := hprime_9967, heq := rfl },
  { C := 3380195, D := 1824768, P := 2665869518693, Q := 2469129062400, lo := 543362, hi := 1086720, k := 16584136561265, N0 := 81201132680794461782806465109698702735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1699, 1), (8467, 1), (10093, 1), (4432667, 1), (5231985149143043, 1)], hprime := hprime_9968, heq := rfl },
  { C := 3380195, D := 1824768, P := 2665789534909, Q := 2469054981120, lo := 543395, hi := 1086787, k := 16582625033065, N0 := 81196260207810376611748905798521488535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (116104957149020679090491546681521, 1)], hprime := hprime_9969, heq := rfl },
  { C := 3380195, D := 1824768, P := 2665489595719, Q := 2468777176320, lo := 543520, hi := 1087036, k := 16576956802315, N0 := 81177989736131222668631044689186839285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (54582330614117, 1), (61673550398975218027, 1)], hprime := hprime_9970, heq := rfl },
  { C := 3380195, D := 1824768, P := 135601579859, Q := 125594219520, lo := 543533, hi := 1087064, k := 843298650215, N0 := 210094076501486900965425887961663385, pe := [(5, 1), (7, 2), (19, 1), (23, 2), (73280741159, 1), (1164256301955273697, 1)], hprime := hprime_9971, heq := rfl },
  { C := 3380195, D := 1824768, P := 2665449603827, Q := 2468740135680, lo := 543536, hi := 1087069, k := 16576201038215, N0 := 81175553828568316617421756311302628985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3366185105891284122638264827339939, 1)], hprime := hprime_9972, heq := rfl },
  { C := 3380195, D := 1824768, P := 2665329628151, Q := 2468629013760, lo := 543586, hi := 1087169, k := 16573933745915, N0 := 81168246325165689486673552029452929285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (65116217, 1), (121054756892723367761501, 1)], hprime := hprime_9973, heq := rfl },
  { C := 3380195, D := 1824768, P := 2664949705177, Q := 2468277127680, lo := 543744, hi := 1087485, k := 16566753986965, N0 := 81145108067742645986550882316228720235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (2315129, 1), (7377915135585168635886653, 1)], hprime := hprime_9974, heq := rfl },
  { C := 3380195, D := 1824768, P := 2664669761933, Q := 2468017843200, lo := 543861, hi := 1087718, k := 16561463638265, N0 := 81128060936059555818519335068245673735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3364215672239666424155891978778589, 1)], hprime := hprime_9975, heq := rfl },
  { C := 3380195, D := 1824768, P := 1849115108377, Q := 1712648071680, lo := 5439048, hi := 10878094, k := 1149166346965, N0 := 39067127866355879236418148821913640235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (241, 1), (263, 1), (631, 1), (941, 1), (218507434409589701209, 1)], hprime := hprime_9976, heq := rfl },
  { C := 3380195, D := 1824768, P := 2664369822743, Q := 2467740038400, lo := 543986, hi := 1087968, k := 16555795407515, N0 := 81109798139393587676189603772013616485, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (11351, 1), (155581, 1), (7536827, 1), (627049432708549, 1)], hprime := hprime_9977, heq := rfl },
  { C := 3380195, D := 1824768, P := 2664349826797, Q := 2467721518080, lo := 543994, hi := 1087985, k := 16555417525465, N0 := 81108580692711220140994175302865789735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (285454719541, 1), (1683233119413888444047, 1)], hprime := hprime_9978, heq := rfl },
  { C := 3380195, D := 1824768, P := 2664249847067, Q := 2467628916480, lo := 544036, hi := 1088068, k := 16553528115215, N0 := 81102493596353189354316820989503487985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (263, 1), (2022421, 1), (208514459, 1), (1318425562464749, 1)], hprime := hprime_9979, heq := rfl },
  { C := 3380195, D := 1824768, P := 2664229851121, Q := 2467610396160, lo := 544044, hi := 1088085, k := 16553150233165, N0 := 81101276204492344574841307733306394035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (499, 1), (25799, 1), (22699903, 1), (129307285808778827, 1)], hprime := hprime_9980, heq := rfl },
  { C := 3380195, D := 1824768, P := 2663949907877, Q := 2467351111680, lo := 544161, hi := 1088318, k := 16547859884465, N0 := 81084233677817165887282638373184902735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1153, 1), (3167, 1), (12379, 1), (51151, 1), (1454226612921024191, 1)], hprime := hprime_9981, heq := rfl },
  { C := 3380195, D := 1824768, P := 2663929911931, Q := 2467332591360, lo := 544169, hi := 1088335, k := 16547482002415, N0 := 81083016423010127997106913149364640785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2417, 1), (3361, 1), (425813812393, 1), (138860806350757, 1)], hprime := hprime_9982, heq := rfl },
  { C := 3380195, D := 1824768, P := 2663629972741, Q := 2467054786560, lo := 544294, hi := 1088585, k := 16541813771665, N0 := 81064758697335014758869339051075367535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2179, 1), (4639, 1), (12042255460561, 1), (27615657597449, 1)], hprime := hprime_9983, heq := rfl },
  { C := 3380195, D := 1824768, P := 2663569984903, Q := 2466999225600, lo := 544319, hi := 1088636, k := 16540680125515, N0 := 81061107398896844511961442689695810485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (923809, 1), (19472469246793, 1), (186862455140447, 1)], hprime := hprime_9984, heq := rfl },
  { C := 3380195, D := 1824768, P := 2663470005173, Q := 2466906624000, lo := 544361, hi := 1088719, k := 16538790715265, N0 := 81055022084238303286181332797232324735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (257, 1), (2131, 1), (5303, 1), (39907678434297625559141, 1)], hprime := hprime_9985, heq := rfl },
  { C := 3380195, D := 1824768, P := 2663270045713, Q := 2466721420800, lo := 544445, hi := 1088886, k := 16535011894765, N0 := 81042852140190255281120053174189513235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (149, 1), (1187100754782753563482058999119, 1)], hprime := hprime_9986, heq := rfl },
  { C := 3380195, D := 1824768, P := 2663150070037, Q := 2466610298880, lo := 544495, hi := 1088986, k := 16532744602465, N0 := 81035550612333608523842607103969688735, pe := [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (741967, 1), (5385273139034397392078387, 1)], hprime := hprime_9987, heq := rfl },
  { C := 3380195, D := 1824768, P := 2663050090307, Q := 2466517697280, lo := 544536, hi := 1089070, k := 16530855192215, N0 := 81029466257051715523161013438144026985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (1459, 1), (8288647, 1), (468556624718095553351, 1)], hprime := hprime_9988, heq := rfl },
  { C := 3380195, D := 1824768, P := 2662990102469, Q := 2466462136320, lo := 544562, hi := 1089120, k := 16529721546065, N0 := 81025815753525625234191887664550095535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (70163, 1), (321577, 1), (27704629, 1), (5375151105704771, 1)], hprime := hprime_9989, heq := rfl },
  { C := 3380195, D := 1824768, P := 2662970106523, Q := 2466443616000, lo := 544570, hi := 1089137, k := 16529343664015, N0 := 81024598937290769389775484144335695985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (95703929, 1), (35107496094468770231425891, 1)], hprime := hprime_9990, heq := rfl },
  { C := 3380195, D := 1824768, P := 2662790143009, Q := 2466276933120, lo := 544645, hi := 1089287, k := 16525942725565, N0 := 81013648002338487457927216559536596035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (935623133, 1), (3782389001, 1), (949300652485373, 1)], hprime := hprime_9991, heq := rfl },
  { C := 3380195, D := 1824768, P := 2662430215981, Q := 2465943567360, lo := 544796, hi := 1089589, k := 16519140848665, N0 := 80991748352705595200887247514443074535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (907, 1), (1153, 1), (1457997143209, 1), (7952075072003, 1)], hprime := hprime_9992, heq := rfl },
  { C := 3380195, D := 1824768, P := 2662390224089, Q := 2465906526720, lo := 544813, hi := 1089622, k := 16518385084565, N0 := 80989315241040349691393634997046237035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (499, 1), (23820210706249, 1), (40364193212553037, 1)], hprime := hprime_9993, heq := rfl },
  { C := 3380195, D := 1824768, P := 2662370228143, Q := 2465888006400, lo := 544821, hi := 1089639, k := 16518007202515, N0 := 80988098698913107625576807541585501485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4253, 1), (1220476373, 1), (647007296078412004031, 1)], hprime := hprime_9994, heq := rfl },
  { C := 3380195, D := 1824768, P := 2662270248413, Q := 2465795404800, lo := 544863, hi := 1089722, k := 16516117792265, N0 := 80982016125330704185792458296658655735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (579321049, 1), (95028128236257016872601, 1)], hprime := hprime_9995, heq := rfl },
  { C := 3380195, D := 1824768, P := 2662150272737, Q := 2465684282880, lo := 544913, hi := 1089823, k := 16513850499965, N0 := 80974717338550195214510772873975471235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (193, 1), (821, 1), (2644518745313, 1), (119602499495503, 1)], hprime := hprime_9996, heq := rfl },
  { C := 3380195, D := 1824768, P := 2662070288953, Q := 2465610201600, lo := 544947, hi := 1089890, k := 16512338971765, N0 := 80969851663434931752722699968689124235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4173531961787, 1), (804511642954930655947, 1)], hprime := hprime_9997, heq := rfl },
  { C := 3380195, D := 1824768, P := 2661850333547, Q := 2465406478080, lo := 545039, hi := 1090074, k := 16508182269215, N0 := 80956471810663895123954333657224245985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (6373, 1), (13395814669, 1), (300178761856965737, 1)], hprime := hprime_9998, heq := rfl },
  { C := 3380195, D := 1824768, P := 2661670370033, Q := 2465239795200, lo := 545114, hi := 1090225, k := 16504781330765, N0 := 80945525480719524672578943960286701235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (47689093211531, 1), (67874674441989487, 1)], hprime := hprime_9999, heq := rfl }]
