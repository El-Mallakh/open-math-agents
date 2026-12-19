-- fac_part_29.lean (t387): gap-table entries 11600..11999 (400 entries).
-- hprime_11600.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_11600 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2509697857, 1), (1157370889733304297564677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2509697857
  · exact FacP25.primeP1157370889733304297564677

private theorem hprime_11601 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (533447, 1), (118530253, 1), (1481684347198113329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP5.primeP533447
  · exact FacP10.primeP118530253
  · exact FacP21.primeP1481684347198113329

private theorem hprime_11602 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1873, 1), (258868513792411, 1), (5988950357550803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1873
  · exact FacP18.primeP258868513792411
  · exact FacP19.primeP5988950357550803

private theorem hprime_11603 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (89, 1), (241, 1), (465791321, 1), (527477147826404891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP241
  · exact FacP11.primeP465791321
  · exact FacP21.primeP527477147826404891

private theorem hprime_11604 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (110573, 1), (620639, 1), (283969861670252333053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP3.primeP110573
  · exact FacP5.primeP620639
  · exact FacP23.primeP283969861670252333053

private theorem hprime_11605 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 2), (2399, 1), (41459550091699, 1), (78687165122329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2399
  · exact FacP17.primeP41459550091699
  · exact FacP17.primeP78687165122329

private theorem hprime_11606 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1493952179, 1), (1943519621735758613970391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1493952179
  · exact FacP25.primeP1943519621735758613970391

private theorem hprime_11607 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (40151, 1), (13492123, 1), (2130810553, 1), (2515179865031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP40151
  · exact FacP8.primeP13492123
  · exact FacP12.primeP2130810553
  · exact FacP16.primeP2515179865031

private theorem hprime_11608 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (20094548057, 1), (104550383464888547699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP13.primeP20094548057
  · exact FacP23.primeP104550383464888547699

private theorem hprime_11609 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (168589161285569, 1), (17219430963621718631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP168589161285569
  · exact FacP22.primeP17219430963621718631

private theorem hprime_11610 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2902399724165283573781874686583909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2902399724165283573781874686583909

private theorem hprime_11611 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (11257, 1), (934423597, 1), (1163271825144063361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP1.primeP11257
  · exact FacP11.primeP934423597
  · exact FacP21.primeP1163271825144063361

private theorem hprime_11612 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (987101, 1), (420026353259739524073886837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP987101
  · exact FacP27.primeP420026353259739524073886837

private theorem hprime_11613 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1049, 1), (2766333531308354435038791864911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1049
  · exact FacP29.primeP2766333531308354435038791864911

private theorem hprime_11614 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3313, 1), (79823, 1), (10972953259665650013765811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3313
  · exact FacP3.primeP79823
  · exact FacP26.primeP10972953259665650013765811

private theorem hprime_11615 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (31, 1), (53, 1), (461084144451803541848831206223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP28.primeP461084144451803541848831206223

private theorem hprime_11616 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (4526022646878853721456577816929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP641
  · exact FacP29.primeP4526022646878853721456577816929

private theorem hprime_11617 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (431, 1), (53322653, 1), (2575468745645057844737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP9.primeP53322653
  · exact FacP23.primeP2575468745645057844737

private theorem hprime_11618 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (11665057, 1), (61388527, 1), (89311357, 1), (161366053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP8.primeP11665057
  · exact FacP9.primeP61388527
  · exact FacP9.primeP89311357
  · exact FacP10.primeP161366053

private theorem hprime_11619 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (810040291, 1), (9971398431565569424831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP11.primeP810040291
  · exact FacP24.primeP9971398431565569424831

private theorem hprime_11620 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (3593, 1), (1017666955336851597885268141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP3593
  · exact FacP27.primeP1017666955336851597885268141

private theorem hprime_11621 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (409970744792897, 1), (1010282998320996391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP409970744792897
  · exact FacP21.primeP1010282998320996391

private theorem hprime_11622 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1148207561, 1), (45028838394422418434299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP1148207561
  · exact FacP24.primeP45028838394422418434299

private theorem hprime_11623 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (25913, 1), (48163, 1), (2322846961875178892640031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP25913
  · exact FacP2.primeP48163
  · exact FacP25.primeP2322846961875178892640031

private theorem hprime_11624 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5501, 1), (3692112349403, 1), (20388301943787229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5501
  · exact FacP16.primeP3692112349403
  · exact FacP20.primeP20388301943787229

private theorem hprime_11625 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (54690608826481974289873570721263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP54690608826481974289873570721263

private theorem hprime_11626 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (27689029, 1), (423788178029969705570803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP8.primeP27689029
  · exact FacP25.primeP423788178029969705570803

private theorem hprime_11627 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (26119607, 1), (38817719, 1), (2858345562489603133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP26119607
  · exact FacP9.primeP38817719
  · exact FacP21.primeP2858345562489603133

private theorem hprime_11628 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16057, 1), (20189662590577, 1), (8939162775603031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16057
  · exact FacP17.primeP20189662590577
  · exact FacP19.primeP8939162775603031

private theorem hprime_11629 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (1068166630549, 1), (6207255752520615043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP15.primeP1068166630549
  · exact FacP22.primeP6207255752520615043

private theorem hprime_11630 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (200231, 1), (14470206202980097311453800369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP200231
  · exact FacP27.primeP14470206202980097311453800369

private theorem hprime_11631 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (9625704323711625944165754654209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP9625704323711625944165754654209

private theorem hprime_11632 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (19, 1), (31, 1), (53, 1), (467, 1), (118914292121504961015242197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP26.primeP118914292121504961015242197

private theorem hprime_11633 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (149, 1), (157, 1), (24370972169, 1), (10833506802374293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP149
  · exact FacP0.primeP157
  · exact FacP13.primeP24370972169
  · exact FacP19.primeP10833506802374293

private theorem hprime_11634 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9770021, 1), (8706087979, 1), (34052894353608271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP9770021
  · exact FacP13.primeP8706087979
  · exact FacP20.primeP34052894353608271

private theorem hprime_11635 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2414129, 1), (1199595514280549923424639291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2414129
  · exact FacP27.primeP1199595514280549923424639291

private theorem hprime_11636 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1249, 1), (5059, 1), (5549119, 1), (82579813059258854291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1249
  · exact FacP0.primeP5059
  · exact FacP7.primeP5549119
  · exact FacP22.primeP82579813059258854291

private theorem hprime_11637 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (113, 1), (229, 1), (371627, 1), (5740435717, 1), (50576074979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP113
  · exact FacP0.primeP229
  · exact FacP4.primeP371627
  · exact FacP12.primeP5740435717
  · exact FacP14.primeP50576074979

private theorem hprime_11638 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (151, 1), (191, 1), (11497, 1), (130314327985671403273471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP151
  · exact FacP0.primeP191
  · exact FacP1.primeP11497
  · exact FacP25.primeP130314327985671403273471

private theorem hprime_11639 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (2963, 1), (1773112977377897014669278653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2963
  · exact FacP27.primeP1773112977377897014669278653

private theorem hprime_11640 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (32159, 1), (292307680516427, 1), (307932704407463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP32159
  · exact FacP18.primeP292307680516427
  · exact FacP18.primeP307932704407463

private theorem hprime_11641 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (3122890778354059, 1), (4704335201049443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP19.primeP3122890778354059
  · exact FacP19.primeP4704335201049443

private theorem hprime_11642 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (1033, 1), (3064156592033, 1), (8387941544459209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP1033
  · exact FacP16.primeP3064156592033
  · exact FacP19.primeP8387941544459209

private theorem hprime_11643 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (75006871, 1), (5511362069141710648871947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP75006871
  · exact FacP26.primeP5511362069141710648871947

private theorem hprime_11644 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (2003, 1), (1436411746500341153464369159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP0.primeP2003
  · exact FacP27.primeP1436411746500341153464369159

private theorem hprime_11645 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (378142211, 1), (655409288431, 1), (1667418600347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP378142211
  · exact FacP15.primeP655409288431
  · exact FacP15.primeP1667418600347

private theorem hprime_11646 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (38189, 1), (82576255807616002577696503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP2.primeP38189
  · exact FacP26.primeP82576255807616002577696503

private theorem hprime_11647 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (155325721, 1), (641917550935899012502751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP10.primeP155325721
  · exact FacP25.primeP641917550935899012502751

private theorem hprime_11648 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (8045230069, 1), (6780427436746831864237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP8045230069
  · exact FacP24.primeP6780427436746831864237

private theorem hprime_11649 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (80191, 1), (234589, 1), (6434911939, 1), (1837122492973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP80191
  · exact FacP4.primeP234589
  · exact FacP12.primeP6434911939
  · exact FacP16.primeP1837122492973

private theorem hprime_11650 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (53, 1), (61, 1), (397, 1), (983, 1), (1301, 1), (98989121031775672283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP397
  · exact FacP0.primeP983
  · exact FacP0.primeP1301
  · exact FacP23.primeP98989121031775672283

private theorem hprime_11651 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1602458387100090405741407163720259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1602458387100090405741407163720259

private theorem hprime_11652 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6553, 1), (25546809901, 1), (17264217608562073463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6553
  · exact FacP13.primeP25546809901
  · exact FacP22.primeP17264217608562073463

private theorem hprime_11653 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61813, 1), (10870490209, 1), (4300415352779885327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP61813
  · exact FacP13.primeP10870490209
  · exact FacP22.primeP4300415352779885327

private theorem hprime_11654 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (83, 1), (4801, 1), (54520121680752808716869251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP4801
  · exact FacP26.primeP54520121680752808716869251

private theorem hprime_11655 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (659, 1), (947, 1), (6658553701, 1), (2474111500882403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP0.primeP659
  · exact FacP0.primeP947
  · exact FacP12.primeP6658553701
  · exact FacP19.primeP2474111500882403

private theorem hprime_11656 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (503, 1), (661, 1), (1277, 1), (101912389, 1), (2302117206741409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP0.primeP661
  · exact FacP0.primeP1277
  · exact FacP9.primeP101912389
  · exact FacP19.primeP2302117206741409

private theorem hprime_11657 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5628402125880503, 1), (513148688213299753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP5628402125880503
  · exact FacP21.primeP513148688213299753

private theorem hprime_11658 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (771073, 1), (1115784265811, 1), (7476273271787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP5.primeP771073
  · exact FacP15.primeP1115784265811
  · exact FacP16.primeP7476273271787

private theorem hprime_11659 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (8724994739500293993130468450039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP29.primeP8724994739500293993130468450039

private theorem hprime_11660 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (4972001, 1), (82974150591525657843894377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4972001
  · exact FacP26.primeP82974150591525657843894377

private theorem hprime_11661 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (419, 1), (743, 1), (403305695049023020381231879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP0.primeP743
  · exact FacP27.primeP403305695049023020381231879

private theorem hprime_11662 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12497, 1), (154001, 1), (355424866883, 1), (4221500077309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12497
  · exact FacP3.primeP154001
  · exact FacP15.primeP355424866883
  · exact FacP16.primeP4221500077309

private theorem hprime_11663 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2502372938068609, 1), (1153925621066315971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2502372938068609
  · exact FacP21.primeP1153925621066315971

private theorem hprime_11664 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (151, 1), (50721308274848384482158532667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP28.primeP50721308274848384482158532667

private theorem hprime_11665 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (67, 1), (277, 1), (36277, 1), (99731705295315469983391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP277
  · exact FacP2.primeP36277
  · exact FacP24.primeP99731705295315469983391

private theorem hprime_11666 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (113, 1), (122453512373827, 1), (6730512108025819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP18.primeP122453512373827
  · exact FacP19.primeP6730512108025819

private theorem hprime_11667 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (281, 1), (503, 1), (13337, 1), (86389, 1), (527699, 1), (154805863117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP0.primeP503
  · exact FacP1.primeP13337
  · exact FacP3.primeP86389
  · exact FacP5.primeP527699
  · exact FacP14.primeP154805863117

private theorem hprime_11668 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (241, 1), (178713163636446196863472339937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP241
  · exact FacP28.primeP178713163636446196863472339937

private theorem hprime_11669 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (137335873, 1), (88481792887, 1), (33922771591637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP137335873
  · exact FacP14.primeP88481792887
  · exact FacP17.primeP33922771591637

private theorem hprime_11670 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6431911253, 1), (9068723737, 1), (49463489858969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP6431911253
  · exact FacP13.primeP9068723737
  · exact FacP17.primeP49463489858969

private theorem hprime_11671 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (109, 1), (1393059786936744422567849223409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP28.primeP1393059786936744422567849223409

private theorem hprime_11672 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (17070887940716680884415717679381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP17070887940716680884415717679381

private theorem hprime_11673 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (30059, 1), (891829, 1), (6190490731, 1), (17383631359099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP30059
  · exact FacP5.primeP891829
  · exact FacP12.primeP6190490731
  · exact FacP17.primeP17383631359099

private theorem hprime_11674 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14786142667, 1), (195088474828531984235527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP14786142667
  · exact FacP25.primeP195088474828531984235527

private theorem hprime_11675 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (8389, 1), (544911325954193958912861301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP0.primeP8389
  · exact FacP27.primeP544911325954193958912861301

private theorem hprime_11676 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8011, 1), (314173, 1), (1146010719083952985258063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8011
  · exact FacP4.primeP314173
  · exact FacP25.primeP1146010719083952985258063

private theorem hprime_11677 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (67, 1), (12483953, 1), (700515847, 1), (15239429122439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP8.primeP12483953
  · exact FacP11.primeP700515847
  · exact FacP17.primeP15239429122439

private theorem hprime_11678 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (72551, 1), (776562719, 1), (51189642117723789181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP72551
  · exact FacP11.primeP776562719
  · exact FacP22.primeP51189642117723789181

private theorem hprime_11679 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 2), (41, 1), (53, 1), (4918896193318326014541195007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP27.primeP4918896193318326014541195007

private theorem hprime_11680 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (8377, 1), (11953, 1), (2155003, 1), (4015741, 1), (255944562581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8377
  · exact FacP1.primeP11953
  · exact FacP6.primeP2155003
  · exact FacP7.primeP4015741
  · exact FacP15.primeP255944562581

private theorem hprime_11681 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (149, 1), (1526381, 1), (408878227769896327155731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP6.primeP1526381
  · exact FacP25.primeP408878227769896327155731

private theorem hprime_11682 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107773, 1), (25337212775909, 1), (1055654992077977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP107773
  · exact FacP17.primeP25337212775909
  · exact FacP18.primeP1055654992077977

private theorem hprime_11683 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (8731, 1), (1626386455701300516998552263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP8731
  · exact FacP27.primeP1626386455701300516998552263

private theorem hprime_11684 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (21690089, 1), (4024655081, 1), (87114648541199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP8.primeP21690089
  · exact FacP12.primeP4024655081
  · exact FacP17.primeP87114648541199

private theorem hprime_11685 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1709, 1), (21798764502871, 1), (77361579975199381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1709
  · exact FacP17.primeP21798764502871
  · exact FacP20.primeP77361579975199381

private theorem hprime_11686 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5880237205057531, 1), (490034842526440219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP5880237205057531
  · exact FacP21.primeP490034842526440219

private theorem hprime_11687 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1223, 1), (2355764980625522417778660849833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1223
  · exact FacP28.primeP2355764980625522417778660849833

private theorem hprime_11688 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (92937220850543673169064986684619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP92937220850543673169064986684619

private theorem hprime_11689 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (151, 1), (74311, 1), (2157547044372110832518951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP3.primeP74311
  · exact FacP25.primeP2157547044372110832518951

private theorem hprime_11690 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2880399737016011412620827514684809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2880399737016011412620827514684809

private theorem hprime_11691 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (555053, 1), (15593551, 1), (534464933, 1), (4123538711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP5.primeP555053
  · exact FacP8.primeP15593551
  · exact FacP11.primeP534464933
  · exact FacP12.primeP4123538711

private theorem hprime_11692 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (21157, 1), (85996790993, 1), (880515675112122239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP21157
  · exact FacP14.primeP85996790993
  · exact FacP21.primeP880515675112122239

private theorem hprime_11693 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (3643599514469, 1), (34369495580096434057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP16.primeP3643599514469
  · exact FacP22.primeP34369495580096434057

private theorem hprime_11694 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (31231, 1), (1403841119, 1), (65690051575214902051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP31231
  · exact FacP11.primeP1403841119
  · exact FacP22.primeP65690051575214902051

private theorem hprime_11695 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (194035969, 1), (840745663, 1), (17651396843603947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP194035969
  · exact FacP11.primeP840745663
  · exact FacP20.primeP17651396843603947

private theorem hprime_11696 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (80449, 1), (444833, 1), (3274333, 1), (1953104339169667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP80449
  · exact FacP5.primeP444833
  · exact FacP7.primeP3274333
  · exact FacP19.primeP1953104339169667

private theorem hprime_11697 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (439, 1), (34499, 1), (1359756118771, 1), (8224638288707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP2.primeP34499
  · exact FacP15.primeP1359756118771
  · exact FacP16.primeP8224638288707

private theorem hprime_11698 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (419, 1), (53917, 1), (26994216461, 1), (24717905517133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP419
  · exact FacP2.primeP53917
  · exact FacP13.primeP26994216461
  · exact FacP17.primeP24717905517133

private theorem hprime_11699 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (272453, 1), (512923437797, 1), (26997491486333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP4.primeP272453
  · exact FacP15.primeP512923437797
  · exact FacP17.primeP26997491486333

private theorem hprime_11700 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (73276057, 1), (1267144156759666515168077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP9.primeP73276057
  · exact FacP25.primeP1267144156759666515168077

private theorem hprime_11701 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (131405413, 1), (1125229099133, 1), (1497401124467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP131405413
  · exact FacP15.primeP1125229099133
  · exact FacP15.primeP1497401124467

private theorem hprime_11702 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (411145362586349005437537094514077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP411145362586349005437537094514077

private theorem hprime_11703 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (425609, 1), (19605419, 1), (276273961, 1), (1248416509619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP425609
  · exact FacP8.primeP19605419
  · exact FacP10.primeP276273961
  · exact FacP15.primeP1248416509619

private theorem hprime_11704 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (383, 1), (2221, 1), (4072751, 1), (9127829544802938443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP0.primeP2221
  · exact FacP7.primeP4072751
  · exact FacP22.primeP9127829544802938443

private theorem hprime_11705 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3137, 1), (3391, 1), (13339, 1), (20276544744290842648393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3137
  · exact FacP0.primeP3391
  · exact FacP1.primeP13339
  · exact FacP24.primeP20276544744290842648393

private theorem hprime_11706 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (23, 1), (53, 1), (940515501507268732832521739171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP28.primeP940515501507268732832521739171

private theorem hprime_11707 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (223, 1), (238393356088962938790531683173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP223
  · exact FacP28.primeP238393356088962938790531683173

private theorem hprime_11708 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (4129, 1), (613563229, 1), (7619899242759841571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP4129
  · exact FacP11.primeP613563229
  · exact FacP22.primeP7619899242759841571

private theorem hprime_11709 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (92757944645060885647544877829489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP92757944645060885647544877829489

private theorem hprime_11710 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (1657, 1), (42169, 1), (43500106834256093135249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1657
  · exact FacP2.primeP42169
  · exact FacP24.primeP43500106834256093135249

private theorem hprime_11711 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (43, 1), (53, 1), (911, 1), (2530962312053177678100806467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP911
  · exact FacP27.primeP2530962312053177678100806467

private theorem hprime_11712 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (161238894443899, 1), (38015205835823369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP18.primeP161238894443899
  · exact FacP20.primeP38015205835823369

private theorem hprime_11713 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2874516094663880313833685144757789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2874516094663880313833685144757789

private theorem hprime_11714 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3697, 1), (777450925414872998798227082737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3697
  · exact FacP28.primeP777450925414872998798227082737

private theorem hprime_11715 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (907, 1), (5522899, 1), (81965077116764349479509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP907
  · exact FacP7.primeP5522899
  · exact FacP24.primeP81965077116764349479509

private theorem hprime_11716 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (71551, 1), (341681, 1), (409575039112961355437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP3.primeP71551
  · exact FacP4.primeP341681
  · exact FacP23.primeP409575039112961355437

private theorem hprime_11717 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11864196893075389, 1), (242202325055672551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP11864196893075389
  · exact FacP20.primeP242202325055672551

private theorem hprime_11718 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (5281, 1), (11003, 1), (50599, 1), (2707280059852814317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP5281
  · exact FacP1.primeP11003
  · exact FacP2.primeP50599
  · exact FacP21.primeP2707280059852814317

private theorem hprime_11719 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (220987396833357309613661142382153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP220987396833357309613661142382153

private theorem hprime_11720 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (599, 1), (1553, 1), (19668471293886569785170571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP599
  · exact FacP0.primeP1553
  · exact FacP26.primeP19668471293886569785170571

private theorem hprime_11721 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18251, 1), (157384047537187625517230703089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP18251
  · exact FacP28.primeP157384047537187625517230703089

private theorem hprime_11722 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (875659, 1), (476570713, 1), (20421355537910141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP5.primeP875659
  · exact FacP11.primeP476570713
  · exact FacP20.primeP20421355537910141

private theorem hprime_11723 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (6427, 1), (27031, 1), (403188795443318787628727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP6427
  · exact FacP1.primeP27031
  · exact FacP25.primeP403188795443318787628727

private theorem hprime_11724 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (6211, 1), (24334724253352991258959327021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP6211
  · exact FacP28.primeP24334724253352991258959327021

private theorem hprime_11725 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229519, 1), (13854851, 1), (902937232496299161911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP229519
  · exact FacP8.primeP13854851
  · exact FacP23.primeP902937232496299161911

private theorem hprime_11726 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (31, 1), (53, 1), (8015989, 1), (56917006881084843442517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP7.primeP8015989
  · exact FacP24.primeP56917006881084843442517

private theorem hprime_11727 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5521, 1), (120929, 1), (970069, 1), (4432796971946747809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5521
  · exact FacP3.primeP120929
  · exact FacP5.primeP970069
  · exact FacP22.primeP4432796971946747809

private theorem hprime_11728 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (21585189566601690347255471765723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP21585189566601690347255471765723

private theorem hprime_11729 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (337, 1), (1066693, 1), (347196266060884521108263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP6.primeP1066693
  · exact FacP25.primeP347196266060884521108263

private theorem hprime_11730 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1027471, 1), (2793711053944279491019077529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1027471
  · exact FacP27.primeP2793711053944279491019077529

private theorem hprime_11731 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1637, 1), (4508133809, 1), (388916336083445299373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1637
  · exact FacP12.primeP4508133809
  · exact FacP23.primeP388916336083445299373

private theorem hprime_11732 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2869990721843685886299009924077459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2869990721843685886299009924077459

private theorem hprime_11733 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (471792989845787, 1), (99710918514957677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP18.primeP471792989845787
  · exact FacP20.primeP99710918514957677

private theorem hprime_11734 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 3), (43, 1), (53, 1), (1085681, 1), (1453339, 1), (35746880719554479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP6.primeP1085681
  · exact FacP6.primeP1453339
  · exact FacP20.primeP35746880719554479

private theorem hprime_11735 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9209, 1), (44201, 1), (287857, 1), (5473001, 1), (4474109084503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9209
  · exact FacP2.primeP44201
  · exact FacP4.primeP287857
  · exact FacP7.primeP5473001
  · exact FacP16.primeP4474109084503

private theorem hprime_11736 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (659, 1), (8543, 1), (12853, 1), (345164933887455612629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP659
  · exact FacP0.primeP8543
  · exact FacP1.primeP12853
  · exact FacP23.primeP345164933887455612629

private theorem hprime_11737 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (63977, 1), (303143, 1), (79853639, 1), (1852473656361941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP63977
  · exact FacP4.primeP303143
  · exact FacP9.primeP79853639
  · exact FacP19.primeP1852473656361941

private theorem hprime_11738 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 2), (113, 1), (504617640811, 1), (135611440175190563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP15.primeP504617640811
  · exact FacP20.primeP135611440175190563

private theorem hprime_11739 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2868358730596933409725323859883509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2868358730596933409725323859883509

private theorem hprime_11740 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (2659, 1), (3734329, 1), (22660956113, 1), (55654992347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP2659
  · exact FacP7.primeP3734329
  · exact FacP13.primeP22660956113
  · exact FacP14.primeP55654992347

private theorem hprime_11741 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (19081, 1), (126859, 1), (15245499708853535091037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP19081
  · exact FacP3.primeP126859
  · exact FacP24.primeP15245499708853535091037

private theorem hprime_11742 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1019, 1), (401968304940227879628335330633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1019
  · exact FacP28.primeP401968304940227879628335330633

private theorem hprime_11743 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (233, 1), (2309, 1), (6765785280827, 1), (97386858095677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP233
  · exact FacP0.primeP2309
  · exact FacP16.primeP6765785280827
  · exact FacP17.primeP97386858095677

private theorem hprime_11744 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (150893, 1), (54746012763816060249301979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP3.primeP150893
  · exact FacP26.primeP54746012763816060249301979

private theorem hprime_11745 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (887, 1), (122527, 1), (265314083, 1), (3427805388921673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP887
  · exact FacP3.primeP122527
  · exact FacP10.primeP265314083
  · exact FacP19.primeP3427805388921673

private theorem hprime_11746 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3257, 1), (6679, 1), (19051, 1), (673351229, 1), (10269837298297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3257
  · exact FacP0.primeP6679
  · exact FacP1.primeP19051
  · exact FacP11.primeP673351229
  · exact FacP16.primeP10269837298297

private theorem hprime_11747 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15942907, 1), (35685598589, 1), (5036983339608533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP15942907
  · exact FacP13.primeP35685598589
  · exact FacP19.primeP5036983339608533

private theorem hprime_11748 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2865655309824458030387328658723889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2865655309824458030387328658723889

private theorem hprime_11749 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (177660064242071, 1), (1240728216801984983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP177660064242071
  · exact FacP21.primeP1240728216801984983

private theorem hprime_11750 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (157, 1), (37811, 1), (20985278459023721341503479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP2.primeP37811
  · exact FacP26.primeP20985278459023721341503479

private theorem hprime_11751 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1549, 1), (2633, 1), (4000260683, 1), (175586904951798799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1549
  · exact FacP0.primeP2633
  · exact FacP12.primeP4000260683
  · exact FacP20.primeP175586904951798799

private theorem hprime_11752 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (8659051, 1), (891146104291, 1), (1321828404497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP8.primeP8659051
  · exact FacP15.primeP891146104291
  · exact FacP15.primeP1321828404497

private theorem hprime_11753 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (733339, 1), (146179963, 1), (26716779554321611627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP733339
  · exact FacP10.primeP146179963
  · exact FacP22.primeP26716779554321611627

private theorem hprime_11754 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (701, 1), (797, 1), (10781, 1), (67926032242994159876611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP0.primeP797
  · exact FacP1.primeP10781
  · exact FacP24.primeP67926032242994159876611

private theorem hprime_11755 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (311, 1), (166013, 1), (633013, 1), (354749899341395143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP4.primeP166013
  · exact FacP5.primeP633013
  · exact FacP21.primeP354749899341395143

private theorem hprime_11756 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (3967, 1), (44111, 1), (527905865791155941028547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP3967
  · exact FacP2.primeP44111
  · exact FacP25.primeP527905865791155941028547

private theorem hprime_11757 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (195887, 1), (2088176053159978553643512021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP195887
  · exact FacP27.primeP2088176053159978553643512021

private theorem hprime_11758 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2203, 1), (10036889, 1), (129477277584207680709377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2203
  · exact FacP8.primeP10036889
  · exact FacP25.primeP129477277584207680709377

private theorem hprime_11759 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (1004537, 1), (19205738796020391770330779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP5.primeP1004537
  · exact FacP26.primeP19205738796020391770330779

private theorem hprime_11760 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1901, 1), (461309, 1), (3264305059868089178451871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1901
  · exact FacP5.primeP461309
  · exact FacP25.primeP3264305059868089178451871

private theorem hprime_11761 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (863, 1), (8739820217, 1), (1075151627203137403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP0.primeP863
  · exact FacP13.primeP8739820217
  · exact FacP21.primeP1075151627203137403

private theorem hprime_11762 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (35279, 1), (823489, 1), (445751120949936463339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP2.primeP35279
  · exact FacP5.primeP823489
  · exact FacP23.primeP445751120949936463339

private theorem hprime_11763 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (131, 1), (263759, 1), (811439371, 1), (2373245109811997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP4.primeP263759
  · exact FacP11.primeP811439371
  · exact FacP19.primeP2373245109811997

private theorem hprime_11764 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (4478899, 1), (7895233421, 1), (372845175967213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP7.primeP4478899
  · exact FacP12.primeP7895233421
  · exact FacP18.primeP372845175967213

private theorem hprime_11765 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10177, 1), (50263, 1), (5592602031637598330221889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10177
  · exact FacP2.primeP50263
  · exact FacP26.primeP5592602031637598330221889

private theorem hprime_11766 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (97666972318129, 1), (29288151436404679691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP97666972318129
  · exact FacP22.primeP29288151436404679691

private theorem hprime_11767 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (13831, 1), (139297, 1), (2552581, 1), (1179768194818139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP13831
  · exact FacP3.primeP139297
  · exact FacP6.primeP2552581
  · exact FacP19.primeP1179768194818139

private theorem hprime_11768 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (6121721, 1), (6221868181, 1), (689163918630899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP7.primeP6121721
  · exact FacP12.primeP6221868181
  · exact FacP18.primeP689163918630899

private theorem hprime_11769 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (5112755219993, 1), (29443448306587232077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP16.primeP5112755219993
  · exact FacP22.primeP29443448306587232077

private theorem hprime_11770 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1307, 1), (20807879, 1), (34914438733, 1), (430298230223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1307
  · exact FacP8.primeP20807879
  · exact FacP13.primeP34914438733
  · exact FacP15.primeP430298230223

private theorem hprime_11771 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (24137, 1), (552659, 1), (214373897614745320341173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP24137
  · exact FacP5.primeP552659
  · exact FacP25.primeP214373897614745320341173

private theorem hprime_11772 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (167, 1), (419, 1), (2417, 1), (994585757961356373857287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP419
  · exact FacP0.primeP2417
  · exact FacP25.primeP994585757961356373857287

private theorem hprime_11773 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (367, 1), (4880279, 1), (2371251131, 1), (21718011679943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP7.primeP4880279
  · exact FacP12.primeP2371251131
  · exact FacP17.primeP21718011679943

private theorem hprime_11774 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6151, 1), (28211, 1), (16474294618978468218436019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6151
  · exact FacP1.primeP28211
  · exact FacP26.primeP16474294618978468218436019

private theorem hprime_11775 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (55624006331, 1), (213247848005497388959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP14.primeP55624006331
  · exact FacP23.primeP213247848005497388959

private theorem hprime_11776 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (30661, 1), (700955833383906882895586203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP2.primeP30661
  · exact FacP27.primeP700955833383906882895586203

private theorem hprime_11777 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (9309505054857827137218470919187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP29.primeP9309505054857827137218470919187

private theorem hprime_11778 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (349893281, 1), (1738427659, 1), (361393124677357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP349893281
  · exact FacP11.primeP1738427659
  · exact FacP18.primeP361393124677357

private theorem hprime_11779 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (397, 1), (11318642389, 1), (1094508466409246093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP397
  · exact FacP13.primeP11318642389
  · exact FacP21.primeP1094508466409246093

private theorem hprime_11780 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1972441, 1), (47541029, 1), (135180517, 1), (225416825143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1972441
  · exact FacP9.primeP47541029
  · exact FacP10.primeP135180517
  · exact FacP14.primeP225416825143

private theorem hprime_11781 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4099, 1), (50823041, 1), (144666229, 1), (94808240420599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4099
  · exact FacP9.primeP50823041
  · exact FacP10.primeP144666229
  · exact FacP17.primeP94808240420599

private theorem hprime_11782 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2856622095022664685752403457652509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2856622095022664685752403457652509

private theorem hprime_11783 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (69672574853695018734373529546779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP29.primeP69672574853695018734373529546779

private theorem hprime_11784 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (31, 1), (53, 1), (1117, 1), (700129, 1), (1294783762204421454703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1117
  · exact FacP5.primeP700129
  · exact FacP23.primeP1294783762204421454703

private theorem hprime_11785 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1019731, 1), (189948246253, 1), (14744354800388113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1019731
  · exact FacP14.primeP189948246253
  · exact FacP19.primeP14744354800388113

private theorem hprime_11786 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (4980413889457, 1), (44109366557424358529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP4980413889457
  · exact FacP22.primeP44109366557424358529

private theorem hprime_11787 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10711, 1), (121963, 1), (2185659197641288250530213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10711
  · exact FacP3.primeP121963
  · exact FacP25.primeP2185659197641288250530213

private theorem hprime_11788 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (57349, 1), (380033771578272800478572861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP2.primeP57349
  · exact FacP27.primeP380033771578272800478572861

private theorem hprime_11789 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (149, 1), (2179, 1), (15749589098839, 1), (19252511276689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP2179
  · exact FacP17.primeP15749589098839
  · exact FacP17.primeP19252511276689

private theorem hprime_11790 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (337, 1), (499, 1), (5939, 1), (150450509369989623113233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP0.primeP499
  · exact FacP0.primeP5939
  · exact FacP25.primeP150450509369989623113233

private theorem hprime_11791 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2633, 1), (33119, 1), (867679, 1), (37729638788883718373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2633
  · exact FacP2.primeP33119
  · exact FacP5.primeP867679
  · exact FacP22.primeP37729638788883718373

private theorem hprime_11792 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (49123, 1), (4844233, 1), (14733674093, 1), (814153676047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP49123
  · exact FacP7.primeP4844233
  · exact FacP13.primeP14733674093
  · exact FacP15.primeP814153676047

private theorem hprime_11793 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (24160999, 1), (1836166513, 1), (64330286545436207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP24160999
  · exact FacP12.primeP1836166513
  · exact FacP20.primeP64330286545436207

private theorem hprime_11794 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (18743, 1), (91951, 1), (27471709, 1), (21847177766023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP1.primeP18743
  · exact FacP3.primeP91951
  · exact FacP8.primeP27471709
  · exact FacP17.primeP21847177766023

private theorem hprime_11795 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6280517, 1), (34645704683, 1), (13115245087069949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6280517
  · exact FacP13.primeP34645704683
  · exact FacP19.primeP13115245087069949

private theorem hprime_11796 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3256054049, 1), (876212175916702167510641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3256054049
  · exact FacP25.primeP876212175916702167510641

private theorem hprime_11797 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (6680505266057644554318707987557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP6680505266057644554318707987557

private theorem hprime_11798 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (170639333, 1), (72998759501817841563637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP10.primeP170639333
  · exact FacP24.primeP72998759501817841563637

private theorem hprime_11799 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (191, 1), (354987813307, 1), (59002787588728619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP15.primeP354987813307
  · exact FacP20.primeP59002787588728619

private theorem hprime_11800 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1307, 1), (1381, 1), (3912018004387, 1), (403947200843471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1307
  · exact FacP0.primeP1381
  · exact FacP16.primeP3912018004387
  · exact FacP18.primeP403947200843471

private theorem hprime_11801 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (468961897, 1), (10550178677, 1), (2539263516103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP11.primeP468961897
  · exact FacP13.primeP10550178677
  · exact FacP16.primeP2539263516103

private theorem hprime_11802 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (159457, 1), (24070070469359258240423909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP3.primeP159457
  · exact FacP26.primeP24070070469359258240423909

private theorem hprime_11803 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (105983, 1), (217749767, 1), (3984725424389739329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP3.primeP105983
  · exact FacP10.primeP217749767
  · exact FacP21.primeP3984725424389739329

private theorem hprime_11804 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1924167552259, 1), (211616411990961646553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP1924167552259
  · exact FacP23.primeP211616411990961646553

private theorem hprime_11805 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (4283, 1), (37693, 1), (2185973, 1), (71473342859840939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP4283
  · exact FacP2.primeP37693
  · exact FacP6.primeP2185973
  · exact FacP20.primeP71473342859840939

private theorem hprime_11806 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (569, 1), (74752428606723828425579912093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP569
  · exact FacP28.primeP74752428606723828425579912093

private theorem hprime_11807 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3313, 1), (45269845373883170743326134237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP3313
  · exact FacP28.primeP45269845373883170743326134237

private theorem hprime_11808 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (131, 1), (2683, 1), (1366837489, 1), (9520168984216469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP131
  · exact FacP0.primeP2683
  · exact FacP11.primeP1366837489
  · exact FacP19.primeP9520168984216469

private theorem hprime_11809 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2849089820691359723082526893110089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2849089820691359723082526893110089

private theorem hprime_11810 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (971, 1), (2953, 1), (993562365281417656492215403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP971
  · exact FacP0.primeP2953
  · exact FacP27.primeP993562365281417656492215403

private theorem hprime_11811 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (659, 1), (430250323, 1), (520856521, 1), (665182660993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP659
  · exact FacP11.primeP430250323
  · exact FacP11.primeP520856521
  · exact FacP15.primeP665182660993

private theorem hprime_11812 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (406953093223108971035966102977177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP406953093223108971035966102977177

private theorem hprime_11813 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (17, 1), (53, 1), (103049, 1), (33174535382295040489374517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP3.primeP103049
  · exact FacP26.primeP33174535382295040489374517

private theorem hprime_11814 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (1283, 1), (4259289398292189743657835713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP0.primeP1283
  · exact FacP27.primeP4259289398292189743657835713

private theorem hprime_11815 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3196649, 1), (46873968059625378262740439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP7.primeP3196649
  · exact FacP26.primeP46873968059625378262740439

private theorem hprime_11816 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (379, 1), (941, 1), (255803, 1), (20406611, 1), (52730604662083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP0.primeP941
  · exact FacP4.primeP255803
  · exact FacP8.primeP20406611
  · exact FacP17.primeP52730604662083

private theorem hprime_11817 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (2969, 1), (283769, 1), (259920489858551189970923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2969
  · exact FacP4.primeP283769
  · exact FacP25.primeP259920489858551189970923

private theorem hprime_11818 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4943, 1), (1675447, 1), (343684358106902317694009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4943
  · exact FacP6.primeP1675447
  · exact FacP25.primeP343684358106902317694009

private theorem hprime_11819 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (303929704190543, 1), (112814793640342531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP18.primeP303929704190543
  · exact FacP20.primeP112814793640342531

private theorem hprime_11820 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (91703, 1), (53730040573999, 1), (577576472828437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP91703
  · exact FacP17.primeP53730040573999
  · exact FacP18.primeP577576472828437

private theorem hprime_11821 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1818243744641, 1), (6308981458917533708993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP16.primeP1818243744641
  · exact FacP24.primeP6308981458917533708993

private theorem hprime_11822 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1123, 1), (335729, 1), (88142566961, 1), (5036502098021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1123
  · exact FacP4.primeP335729
  · exact FacP14.primeP88142566961
  · exact FacP16.primeP5036502098021

private theorem hprime_11823 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (25991957, 1), (709472353, 1), (154271930598088879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP25991957
  · exact FacP11.primeP709472353
  · exact FacP20.primeP154271930598088879

private theorem hprime_11824 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (1051, 1), (106109, 1), (125659757973515833630267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1051
  · exact FacP3.primeP106109
  · exact FacP25.primeP125659757973515833630267

private theorem hprime_11825 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1283, 1), (18401473, 1), (91499081, 1), (1316766252283441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1283
  · exact FacP8.primeP18401473
  · exact FacP9.primeP91499081
  · exact FacP19.primeP1316766252283441

private theorem hprime_11826 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (193, 1), (307, 1), (277897, 1), (327718594327702990831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP0.primeP307
  · exact FacP4.primeP277897
  · exact FacP23.primeP327718594327702990831

private theorem hprime_11827 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4219, 1), (29567, 1), (6578575961, 1), (3465144043419953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4219
  · exact FacP2.primeP29567
  · exact FacP12.primeP6578575961
  · exact FacP19.primeP3465144043419953

private theorem hprime_11828 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (191, 1), (919, 1), (522570899328313075599104111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP919
  · exact FacP27.primeP522570899328313075599104111

private theorem hprime_11829 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (2191033721, 1), (1804914244441542554941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP719
  · exact FacP12.primeP2191033721
  · exact FacP23.primeP1804914244441542554941

private theorem hprime_11830 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (894997, 1), (970877, 1), (33191707, 1), (3107158964249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP5.primeP894997
  · exact FacP5.primeP970877
  · exact FacP9.primeP33191707
  · exact FacP16.primeP3107158964249

private theorem hprime_11831 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (17862281, 1), (881400803, 1), (532236373910453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP8.primeP17862281
  · exact FacP11.primeP881400803
  · exact FacP18.primeP532236373910453

private theorem hprime_11832 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (502961, 1), (48019243, 1), (5117582999774534621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP5.primeP502961
  · exact FacP9.primeP48019243
  · exact FacP22.primeP5117582999774534621

private theorem hprime_11833 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (402854983, 1), (1007752182150357414516289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP402854983
  · exact FacP25.primeP1007752182150357414516289

private theorem hprime_11834 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (14737, 1), (21523, 1), (1279796605826550880197887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP14737
  · exact FacP1.primeP21523
  · exact FacP25.primeP1279796605826550880197887

private theorem hprime_11835 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (1901, 1), (3331, 1), (5041850252135937133322521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP1901
  · exact FacP0.primeP3331
  · exact FacP26.primeP5041850252135937133322521

private theorem hprime_11836 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (405792386531205640114619473736927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP405792386531205640114619473736927

private theorem hprime_11837 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (2713, 1), (15626551629503770890374709679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP2713
  · exact FacP27.primeP15626551629503770890374709679

private theorem hprime_11838 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3905177, 1), (85940347, 1), (4768503456115095161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3905177
  · exact FacP9.primeP85940347
  · exact FacP22.primeP4768503456115095161

private theorem hprime_11839 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2840268341849384936933870258544989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2840268341849384936933870258544989

private theorem hprime_11840 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (491, 1), (503, 1), (1826197, 1), (6226609, 1), (2346339447391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP0.primeP491
  · exact FacP0.primeP503
  · exact FacP6.primeP1826197
  · exact FacP7.primeP6226609
  · exact FacP16.primeP2346339447391

private theorem hprime_11841 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 2), (53, 1), (1123821611096870306986768261267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP28.primeP1123821611096870306986768261267

private theorem hprime_11842 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2839618879199455302856569160350289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2839618879199455302856569160350289

private theorem hprime_11843 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (23, 1), (53, 1), (13217, 1), (2478473, 1), (554247049, 1), (74724541747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP13217
  · exact FacP6.primeP2478473
  · exact FacP11.primeP554247049
  · exact FacP14.primeP74724541747

private theorem hprime_11844 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (43, 2), (53, 1), (83, 1), (9355186242713, 1), (63792124557859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP16.primeP9355186242713
  · exact FacP17.primeP63792124557859

private theorem hprime_11845 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1005407317, 1), (4279940633, 1), (659795455474849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1005407317
  · exact FacP12.primeP4279940633
  · exact FacP18.primeP659795455474849

private theorem hprime_11846 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (47367329, 1), (304249444446652840414693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP9.primeP47367329
  · exact FacP25.primeP304249444446652840414693

private theorem hprime_11847 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (257, 1), (439, 1), (27481, 1), (39804461880384637310041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP0.primeP439
  · exact FacP1.primeP27481
  · exact FacP24.primeP39804461880384637310041

private theorem hprime_11848 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (148313987, 1), (19134424588547536092456757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP148313987
  · exact FacP26.primeP19134424588547536092456757

private theorem hprime_11849 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (31, 1), (53, 1), (1677197, 1), (49093114771, 1), (6578443717873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP6.primeP1677197
  · exact FacP14.primeP49093114771
  · exact FacP16.primeP6578443717873

private theorem hprime_11850 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (331, 1), (36306799646981, 1), (12425921152896071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP17.primeP36306799646981
  · exact FacP19.primeP12425921152896071

private theorem hprime_11851 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13894917623, 1), (204183614584602481250483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP13894917623
  · exact FacP25.primeP204183614584602481250483

private theorem hprime_11852 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (13669, 1), (29649733025651090826359793373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP13669
  · exact FacP28.primeP29649733025651090826359793373

private theorem hprime_11853 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 2), (53, 1), (1402200124959812419403466414983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP28.primeP1402200124959812419403466414983

private theorem hprime_11854 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (6490555331544525094740451785697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP6490555331544525094740451785697

private theorem hprime_11855 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (152190953347, 1), (18635410431266867783137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP152190953347
  · exact FacP24.primeP18635410431266867783137

private theorem hprime_11856 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (83143325779321, 1), (2623787500508993183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP83143325779321
  · exact FacP21.primeP2623787500508993183

private theorem hprime_11857 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (277, 1), (1940881, 1), (753494506020437039720021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP6.primeP1940881
  · exact FacP25.primeP753494506020437039720021

private theorem hprime_11858 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (46484993399722689684031047040519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP46484993399722689684031047040519

private theorem hprime_11859 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (599, 1), (130639777, 1), (4527152779, 1), (17136985351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP0.primeP599
  · exact FacP10.primeP130639777
  · exact FacP12.primeP4527152779
  · exact FacP13.primeP17136985351

private theorem hprime_11860 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2617, 1), (499730939, 1), (69931034872105728403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP2617
  · exact FacP11.primeP499730939
  · exact FacP22.primeP69931034872105728403

private theorem hprime_11861 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (109, 1), (197, 1), (2161, 1), (174067, 1), (111985554432575231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP109
  · exact FacP0.primeP197
  · exact FacP0.primeP2161
  · exact FacP4.primeP174067
  · exact FacP20.primeP111985554432575231

private theorem hprime_11862 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 2), (221980749998845105352043119131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP28.primeP221980749998845105352043119131

private theorem hprime_11863 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9049, 1), (86869, 1), (401411, 1), (8982772909550796199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9049
  · exact FacP3.primeP86869
  · exact FacP5.primeP401411
  · exact FacP22.primeP8982772909550796199

private theorem hprime_11864 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (691, 1), (1789, 1), (19993, 1), (76801, 1), (2877373, 1), (6252351893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP691
  · exact FacP0.primeP1789
  · exact FacP1.primeP19993
  · exact FacP3.primeP76801
  · exact FacP7.primeP2877373
  · exact FacP12.primeP6252351893

private theorem hprime_11865 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (4147799, 1), (100623409, 1), (234145848187260101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP7.primeP4147799
  · exact FacP9.primeP100623409
  · exact FacP20.primeP234145848187260101

private theorem hprime_11866 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (367, 1), (1871, 1), (38567433958608176589637141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP367
  · exact FacP0.primeP1871
  · exact FacP26.primeP38567433958608176589637141

private theorem hprime_11867 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (9077170248439177, 1), (18362155681210001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP19.primeP9077170248439177
  · exact FacP20.primeP18362155681210001

private theorem hprime_11868 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9134717, 1), (310169836474436182420328917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP9134717
  · exact FacP27.primeP310169836474436182420328917

private theorem hprime_11869 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (89, 1), (868891, 1), (1592906223779377815163367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP5.primeP868891
  · exact FacP25.primeP1592906223779377815163367

private theorem hprime_11870 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (191, 1), (359, 1), (1091, 1), (2551, 1), (10937, 1), (15249839888950847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP191
  · exact FacP0.primeP359
  · exact FacP0.primeP1091
  · exact FacP0.primeP2551
  · exact FacP1.primeP10937
  · exact FacP19.primeP15249839888950847

private theorem hprime_11871 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (5985270167, 1), (8867931571, 1), (27467322439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP12.primeP5985270167
  · exact FacP13.primeP8867931571
  · exact FacP13.primeP27467322439

private theorem hprime_11872 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2832479691364890797304917628488909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2832479691364890797304917628488909

private theorem hprime_11873 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (571, 1), (937, 1), (227207, 1), (3094023397, 1), (579270139171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP0.primeP937
  · exact FacP4.primeP227207
  · exact FacP12.primeP3094023397
  · exact FacP15.primeP579270139171

private theorem hprime_11874 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (907, 1), (10597, 1), (554260423, 1), (590000904309617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP907
  · exact FacP1.primeP10597
  · exact FacP11.primeP554260423
  · exact FacP18.primeP590000904309617

private theorem hprime_11875 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (701, 1), (10928137470119, 1), (369606194583514261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP16.primeP10928137470119
  · exact FacP21.primeP369606194583514261

private theorem hprime_11876 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (131, 1), (481879, 1), (2360428102734470765776639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP5.primeP481879
  · exact FacP25.primeP2360428102734470765776639

private theorem hprime_11877 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (227, 1), (17480077, 1), (3287623746793952690923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP8.primeP17480077
  · exact FacP24.primeP3287623746793952690923

private theorem hprime_11878 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (6131, 1), (222823, 1), (9909106633, 1), (6745093644161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP6131
  · exact FacP4.primeP222823
  · exact FacP13.primeP9909106633
  · exact FacP16.primeP6745093644161

private theorem hprime_11879 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (4651, 1), (16843, 1), (58370128758082702155977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP619
  · exact FacP0.primeP4651
  · exact FacP1.primeP16843
  · exact FacP24.primeP58370128758082702155977

private theorem hprime_11880 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6975329, 1), (554916449, 1), (731195441055325229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6975329
  · exact FacP11.primeP554916449
  · exact FacP21.primeP731195441055325229

private theorem hprime_11881 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2258329, 1), (1253190919267795230967602791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2258329
  · exact FacP27.primeP1253190919267795230967602791

private theorem hprime_11882 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1599915569917084332290000439908009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1599915569917084332290000439908009

private theorem hprime_11883 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (683681, 1), (17173377751318349877456209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP5.primeP683681
  · exact FacP26.primeP17173377751318349877456209

private theorem hprime_11884 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (719, 1), (1831, 1), (8363, 1), (4848972862315039795229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP719
  · exact FacP0.primeP1831
  · exact FacP0.primeP8363
  · exact FacP24.primeP4848972862315039795229

private theorem hprime_11885 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (27091, 1), (106013, 1), (437473, 1), (321683551398538103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP27091
  · exact FacP3.primeP106013
  · exact FacP5.primeP437473
  · exact FacP21.primeP321683551398538103

private theorem hprime_11886 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7549, 1), (8541053, 1), (5599428803, 1), (7835907665549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7549
  · exact FacP8.primeP8541053
  · exact FacP12.primeP5599428803
  · exact FacP16.primeP7835907665549

private theorem hprime_11887 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (122996237700062534985735695195693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP122996237700062534985735695195693

private theorem hprime_11888 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (157, 1), (22680181, 1), (46730803563227156458781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP8.primeP22680181
  · exact FacP24.primeP46730803563227156458781

private theorem hprime_11889 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (92460523, 1), (134763873746685356779409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP9.primeP92460523
  · exact FacP25.primeP134763873746685356779409

private theorem hprime_11890 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (17599, 1), (5471071, 1), (1546089523894483654589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP17599
  · exact FacP7.primeP5471071
  · exact FacP23.primeP1546089523894483654589

private theorem hprime_11891 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (60804119, 1), (3789375659, 1), (12274541164946279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP60804119
  · exact FacP12.primeP3789375659
  · exact FacP19.primeP12274541164946279

private theorem hprime_11892 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (439, 1), (601, 1), (345755977327013052105017401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP0.primeP601
  · exact FacP27.primeP345755977327013052105017401

private theorem hprime_11893 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2827802375895743286930249231315739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2827802375895743286930249231315739

private theorem hprime_11894 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (9074532396623, 1), (23968385990857151861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP9074532396623
  · exact FacP22.primeP23968385990857151861

private theorem hprime_11895 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2003, 1), (1381327, 1), (1021898162560029507390389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2003
  · exact FacP6.primeP1381327
  · exact FacP25.primeP1021898162560029507390389

private theorem hprime_11896 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (1830851185733, 1), (16967565272310873403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP1830851185733
  · exact FacP22.primeP16967565272310873403

private theorem hprime_11897 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (2659, 1), (24075700702727, 1), (80136347029513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2659
  · exact FacP17.primeP24075700702727
  · exact FacP17.primeP80136347029513

private theorem hprime_11898 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (2129, 1), (15996226642368255339922809227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP2129
  · exact FacP27.primeP15996226642368255339922809227

private theorem hprime_11899 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (592723, 1), (994528603339, 1), (9845982543931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP5.primeP592723
  · exact FacP15.primeP994528603339
  · exact FacP16.primeP9845982543931

private theorem hprime_11900 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1277, 1), (1289, 1), (2339, 1), (31729, 1), (1360994610040774369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1277
  · exact FacP0.primeP1289
  · exact FacP0.primeP2339
  · exact FacP2.primeP31729
  · exact FacP21.primeP1360994610040774369

private theorem hprime_11901 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (61, 1), (154927335276661254247787078951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP28.primeP154927335276661254247787078951

private theorem hprime_11902 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (46889, 1), (60260073272224453756375132681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP46889
  · exact FacP28.primeP60260073272224453756375132681

private theorem hprime_11903 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (304753517, 1), (20648296214878794671423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP10.primeP304753517
  · exact FacP24.primeP20648296214878794671423

private theorem hprime_11904 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (367, 1), (92026621, 1), (11950538735508277491091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP9.primeP92026621
  · exact FacP24.primeP11950538735508277491091

private theorem hprime_11905 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3505631, 1), (471245851, 1), (1709881327363304219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3505631
  · exact FacP11.primeP471245851
  · exact FacP21.primeP1709881327363304219

private theorem hprime_11906 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (48987053, 1), (440169541562547719803163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP9.primeP48987053
  · exact FacP25.primeP440169541562547719803163

private theorem hprime_11907 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (383, 1), (277723151998939, 1), (435279165477427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP383
  · exact FacP18.primeP277723151998939
  · exact FacP18.primeP435279165477427

private theorem hprime_11908 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4793, 1), (26149666793, 1), (22529768605038363541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4793
  · exact FacP13.primeP26149666793
  · exact FacP22.primeP22529768605038363541

private theorem hprime_11909 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 2), (883, 1), (18974399, 1), (5362779116293441529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP883
  · exact FacP8.primeP18974399
  · exact FacP22.primeP5362779116293441529

private theorem hprime_11910 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (16410943781, 1), (13233729772951697349553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP16410943781
  · exact FacP24.primeP13233729772951697349553

private theorem hprime_11911 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5237541798183347, 1), (539009096594647397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP5237541798183347
  · exact FacP21.primeP539009096594647397

private theorem hprime_11912 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (521, 1), (37614470959333, 1), (1321548393640697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP521
  · exact FacP17.primeP37614470959333
  · exact FacP19.primeP1321548393640697

private theorem hprime_11913 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2251, 1), (4519, 1), (4424689589, 1), (2162523888555001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2251
  · exact FacP0.primeP4519
  · exact FacP12.primeP4424689589
  · exact FacP19.primeP2162523888555001

private theorem hprime_11914 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (489988477861607, 1), (338841272085076331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP18.primeP489988477861607
  · exact FacP21.primeP338841272085076331

private theorem hprime_11915 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (91038837038985924594176076064319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP91038837038985924594176076064319

private theorem hprime_11916 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (56369, 1), (254107678427687540726392523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP2.primeP56369
  · exact FacP26.primeP254107678427687540726392523

private theorem hprime_11917 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3152104127, 1), (5059761991, 1), (10407119603611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP12.primeP3152104127
  · exact FacP12.primeP5059761991
  · exact FacP16.primeP10407119603611

private theorem hprime_11918 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (419, 1), (58741, 1), (500452289744698151808949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP419
  · exact FacP2.primeP58741
  · exact FacP25.primeP500452289744698151808949

private theorem hprime_11919 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (41, 1), (53, 1), (89, 1), (311, 1), (859, 1), (59046537132770176687241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP311
  · exact FacP0.primeP859
  · exact FacP24.primeP59046537132770176687241

private theorem hprime_11920 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9209, 1), (98369, 1), (174673, 1), (17822913837369649633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9209
  · exact FacP3.primeP98369
  · exact FacP4.primeP174673
  · exact FacP22.primeP17822913837369649633

private theorem hprime_11921 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (26613383, 1), (105957674305835915245594283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP26613383
  · exact FacP26.primeP105957674305835915245594283

private theorem hprime_11922 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2819753491405100548542671857438159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2819753491405100548542671857438159

private theorem hprime_11923 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (139709, 1), (113200065795851, 1), (178274916498071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP139709
  · exact FacP18.primeP113200065795851
  · exact FacP18.primeP178274916498071

private theorem hprime_11924 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (364883, 1), (2887147099, 1), (2675973463254144377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP364883
  · exact FacP12.primeP2887147099
  · exact FacP21.primeP2675973463254144377

private theorem hprime_11925 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (5603574522806520166765882622803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP29.primeP5603574522806520166765882622803

private theorem hprime_11926 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2437, 1), (188102302824697, 1), (6147593763618451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2437
  · exact FacP18.primeP188102302824697
  · exact FacP19.primeP6147593763618451

private theorem hprime_11927 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3691, 1), (2553436439899, 1), (17586804334505353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP3691
  · exact FacP16.primeP2553436439899
  · exact FacP20.primeP17586804334505353

private theorem hprime_11928 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (138475939523771, 1), (20347415964544219609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP138475939523771
  · exact FacP22.primeP20347415964544219609

private theorem hprime_11929 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (2161, 1), (55207, 1), (49118689, 1), (585553252520903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP821
  · exact FacP0.primeP2161
  · exact FacP2.primeP55207
  · exact FacP9.primeP49118689
  · exact FacP18.primeP585553252520903

private theorem hprime_11930 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (503, 1), (4839937844082217529739535609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP503
  · exact FacP27.primeP4839937844082217529739535609

private theorem hprime_11931 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2399, 1), (7757, 1), (151352150142406324101344513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2399
  · exact FacP0.primeP7757
  · exact FacP26.primeP151352150142406324101344513

private theorem hprime_11932 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (289637, 1), (73468146251, 1), (132354326073618707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP289637
  · exact FacP14.primeP73468146251
  · exact FacP20.primeP132354326073618707

private theorem hprime_11933 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (12978071364679103235823350981167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP12978071364679103235823350981167

private theorem hprime_11934 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (23509, 1), (1396216937, 1), (2958299166971210627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP23509
  · exact FacP11.primeP1396216937
  · exact FacP21.primeP2958299166971210627

private theorem hprime_11935 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (41, 1), (53, 1), (349, 1), (19038389, 1), (119812136382831248791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP8.primeP19038389
  · exact FacP23.primeP119812136382831248791

private theorem hprime_11936 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2815733350881795953597672791317289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2815733350881795953597672791317289

private theorem hprime_11937 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (665557313, 1), (31804104761915777869441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP11.primeP665557313
  · exact FacP24.primeP31804104761915777869441

private theorem hprime_11938 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 2), (53, 1), (101004709920889, 1), (29001444923610091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP17.primeP101004709920889
  · exact FacP20.primeP29001444923610091

private theorem hprime_11939 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (249217, 1), (304067, 1), (21104738026651817835751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP249217
  · exact FacP4.primeP304067
  · exact FacP24.primeP21104738026651817835751

private theorem hprime_11940 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 2), (79847, 1), (2574929527, 1), (6300256315531907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP3.primeP79847
  · exact FacP12.primeP2574929527
  · exact FacP19.primeP6300256315531907

private theorem hprime_11941 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (29, 1), (53, 1), (56813, 1), (344209, 1), (129903439, 1), (321059086553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP56813
  · exact FacP4.primeP344209
  · exact FacP10.primeP129903439
  · exact FacP15.primeP321059086553

private theorem hprime_11942 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (114025297, 1), (24681784082351628851977837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP114025297
  · exact FacP26.primeP24681784082351628851977837

private theorem hprime_11943 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (122302717872991049897231451616343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP122302717872991049897231451616343

private theorem hprime_11944 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (21472643831843822482067808607789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP29.primeP21472643831843822482067808607789

private theorem hprime_11945 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (22853, 1), (1343756589907, 1), (91596469180069229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP22853
  · exact FacP15.primeP1343756589907
  · exact FacP20.primeP91596469180069229

private theorem hprime_11946 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (27241, 1), (78839, 1), (1309698343397721719032711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP27241
  · exact FacP3.primeP78839
  · exact FacP25.primeP1309698343397721719032711

private theorem hprime_11947 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5189, 1), (541940937583027069009980770681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5189
  · exact FacP28.primeP541940937583027069009980770681

private theorem hprime_11948 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (562007, 1), (128442029, 1), (38956471849244581913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP562007
  · exact FacP10.primeP128442029
  · exact FacP22.primeP38956471849244581913

private theorem hprime_11949 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (44797, 1), (135181, 1), (8662845001, 1), (53594202841787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP44797
  · exact FacP3.primeP135181
  · exact FacP13.primeP8662845001
  · exact FacP17.primeP53594202841787

private theorem hprime_11950 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (70697483, 1), (39767174322077230350971573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP70697483
  · exact FacP26.primeP39767174322077230350971573

private theorem hprime_11951 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7529, 1), (18311, 1), (88411, 1), (230637669687416265871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7529
  · exact FacP1.primeP18311
  · exact FacP3.primeP88411
  · exact FacP23.primeP230637669687416265871

private theorem hprime_11952 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (67, 1), (825199, 1), (1240052378132159383508503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP5.primeP825199
  · exact FacP25.primeP1240052378132159383508503

private theorem hprime_11953 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (76278172987, 1), (169809393977774942971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP14.primeP76278172987
  · exact FacP23.primeP169809393977774942971

private theorem hprime_11954 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (46068738283246184268305303053549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP46068738283246184268305303053549

private theorem hprime_11955 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (237691, 1), (25270471, 1), (467846028497966367419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP237691
  · exact FacP8.primeP25270471
  · exact FacP23.primeP467846028497966367419

private theorem hprime_11956 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (14347, 1), (46447, 1), (15223559969841086860963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP1.primeP14347
  · exact FacP2.primeP46447
  · exact FacP24.primeP15223559969841086860963

private theorem hprime_11957 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (419, 1), (32159, 1), (940903, 1), (766891824082717687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP2.primeP32159
  · exact FacP5.primeP940903
  · exact FacP21.primeP766891824082717687

private theorem hprime_11958 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (120587, 1), (419710927328994508534666193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP120587
  · exact FacP27.primeP419710927328994508534666193

private theorem hprime_11959 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (587, 1), (11057510984483, 1), (10065696660085903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP16.primeP11057510984483
  · exact FacP19.primeP10065696660085903

private theorem hprime_11960 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4275937, 1), (78462847, 1), (8372641276852434401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4275937
  · exact FacP9.primeP78462847
  · exact FacP22.primeP8372641276852434401

private theorem hprime_11961 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (107, 1), (380128228829, 1), (5312258413382340731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP15.primeP380128228829
  · exact FacP22.primeP5312258413382340731

private theorem hprime_11962 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2808762673871265343722992877549059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2808762673871265343722992877549059

private theorem hprime_11963 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2679342377, 1), (269460880159, 1), (3890180096323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2679342377
  · exact FacP15.primeP269460880159
  · exact FacP16.primeP3890180096323

private theorem hprime_11964 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (281, 1), (31925076720947, 1), (10795508652050303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP17.primeP31925076720947
  · exact FacP19.primeP10795508652050303

private theorem hprime_11965 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (3680000069848107727108372204993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP29.primeP3680000069848107727108372204993

private theorem hprime_11966 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (353, 1), (439, 1), (18205493, 1), (19054261, 1), (73252173733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP0.primeP439
  · exact FacP8.primeP18205493
  · exact FacP8.primeP19054261
  · exact FacP14.primeP73252173733

private theorem hprime_11967 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (5659, 1), (167543, 1), (1863513496711946620613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP5659
  · exact FacP4.primeP167543
  · exact FacP23.primeP1863513496711946620613

private theorem hprime_11968 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (491221547, 1), (2262520081, 1), (47660921017159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP491221547
  · exact FacP12.primeP2262520081
  · exact FacP17.primeP47660921017159

private theorem hprime_11969 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (690661, 1), (4064570652158949156199906949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP690661
  · exact FacP27.primeP4064570652158949156199906949

private theorem hprime_11970 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8521189, 1), (14420473, 1), (314034209, 1), (72733974133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP8521189
  · exact FacP8.primeP14420473
  · exact FacP10.primeP314034209
  · exact FacP14.primeP72733974133

private theorem hprime_11971 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (383, 1), (561617363, 1), (19562059499423732563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP11.primeP561617363
  · exact FacP22.primeP19562059499423732563

private theorem hprime_11972 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (3060576487567973867420322494167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP29.primeP3060576487567973867420322494167

private theorem hprime_11973 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (4507, 1), (1948447, 1), (1301794099, 1), (1285242476849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP4507
  · exact FacP6.primeP1948447
  · exact FacP11.primeP1301794099
  · exact FacP15.primeP1285242476849

private theorem hprime_11974 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (26881, 1), (32059, 1), (718723, 1), (61476013, 1), (809782969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP26881
  · exact FacP2.primeP32059
  · exact FacP5.primeP718723
  · exact FacP9.primeP61476013
  · exact FacP11.primeP809782969

private theorem hprime_11975 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1069, 1), (2879, 1), (31437511049588671918570091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1069
  · exact FacP0.primeP2879
  · exact FacP26.primeP31437511049588671918570091

private theorem hprime_11976 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (6790554647955779, 1), (21745579571914739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP19.primeP6790554647955779
  · exact FacP20.primeP21745579571914739

private theorem hprime_11977 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2805073100897445351093539672479459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2805073100897445351093539672479459

private theorem hprime_11978 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1736711, 1), (55684326215162675409070561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP6.primeP1736711
  · exact FacP26.primeP55684326215162675409070561

private theorem hprime_11979 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (63864071, 1), (43902342574395904249882909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP63864071
  · exact FacP26.primeP43902342574395904249882909

private theorem hprime_11980 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1146163430679031, 1), (2446031502526911919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1146163430679031
  · exact FacP21.primeP2446031502526911919

private theorem hprime_11981 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (71, 1), (7411, 1), (1354325659129281383007107789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP71
  · exact FacP0.primeP7411
  · exact FacP27.primeP1354325659129281383007107789

private theorem hprime_11982 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (859, 1), (29027, 1), (16057560445571096987962909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP859
  · exact FacP2.primeP29027
  · exact FacP26.primeP16057560445571096987962909

private theorem hprime_11983 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (96640827929736306181164362407091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP96640827929736306181164362407091

private theorem hprime_11984 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1667, 1), (24448663, 1), (3618619415151526214461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1667
  · exact FacP8.primeP24448663
  · exact FacP24.primeP3618619415151526214461

private theorem hprime_11985 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (811, 1), (333491, 1), (13590971, 1), (762272654242873679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP811
  · exact FacP4.primeP333491
  · exact FacP8.primeP13590971
  · exact FacP21.primeP762272654242873679

private theorem hprime_11986 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (157, 1), (615384738351694304444269048303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP28.primeP615384738351694304444269048303

private theorem hprime_11987 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (1279, 1), (50937906198544398716555960537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP1279
  · exact FacP28.primeP50937906198544398716555960537

private theorem hprime_11988 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (817663687, 1), (8762079566774845482527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP11.primeP817663687
  · exact FacP24.primeP8762079566774845482527

private theorem hprime_11989 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (479, 1), (19048612313760541162038094453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP0.primeP479
  · exact FacP27.primeP19048612313760541162038094453

private theorem hprime_11990 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8623, 1), (324766849667834002903380137333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8623
  · exact FacP28.primeP324766849667834002903380137333

private theorem hprime_11991 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (10453, 1), (778391, 1), (11601547, 1), (199098376184681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP1.primeP10453
  · exact FacP5.primeP778391
  · exact FacP8.primeP11601547
  · exact FacP18.primeP199098376184681

private theorem hprime_11992 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 3), (53, 1), (230149931481354691819064825327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP28.primeP230149931481354691819064825327

private theorem hprime_11993 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (3253, 1), (2271132683264550281183427047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP0.primeP3253
  · exact FacP27.primeP2271132683264550281183427047

private theorem hprime_11994 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (157, 1), (11171, 1), (1530547807632558046595729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP157
  · exact FacP1.primeP11171
  · exact FacP25.primeP1530547807632558046595729

private theorem hprime_11995 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1543, 1), (5557813, 1), (18821353, 1), (17343831876142207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1543
  · exact FacP7.primeP5557813
  · exact FacP8.primeP18821353
  · exact FacP20.primeP17343831876142207

private theorem hprime_11996 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (227, 1), (23497, 1), (2747811676923883312515791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP227
  · exact FacP1.primeP23497
  · exact FacP25.primeP2747811676923883312515791

private theorem hprime_11997 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (193, 1), (3930992773129, 1), (527066342617183591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP16.primeP3930992773129
  · exact FacP21.primeP527066342617183591

private theorem hprime_11998 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (2032573, 1), (66793553, 1), (19880845058429513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP6.primeP2032573
  · exact FacP9.primeP66793553
  · exact FacP20.primeP19880845058429513

private theorem hprime_11999 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (11071, 1), (1299434629, 1), (1151146435816119109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11071
  · exact FacP11.primeP1299434629
  · exact FacP21.primeP1151146435816119109

def facTablePart_29 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 2475988015477, Q := 2293260103680, lo := 644005, hi := 1288007, k := 12995768614465, N0 := 70045664694026123897216644880499212735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2509697857, 1), (1157370889733304297564677, 1)], hprime := hprime_11600, heq := rfl },
  { C := 3380195, D := 1824768, P := 2475828047909, Q := 2293111941120, lo := 644113, hi := 1288224, k := 12992745558065, N0 := 70036614007822131992107783066224963535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (533447, 1), (118530253, 1), (1481684347198113329, 1)], hprime := hprime_11601, heq := rfl },
  { C := 3380195, D := 1824768, P := 2475628088449, Q := 2292926737920, lo := 644249, hi := 1288494, k := 12988966737565, N0 := 70025301472389983446520433992643144035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1873, 1), (258868513792411, 1), (5988950357550803, 1)], hprime := hprime_11602, heq := rfl },
  { C := 3380195, D := 1824768, P := 2475588096557, Q := 2292889697280, lo := 644276, hi := 1288549, k := 12988210973465, N0 := 70023039074946599248842794603828245735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (89, 1), (241, 1), (465791321, 1), (527477147826404891, 1)], hprime := hprime_11603, heq := rfl },
  { C := 3380195, D := 1824768, P := 2475568100611, Q := 2292871176960, lo := 644289, hi := 1288576, k := 12987833091415, N0 := 70021907889930287838933953712658479785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (110573, 1), (620639, 1), (283969861670252333053, 1)], hprime := hprime_11604, heq := rfl },
  { C := 3380195, D := 1824768, P := 2475528108719, Q := 2292834136320, lo := 644316, hi := 1288630, k := 12987077327315, N0 := 70019645547308426396976229536794314285, pe := [(5, 1), (7, 2), (13, 1), (53, 2), (2399, 1), (41459550091699, 1), (78687165122329, 1)], hprime := hprime_11605, heq := rfl },
  { C := 3380195, D := 1824768, P := 2475508112773, Q := 2292815616000, lo := 644330, hi := 1288657, k := 12986699445265, N0 := 70018514389702876364927346252099914735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1493952179, 1), (1943519621735758613970391, 1)], hprime := hprime_11606, heq := rfl },
  { C := 3380195, D := 1824768, P := 2475408133043, Q := 2292723014400, lo := 644398, hi := 1288792, k := 12984810035015, N0 := 70012858738728933093982717861004748985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (40151, 1), (13492123, 1), (2130810553, 1), (2515179865031, 1)], hprime := hprime_11607, heq := rfl },
  { C := 3380195, D := 1824768, P := 1839357086729, Q := 1703610155520, lo := 6444492, hi := 12888980, k := 964759906565, N0 := 38655890042759099317332516727982135035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (20094548057, 1), (104550383464888547699, 1)], hprime := hprime_11608, heq := rfl },
  { C := 3380195, D := 1824768, P := 2475288157367, Q := 2292611892480, lo := 644479, hi := 1288955, k := 12982542742715, N0 := 70006072259078576325308697462919580485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (168589161285569, 1), (17219430963621718631, 1)], hprime := hprime_11609, heq := rfl },
  { C := 3380195, D := 1824768, P := 2475028210069, Q := 2292371128320, lo := 644655, hi := 1289307, k := 12977630276065, N0 := 69991369348245813381749908066970965535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2902399724165283573781874686583909, 1)], hprime := hprime_11610, heq := rfl },
  { C := 3380195, D := 1824768, P := 1839337090783, Q := 1703591635200, lo := 6446947, hi := 12893890, k := 964382024515, N0 := 38655049576277961490134050114548407485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (11257, 1), (934423597, 1), (1163271825144063361, 1)], hprime := hprime_11611, heq := rfl },
  { C := 3380195, D := 1824768, P := 2474968222231, Q := 2292315567360, lo := 644696, hi := 1289389, k := 12976496629915, N0 := 69987976588108959109962155981247293285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (987101, 1), (420026353259739524073886837, 1)], hprime := hprime_11612, heq := rfl },
  { C := 3380195, D := 1824768, P := 2474808254663, Q := 2292167404800, lo := 644804, hi := 1289606, k := 12973473573515, N0 := 69978929629768514593807528647622874485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1049, 1), (2766333531308354435038791864911, 1)], hprime := hprime_11613, heq := rfl },
  { C := 3380195, D := 1824768, P := 2474788258717, Q := 2292148884480, lo := 644818, hi := 1289633, k := 12973095691465, N0 := 69977798801092101096078136640632871735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3313, 1), (79823, 1), (10972953259665650013765811, 1)], hprime := hprime_11614, heq := rfl },
  { C := 3380195, D := 1824768, P := 2474688278987, Q := 2292056282880, lo := 644886, hi := 1289769, k := 12971206281215, N0 := 69972144794763840496730964638059689985, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (31, 1), (53, 1), (461084144451803541848831206223, 1)], hprime := hprime_11615, heq := rfl },
  { C := 3380195, D := 1824768, P := 2474508315473, Q := 2291889600000, lo := 645008, hi := 1290013, k := 12967805342765, N0 := 69961968158998960352965164769410657235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (4526022646878853721456577816929, 1)], hprime := hprime_11616, heq := rfl },
  { C := 3380195, D := 1824768, P := 2474128392499, Q := 2291537713920, lo := 645266, hi := 1290530, k := 12960625583815, N0 := 69940486580582833330820272820856297785, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (431, 1), (53322653, 1), (2575468745645057844737, 1)], hprime := hprime_11617, heq := rfl },
  { C := 3380195, D := 1824768, P := 2474008416823, Q := 2291426592000, lo := 645348, hi := 1290693, k := 12958358291515, N0 := 69933703609509932928220826051618028485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (11665057, 1), (61388527, 1), (89311357, 1), (161366053, 1)], hprime := hprime_11618, heq := rfl },
  { C := 3380195, D := 1824768, P := 2473888441147, Q := 2291315470080, lo := 645430, hi := 1290856, k := 12956090999215, N0 := 69926920967366169059940870560084155985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (810040291, 1), (9971398431565569424831, 1)], hprime := hprime_11619, heq := rfl },
  { C := 3380195, D := 1824768, P := 2473828453309, Q := 2291259909120, lo := 645470, hi := 1290938, k := 12954957353065, N0 := 69923529769642713326170702043456368535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (3593, 1), (1017666955336851597885268141, 1)], hprime := hprime_11620, heq := rfl },
  { C := 3380195, D := 1824768, P := 2473708477633, Q := 2291148787200, lo := 645552, hi := 1291101, k := 12952690060765, N0 := 69916747620892654259369983468479091235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (409970744792897, 1), (1010282998320996391, 1)], hprime := hprime_11621, heq := rfl },
  { C := 3380195, D := 1824768, P := 134957313353, Q := 124997463360, lo := 645574, hi := 1291145, k := 706631757125, N0 := 208102372147779757323525771477324475, pe := [(5, 2), (7, 1), (23, 1), (1148207561, 1), (45028838394422418434299, 1)], hprime := hprime_11622, heq := rfl },
  { C := 3380195, D := 1824768, P := 2473588501957, Q := 2291037665280, lo := 645634, hi := 1291265, k := 12950422768465, N0 := 69909965801071731726888756171206210735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (25913, 1), (48163, 1), (2322846961875178892640031, 1)], hprime := hprime_11623, heq := rfl },
  { C := 3380195, D := 1824768, P := 2473428534389, Q := 2290889502720, lo := 645743, hi := 1291483, k := 12947399712065, N0 := 69900923886311380736966328429049209535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5501, 1), (3692112349403, 1), (20388301943787229, 1)], hprime := hprime_11624, heq := rfl },
  { C := 3380195, D := 1824768, P := 2473408538443, Q := 2290870982400, lo := 645756, hi := 1291510, k := 12947021830015, N0 := 69899793688082478930015961370992633985, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (54690608826481974289873570721263, 1)], hprime := hprime_11625, heq := rfl },
  { C := 3380195, D := 1824768, P := 2473308558713, Q := 2290778380800, lo := 645825, hi := 1291646, k := 12945132419765, N0 := 69894142833991776784563914113086588235, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (27689029, 1), (423788178029969705570803, 1)], hprime := hprime_11626, heq := rfl },
  { C := 3380195, D := 1824768, P := 2473188583037, Q := 2290667258880, lo := 645906, hi := 1291810, k := 12942865127465, N0 := 69887362110601309366480991074828363735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (26119607, 1), (38817719, 1), (2858345562489603133, 1)], hprime := hprime_11627, heq := rfl },
  { C := 3380195, D := 1824768, P := 2473128595199, Q := 2290611697920, lo := 645947, hi := 1291892, k := 12941731481315, N0 := 69883971872254501857809338784838400285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16057, 1), (20189662590577, 1), (8939162775603031, 1)], hprime := hprime_11628, heq := rfl },
  { C := 3380195, D := 1824768, P := 2472928635739, Q := 2290426494720, lo := 646084, hi := 1292164, k := 12937952660815, N0 := 69872671671664973349202912625171460785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (1068166630549, 1), (6207255752520615043, 1)], hprime := hprime_11629, heq := rfl },
  { C := 3380195, D := 1824768, P := 2472888643847, Q := 2290389454080, lo := 646111, hi := 1292219, k := 12937196896715, N0 := 69870411741190113158921457819139538485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (200231, 1), (14470206202980097311453800369, 1)], hprime := hprime_11630, heq := rfl },
  { C := 3380195, D := 1824768, P := 2472868647901, Q := 2290370933760, lo := 646125, hi := 1292246, k := 12936819014665, N0 := 69869281789658063752710709219361260535, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (9625704323711625944165754654209, 1)], hprime := hprime_11631, heq := rfl },
  { C := 3380195, D := 1824768, P := 1839217115107, Q := 1703480513280, lo := 6461718, hi := 12923433, k := 962114732215, N0 := 38650006969266464171962953679273606985, pe := [(5, 1), (7, 3), (13, 1), (19, 1), (31, 1), (53, 1), (467, 1), (118914292121504961015242197, 1)], hprime := hprime_11632, heq := rfl },
  { C := 3380195, D := 1824768, P := 2472588704657, Q := 2290111649280, lo := 646316, hi := 1292629, k := 12931528665965, N0 := 69853463427586020290858745049103193235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (149, 1), (157, 1), (24370972169, 1), (10833506802374293, 1)], hprime := hprime_11633, heq := rfl },
  { C := 3380195, D := 1824768, P := 2472508720873, Q := 2290037568000, lo := 646370, hi := 1292738, k := 12930017137765, N0 := 69848944224494572978934817992448142235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9770021, 1), (8706087979, 1), (34052894353608271, 1)], hprime := hprime_11634, heq := rfl },
  { C := 3380195, D := 1824768, P := 2472288765467, Q := 2289833844480, lo := 646521, hi := 1293039, k := 12925860435215, N0 := 69836517169789030762292852764719327985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2414129, 1), (1199595514280549923424639291, 1)], hprime := hprime_11635, heq := rfl },
  { C := 3380195, D := 1824768, P := 2472088806007, Q := 2289648641280, lo := 646658, hi := 1293312, k := 12922081614715, N0 := 69825220806706095154080491511603684485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1249, 1), (5059, 1), (5549119, 1), (82579813059258854291, 1)], hprime := hprime_11636, heq := rfl },
  { C := 3380195, D := 1824768, P := 2471988826277, Q := 2289556039680, lo := 646726, hi := 1293449, k := 12920192204465, N0 := 69819572967799144573223780965987942735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (113, 1), (229, 1), (371627, 1), (5740435717, 1), (50576074979, 1)], hprime := hprime_11637, heq := rfl },
  { C := 3380195, D := 1824768, P := 2471908842493, Q := 2289481958400, lo := 646781, hi := 1293558, k := 12918680676265, N0 := 69815054861138152375698158168347547735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (151, 1), (191, 1), (11497, 1), (130314327985671403273471, 1)], hprime := hprime_11638, heq := rfl },
  { C := 3380195, D := 1824768, P := 2471788866817, Q := 2289370836480, lo := 646863, hi := 1293723, k := 12916413383965, N0 := 69808277975254277858009300036640619235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (2963, 1), (1773112977377897014669278653, 1)], hprime := hprime_11639, heq := rfl },
  { C := 3380195, D := 1824768, P := 2471728878979, Q := 2289315275520, lo := 646904, hi := 1293805, k := 12915279737815, N0 := 69804889655660766799534680199926303785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (32159, 1), (292307680516427, 1), (307932704407463, 1)], hprime := hprime_11640, heq := rfl },
  { C := 3380195, D := 1824768, P := 2471508923573, Q := 2289111552000, lo := 647055, hi := 1294106, k := 12911123035265, N0 := 69792466520694101616866652698174884735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (3122890778354059, 1), (4704335201049443, 1)], hprime := hprime_11641, heq := rfl },
  { C := 3380195, D := 1824768, P := 2471428939789, Q := 2289037470720, lo := 647109, hi := 1294216, k := 12909611507065, N0 := 69787949291177473510859673307746214535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (1033, 1), (3064156592033, 1), (8387941544459209, 1)], hprime := hprime_11642, heq := rfl },
  { C := 3380195, D := 1824768, P := 2471328960059, Q := 2288944869120, lo := 647178, hi := 1294353, k := 12907722096815, N0 := 69782302959862398712300631118275624785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (75006871, 1), (5511362069141710648871947, 1)], hprime := hprime_11643, heq := rfl },
  { C := 3380195, D := 1824768, P := 1839117135377, Q := 1703387911680, lo := 6474080, hi := 12948158, k := 960225321965, N0 := 38645805048022195703869984709235465235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (2003, 1), (1436411746500341153464369159, 1)], hprime := hprime_11644, heq := rfl },
  { C := 3380195, D := 1824768, P := 2470909045193, Q := 2288555942400, lo := 647466, hi := 1294929, k := 12899786573765, N0 := 69758590862718369943608796111757490235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (378142211, 1), (655409288431, 1), (1667418600347, 1)], hprime := hprime_11645, heq := rfl },
  { C := 3380195, D := 1824768, P := 2470489130327, Q := 2288167015680, lo := 647754, hi := 1295506, k := 12891851050715, N0 := 69734882794956263720330729257118216485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (38189, 1), (82576255807616002577696503, 1)], hprime := hprime_11646, heq := rfl },
  { C := 3380195, D := 1824768, P := 2470369154651, Q := 2288055893760, lo := 647837, hi := 1295671, k := 12889583758415, N0 := 69728109801400504858755851244913316785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (155325721, 1), (641917550935899012502751, 1)], hprime := hprime_11647, heq := rfl },
  { C := 3380195, D := 1824768, P := 2470229183029, Q := 2287926251520, lo := 647933, hi := 1295863, k := 12886938584065, N0 := 69720208391315333751127850595550657535, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (8045230069, 1), (6780427436746831864237, 1)], hprime := hprime_11648, heq := rfl },
  { C := 3380195, D := 1824768, P := 2470189191137, Q := 2287889210880, lo := 647961, hi := 1295918, k := 12886182819965, N0 := 69717950927808997568242580372301711235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (80191, 1), (234589, 1), (6434911939, 1), (1837122492973, 1)], hprime := hprime_11649, heq := rfl },
  { C := 3380195, D := 1824768, P := 2470169195191, Q := 2287870690560, lo := 647974, hi := 1295946, k := 12885804937915, N0 := 69716822209761210165729924063914921285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (53, 1), (61, 1), (397, 1), (983, 1), (1301, 1), (98989121031775672283, 1)], hprime := hprime_11650, heq := rfl },
  { C := 3380195, D := 1824768, P := 1839057147539, Q := 1703332350720, lo := 6481521, hi := 12963040, k := 959091675815, N0 := 38643284004918680134454033753114045785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1602458387100090405741407163720259, 1)], hprime := hprime_11651, heq := rfl },
  { C := 3380195, D := 1824768, P := 2469809268163, Q := 2287537324800, lo := 648222, hi := 1296441, k := 12879003061015, N0 := 69696506847314435458519694082048586985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6553, 1), (25546809901, 1), (17264217608562073463, 1)], hprime := hprime_11652, heq := rfl },
  { C := 3380195, D := 1824768, P := 2469569316811, Q := 2287315080960, lo := 648388, hi := 1296772, k := 12874468476415, N0 := 69682964916995601658643663815993014785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61813, 1), (10870490209, 1), (4300415352779885327, 1)], hprime := hprime_11653, heq := rfl },
  { C := 3380195, D := 1824768, P := 2469509328973, Q := 2287259520000, lo := 648429, hi := 1296855, k := 12873334830265, N0 := 69679579639996603542624338298044369735, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (83, 1), (4801, 1), (54520121680752808716869251, 1)], hprime := hprime_11654, heq := rfl },
  { C := 3380195, D := 1824768, P := 2469289373567, Q := 2287055796480, lo := 648581, hi := 1297158, k := 12869178127715, N0 := 69667167661209819148959056631767075485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (659, 1), (947, 1), (6658553701, 1), (2474111500882403, 1)], hprime := hprime_11655, heq := rfl },
  { C := 3380195, D := 1824768, P := 2469209389783, Q := 2286981715200, lo := 648636, hi := 1297268, k := 12867666599515, N0 := 69662654488485874966225802999692632485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (503, 1), (661, 1), (1277, 1), (101912389, 1), (2302117206741409, 1)], hprime := hprime_11656, heq := rfl },
  { C := 3380195, D := 1824768, P := 2468969438431, Q := 2286759471360, lo := 648801, hi := 1297600, k := 12863132014915, N0 := 69649115847458406509544685510681028285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5628402125880503, 1), (513148688213299753, 1)], hprime := hprime_11657, heq := rfl },
  { C := 3380195, D := 1824768, P := 2468909450593, Q := 2286703910400, lo := 648843, hi := 1297683, k := 12861998368765, N0 := 69645731392782249729324088186993375235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (771073, 1), (1115784265811, 1), (7476273271787, 1)], hprime := hprime_11658, heq := rfl },
  { C := 3380195, D := 1824768, P := 2468869458701, Q := 2286666869760, lo := 648870, hi := 1297738, k := 12861242604665, N0 := 69643475135349414172276952648660550535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (8724994739500293993130468450039, 1)], hprime := hprime_11659, heq := rfl },
  { C := 3380195, D := 1824768, P := 2468809470863, Q := 2286611308800, lo := 648912, hi := 1297821, k := 12860108958515, N0 := 69640090817727064281356143357349729485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (4972001, 1), (82974150591525657843894377, 1)], hprime := hprime_11660, heq := rfl },
  { C := 3380195, D := 1824768, P := 2468789474917, Q := 2286592788480, lo := 648926, hi := 1297848, k := 12859731076465, N0 := 69638962730126788569622511997896366735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (419, 1), (743, 1), (403305695049023020381231879, 1)], hprime := hprime_11661, heq := rfl },
  { C := 3380195, D := 1824768, P := 2468729487079, Q := 2286537227520, lo := 648967, hi := 1297931, k := 12858597430315, N0 := 69635578522147484190141533132487011285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12497, 1), (154001, 1), (355424866883, 1), (4221500077309, 1)], hprime := hprime_11662, heq := rfl },
  { C := 3380195, D := 1824768, P := 2468689495187, Q := 2286500186880, lo := 648995, hi := 1297986, k := 12857841666215, N0 := 69633322429179216900254143233006384985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2502372938068609, 1), (1153925621066315971, 1)], hprime := hprime_11663, heq := rfl },
  { C := 3380195, D := 1824768, P := 2468629507349, Q := 2286444625920, lo := 649036, hi := 1298069, k := 12856708020065, N0 := 69629938358253719410072952399973861535, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (151, 1), (50721308274848384482158532667, 1)], hprime := hprime_11664, heq := rfl },
  { C := 3380195, D := 1824768, P := 2468569519511, Q := 2286389064960, lo := 649078, hi := 1298152, k := 12855574373915, N0 := 69626554369560506053471634386367437285, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (67, 1), (277, 1), (36277, 1), (99731705295315469983391, 1)], hprime := hprime_11665, heq := rfl },
  { C := 3380195, D := 1824768, P := 2468489535727, Q := 2286314983680, lo := 649133, hi := 1298263, k := 12854062845715, N0 := 69622042512553108008016345865110581485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (113, 1), (122453512373827, 1), (6730512108025819, 1)], hprime := hprime_11666, heq := rfl },
  { C := 3380195, D := 1824768, P := 2468389555997, Q := 2286222382080, lo := 649202, hi := 1298401, k := 12852173435465, N0 := 69616402896874570785146917262104759735, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (281, 1), (503, 1), (13337, 1), (86389, 1), (527699, 1), (154805863117, 1)], hprime := hprime_11667, heq := rfl },
  { C := 3380195, D := 1824768, P := 2467889657347, Q := 2285759374080, lo := 649548, hi := 1299093, k := 12842726384215, N0 := 69588208244827056903294475056496450985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (241, 1), (178713163636446196863472339937, 1)], hprime := hprime_11668, heq := rfl },
  { C := 3380195, D := 1824768, P := 2467829669509, Q := 2285703813120, lo := 649590, hi := 1299176, k := 12841592738065, N0 := 69584825270332014527511588482478583535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (137335873, 1), (88481792887, 1), (33922771591637, 1)], hprime := hprime_11669, heq := rfl },
  { C := 3380195, D := 1824768, P := 2467669701941, Q := 2285555650560, lo := 649700, hi := 1299398, k := 12838569681665, N0 := 69575804407036401734036602513402977535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6431911253, 1), (9068723737, 1), (49463489858969, 1)], hprime := hprime_11670, heq := rfl },
  { C := 3380195, D := 1824768, P := 2467609714103, Q := 2285500089600, lo := 649742, hi := 1299481, k := 12837436035515, N0 := 69572421734059734514713249610614140485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (109, 1), (1393059786936744422567849223409, 1)], hprime := hprime_11671, heq := rfl },
  { C := 3380195, D := 1824768, P := 2467589718157, Q := 2285481569280, lo := 649756, hi := 1299509, k := 12837058153465, N0 := 69571294194674686360178770380668105735, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (17070887940716680884415717679381, 1)], hprime := hprime_11672, heq := rfl },
  { C := 3380195, D := 1824768, P := 2467529730319, Q := 2285426008320, lo := 649797, hi := 1299592, k := 12835924507315, N0 := 69567911631341064652295247903780734285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (30059, 1), (891829, 1), (6190490731, 1), (17383631359099, 1)], hprime := hprime_11673, heq := rfl },
  { C := 3380195, D := 1824768, P := 2467429750589, Q := 2285333406720, lo := 649867, hi := 1299731, k := 12834035097065, N0 := 69562274208523437658222427818804224535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14786142667, 1), (195088474828531984235527, 1)], hprime := hprime_11674, heq := rfl },
  { C := 3380195, D := 1824768, P := 2467369762751, Q := 2285277845760, lo := 649908, hi := 1299814, k := 12832901450915, N0 := 69558891864475906973218566193719784285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (8389, 1), (544911325954193958912861301, 1)], hprime := hprime_11675, heq := rfl },
  { C := 3380195, D := 1824768, P := 2467309774913, Q := 2285222284800, lo := 649950, hi := 1299897, k := 12831767804765, N0 := 69555509602660660421794577388061443235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8011, 1), (314173, 1), (1146010719083952985258063, 1)], hprime := hprime_11676, heq := rfl },
  { C := 3380195, D := 1824768, P := 2467229791129, Q := 2285148203520, lo := 650005, hi := 1300008, k := 12830256276565, N0 := 69551000048157218116575727810735365035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (67, 1), (12483953, 1), (700515847, 1), (15239429122439, 1)], hprime := hprime_11677, heq := rfl },
  { C := 3380195, D := 1824768, P := 2467189799237, Q := 2285111162880, lo := 650033, hi := 1300063, k := 12829500512465, N0 := 69548745325727019719686218235023058735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (72551, 1), (776562719, 1), (51189642117723789181, 1)], hprime := hprime_11678, heq := rfl },
  { C := 3380195, D := 1824768, P := 2466889860047, Q := 2284833358080, lo := 650242, hi := 1300480, k := 12823832281715, N0 := 69531836072457890302063094692383833485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 2), (41, 1), (53, 1), (4918896193318326014541195007, 1)], hprime := hprime_11679, heq := rfl },
  { C := 3380195, D := 1824768, P := 2466809876263, Q := 2284759276800, lo := 650297, hi := 1300591, k := 12822320753515, N0 := 69527327285455766576923058096368014485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (8377, 1), (11953, 1), (2155003, 1), (4015741, 1), (255944562581, 1)], hprime := hprime_11680, heq := rfl },
  { C := 3380195, D := 1824768, P := 2466629912749, Q := 2284592593920, lo := 650422, hi := 1300841, k := 12818919815065, N0 := 69517183049210835063627149081602066535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (149, 1), (1526381, 1), (408878227769896327155731, 1)], hprime := hprime_11681, heq := rfl },
  { C := 3380195, D := 1824768, P := 2466589920857, Q := 2284555553280, lo := 650450, hi := 1300897, k := 12818164050965, N0 := 69514928874995864223936791635397088235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107773, 1), (25337212775909, 1), (1055654992077977, 1)], hprime := hprime_11682, heq := rfl },
  { C := 3380195, D := 1824768, P := 2466569924911, Q := 2284537032960, lo := 650464, hi := 1300925, k := 12817786168915, N0 := 69513801801593759493021591715532282285, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (8731, 1), (1626386455701300516998552263, 1)], hprime := hprime_11683, heq := rfl },
  { C := 3380195, D := 1824768, P := 2466389961397, Q := 2284370350080, lo := 650589, hi := 1301175, k := 12814385230465, N0 := 69503658552136237582684156533879524735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (21690089, 1), (4024655081, 1), (87114648541199, 1)], hprime := hprime_11684, heq := rfl },
  { C := 3380195, D := 1824768, P := 2466329973559, Q := 2284314789120, lo := 650631, hi := 1301258, k := 12813251584315, N0 := 69500277633448298546398090445514137285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1709, 1), (21798764502871, 1), (77361579975199381, 1)], hprime := hprime_11685, heq := rfl },
  { C := 3380195, D := 1824768, P := 2466110018153, Q := 2284111065600, lo := 650784, hi := 1301565, k := 12809094881765, N0 := 69487881635135397445088093354375454235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5880237205057531, 1), (490034842526440219, 1)], hprime := hprime_11686, heq := rfl },
  { C := 3380195, D := 1824768, P := 2465930054639, Q := 2283944382720, lo := 650909, hi := 1301815, k := 12805693943315, N0 := 69477740277020410607087733019522978285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1223, 1), (2355764980625522417778660849833, 1)], hprime := hprime_11687, heq := rfl },
  { C := 3380195, D := 1824768, P := 2465910058693, Q := 2283925862400, lo := 650923, hi := 1301843, k := 12805316061265, N0 := 69476613505136681032632066770887202735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (92937220850543673169064986684619, 1)], hprime := hprime_11688, heq := rfl },
  { C := 3380195, D := 1824768, P := 2465870066801, Q := 2283888821760, lo := 650951, hi := 1301899, k := 12804560297165, N0 := 69474359988779983261580691880091018035, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (151, 1), (74311, 1), (2157547044372110832518951, 1)], hprime := hprime_11689, heq := rfl },
  { C := 3380195, D := 1824768, P := 2465630115449, Q := 2283666577920, lo := 651118, hi := 1302233, k := 12800025712565, N0 := 69460839658141115215351255516624169035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2880399737016011412620827514684809, 1)], hprime := hprime_11690, heq := rfl },
  { C := 3380195, D := 1824768, P := 2465610119503, Q := 2283648057600, lo := 651132, hi := 1302261, k := 12799647830515, N0 := 69459713023311192530195377300365225485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (555053, 1), (15593551, 1), (534464933, 1), (4123538711, 1)], hprime := hprime_11691, heq := rfl },
  { C := 3380195, D := 1824768, P := 1838817196187, Q := 1703110106880, lo := 6511462, hi := 13022921, k := 954557091215, N0 := 38633200654827459192588958122889359985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (21157, 1), (85996790993, 1), (880515675112122239, 1)], hprime := hprime_11692, heq := rfl },
  { C := 3380195, D := 1824768, P := 2465570127611, Q := 2283611016960, lo := 651160, hi := 1302317, k := 12798892066415, N0 := 69457459781062108537743578474322704785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (3643599514469, 1), (34369495580096434057, 1)], hprime := hprime_11693, heq := rfl },
  { C := 3380195, D := 1824768, P := 2465490143827, Q := 2283536935680, lo := 651216, hi := 1302429, k := 12797380538215, N0 := 69452953406206986064279811248139128985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (31231, 1), (1403841119, 1), (65690051575214902051, 1)], hprime := hprime_11694, heq := rfl },
  { C := 3380195, D := 1824768, P := 2465270188421, Q := 2283333212160, lo := 651369, hi := 1302736, k := 12793223835665, N0 := 69440561629151337153403285554206871535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (194035969, 1), (840745663, 1), (17651396843603947, 1)], hprime := hprime_11695, heq := rfl },
  { C := 3380195, D := 1824768, P := 1838797200241, Q := 1703091586560, lo := 6513970, hi := 13027937, k := 954179209165, N0 := 38632360435043173766130109967733930035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (80449, 1), (444833, 1), (3274333, 1), (1953104339169667, 1)], hprime := hprime_11696, heq := rfl },
  { C := 3380195, D := 1824768, P := 2465190204637, Q := 2283259130880, lo := 651425, hi := 1302847, k := 12791712307465, N0 := 69436055802511442237138670457530623735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (439, 1), (34499, 1), (1359756118771, 1), (8224638288707, 1)], hprime := hprime_11697, heq := rfl },
  { C := 3380195, D := 1824768, P := 2465070228961, Q := 2283148008960, lo := 651509, hi := 1303015, k := 12789445015165, N0 := 69429297336659213641341323877269916035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (419, 1), (53917, 1), (26994216461, 1), (24717905517133, 1)], hprime := hprime_11698, heq := rfl },
  { C := 3380195, D := 1824768, P := 2464890265447, Q := 2282981326080, lo := 651635, hi := 1303266, k := 12786044076715, N0 := 69419160254623001749494350152574598485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (272453, 1), (512923437797, 1), (26997491486333, 1)], hprime := hprime_11699, heq := rfl },
  { C := 3380195, D := 1824768, P := 2464770289771, Q := 2282870204160, lo := 651718, hi := 1303434, k := 12783776784415, N0 := 69412402611093614489495731766574882785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (73276057, 1), (1267144156759666515168077, 1)], hprime := hprime_11700, heq := rfl },
  { C := 3380195, D := 1824768, P := 2464730297879, Q := 2282833163520, lo := 651746, hi := 1303490, k := 12783021020315, N0 := 69410150136345849077122745921842621285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (131405413, 1), (1125229099133, 1), (1497401124467, 1)], hprime := hprime_11701, heq := rfl },
  { C := 3380195, D := 1824768, P := 2464610322203, Q := 2282722041600, lo := 651830, hi := 1303658, k := 12780753728015, N0 := 69403392931388643862883449239448767985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (411145362586349005437537094514077, 1)], hprime := hprime_11702, heq := rfl },
  { C := 3380195, D := 1824768, P := 2464590326257, Q := 2282703521280, lo := 651844, hi := 1303686, k := 12780375845965, N0 := 69402266762541664601346850333271053235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (425609, 1), (19605419, 1), (276273961, 1), (1248416509619, 1)], hprime := hprime_11703, heq := rfl },
  { C := 3380195, D := 1824768, P := 2464470350581, Q := 2282592399360, lo := 651928, hi := 1303853, k := 12778108553665, N0 := 69395509941335118677146960141532329535, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (383, 1), (2221, 1), (4072751, 1), (9127829544802938443, 1)], hprime := hprime_11704, heq := rfl },
  { C := 3380195, D := 1824768, P := 2464230399229, Q := 2282370155520, lo := 652096, hi := 1304189, k := 12773573969065, N0 := 69381997285709436431705653591168072535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3137, 1), (3391, 1), (13339, 1), (20276544744290842648393, 1)], hprime := hprime_11705, heq := rfl },
  { C := 3380195, D := 1824768, P := 2464190407337, Q := 2282333114880, lo := 652124, hi := 1304245, k := 12772818204965, N0 := 69379745304355375820811904662992406235, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (23, 1), (53, 1), (940515501507268732832521739171, 1)], hprime := hprime_11706, heq := rfl },
  { C := 3380195, D := 1824768, P := 61200554573, Q := 56683952640, lo := 652141, hi := 1304279, k := 317217093305, N0 := 42795183318310181956982295104801095, pe := [(5, 1), (7, 1), (23, 1), (223, 1), (238393356088962938790531683173, 1)], hprime := hprime_11707, heq := rfl },
  { C := 3380195, D := 1824768, P := 2463890468147, Q := 2282055310080, lo := 652334, hi := 1304666, k := 12767149974215, N0 := 69362856609157279798156985976877980985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (4129, 1), (613563229, 1), (7619899242759841571, 1)], hprime := hprime_11708, heq := rfl },
  { C := 3380195, D := 1824768, P := 2463530541119, Q := 2281721944320, lo := 652587, hi := 1305170, k := 12760348097315, N0 := 69342592888584940979106886594601944285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (92757944645060885647544877829489, 1)], hprime := hprime_11709, heq := rfl },
  { C := 3380195, D := 1824768, P := 1838697220511, Q := 1702998984960, lo := 6526539, hi := 13053075, k := 952289798915, N0 := 38628159473175553523135657224333612285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (1657, 1), (42169, 1), (43500106834256093135249, 1)], hprime := hprime_11710, heq := rfl },
  { C := 3380195, D := 1824768, P := 2463410565443, Q := 2281610822400, lo := 652671, hi := 1305339, k := 12758080805015, N0 := 69335838972919101108062502689252058985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (43, 1), (53, 1), (911, 1), (2530962312053177678100806467, 1)], hprime := hprime_11711, heq := rfl },
  { C := 3380195, D := 1824768, P := 2463210605983, Q := 2281425619200, lo := 652811, hi := 1305619, k := 12754301984515, N0 := 69324583177763004732587399019678687485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (161238894443899, 1), (38015205835823369, 1)], hprime := hprime_11712, heq := rfl },
  { C := 3380195, D := 1824768, P := 2463110626253, Q := 2281333017600, lo := 652881, hi := 1305760, k := 12752412574265, N0 := 69318955622819473768099317265834081735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2874516094663880313833685144757789, 1)], hprime := hprime_11713, heq := rfl },
  { C := 3380195, D := 1824768, P := 2462990650577, Q := 2281221895680, lo := 652966, hi := 1305928, k := 12750145281965, N0 := 69312202858405611767173152832449585235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3697, 1), (777450925414872998798227082737, 1)], hprime := hprime_11714, heq := rfl },
  { C := 3380195, D := 1824768, P := 2462930662739, Q := 2281166334720, lo := 653008, hi := 1306013, k := 12749011635815, N0 := 69308826599547106967079879844896485785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (907, 1), (5522899, 1), (81965077116764349479509, 1)], hprime := hprime_11715, heq := rfl },
  { C := 3380195, D := 1824768, P := 2462790691117, Q := 2281036692480, lo := 653106, hi := 1306210, k := 12746366461465, N0 := 69300948982002811841895081616151861735, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (71551, 1), (341681, 1), (409575039112961355437, 1)], hprime := hprime_11716, heq := rfl },
  { C := 3380195, D := 1824768, P := 2462690711387, Q := 2280944090880, lo := 653177, hi := 1306350, k := 12744477051215, N0 := 69295322386435929102505516088945079985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11864196893075389, 1), (242202325055672551, 1)], hprime := hprime_11717, heq := rfl },
  { C := 3380195, D := 1824768, P := 2462670715441, Q := 2280925570560, lo := 653191, hi := 1306378, k := 12744099169165, N0 := 69294197094733313932487560589979090035, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (5281, 1), (11003, 1), (50599, 1), (2707280059852814317, 1)], hprime := hprime_11718, heq := rfl },
  { C := 3380195, D := 1824768, P := 2462390772197, Q := 2280666286080, lo := 653388, hi := 1306772, k := 12738808820465, N0 := 69278443970273349777334699831093054735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (220987396833357309613661142382153, 1)], hprime := hprime_11719, heq := rfl },
  { C := 3380195, D := 1824768, P := 2462270796521, Q := 2280555164160, lo := 653472, hi := 1306941, k := 12736541528165, N0 := 69271693179434306982325483063934939035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (599, 1), (1553, 1), (19668471293886569785170571, 1)], hprime := hprime_11720, heq := rfl },
  { C := 3380195, D := 1824768, P := 2462210808683, Q := 2280499603200, lo := 653514, hi := 1307026, k := 12735407882015, N0 := 69268317907363211785190683909495029985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18251, 1), (157384047537187625517230703089, 1)], hprime := hprime_11721, heq := rfl },
  { C := 3380195, D := 1824768, P := 2462010849223, Q := 2280314400000, lo := 653655, hi := 1307307, k := 12731629061515, N0 := 69257067594359390981707101534994938485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (875659, 1), (476570713, 1), (20421355537910141, 1)], hprime := hprime_11722, heq := rfl },
  { C := 3380195, D := 1824768, P := 2461970857331, Q := 2280277359360, lo := 653683, hi := 1307364, k := 12730873297415, N0 := 69254817641401672332450215485996385785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (6427, 1), (27031, 1), (403188795443318787628727, 1)], hprime := hprime_11723, heq := rfl },
  { C := 3380195, D := 1824768, P := 2461910869493, Q := 2280221798400, lo := 653726, hi := 1307448, k := 12729739651265, N0 := 69251442780491997803214780428686972735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (6211, 1), (24334724253352991258959327021, 1)], hprime := hprime_11724, heq := rfl },
  { C := 3380195, D := 1824768, P := 2461730905979, Q := 2280055115520, lo := 653853, hi := 1307702, k := 12726338712815, N0 := 69241318691156679016987712173315328785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229519, 1), (13854851, 1), (902937232496299161911, 1)], hprime := hprime_11725, heq := rfl },
  { C := 3380195, D := 1824768, P := 2461670918141, Q := 2279999554560, lo := 653895, hi := 1307787, k := 12725205066665, N0 := 69237944159176141022071768393710312535, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (31, 1), (53, 1), (8015989, 1), (56917006881084843442517, 1)], hprime := hprime_11726, heq := rfl },
  { C := 3380195, D := 1824768, P := 2461590934357, Q := 2279925473280, lo := 653951, hi := 1307900, k := 12723693538465, N0 := 69233444911118976792196978851122000735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5521, 1), (120929, 1), (970069, 1), (4432796971946747809, 1)], hprime := hprime_11727, heq := rfl },
  { C := 3380195, D := 1824768, P := 2461530946519, Q := 2279869912320, lo := 653994, hi := 1307984, k := 12722559892315, N0 := 69230070571013768442300738316844549285, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (21585189566601690347255471765723, 1)], hprime := hprime_11728, heq := rfl },
  { C := 3380195, D := 1824768, P := 2461430966789, Q := 2279777310720, lo := 654064, hi := 1308125, k := 12720670482065, N0 := 69224446853576830378206721469551239535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (337, 1), (1066693, 1), (347196266060884521108263, 1)], hprime := hprime_11729, heq := rfl },
  { C := 3380195, D := 1824768, P := 2461370978951, Q := 2279721749760, lo := 654107, hi := 1308210, k := 12719536835915, N0 := 69221072732757713051190141787076719285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1027471, 1), (2793711053944279491019077529, 1)], hprime := hprime_11730, heq := rfl },
  { C := 3380195, D := 1824768, P := 2461231007329, Q := 2279592107520, lo := 654205, hi := 1308408, k := 12716891661565, N0 := 69213200103971988696517627936848780035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1637, 1), (4508133809, 1), (388916336083445299373, 1)], hprime := hprime_11731, heq := rfl },
  { C := 3380195, D := 1824768, P := 2461171019491, Q := 2279536546560, lo := 654248, hi := 1308493, k := 12715758015415, N0 := 69209826257260485148100624319127923785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2869990721843685886299009924077459, 1)], hprime := hprime_11732, heq := rfl },
  { C := 3380195, D := 1824768, P := 2461011051923, Q := 2279388384000, lo := 654361, hi := 1308719, k := 12712734959015, N0 := 69200829734720975894267992900177680985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (471792989845787, 1), (99710918514957677, 1)], hprime := hprime_11733, heq := rfl },
  { C := 3380195, D := 1824768, P := 2460831088409, Q := 2279221701120, lo := 654488, hi := 1308973, k := 12709334020565, N0 := 69190709345838443119135201518980501035, pe := [(5, 1), (7, 2), (13, 3), (43, 1), (53, 1), (1085681, 1), (1453339, 1), (35746880719554479, 1)], hprime := hprime_11734, heq := rfl },
  { C := 3380195, D := 1824768, P := 2460811092463, Q := 2279203180800, lo := 654502, hi := 1309002, k := 12708956138515, N0 := 69189584903869430662775931820750869485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9209, 1), (44201, 1), (287857, 1), (5473001, 1), (4474109084503, 1)], hprime := hprime_11735, heq := rfl },
  { C := 3380195, D := 1824768, P := 1793206443361, Q := 1660865256960, lo := 65451999, hi := 130903995, k := 92608135165, N0 := 36740418426619502894010456931441836035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (659, 1), (8543, 1), (12853, 1), (345164933887455612629, 1)], hprime := hprime_11736, heq := rfl },
  { C := 3380195, D := 1824768, P := 2460711112733, Q := 2279110579200, lo := 654573, hi := 1309143, k := 12707066728265, N0 := 69183962831078175270279371361979543735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (63977, 1), (303143, 1), (79853639, 1), (1852473656361941, 1)], hprime := hprime_11737, heq := rfl },
  { C := 3380195, D := 1824768, P := 2460691116787, Q := 2279092058880, lo := 654587, hi := 1309171, k := 12706688846215, N0 := 69182838443930685569640016876700644985, pe := [(5, 1), (7, 2), (13, 1), (53, 2), (113, 1), (504617640811, 1), (135611440175190563, 1)], hprime := hprime_11738, heq := rfl },
  { C := 3380195, D := 1824768, P := 2460471161381, Q := 2278888335360, lo := 654743, hi := 1309483, k := 12702532143665, N0 := 69170470788345049175526184881090819535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2868358730596933409725323859883509, 1)], hprime := hprime_11739, heq := rfl },
  { C := 3380195, D := 1824768, P := 2460231210029, Q := 2278666091520, lo := 654913, hi := 1309822, k := 12697997559065, N0 := 69156980061328469218050963511019682535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (2659, 1), (3734329, 1), (22660956113, 1), (55654992347, 1)], hprime := hprime_11740, heq := rfl },
  { C := 3380195, D := 1824768, P := 134907754391, Q := 124951559040, lo := 655083, hi := 1310163, k := 696118919195, N0 := 207949557021633505806025169821253605, pe := [(5, 1), (7, 2), (23, 1), (19081, 1), (126859, 1), (15245499708853535091037, 1)], hprime := hprime_11741, heq := rfl },
  { C := 3380195, D := 1824768, P := 2459991258677, Q := 2278443847680, lo := 655083, hi := 1310163, k := 12693462974465, N0 := 69143490650028435397853707251766132735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1019, 1), (401968304940227879628335330633, 1)], hprime := hprime_11742, heq := rfl },
  { C := 3380195, D := 1824768, P := 59731860691, Q := 55323648000, lo := 655158, hi := 1310312, k := 308178913255, N0 := 40765827270839115362128694972446745, pe := [(5, 1), (23, 1), (233, 1), (2309, 1), (6765785280827, 1), (97386858095677, 1)], hprime := hprime_11743, heq := rfl },
  { C := 3380195, D := 1824768, P := 2459671323541, Q := 2278147522560, lo := 655310, hi := 1310616, k := 12687416861665, N0 := 69125506814965239851134200189588757535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (150893, 1), (54746012763816060249301979, 1)], hprime := hprime_11744, heq := rfl },
  { C := 3380195, D := 1824768, P := 2459611335703, Q := 2278091961600, lo := 655352, hi := 1310702, k := 12686283215515, N0 := 69122135106293123775793889876946480485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (887, 1), (122527, 1), (265314083, 1), (3427805388921673, 1)], hprime := hprime_11745, heq := rfl },
  { C := 3380195, D := 1824768, P := 2459391380297, Q := 2277888238080, lo := 655508, hi := 1311014, k := 12682126512965, N0 := 69109772878038240197951663963459202235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3257, 1), (6679, 1), (19051, 1), (673351229, 1), (10269837298297, 1)], hprime := hprime_11746, heq := rfl },
  { C := 3380195, D := 1824768, P := 2459331392459, Q := 2277832677120, lo := 655551, hi := 1311099, k := 12680992866815, N0 := 69106401553116783412650760141472054785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15942907, 1), (35685598589, 1), (5036983339608533, 1)], hprime := hprime_11747, heq := rfl },
  { C := 3380195, D := 1824768, P := 2459311396513, Q := 2277814156800, lo := 655565, hi := 1311128, k := 12680614984765, N0 := 69105277796416805402790430605126583235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2865655309824458030387328658723889, 1)], hprime := hprime_11748, heq := rfl },
  { C := 3380195, D := 1824768, P := 2459271404621, Q := 2277777116160, lo := 655594, hi := 1311184, k := 12679859220665, N0 := 69103030310427610760929729138911006535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (177660064242071, 1), (1240728216801984983, 1)], hprime := hprime_11749, heq := rfl },
  { C := 3380195, D := 1824768, P := 2459131432999, Q := 2277647473920, lo := 655693, hi := 1311383, k := 12677214046315, N0 := 69095164397278423981946828875147835285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (157, 1), (37811, 1), (20985278459023721341503479, 1)], hprime := hprime_11750, heq := rfl },
  { C := 3380195, D := 1824768, P := 2458911477593, Q := 2277443750400, lo := 655850, hi := 1311696, k := 12673057343765, N0 := 69082804581170541655780872331492800235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1549, 1), (2633, 1), (4000260683, 1), (175586904951798799, 1)], hprime := hprime_11751, heq := rfl },
  { C := 3380195, D := 1824768, P := 1838437273213, Q := 1702758220800, lo := 6559454, hi := 13118905, k := 947377332265, N0 := 38617238041339434627888426744032075735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (8659051, 1), (891146104291, 1), (1321828404497, 1)], hprime := hprime_11752, heq := rfl },
  { C := 3380195, D := 1824768, P := 2458611538403, Q := 2277165945600, lo := 656063, hi := 1312123, k := 12667389113015, N0 := 69065952068177464408269994192862022985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (733339, 1), (146179963, 1), (26716779554321611627, 1)], hprime := hprime_11753, heq := rfl },
  { C := 3380195, D := 1824768, P := 2458591542457, Q := 2277147425280, lo := 656077, hi := 1312151, k := 12667011230965, N0 := 69064828640406622932729155934220948235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (701, 1), (797, 1), (10781, 1), (67926032242994159876611, 1)], hprime := hprime_11754, heq := rfl },
  { C := 3380195, D := 1824768, P := 2458491562727, Q := 2277054823680, lo := 656148, hi := 1312294, k := 12665121820715, N0 := 69059211638606222444324752673392406485, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (311, 1), (166013, 1), (633013, 1), (354749899341395143, 1)], hprime := hprime_11755, heq := rfl },
  { C := 3380195, D := 1824768, P := 2458471566781, Q := 2277036303360, lo := 656163, hi := 1312322, k := 12664743938665, N0 := 69058088265656903724503829627702064535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (3967, 1), (44111, 1), (527905865791155941028547, 1)], hprime := hprime_11756, heq := rfl },
  { C := 3380195, D := 1824768, P := 2458311599213, Q := 2276888140800, lo := 656277, hi := 1312550, k := 12661720882265, N0 := 69049101610991490500255936539883725735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (195887, 1), (2088176053159978553643512021, 1)], hprime := hprime_11757, heq := rfl },
  { C := 3380195, D := 1824768, P := 2458131635699, Q := 2276721457920, lo := 656405, hi := 1312807, k := 12658319943815, N0 := 69038992323467315758405975781209937785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2203, 1), (10036889, 1), (129477277584207680709377, 1)], hprime := hprime_11758, heq := rfl },
  { C := 3380195, D := 1824768, P := 1838397281321, Q := 1702721180160, lo := 6564548, hi := 13129093, k := 946621568165, N0 := 38615557958110761687150179317900979035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (1004537, 1), (19205738796020391770330779, 1)], hprime := hprime_11759, heq := rfl },
  { C := 3380195, D := 1824768, P := 2458011660023, Q := 2276610336000, lo := 656490, hi := 1312978, k := 12656052651515, N0 := 69032253209612619931738699372557908485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1901, 1), (461309, 1), (3264305059868089178451871, 1)], hprime := hprime_11760, heq := rfl },
  { C := 3380195, D := 1824768, P := 2457991664077, Q := 2276591815680, lo := 656505, hi := 1313006, k := 12655674769465, N0 := 69031130055949392234797437178670497735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (863, 1), (8739820217, 1), (1075151627203137403, 1)], hprime := hprime_11761, heq := rfl },
  { C := 3380195, D := 1824768, P := 2457711720833, Q := 2276332531200, lo := 656704, hi := 1313406, k := 12650384420765, N0 := 69015406864040852702718282690884571235, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (35279, 1), (823489, 1), (445751120949936463339, 1)], hprime := hprime_11762, heq := rfl },
  { C := 3380195, D := 1824768, P := 2457391785697, Q := 2276036206080, lo := 656933, hi := 1313863, k := 12644338307965, N0 := 68997439694720574894853000365729967235, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (131, 1), (263759, 1), (811439371, 1), (2373245109811997, 1)], hprime := hprime_11763, heq := rfl },
  { C := 3380195, D := 1824768, P := 2457331797859, Q := 2275980645120, lo := 656976, hi := 1313949, k := 12643204661815, N0 := 68994071110875255895547857191279459785, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (4478899, 1), (7895233421, 1), (372845175967213, 1)], hprime := hprime_11764, heq := rfl },
  { C := 3380195, D := 1824768, P := 2457211822183, Q := 2275869523200, lo := 657062, hi := 1314120, k := 12640937369515, N0 := 68987334189881470297677189300656742485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10177, 1), (50263, 1), (5592602031637598330221889, 1)], hprime := hprime_11765, heq := rfl },
  { C := 3380195, D := 1824768, P := 2457091846507, Q := 2275758401280, lo := 657147, hi := 1314292, k := 12638670077215, N0 := 68980597597816821234126012687738421985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (97666972318129, 1), (29288151436404679691, 1)], hprime := hprime_11766, heq := rfl },
  { C := 3380195, D := 1824768, P := 2457031858669, Q := 2275702840320, lo := 657190, hi := 1314378, k := 12637536431065, N0 := 68977229425132922902720233610418410535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (13831, 1), (139297, 1), (2552581, 1), (1179768194818139, 1)], hprime := hprime_11767, heq := rfl },
  { C := 3380195, D := 1824768, P := 1838337293483, Q := 1702665619200, lo := 6572204, hi := 13144406, k := 945487922015, N0 := 38613037901794655720692702194892749985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (6121721, 1), (6221868181, 1), (689163918630899, 1)], hprime := hprime_11768, heq := rfl },
  { C := 3380195, D := 1824768, P := 2456971870831, Q := 2275647279360, lo := 657233, hi := 1314463, k := 12636402784915, N0 := 68973861334681308704894327352524498285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (5112755219993, 1), (29443448306587232077, 1)], hprime := hprime_11769, heq := rfl },
  { C := 3380195, D := 1824768, P := 2456911882993, Q := 2275591718400, lo := 657276, hi := 1314549, k := 12635269138765, N0 := 68970493326461978640648293914056685235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1307, 1), (20807879, 1), (34914438733, 1), (430298230223, 1)], hprime := hprime_11770, heq := rfl },
  { C := 3380195, D := 1824768, P := 2456731919479, Q := 2275425035520, lo := 657405, hi := 1314807, k := 12631868200315, N0 := 68960389795197693249389430515209841285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (24137, 1), (552659, 1), (214373897614745320341173, 1)], hprime := hprime_11771, heq := rfl },
  { C := 3380195, D := 1824768, P := 2456691927587, Q := 2275387994880, lo := 657434, hi := 1314864, k := 12631112436215, N0 := 68958144666533977103485083205875774985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (167, 1), (419, 1), (2417, 1), (994585757961356373857287, 1)], hprime := hprime_11772, heq := rfl },
  { C := 3380195, D := 1824768, P := 2456611943803, Q := 2275313913600, lo := 657491, hi := 1314979, k := 12629600908015, N0 := 68953654518849590323116219013109107985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (367, 1), (4880279, 1), (2371251131, 1), (21718011679943, 1)], hprime := hprime_11773, heq := rfl },
  { C := 3380195, D := 1824768, P := 2456332000559, Q := 2275054629120, lo := 657691, hi := 1315380, k := 12624310559315, N0 := 68937940153206214461943413810391162285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6151, 1), (28211, 1), (16474294618978468218436019, 1)], hprime := hprime_11774, heq := rfl },
  { C := 3380195, D := 1824768, P := 2456312004613, Q := 2275036108800, lo := 657706, hi := 1315408, k := 12623932677265, N0 := 68936817767044305345080964597814010735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (55624006331, 1), (213247848005497388959, 1)], hprime := hprime_11775, heq := rfl },
  { C := 3380195, D := 1824768, P := 2456212024883, Q := 2274943507200, lo := 657777, hi := 1315552, k := 12622043267015, N0 := 68931205973288566650068506567305084985, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (30661, 1), (700955833383906882895586203, 1)], hprime := hprime_11776, heq := rfl },
  { C := 3380195, D := 1824768, P := 2456032061369, Q := 2274776824320, lo := 657906, hi := 1315810, k := 12618642328565, N0 := 68921105320154225934105191848371713035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (9309505054857827137218470919187, 1)], hprime := hprime_11777, heq := rfl },
  { C := 3380195, D := 1824768, P := 2455892089747, Q := 2274647182080, lo := 658007, hi := 1316011, k := 12615997154215, N0 := 68913249768272839986186266832297040985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (349893281, 1), (1738427659, 1), (361393124677357, 1)], hprime := hprime_11778, heq := rfl },
  { C := 3380195, D := 1824768, P := 2455792110017, Q := 2274554580480, lo := 658079, hi := 1316154, k := 12614107743965, N0 := 68907638933893749516272325028425939235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (397, 1), (11318642389, 1), (1094508466409246093, 1)], hprime := hprime_11779, heq := rfl },
  { C := 3380195, D := 1824768, P := 2455772114071, Q := 2274536060160, lo := 658093, hi := 1316183, k := 12613729861915, N0 := 68906516794428692800149494274127085285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1972441, 1), (47541029, 1), (135180517, 1), (225416825143, 1)], hprime := hprime_11780, heq := rfl },
  { C := 3380195, D := 1824768, P := 2455712126233, Q := 2274480499200, lo := 658136, hi := 1316269, k := 12612596215765, N0 := 68903150430855045407500917224181256235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4099, 1), (50823041, 1), (144666229, 1), (94808240420599, 1)], hprime := hprime_11781, heq := rfl },
  { C := 3380195, D := 1824768, P := 2455432182989, Q := 2274221214720, lo := 658337, hi := 1316671, k := 12607305867065, N0 := 68887441821471558896919209381290254535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2856622095022664685752403457652509, 1)], hprime := hprime_11782, heq := rfl },
  { C := 3380195, D := 1824768, P := 2455412187043, Q := 2274202694400, lo := 658352, hi := 1316700, k := 12606927985015, N0 := 68886319846471070447956124265843598985, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (69672574853695018734373529546779, 1)], hprime := hprime_11783, heq := rfl },
  { C := 3380195, D := 1824768, P := 2455372195151, Q := 2274165653760, lo := 658380, hi := 1316758, k := 12606172220915, N0 := 68884075923880854927889911641425654285, pe := [(5, 1), (7, 2), (13, 2), (31, 1), (53, 1), (1117, 1), (700129, 1), (1294783762204421454703, 1)], hprime := hprime_11784, heq := rfl },
  { C := 3380195, D := 1824768, P := 2455132243799, Q := 2273943409920, lo := 658553, hi := 1317103, k := 12601637636315, N0 := 68870613155840880387571448876228245285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1019731, 1), (189948246253, 1), (14744354800388113, 1)], hprime := hprime_11785, heq := rfl },
  { C := 3380195, D := 1824768, P := 2455112247853, Q := 2273924889600, lo := 658567, hi := 1317132, k := 12601259754265, N0 := 68869491317894198827908151793158421735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (4980413889457, 1), (44109366557424358529, 1)], hprime := hprime_11786, heq := rfl },
  { C := 3380195, D := 1824768, P := 2454832304609, Q := 2273665605120, lo := 658769, hi := 1317534, k := 12595969405565, N0 := 68853786546017305217720508856818716035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10711, 1), (121963, 1), (2185659197641288250530213, 1)], hprime := hprime_11787, heq := rfl },
  { C := 3380195, D := 1824768, P := 2454772316771, Q := 2273610044160, lo := 658812, hi := 1317621, k := 12594835759415, N0 := 68850421470749442584489939311215107785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (57349, 1), (380033771578272800478572861, 1)], hprime := hprime_11788, heq := rfl },
  { C := 3380195, D := 1824768, P := 2454712328933, Q := 2273554483200, lo := 658855, hi := 1317707, k := 12593702113265, N0 := 68847056477713864084839242585037598735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (149, 1), (2179, 1), (15749589098839, 1), (19252511276689, 1)], hprime := hprime_11789, heq := rfl },
  { C := 3380195, D := 1824768, P := 2454692332987, Q := 2273535962880, lo := 658870, hi := 1317736, k := 12593324231215, N0 := 68845934831642512170195648747295339985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (337, 1), (499, 1), (5939, 1), (150450509369989623113233, 1)], hprime := hprime_11790, heq := rfl },
  { C := 3380195, D := 1824768, P := 2454632345149, Q := 2273480401920, lo := 658913, hi := 1317822, k := 12592190585065, N0 := 68842569948249979181984782447019296535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2633, 1), (33119, 1), (867679, 1), (37729638788883718373, 1)], hprime := hprime_11791, heq := rfl },
  { C := 3380195, D := 1824768, P := 2454512369473, Q := 2273369280000, lo := 658999, hi := 1317995, k := 12589923292765, N0 := 68835840428161765606302668304745507235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (49123, 1), (4844233, 1), (14733674093, 1), (814153676047, 1)], hprime := hprime_11792, heq := rfl },
  { C := 3380195, D := 1824768, P := 2454272418121, Q := 2273147036160, lo := 659172, hi := 1318341, k := 12585388708165, N0 := 68822382374772748057896913853311119035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (24160999, 1), (1836166513, 1), (64330286545436207, 1)], hprime := hprime_11793, heq := rfl },
  { C := 3380195, D := 1824768, P := 2454232426229, Q := 2273109995520, lo := 659201, hi := 1318399, k := 12584632944065, N0 := 68820139493791464896509090274957097535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (18743, 1), (91951, 1), (27471709, 1), (21847177766023, 1)], hprime := hprime_11794, heq := rfl },
  { C := 3380195, D := 1824768, P := 2454212430283, Q := 2273091475200, lo := 659215, hi := 1318428, k := 12584255062015, N0 := 68819018067006204004745157289017769985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6280517, 1), (34645704683, 1), (13115245087069949, 1)], hprime := hprime_11795, heq := rfl },
  { C := 3380195, D := 1824768, P := 2453872499201, Q := 2272776629760, lo := 659461, hi := 1318919, k := 12577831067165, N0 := 68799955209605599115616134458292888035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3256054049, 1), (876212175916702167510641, 1)], hprime := hprime_11796, heq := rfl },
  { C := 3380195, D := 1824768, P := 2453692535687, Q := 2272609946880, lo := 659591, hi := 1319179, k := 12574430128715, N0 := 68789864177648502028497939612213122485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (6680505266057644554318707987557, 1)], hprime := hprime_11797, heq := rfl },
  { C := 3380195, D := 1824768, P := 2453672539741, Q := 2272591426560, lo := 659605, hi := 1319207, k := 12574052246665, N0 := 68788742997560093537473625084552092535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (170639333, 1), (72998759501817841563637, 1)], hprime := hprime_11798, heq := rfl },
  { C := 3380195, D := 1824768, P := 2453612551903, Q := 2272535865600, lo := 659649, hi := 1319294, k := 12572918600515, N0 := 68785379512116390820120596714519735485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (191, 1), (354987813307, 1), (59002787588728619, 1)], hprime := hprime_11799, heq := rfl },
  { C := 3380195, D := 1824768, P := 2453572560011, Q := 2272498824960, lo := 659677, hi := 1319352, k := 12572162836415, N0 := 68783137234171857971651840478623774785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1307, 1), (1381, 1), (3912018004387, 1), (403947200843471, 1)], hprime := hprime_11800, heq := rfl },
  { C := 3380195, D := 1824768, P := 2453392596497, Q := 2272332142080, lo := 659808, hi := 1319612, k := 12568761897965, N0 := 68773047435699022888231737923935497235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (468961897, 1), (10550178677, 1), (2539263516103, 1)], hprime := hprime_11801, heq := rfl },
  { C := 3380195, D := 1824768, P := 2453332608659, Q := 2272276581120, lo := 659851, hi := 1319699, k := 12567628251815, N0 := 68769684334005979460918116044558269785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (159457, 1), (24070070469359258240423909, 1)], hprime := hprime_11802, heq := rfl },
  { C := 3380195, D := 1824768, P := 2452892697847, Q := 2271869134080, lo := 660169, hi := 1320336, k := 12559314846715, N0 := 68745024100910120631114336189367188485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (105983, 1), (217749767, 1), (3984725424389739329, 1)], hprime := hprime_11803, heq := rfl },
  { C := 3380195, D := 1824768, P := 2452712734333, Q := 2271702451200, lo := 660300, hi := 1320596, k := 12555913908265, N0 := 68734937098334946089409909495166283735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1924167552259, 1), (211616411990961646553, 1)], hprime := hprime_11804, heq := rfl },
  { C := 3380195, D := 1824768, P := 2452672742441, Q := 2271665410560, lo := 660329, hi := 1320654, k := 12555158144165, N0 := 68732695642713254576739881453531315035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (4283, 1), (37693, 1), (2185973, 1), (71473342859840939, 1)], hprime := hprime_11805, heq := rfl },
  { C := 3380195, D := 1824768, P := 2452492778927, Q := 2271498727680, lo := 660459, hi := 1320915, k := 12551757205715, N0 := 68722609544693205504414055773017501485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (569, 1), (74752428606723828425579912093, 1)], hprime := hprime_11806, heq := rfl },
  { C := 3380195, D := 1824768, P := 2452412795143, Q := 2271424646400, lo := 660517, hi := 1321031, k := 12550245677515, N0 := 68718127072022004524833321393353426485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3313, 1), (45269845373883170743326134237, 1)], hprime := hprime_11807, heq := rfl },
  { C := 3380195, D := 1824768, P := 2452292819467, Q := 2271313524480, lo := 660604, hi := 1321205, k := 12547978385215, N0 := 68711403637122816834061795888610977985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (131, 1), (2683, 1), (1366837489, 1), (9520168984216469, 1)], hprime := hprime_11808, heq := rfl },
  { C := 3380195, D := 1824768, P := 2452192839737, Q := 2271220922880, lo := 660677, hi := 1321350, k := 12546088974965, N0 := 68705801025972139722135136027349796235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2849089820691359723082526893110089, 1)], hprime := hprime_11809, heq := rfl },
  { C := 3380195, D := 1824768, P := 2452112855953, Q := 2271146841600, lo := 660735, hi := 1321467, k := 12544577446765, N0 := 68701319101516166299753553777193049235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (971, 1), (2953, 1), (993562365281417656492215403, 1)], hprime := hprime_11810, heq := rfl },
  { C := 3380195, D := 1824768, P := 2452072864061, Q := 2271109800960, lo := 660764, hi := 1321525, k := 12543821682665, N0 := 68699078194109702344282677865065408535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (659, 1), (430250323, 1), (520856521, 1), (665182660993, 1)], hprime := hprime_11811, heq := rfl },
  { C := 3380195, D := 1824768, P := 2452012876223, Q := 2271054240000, lo := 660807, hi := 1321612, k := 12542688036515, N0 := 68695716901526909855726258013062363485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (406953093223108971035966102977177, 1)], hprime := hprime_11812, heq := rfl },
  { C := 3380195, D := 1824768, P := 2451592961357, Q := 2270665313280, lo := 661112, hi := 1322222, k := 12534752513465, N0 := 68672190155951318176067757992971825735, pe := [(5, 1), (7, 3), (13, 1), (17, 1), (53, 1), (103049, 1), (33174535382295040489374517, 1)], hprime := hprime_11813, heq := rfl },
  { C := 3380195, D := 1824768, P := 2451333014059, Q := 2270424549120, lo := 661302, hi := 1322600, k := 12529840046815, N0 := 68657627999378230543391277848029674785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (1283, 1), (4259289398292189743657835713, 1)], hprime := hprime_11814, heq := rfl },
  { C := 3380195, D := 1824768, P := 2451273026221, Q := 2270368988160, lo := 661345, hi := 1322687, k := 12528706400665, N0 := 68654267720993609035653289435615186535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3196649, 1), (46873968059625378262740439, 1)], hprime := hprime_11815, heq := rfl },
  { C := 3380195, D := 1824768, P := 2451233034329, Q := 2270331947520, lo := 661374, hi := 1322746, k := 12527950636565, N0 := 68652027581088463660261226504797805035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (379, 1), (941, 1), (255803, 1), (20406611, 1), (52730604662083, 1)], hprime := hprime_11816, heq := rfl },
  { C := 3380195, D := 1824768, P := 2451213038383, Q := 2270313427200, lo := 661389, hi := 1322775, k := 12527572754515, N0 := 68650907524841271661495173842626797485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (2969, 1), (283769, 1), (259920489858551189970923, 1)], hprime := hprime_11817, heq := rfl },
  { C := 3380195, D := 1824768, P := 2450993082977, Q := 2270109703680, lo := 661549, hi := 1323095, k := 12523416051965, N0 := 68638587509158909987987661901203775235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4943, 1), (1675447, 1), (343684358106902317694009, 1)], hprime := hprime_11818, heq := rfl },
  { C := 3380195, D := 1824768, P := 2450813119463, Q := 2269943020800, lo := 661680, hi := 1323357, k := 12520015113515, N0 := 68628508318650728136371153052482294485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (303929704190543, 1), (112814793640342531, 1)], hprime := hprime_11819, heq := rfl },
  { C := 3380195, D := 1824768, P := 2450793123517, Q := 2269924500480, lo := 661695, hi := 1323386, k := 12519637231465, N0 := 68627388454278865782624803635638851735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (91703, 1), (53730040573999, 1), (577576472828437, 1)], hprime := hprime_11820, heq := rfl },
  { C := 3380195, D := 1824768, P := 187455380737, Q := 173620930560, lo := 6618166, hi := 13236329, k := 95741916445, N0 := 401494312545649952770812226403977955, pe := [(5, 1), (7, 1), (1818243744641, 1), (6308981458917533708993, 1)], hprime := hprime_11821, heq := rfl },
  { C := 3380195, D := 1824768, P := 2450573168111, Q := 2269720776960, lo := 661855, hi := 1323707, k := 12515480528915, N0 := 68615070549225130204334027392819042285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1123, 1), (335729, 1), (88142566961, 1), (5036502098021, 1)], hprime := hprime_11822, heq := rfl },
  { C := 3380195, D := 1824768, P := 2450373208651, Q := 2269535573760, lo := 662001, hi := 1323999, k := 12511701708415, N0 := 68603873413098382449168201580529766785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (25991957, 1), (709472353, 1), (154271930598088879, 1)], hprime := hprime_11823, heq := rfl },
  { C := 3380195, D := 1824768, P := 2450333216759, Q := 2269498533120, lo := 662030, hi := 1324057, k := 12510945944315, N0 := 68601634095516078409574866843973377285, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (1051, 1), (106109, 1), (125659757973515833630267, 1)], hprime := hprime_11824, heq := rfl },
  { C := 3380195, D := 1824768, P := 2450213241083, Q := 2269387411200, lo := 662118, hi := 1324232, k := 12508678652015, N0 := 68594916362055257313674523486107139985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1283, 1), (18401473, 1), (91499081, 1), (1316766252283441, 1)], hprime := hprime_11825, heq := rfl },
  { C := 3380195, D := 1824768, P := 2449893305947, Q := 2269091086080, lo := 662351, hi := 1324700, k := 12502632539215, N0 := 68577004014257735225724454111685335985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (193, 1), (307, 1), (277897, 1), (327718594327702990831, 1)], hprime := hprime_11826, heq := rfl },
  { C := 3380195, D := 1824768, P := 2449833318109, Q := 2269035525120, lo := 662395, hi := 1324787, k := 12501498893065, N0 := 68573645709447932923903413365497228535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4219, 1), (29567, 1), (6578575961, 1), (3465144043419953, 1)], hprime := hprime_11827, heq := rfl },
  { C := 3380195, D := 1824768, P := 2449793326217, Q := 2268998484480, lo := 662424, hi := 1324846, k := 12500743128965, N0 := 68571406885259333685789315545497434235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (191, 1), (919, 1), (522570899328313075599104111, 1)], hprime := hprime_11828, heq := rfl },
  { C := 3380195, D := 1824768, P := 2449733338379, Q := 2268942923520, lo := 662468, hi := 1324934, k := 12499609482815, N0 := 68568048717503338273268062831686158785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (2191033721, 1), (1804914244441542554941, 1)], hprime := hprime_11829, heq := rfl },
  { C := 3380195, D := 1824768, P := 1793146455523, Q := 1660809696000, lo := 66260931, hi := 132521859, k := 91474489015, N0 := 36737960318624110891057170442761670985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (894997, 1), (970877, 1), (33191707, 1), (3107158964249, 1)], hprime := hprime_11830, heq := rfl },
  { C := 3380195, D := 1824768, P := 1837917378617, Q := 1702276692480, lo := 6626318, hi := 13252633, k := 937552398965, N0 := 38595399810085869695726801277765924235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (17862281, 1), (881400803, 1), (532236373910453, 1)], hprime := hprime_11831, heq := rfl },
  { C := 3380195, D := 1824768, P := 2449473391081, Q := 2268702159360, lo := 662658, hi := 1325314, k := 12494697016165, N0 := 68553497607467085918154498096316667035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (502961, 1), (48019243, 1), (5117582999774534621, 1)], hprime := hprime_11832, heq := rfl },
  { C := 3380195, D := 1824768, P := 2449073472161, Q := 2268331752960, lo := 662951, hi := 1325899, k := 12487139375165, N0 := 68531114299518141551805889061884676035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (402854983, 1), (1007752182150357414516289, 1)], hprime := hprime_11833, heq := rfl },
  { C := 3380195, D := 1824768, P := 2448933500539, Q := 2268202110720, lo := 663054, hi := 1326105, k := 12484494200815, N0 := 68523281005174994426172540503807520785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (14737, 1), (21523, 1), (1279796605826550880197887, 1)], hprime := hprime_11834, heq := rfl },
  { C := 3380195, D := 1824768, P := 2448893508647, Q := 2268165070080, lo := 663083, hi := 1326163, k := 12483738436715, N0 := 68521043003309236523857170878068718485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (1901, 1), (3331, 1), (5041850252135937133322521, 1)], hprime := hprime_11835, heq := rfl },
  { C := 3380195, D := 1824768, P := 2448513585673, Q := 2267813184000, lo := 663362, hi := 1326721, k := 12476558677765, N0 := 68499783808400168079548340264161962235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (405792386531205640114619473736927, 1)], hprime := hprime_11836, heq := rfl },
  { C := 3380195, D := 1824768, P := 2448473593781, Q := 2267776143360, lo := 663391, hi := 1326779, k := 12475802913665, N0 := 68497546190285069467272377129078289535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (2713, 1), (15626551629503770890374709679, 1)], hprime := hprime_11837, heq := rfl },
  { C := 3380195, D := 1824768, P := 1837857390779, Q := 1702221131520, lo := 6634124, hi := 13268244, k := 936418752815, N0 := 38592880411628036797908306710166488785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3905177, 1), (85940347, 1), (4768503456115095161, 1)], hprime := hprime_11838, heq := rfl },
  { C := 3380195, D := 1824768, P := 2448393609997, Q := 2267702062080, lo := 663450, hi := 1326897, k := 12474291385465, N0 := 68493071063697917754160281284812409735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2840268341849384936933870258544989, 1)], hprime := hprime_11839, heq := rfl },
  { C := 3380195, D := 1824768, P := 2448273634321, Q := 2267590940160, lo := 663538, hi := 1327073, k := 12472024093165, N0 := 68486358647924803963091713583167254035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (491, 1), (503, 1), (1826197, 1), (6226609, 1), (2346339447391, 1)], hprime := hprime_11840, heq := rfl },
  { C := 3380195, D := 1824768, P := 2448233642429, Q := 2267553899520, lo := 663567, hi := 1327132, k := 12471268329065, N0 := 68484121249095796373695411299886512535, pe := [(5, 1), (7, 2), (13, 1), (19, 2), (53, 1), (1123821611096870306986768261267, 1)], hprime := hprime_11841, heq := rfl },
  { C := 3380195, D := 1824768, P := 2448113666753, Q := 2267442777600, lo := 663655, hi := 1327308, k := 12469001036765, N0 := 68477409271894864628386165301847219235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2839618879199455302856569160350289, 1)], hprime := hprime_11842, heq := rfl },
  { C := 3380195, D := 1824768, P := 2448093670807, Q := 2267424257280, lo := 663670, hi := 1327337, k := 12468623154715, N0 := 68476290641007264278337908176395264485, pe := [(5, 1), (7, 2), (13, 2), (23, 1), (53, 1), (13217, 1), (2478473, 1), (554247049, 1), (74724541747, 1)], hprime := hprime_11843, heq := rfl },
  { C := 3380195, D := 1824768, P := 2447933703239, Q := 2267276094720, lo := 663788, hi := 1327572, k := 12465600098315, N0 := 68467341922835598012271342450484023285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (43, 2), (53, 1), (83, 1), (9355186242713, 1), (63792124557859, 1)], hprime := hprime_11844, heq := rfl },
  { C := 3380195, D := 1824768, P := 2447913707293, Q := 2267257574400, lo := 663802, hi := 1327602, k := 12465222216265, N0 := 68466223374180281795802958144458167735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1005407317, 1), (4279940633, 1), (659795455474849, 1)], hprime := hprime_11845, heq := rfl },
  { C := 3380195, D := 1824768, P := 2447873715401, Q := 2267220533760, lo := 663832, hi := 1327661, k := 12464466452165, N0 := 68463986304280410740726147138881823035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (47367329, 1), (304249444446652840414693, 1)], hprime := hprime_11846, heq := rfl },
  { C := 3380195, D := 1824768, P := 2447633764049, Q := 2266998289920, lo := 664008, hi := 1328014, k := 12459931867565, N0 := 68450564652382502990344094086734014035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (257, 1), (439, 1), (27481, 1), (39804461880384637310041, 1)], hprime := hprime_11847, heq := rfl },
  { C := 3380195, D := 1824768, P := 2447373816751, Q := 2266757525760, lo := 664200, hi := 1328396, k := 12455019400915, N0 := 68436026014242677561511240297656234285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (148313987, 1), (19134424588547536092456757, 1)], hprime := hprime_11848, heq := rfl },
  { C := 3380195, D := 1824768, P := 2447313828913, Q := 2266701964800, lo := 664244, hi := 1328485, k := 12453885754765, N0 := 68432671163188808870044857967364293235, pe := [(5, 1), (7, 1), (13, 3), (31, 1), (53, 1), (1677197, 1), (49093114771, 1), (6578443717873, 1)], hprime := hprime_11849, heq := rfl },
  { C := 3380195, D := 1824768, P := 2447093873507, Q := 2266498241280, lo := 664406, hi := 1328809, k := 12449729052215, N0 := 68420370746200832366407034655828246985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (331, 1), (36306799646981, 1), (12425921152896071, 1)], hprime := hprime_11850, heq := rfl },
  { C := 3380195, D := 1824768, P := 2447033885669, Q := 2266442680320, lo := 664450, hi := 1328897, k := 12448595406065, N0 := 68417016278897622964980058816191435535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13894917623, 1), (204183614584602481250483, 1)], hprime := hprime_11851, heq := rfl },
  { C := 3380195, D := 1824768, P := 2446973897831, Q := 2266387119360, lo := 664494, hi := 1328986, k := 12447461759915, N0 := 68413661893826697697132955795980723285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (13669, 1), (29649733025651090826359793373, 1)], hprime := hprime_11852, heq := rfl },
  { C := 3380195, D := 1824768, P := 2446833926209, Q := 2266257477120, lo := 664598, hi := 1329192, k := 12444816585565, N0 := 68405835315120088147189220824368336035, pe := [(5, 1), (7, 2), (13, 1), (17, 2), (53, 1), (1402200124959812419403466414983, 1)], hprime := hprime_11853, heq := rfl },
  { C := 3380195, D := 1824768, P := 2446713950533, Q := 2266146355200, lo := 664686, hi := 1329369, k := 12442549293265, N0 := 68399127175425749302274039732880338735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (6490555331544525094740451785697, 1)], hprime := hprime_11854, heq := rfl },
  { C := 3380195, D := 1824768, P := 2446613970803, Q := 2266053753600, lo := 664760, hi := 1329517, k := 12440659883015, N0 := 68393537310279112895227666882664532985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (152190953347, 1), (18635410431266867783137, 1)], hprime := hprime_11855, heq := rfl },
  { C := 3380195, D := 1824768, P := 2446533987019, Q := 2265979672320, lo := 664819, hi := 1329635, k := 12439148354815, N0 := 68389065582626372036750314241344086785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (83143325779321, 1), (2623787500508993183, 1)], hprime := hprime_11856, heq := rfl },
  { C := 3380195, D := 1824768, P := 2446414011343, Q := 2265868550400, lo := 664907, hi := 1329812, k := 12436881062515, N0 := 68382358265254874527633861344117081485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (277, 1), (1940881, 1), (753494506020437039720021, 1)], hprime := hprime_11857, heq := rfl },
  { C := 3380195, D := 1824768, P := 2446374019451, Q := 2265831509760, lo := 664937, hi := 1329871, k := 12436125298415, N0 := 68380122565893072365554930662309056785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (46484993399722689684031047040519, 1)], hprime := hprime_11858, heq := rfl },
  { C := 3380195, D := 1824768, P := 2446194055937, Q := 2265664826880, lo := 665070, hi := 1330137, k := 12432724359965, N0 := 68370062371042525370889043101016491235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (599, 1), (130639777, 1), (4527152779, 1), (17136985351, 1)], hprime := hprime_11859, heq := rfl },
  { C := 3380195, D := 1824768, P := 2446174059991, Q := 2265646306560, lo := 665085, hi := 1330166, k := 12432346477915, N0 := 68368944617299289112359429382776261285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2617, 1), (499730939, 1), (69931034872105728403, 1)], hprime := hprime_11860, heq := rfl },
  { C := 3380195, D := 1824768, P := 1837717419157, Q := 1702091489280, lo := 6652410, hi := 13304817, k := 933773578465, N0 := 38587002135018642778031324794647080735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (109, 1), (197, 1), (2161, 1), (174067, 1), (111985554432575231, 1)], hprime := hprime_11861, heq := rfl },
  { C := 3380195, D := 1824768, P := 2445894116747, Q := 2265387022080, lo := 665292, hi := 1330580, k := 12427056129215, N0 := 68353297024270629718043353554050865985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 2), (221980749998845105352043119131, 1)], hprime := hprime_11862, heq := rfl },
  { C := 3380195, D := 1824768, P := 2445874120801, Q := 2265368501760, lo := 665307, hi := 1330610, k := 12426678247165, N0 := 68352179407581200348813527868187468035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9049, 1), (86869, 1), (401411, 1), (8982772909550796199, 1)], hprime := hprime_11863, heq := rfl },
  { C := 3380195, D := 1824768, P := 2445834128909, Q := 2265331461120, lo := 665336, hi := 1330669, k := 12425922483065, N0 := 68349944201613102988213834102936038535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (691, 1), (1789, 1), (19993, 1), (76801, 1), (2877373, 1), (6252351893, 1)], hprime := hprime_11864, heq := rfl },
  { C := 3380195, D := 1824768, P := 2445694157287, Q := 2265201818880, lo := 665440, hi := 1330876, k := 12423277308715, N0 := 68342121268537756693644460792547382485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (4147799, 1), (100623409, 1), (234145848187260101, 1)], hprime := hprime_11865, heq := rfl },
  { C := 3380195, D := 1824768, P := 2445534189719, Q := 2265053656320, lo := 665558, hi := 1331113, k := 12420254252315, N0 := 68333181321809731342764329138753389285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (367, 1), (1871, 1), (38567433958608176589637141, 1)], hprime := hprime_11866, heq := rfl },
  { C := 3380195, D := 1824768, P := 2445474201881, Q := 2264998095360, lo := 665603, hi := 1331202, k := 12419120606165, N0 := 68329828992545909414414046604195157035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (9077170248439177, 1), (18362155681210001, 1)], hprime := hprime_11867, heq := rfl },
  { C := 3380195, D := 1824768, P := 2445394218097, Q := 2264924014080, lo := 665662, hi := 1331321, k := 12417609077965, N0 := 68325359348111033273293472055002557235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9134717, 1), (310169836474436182420328917, 1)], hprime := hprime_11868, heq := rfl },
  { C := 3380195, D := 1824768, P := 2445334230259, Q := 2264868453120, lo := 665706, hi := 1331409, k := 12416475431815, N0 := 68322007210722540989962892765771889785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (89, 1), (868891, 1), (1592906223779377815163367, 1)], hprime := hprime_11869, heq := rfl },
  { C := 3380195, D := 1824768, P := 2445174262691, Q := 2264720290560, lo := 665825, hi := 1331647, k := 12413452375415, N0 := 68313068579711061776360726222795483785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (191, 1), (359, 1), (1091, 1), (2551, 1), (10937, 1), (15249839888950847, 1)], hprime := hprime_11870, heq := rfl },
  { C := 3380195, D := 1824768, P := 2445114274853, Q := 2264664729600, lo := 665869, hi := 1331736, k := 12412318729265, N0 := 68309716743840944649489680604793846735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (5985270167, 1), (8867931571, 1), (27467322439, 1)], hprime := hprime_11871, heq := rfl },
  { C := 3380195, D := 1824768, P := 2445034291069, Q := 2264590648320, lo := 665929, hi := 1331854, k := 12410807201065, N0 := 68305247757264341577008088611010040535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2832479691364890797304917628488909, 1)], hprime := hprime_11872, heq := rfl },
  { C := 3380195, D := 1824768, P := 2444974303231, Q := 2264535087360, lo := 665973, hi := 1331943, k := 12409673554915, N0 := 68301896113269554095156746238335968285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (571, 1), (937, 1), (227207, 1), (3094023397, 1), (579270139171, 1)], hprime := hprime_11873, heq := rfl },
  { C := 3380195, D := 1824768, P := 2444794339717, Q := 2264368404480, lo := 666107, hi := 1332210, k := 12406272616465, N0 := 68291841674678896451081956036870346735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (907, 1), (10597, 1), (554260423, 1), (590000904309617, 1)], hprime := hprime_11874, heq := rfl },
  { C := 3380195, D := 1824768, P := 2444574384311, Q := 2264164680960, lo := 666270, hi := 1332537, k := 12402115913915, N0 := 68279553921462676518744546916953577285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (701, 1), (10928137470119, 1), (369606194583514261, 1)], hprime := hprime_11875, heq := rfl },
  { C := 3380195, D := 1824768, P := 2444434412689, Q := 2264035038720, lo := 666374, hi := 1332745, k := 12399470739565, N0 := 68271735017769252769588941758443782035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (131, 1), (481879, 1), (2360428102734470765776639, 1)], hprime := hprime_11876, heq := rfl },
  { C := 3380195, D := 1824768, P := 2444314437013, Q := 2263923916800, lo := 666463, hi := 1332923, k := 12397203447265, N0 := 68265033456657644611063586221043720735, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (227, 1), (17480077, 1), (3287623746793952690923, 1)], hprime := hprime_11877, heq := rfl },
  { C := 3380195, D := 1824768, P := 2444214457283, Q := 2263831315200, lo := 666537, hi := 1333072, k := 12395314037015, N0 := 68259449073663283776008734665901194985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (6131, 1), (222823, 1), (9909106633, 1), (6745093644161, 1)], hprime := hprime_11878, heq := rfl },
  { C := 3380195, D := 1824768, P := 2444134473499, Q := 2263757233920, lo := 666597, hi := 1333191, k := 12393802508815, N0 := 68254981731732363375124599060639372785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (4651, 1), (16843, 1), (58370128758082702155977, 1)], hprime := hprime_11879, heq := rfl },
  { C := 3380195, D := 1824768, P := 2444074485661, Q := 2263701672960, lo := 666641, hi := 1333280, k := 12392668862665, N0 := 68251631321221837896971348979356788535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6975329, 1), (554916449, 1), (731195441055325229, 1)], hprime := hprime_11880, heq := rfl },
  { C := 3380195, D := 1824768, P := 2444014497823, Q := 2263646112000, lo := 666686, hi := 1333369, k := 12391535216515, N0 := 68248280992943596552397971717500303485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2258329, 1), (1253190919267795230967602791, 1)], hprime := hprime_11881, heq := rfl },
  { C := 3380195, D := 1824768, P := 1837597443481, Q := 1701980367360, lo := 6668167, hi := 13336330, k := 931506286165, N0 := 38581963968550488673173360608381637035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1599915569917084332290000439908009, 1)], hprime := hprime_11882, heq := rfl },
  { C := 3380195, D := 1824768, P := 2443794542417, Q := 2263442388480, lo := 666850, hi := 1333697, k := 12387378513965, N0 := 68235997159466253654034500323560929235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (683681, 1), (17173377751318349877456209, 1)], hprime := hprime_11883, heq := rfl },
  { C := 3380195, D := 1824768, P := 2443734554579, Q := 2263386827520, lo := 666894, hi := 1333786, k := 12386244867815, N0 := 68232647214938671599500529552359573785, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (719, 1), (1831, 1), (8363, 1), (4848972862315039795229, 1)], hprime := hprime_11884, heq := rfl },
  { C := 3380195, D := 1824768, P := 2443614578903, Q := 2263275705600, lo := 666984, hi := 1333965, k := 12383977575515, N0 := 68225947572580359891172206468235160485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (27091, 1), (106013, 1), (437473, 1), (321683551398538103, 1)], hprime := hprime_11885, heq := rfl },
  { C := 3380195, D := 1824768, P := 2443534595119, Q := 2263201624320, lo := 667043, hi := 1334084, k := 12382466047315, N0 := 68221481327079894604686375121987994285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7549, 1), (8541053, 1), (5599428803, 1), (7835907665549, 1)], hprime := hprime_11886, heq := rfl },
  { C := 3380195, D := 1824768, P := 2443494603227, Q := 2263164583680, lo := 667073, hi := 1334143, k := 12381710283215, N0 := 68219248259151184717163374661815143985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (122996237700062534985735695195693, 1)], hprime := hprime_11887, heq := rfl },
  { C := 3380195, D := 1824768, P := 2443434615389, Q := 2263109022720, lo := 667118, hi := 1334233, k := 12380576637065, N0 := 68215898725785023330528767987744284535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (157, 1), (22680181, 1), (46730803563227156458781, 1)], hprime := hprime_11888, heq := rfl },
  { C := 3380195, D := 1824768, P := 2443314639713, Q := 2262997900800, lo := 667207, hi := 1334412, k := 12378309344765, N0 := 68209199905749552957999173097880863235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (92460523, 1), (134763873746685356779409, 1)], hprime := hprime_11889, heq := rfl },
  { C := 3380195, D := 1824768, P := 2443294643767, Q := 2262979380480, lo := 667222, hi := 1334441, k := 12377931462715, N0 := 68208083467722862836747524490458220485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (17599, 1), (5471071, 1), (1546089523894483654589, 1)], hprime := hprime_11890, heq := rfl },
  { C := 3380195, D := 1824768, P := 2443174668091, Q := 2262868258560, lo := 667312, hi := 1334620, k := 12375664170415, N0 := 68201385031438051754257336091249928785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (60804119, 1), (3789375659, 1), (12274541164946279, 1)], hprime := hprime_11891, heq := rfl },
  { C := 3380195, D := 1824768, P := 2443074688361, Q := 2262775656960, lo := 667386, hi := 1334770, k := 12373774760165, N0 := 68195803252466021815898457151267211035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (439, 1), (601, 1), (345755977327013052105017401, 1)], hprime := hprime_11892, heq := rfl },
  { C := 3380195, D := 1824768, P := 2443014700523, Q := 2262720096000, lo := 667431, hi := 1334859, k := 12372641114015, N0 := 68192454294725849364322960213179045985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2827802375895743286930249231315739, 1)], hprime := hprime_11893, heq := rfl },
  { C := 3380195, D := 1824768, P := 2442894724847, Q := 2262608974080, lo := 667521, hi := 1335038, k := 12370373821715, N0 := 68185756625942356861911584795281013485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (9074532396623, 1), (23968385990857151861, 1)], hprime := hprime_11894, heq := rfl },
  { C := 3380195, D := 1824768, P := 2442834737009, Q := 2262553413120, lo := 667565, hi := 1335128, k := 12369240175565, N0 := 68182407914899036811075706315471146035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2003, 1), (1381327, 1), (1021898162560029507390389, 1)], hprime := hprime_11895, heq := rfl },
  { C := 3380195, D := 1824768, P := 2442634777549, Q := 2262368209920, lo := 667715, hi := 1335426, k := 12365461355065, N0 := 68171246138654466495255192856404526535, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (1830851185733, 1), (16967565272310873403, 1)], hprime := hprime_11896, heq := rfl },
  { C := 3380195, D := 1824768, P := 2442534797819, Q := 2262275608320, lo := 667789, hi := 1335576, k := 12363571944815, N0 := 68165665593166698560594406207813296785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (2659, 1), (24075700702727, 1), (80136347029513, 1)], hprime := hprime_11897, heq := rfl },
  { C := 3380195, D := 1824768, P := 2442514801873, Q := 2262257088000, lo := 667804, hi := 1335606, k := 12363194062765, N0 := 68164549511479906351522206484570417235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (2129, 1), (15996226642368255339922809227, 1)], hprime := hprime_11898, heq := rfl },
  { C := 3380195, D := 1824768, P := 2442474809981, Q := 2262220047360, lo := 667834, hi := 1335665, k := 12362438298665, N0 := 68162317375517083311237764644560024535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (592723, 1), (994528603339, 1), (9845982543931, 1)], hprime := hprime_11899, heq := rfl },
  { C := 3380195, D := 1824768, P := 2442414822143, Q := 2262164486400, lo := 667879, hi := 1335755, k := 12361304652515, N0 := 68158969240099752195460995900732851485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1277, 1), (1289, 1), (2339, 1), (31729, 1), (1360994610040774369, 1)], hprime := hprime_11900, heq := rfl },
  { C := 3380195, D := 1824768, P := 2442114882953, Q := 2261886681600, lo := 668103, hi := 1336204, k := 12355636421765, N0 := 68142229796497358620275244472988474235, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (61, 1), (154927335276661254247787078951, 1)], hprime := hprime_11901, heq := rfl },
  { C := 3380195, D := 1824768, P := 2442034899169, Q := 2261812600320, lo := 668163, hi := 1336324, k := 12354124893565, N0 := 68137766292073031119785173774277948035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (46889, 1), (60260073272224453756375132681, 1)], hprime := hprime_11902, heq := rfl },
  { C := 3380195, D := 1824768, P := 2441974911331, Q := 2261757039360, lo := 668208, hi := 1336413, k := 12352991247415, N0 := 68134418759692450316927472372908835785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (304753517, 1), (20648296214878794671423, 1)], hprime := hprime_11903, heq := rfl },
  { C := 3380195, D := 1824768, P := 2441934919439, Q := 2261719998720, lo := 668238, hi := 1336473, k := 12352235483315, N0 := 68132187117123332078122267449455038285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (367, 1), (92026621, 1), (11950538735508277491091, 1)], hprime := hprime_11904, heq := rfl },
  { C := 3380195, D := 1824768, P := 2441694968087, Q := 2261497754880, lo := 668418, hi := 1336833, k := 12347700898715, N0 := 68118798029209941225369850890042512485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3505631, 1), (471245851, 1), (1709881327363304219, 1)], hprime := hprime_11905, heq := rfl },
  { C := 3380195, D := 1824768, P := 2441674972141, Q := 2261479234560, lo := 668433, hi := 1336863, k := 12347323016665, N0 := 68117682331273808306337057657454762535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (48987053, 1), (440169541562547719803163, 1)], hprime := hprime_11906, heq := rfl },
  { C := 3380195, D := 1824768, P := 2441495008627, Q := 2261312551680, lo := 668568, hi := 1337132, k := 12343922078215, N0 := 68107641461010032702941282661295508985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (383, 1), (277723151998939, 1), (435279165477427, 1)], hprime := hprime_11907, heq := rfl },
  { C := 3380195, D := 1824768, P := 2441275053221, Q := 2261108828160, lo := 668733, hi := 1337462, k := 12339765375665, N0 := 68095370291304446375878225458975411535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4793, 1), (26149666793, 1), (22529768605038363541, 1)], hprime := hprime_11908, heq := rfl },
  { C := 3380195, D := 1824768, P := 2441095089707, Q := 2260942145280, lo := 668868, hi := 1337732, k := 12336364437215, N0 := 68085331065686353444079906851338141985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 2), (883, 1), (18974399, 1), (5362779116293441529, 1)], hprime := hprime_11909, heq := rfl },
  { C := 3380195, D := 1824768, P := 2441075093761, Q := 2260923624960, lo := 668883, hi := 1337762, k := 12335986555165, N0 := 68084215641857834303646689683504056035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (16410943781, 1), (13233729772951697349553, 1)], hprime := hprime_11910, heq := rfl },
  { C := 3380195, D := 1824768, P := 2440975114031, Q := 2260831023360, lo := 668958, hi := 1337913, k := 12334097144915, N0 := 68078638659769045490780391876710458285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5237541798183347, 1), (539009096594647397, 1)], hprime := hprime_11911, heq := rfl },
  { C := 3380195, D := 1824768, P := 2440915126193, Q := 2260775462400, lo := 669003, hi := 1338003, k := 12332963498765, N0 := 68075292580158817714500443618535765235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (521, 1), (37614470959333, 1), (1321548393640697, 1)], hprime := hprime_11912, heq := rfl },
  { C := 3380195, D := 1824768, P := 2440795150517, Q := 2260664340480, lo := 669093, hi := 1338183, k := 12330696206465, N0 := 68068600667635214562680165560464676735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2251, 1), (4519, 1), (4424689589, 1), (2162523888555001, 1)], hprime := hprime_11913, heq := rfl },
  { C := 3380195, D := 1824768, P := 2440715166733, Q := 2260590259200, lo := 669153, hi := 1338303, k := 12329184678265, N0 := 68064139575357888313866364231586393735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (489988477861607, 1), (338841272085076331, 1)], hprime := hprime_11914, heq := rfl },
  { C := 3380195, D := 1824768, P := 2440595191057, Q := 2260479137280, lo := 669243, hi := 1338483, k := 12326917385965, N0 := 68057448211049512719245238303022633235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (91038837038985924594176076064319, 1)], hprime := hprime_11915, heq := rfl },
  { C := 3380195, D := 1824768, P := 2440415227543, Q := 2260312454400, lo := 669379, hi := 1338754, k := 12323516447515, N0 := 68047411781329080329162595555872736485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (56369, 1), (254107678427687540726392523, 1)], hprime := hprime_11916, heq := rfl },
  { C := 3380195, D := 1824768, P := 2440375235651, Q := 2260275413760, lo := 669409, hi := 1338814, k := 12322760683415, N0 := 68045181564119553739075186169137991785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3152104127, 1), (5059761991, 1), (10407119603611, 1)], hprime := hprime_11917, heq := rfl },
  { C := 3380195, D := 1824768, P := 2439935324839, Q := 2259867966720, lo := 669740, hi := 1339477, k := 12314447278315, N0 := 68020651586961762499789952284888043285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (419, 1), (58741, 1), (500452289744698151808949, 1)], hprime := hprime_11918, heq := rfl },
  { C := 3380195, D := 1824768, P := 2439835345109, Q := 2259775365120, lo := 669815, hi := 1339627, k := 12312557868065, N0 := 68015077208895304583619627093254253535, pe := [(5, 1), (7, 3), (13, 1), (41, 1), (53, 1), (89, 1), (311, 1), (859, 1), (59046537132770176687241, 1)], hprime := hprime_11919, heq := rfl },
  { C := 3380195, D := 1824768, P := 2439715369433, Q := 2259664243200, lo := 669906, hi := 1339808, k := 12310290575765, N0 := 68008388256733930240674770534522736235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9209, 1), (98369, 1), (174673, 1), (17822913837369649633, 1)], hprime := hprime_11920, heq := rfl },
  { C := 3380195, D := 1824768, P := 2439595393757, Q := 2259553121280, lo := 669996, hi := 1339989, k := 12308023283465, N0 := 68001699633501692432049405253495615735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (26613383, 1), (105957674305835915245594283, 1)], hprime := hprime_11921, heq := rfl },
  { C := 3380195, D := 1824768, P := 2439535405919, Q := 2259497560320, lo := 670041, hi := 1340080, k := 12306889637315, N0 := 67998355445233999728106531842121204285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2819753491405100548542671857438159, 1)], hprime := hprime_11922, heq := rfl },
  { C := 3380195, D := 1824768, P := 2439395434297, Q := 2259367918080, lo := 670147, hi := 1340291, k := 12304244462965, N0 := 67990552659068266160605999291126852235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (139709, 1), (113200065795851, 1), (178274916498071, 1)], hprime := hprime_11923, heq := rfl },
  { C := 3380195, D := 1824768, P := 2439235466729, Q := 2259219755520, lo := 670268, hi := 1340532, k := 12301221406565, N0 := 67981635737379798212090257076640635035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (364883, 1), (2887147099, 1), (2675973463254144377, 1)], hprime := hprime_11924, heq := rfl },
  { C := 3380195, D := 1824768, P := 2439035507269, Q := 2259034552320, lo := 670419, hi := 1340834, k := 12297442586065, N0 := 67970490407592054612244307502793855535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (5603574522806520166765882622803, 1)], hprime := hprime_11925, heq := rfl },
  { C := 3380195, D := 1824768, P := 2438815551863, Q := 2258830828800, lo := 670585, hi := 1341167, k := 12293285883515, N0 := 67958231600139849700022130820864004485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2437, 1), (188102302824697, 1), (6147593763618451, 1)], hprime := hprime_11926, heq := rfl },
  { C := 3380195, D := 1824768, P := 2438675580241, Q := 2258701186560, lo := 670691, hi := 1341378, k := 12290640709165, N0 := 67950431116478071872758037213800430035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3691, 1), (2553436439899, 1), (17586804334505353, 1)], hprime := hprime_11927, heq := rfl },
  { C := 3380195, D := 1824768, P := 2438615592403, Q := 2258645625600, lo := 670736, hi := 1341469, k := 12289507063015, N0 := 67947088189105402550373213700292872985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (138475939523771, 1), (20347415964544219609, 1)], hprime := hprime_11928, heq := rfl },
  { C := 3380195, D := 1824768, P := 2438395636997, Q := 2258441902080, lo := 670902, hi := 1341802, k := 12285350360465, N0 := 67934831492281823733367772716966234735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (2161, 1), (55207, 1), (49118689, 1), (585553252520903, 1)], hprime := hprime_11929, heq := rfl },
  { C := 3380195, D := 1824768, P := 2438215673483, Q := 2258275219200, lo := 671039, hi := 1342074, k := 12281949422015, N0 := 67924804108112646037071140106687249985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (503, 1), (4839937844082217529739535609, 1)], hprime := hprime_11930, heq := rfl },
  { C := 3380195, D := 1824768, P := 2438135689699, Q := 2258201137920, lo := 671099, hi := 1342195, k := 12280437893815, N0 := 67920347730486276780170047091571987785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2399, 1), (7757, 1), (151352150142406324101344513, 1)], hprime := hprime_11931, heq := rfl },
  { C := 3380195, D := 1824768, P := 2438075701861, Q := 2258145576960, lo := 671145, hi := 1342286, k := 12279304247665, N0 := 67917005543204164660004078952899323535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (289637, 1), (73468146251, 1), (132354326073618707, 1)], hprime := hprime_11932, heq := rfl },
  { C := 3380195, D := 1824768, P := 2438015714023, Q := 2258090016000, lo := 671190, hi := 1342377, k := 12278170601515, N0 := 67913663438154336673417983633652758485, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (12978071364679103235823350981167, 1)], hprime := hprime_11933, heq := rfl },
  { C := 3380195, D := 1824768, P := 2437895738347, Q := 2257978894080, lo := 671281, hi := 1342559, k := 12275903309215, N0 := 67906979474751533100985411453437925985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (23509, 1), (1396216937, 1), (2958299166971210627, 1)], hprime := hprime_11934, heq := rfl },
  { C := 3380195, D := 1824768, P := 1837257512399, Q := 1701665521920, lo := 6713230, hi := 13426457, k := 925082291315, N0 := 38567690949825335166616366102607590285, pe := [(5, 1), (7, 3), (13, 1), (41, 1), (53, 1), (349, 1), (19038389, 1), (119812136382831248791, 1)], hprime := hprime_11935, heq := rfl },
  { C := 3380195, D := 1824768, P := 2437795758617, Q := 2257886292480, lo := 671357, hi := 1342711, k := 12274013898965, N0 := 67901409756514509421007879362616424235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2815733350881795953597672791317289, 1)], hprime := hprime_11936, heq := rfl },
  { C := 3380195, D := 1824768, P := 2437595799157, Q := 2257701089280, lo := 671509, hi := 1343014, k := 12270235078465, N0 := 67890271005309496507551755342857580735, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (665557313, 1), (31804104761915777869441, 1)], hprime := hprime_11937, heq := rfl },
  { C := 3380195, D := 1824768, P := 2437495819427, Q := 2257608487680, lo := 671584, hi := 1343166, k := 12268345668215, N0 := 67884701972341507274073163413920238985, pe := [(5, 1), (7, 1), (13, 1), (31, 2), (53, 1), (101004709920889, 1), (29001444923610091, 1)], hprime := hprime_11938, heq := rfl },
  { C := 3380195, D := 1824768, P := 1837237516453, Q := 1701647001600, lo := 6715900, hi := 13431797, k := 924704409265, N0 := 38566851442720845564516415715811686735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (249217, 1), (304067, 1), (21104738026651817835751, 1)], hprime := hprime_11939, heq := rfl },
  { C := 3380195, D := 1824768, P := 2437375843751, Q := 2257497365760, lo := 671675, hi := 1343348, k := 12266078375915, N0 := 67878019434298295350358386770424459285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 2), (79847, 1), (2574929527, 1), (6300256315531907, 1)], hprime := hprime_11940, heq := rfl },
  { C := 3380195, D := 1824768, P := 2437315855913, Q := 2257441804800, lo := 671721, hi := 1343439, k := 12264944729765, N0 := 67874678288625115588870807677815718235, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (29, 1), (53, 1), (56813, 1), (344209, 1), (129903439, 1), (321059086553, 1)], hprime := hprime_11941, heq := rfl },
  { C := 3380195, D := 1824768, P := 2437195880237, Q := 2257330682880, lo := 671812, hi := 1343621, k := 12262677437465, N0 := 67867996243975608466635267950876533735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (114025297, 1), (24681784082351628851977837, 1)], hprime := hprime_11942, heq := rfl },
  { C := 3380195, D := 1824768, P := 2436596001857, Q := 2256775073280, lo := 672268, hi := 1344534, k := 12251340975965, N0 := 67834590954665120870249938481746563235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (122302717872991049897231451616343, 1)], hprime := hprime_11943, heq := rfl },
  { C := 3380195, D := 1824768, P := 2436576005911, Q := 2256756552960, lo := 672284, hi := 1344564, k := 12250963093915, N0 := 67833477586643705069313541799564957285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (21472643831843822482067808607789, 1)], hprime := hprime_11944, heq := rfl },
  { C := 3380195, D := 1824768, P := 2436536014019, Q := 2256719512320, lo := 672314, hi := 1344625, k := 12250207329815, N0 := 67831250878011634845300706041677111785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (22853, 1), (1343756589907, 1), (91596469180069229, 1)], hprime := hprime_11945, heq := rfl },
  { C := 3380195, D := 1824768, P := 2436516018073, Q := 2256700992000, lo := 672329, hi := 1344655, k := 12249829447765, N0 := 67830137537400980422224266965970872235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (27241, 1), (78839, 1), (1309698343397721719032711, 1)], hprime := hprime_11946, heq := rfl },
  { C := 3380195, D := 1824768, P := 2436236074829, Q := 2256441707520, lo := 672542, hi := 1345082, k := 12244539099065, N0 := 67814551728228466724252636132721342535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5189, 1), (541940937583027069009980770681, 1)], hprime := hprime_11947, heq := rfl },
  { C := 3380195, D := 1824768, P := 2436216078883, Q := 2256423187200, lo := 672558, hi := 1345112, k := 12244161217015, N0 := 67813438524671619190475985089391934985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (562007, 1), (128442029, 1), (38956471849244581913, 1)], hprime := hprime_11948, heq := rfl },
  { C := 3380195, D := 1824768, P := 2435976127531, Q := 2256200943360, lo := 672741, hi := 1345478, k := 12239626632415, N0 := 67800080794669244609515070337798570785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (44797, 1), (135181, 1), (8662845001, 1), (53594202841787, 1)], hprime := hprime_11949, heq := rfl },
  { C := 3380195, D := 1824768, P := 2435936135639, Q := 2256163902720, lo := 672771, hi := 1345539, k := 12238870868315, N0 := 67797854634252401942701386709418053285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (70697483, 1), (39767174322077230350971573, 1)], hprime := hprime_11950, heq := rfl },
  { C := 3380195, D := 1824768, P := 2435816159963, Q := 2256052780800, lo := 672863, hi := 1345722, k := 12236603576015, N0 := 67791176372287964965139996676079431985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7529, 1), (18311, 1), (88411, 1), (230637669687416265871, 1)], hprime := hprime_11951, heq := rfl },
  { C := 3380195, D := 1824768, P := 2435736176179, Q := 2255978699520, lo := 672924, hi := 1345844, k := 12235092047815, N0 := 67786724380383416165832120697022793785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (67, 1), (825199, 1), (1240052378132159383508503, 1)], hprime := hprime_11952, heq := rfl },
  { C := 3380195, D := 1824768, P := 2435636196449, Q := 2255886097920, lo := 673000, hi := 1345997, k := 12233202637565, N0 := 67781159596083440500646957771767244035, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (76278172987, 1), (169809393977774942971, 1)], hprime := hprime_11953, heq := rfl },
  { C := 3380195, D := 1824768, P := 2435396245097, Q := 2255663854080, lo := 673183, hi := 1346363, k := 12228668052965, N0 := 67767805045729385751441125371316382235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (46068738283246184268305303053549, 1)], hprime := hprime_11954, heq := rfl },
  { C := 3380195, D := 1824768, P := 2435376249151, Q := 2255645333760, lo := 673198, hi := 1346394, k := 12228290170915, N0 := 67766692225923197507703880818642104285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (237691, 1), (25270471, 1), (467846028497966367419, 1)], hprime := hprime_11955, heq := rfl },
  { C := 3380195, D := 1824768, P := 2435336257259, Q := 2255608293120, lo := 673229, hi := 1346455, k := 12227534406815, N0 := 67764466613721582398089349319768914785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (14347, 1), (46447, 1), (15223559969841086860963, 1)], hprime := hprime_11956, heq := rfl },
  { C := 3380195, D := 1824768, P := 2435276269421, Q := 2255552732160, lo := 673275, hi := 1346547, k := 12226400760665, N0 := 67761128263946063178317446087647546535, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (419, 1), (32159, 1), (940903, 1), (766891824082717687, 1)], hprime := hprime_11957, heq := rfl },
  { C := 3380195, D := 1824768, P := 59714698829, Q := 55307750400, lo := 673375, hi := 1346746, k := 299755522745, N0 := 40742403683026275944539182733309255, pe := [(5, 1), (7, 1), (23, 1), (120587, 1), (419710927328994508534666193, 1)], hprime := hprime_11958, heq := rfl },
  { C := 3380195, D := 1824768, P := 2435036318069, Q := 2255330488320, lo := 673458, hi := 1346913, k := 12221866176065, N0 := 67747775687166827635028561353423065535, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (587, 1), (11057510984483, 1), (10065696660085903, 1)], hprime := hprime_11959, heq := rfl },
  { C := 3380195, D := 1824768, P := 2434896346447, Q := 2255200846080, lo := 673565, hi := 1347128, k := 12219221001715, N0 := 67739987291650817444005772201996073485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4275937, 1), (78462847, 1), (8372641276852434401, 1)], hprime := hprime_11960, heq := rfl },
  { C := 3380195, D := 1824768, P := 2434836358609, Q := 2255145285120, lo := 673611, hi := 1347219, k := 12218087355565, N0 := 67736649544912048537152936312332766035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (107, 1), (380128228829, 1), (5312258413382340731, 1)], hprime := hprime_11961, heq := rfl },
  { C := 3380195, D := 1824768, P := 2434776370771, Q := 2255089724160, lo := 673657, hi := 1347311, k := 12216953709415, N0 := 67733311880405563763879973242095557785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2808762673871265343722992877549059, 1)], hprime := hprime_11962, heq := rfl },
  { C := 3380195, D := 1824768, P := 2434716382933, Q := 2255034163200, lo := 673703, hi := 1347403, k := 12215820063265, N0 := 67729974298131363124186882991284448735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2679342377, 1), (269460880159, 1), (3890180096323, 1)], hprime := hprime_11963, heq := rfl },
  { C := 3380195, D := 1824768, P := 2434676391041, Q := 2254997122560, lo := 673734, hi := 1347464, k := 12215064299165, N0 := 67727749288966498327491418834869320035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (281, 1), (31925076720947, 1), (10795508652050303, 1)], hprime := hprime_11964, heq := rfl },
  { C := 3380195, D := 1824768, P := 2434376451851, Q := 2254719317760, lo := 673963, hi := 1347924, k := 12209396068415, N0 := 67711062885187370911323635936958926785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (3680000069848107727108372204993, 1)], hprime := hprime_11965, heq := rfl },
  { C := 3380195, D := 1824768, P := 2434296468067, Q := 2254645236480, lo := 674025, hi := 1348046, k := 12207884540215, N0 := 67706613524715914386571690179537462985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (353, 1), (439, 1), (18205493, 1), (19054261, 1), (73252173733, 1)], hprime := hprime_11966, heq := rfl },
  { C := 3380195, D := 1824768, P := 2434236480229, Q := 2254589675520, lo := 674071, hi := 1348138, k := 12206750894065, N0 := 67703276600299986815517582484135147535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (5659, 1), (167543, 1), (1863513496711946620613, 1)], hprime := hprime_11967, heq := rfl },
  { C := 3380195, D := 1824768, P := 2434196488337, Q := 2254552634880, lo := 674101, hi := 1348200, k := 12205995129965, N0 := 67701052029707304064581440031325881235, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (491221547, 1), (2262520081, 1), (47660921017159, 1)], hprime := hprime_11968, heq := rfl },
  { C := 3380195, D := 1824768, P := 2434116504553, Q := 2254478553600, lo := 674163, hi := 1348322, k := 12204483601765, N0 := 67696602998164984074148985551608814235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (690661, 1), (4064570652158949156199906949, 1)], hprime := hprime_11969, heq := rfl },
  { C := 3380195, D := 1824768, P := 2433876553201, Q := 2254256309760, lo := 674347, hi := 1348690, k := 12199949017165, N0 := 67683256780682388194370265519669338035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8521189, 1), (14420473, 1), (314034209, 1), (72733974133, 1)], hprime := hprime_11970, heq := rfl },
  { C := 3380195, D := 1824768, P := 2433836561309, Q := 2254219269120, lo := 674377, hi := 1348752, k := 12199193253065, N0 := 67681032539018841977753614344564468535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (383, 1), (561617363, 1), (19562059499423732563, 1)], hprime := hprime_11971, heq := rfl },
  { C := 3380195, D := 1824768, P := 2433816565363, Q := 2254200748800, lo := 674393, hi := 1348783, k := 12198815371015, N0 := 67679920431892449558375267560249716985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (3060576487567973867420322494167, 1)], hprime := hprime_11972, heq := rfl },
  { C := 3380195, D := 1824768, P := 2433716585633, Q := 2254108147200, lo := 674470, hi := 1348936, k := 12196925960765, N0 := 67674360033314294350783321671052791235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (4507, 1), (1948447, 1), (1301794099, 1), (1285242476849, 1)], hprime := hprime_11973, heq := rfl },
  { C := 3380195, D := 1824768, P := 2433536622119, Q := 2253941464320, lo := 674608, hi := 1349213, k := 12193525022315, N0 := 67664351891499603912176928806481019285, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (26881, 1), (32059, 1), (718723, 1), (61476013, 1), (809782969, 1)], hprime := hprime_11974, heq := rfl },
  { C := 3380195, D := 1824768, P := 2433516626173, Q := 2253922944000, lo := 674623, hi := 1349243, k := 12193147140265, N0 := 67663239921427018382098370054543099735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1069, 1), (2879, 1), (31437511049588671918570091, 1)], hprime := hprime_11975, heq := rfl },
  { C := 3380195, D := 1824768, P := 2433416646443, Q := 2253830342400, lo := 674700, hi := 1349397, k := 12191257730015, N0 := 67657680208117897621005364327230333985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (6790554647955779, 1), (21745579571914739, 1)], hprime := hprime_11976, heq := rfl },
  { C := 3380195, D := 1824768, P := 2433176695091, Q := 2253608098560, lo := 674884, hi := 1349766, k := 12186723145415, N0 := 67644337828141894641620709201842153785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2805073100897445351093539672479459, 1)], hprime := hprime_11977, heq := rfl },
  { C := 3380195, D := 1824768, P := 2432936743739, Q := 2253385854720, lo := 675069, hi := 1350135, k := 12182188560815, N0 := 67630996763882437799514019187271560785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1736711, 1), (55684326215162675409070561, 1)], hprime := hprime_11978, heq := rfl },
  { C := 3380195, D := 1824768, P := 2432616808603, Q := 2253089529600, lo := 675315, hi := 1350628, k := 12176142448015, N0 := 67613210724873344890248600451338127985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (63864071, 1), (43902342574395904249882909, 1)], hprime := hprime_11979, heq := rfl },
  { C := 3380195, D := 1824768, P := 2432516828873, Q := 2252996928000, lo := 675393, hi := 1350782, k := 12174253037765, N0 := 67607653067371327468652415209677842235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1146163430679031, 1), (2446031502526911919, 1)], hprime := hprime_11980, heq := rfl },
  { C := 3380195, D := 1824768, P := 192639588017, Q := 178422773760, lo := 675590, hi := 1351178, k := 963839852045, N0 := 424009155639551122398277475196666355, pe := [(5, 1), (7, 1), (17, 1), (71, 1), (7411, 1), (1354325659129281383007107789, 1)], hprime := hprime_11981, heq := rfl },
  { C := 3380195, D := 1824768, P := 2432136905899, Q := 2252645041920, lo := 675686, hi := 1351368, k := 12167073278815, N0 := 67586536052081525983943689383496602785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (859, 1), (29027, 1), (16057560445571096987962909, 1)], hprime := hprime_11982, heq := rfl },
  { C := 3380195, D := 1824768, P := 2432096914007, Q := 2252608001280, lo := 675716, hi := 1351430, k := 12166317514715, N0 := 67584313400242139683204579383962984485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (96640827929736306181164362407091, 1)], hprime := hprime_11983, heq := rfl },
  { C := 3380195, D := 1824768, P := 2431896954547, Q := 2252422798080, lo := 675871, hi := 1351739, k := 12162538694215, N0 := 67573200689260435736708181515802220985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1667, 1), (24448663, 1), (3618619415151526214461, 1)], hprime := hprime_11984, heq := rfl },
  { C := 3380195, D := 1824768, P := 2431836966709, Q := 2252367237120, lo := 675917, hi := 1351831, k := 12161405048065, N0 := 67569867054135873508848986597443873535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (811, 1), (333491, 1), (13590971, 1), (762272654242873679, 1)], hprime := hprime_11985, heq := rfl },
  { C := 3380195, D := 1824768, P := 2431776978871, Q := 2252311676160, lo := 675963, hi := 1351924, k := 12160271401915, N0 := 67566533501243595414569664498511625285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (157, 1), (615384738351694304444269048303, 1)], hprime := hprime_11986, heq := rfl },
  { C := 3380195, D := 1824768, P := 2431597015357, Q := 2252144993280, lo := 676102, hi := 1352202, k := 12156870463465, N0 := 67556533335960465933210935118271475735, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (1279, 1), (50937906198544398716555960537, 1)], hprime := hprime_11987, heq := rfl },
  { C := 3380195, D := 1824768, P := 2431537027519, Q := 2252089432320, lo := 676149, hi := 1352295, k := 12155736817315, N0 := 67553200111997324373251104297043624285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (817663687, 1), (8762079566774845482527, 1)], hprime := hprime_11988, heq := rfl },
  { C := 3380195, D := 1824768, P := 2431477039681, Q := 2252033871360, lo := 676195, hi := 1352387, k := 12154603171165, N0 := 67549866970266466946871146295241872035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (479, 1), (19048612313760541162038094453, 1)], hprime := hprime_11989, heq := rfl },
  { C := 3380195, D := 1824768, P := 2431177100491, Q := 2251756066560, lo := 676427, hi := 1352852, k := 12148934940415, N0 := 67533202495096441818669448577624598785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8623, 1), (324766849667834002903380137333, 1)], hprime := hprime_11990, heq := rfl },
  { C := 3380195, D := 1824768, P := 2431117112653, Q := 2251700505600, lo := 676474, hi := 1352944, k := 12147801294265, N0 := 67529869846759289193768727492379441735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (10453, 1), (778391, 1), (11601547, 1), (199098376184681, 1)], hprime := hprime_11991, heq := rfl },
  { C := 3380195, D := 1824768, P := 2431077120761, Q := 2251663464960, lo := 676505, hi := 1353006, k := 12147045530165, N0 := 67527648126885789740268176113008281035, pe := [(5, 1), (7, 1), (13, 1), (23, 3), (53, 1), (230149931481354691819064825327, 1)], hprime := hprime_11992, heq := rfl },
  { C := 3380195, D := 1824768, P := 2430997136977, Q := 2251589383680, lo := 676567, hi := 1353130, k := 12145534001965, N0 := 67523204796781836344706903780167425235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (3253, 1), (2271132683264550281183427047, 1)], hprime := hprime_11993, heq := rfl },
  { C := 3380195, D := 1824768, P := 2430877161301, Q := 2251478261760, lo := 676660, hi := 1353316, k := 12143266709665, N0 := 67516540075733520029964571345659805535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (157, 1), (11171, 1), (1530547807632558046595729, 1)], hprime := hprime_11994, heq := rfl },
  { C := 3380195, D := 1824768, P := 2430717193733, Q := 2251330099200, lo := 676783, hi := 1353564, k := 12140243653265, N0 := 67507654292669977330360670087189818735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1543, 1), (5557813, 1), (18821353, 1), (17343831876142207, 1)], hprime := hprime_11995, heq := rfl },
  { C := 3380195, D := 1824768, P := 2430697197787, Q := 2251311578880, lo := 676799, hi := 1353595, k := 12139865771215, N0 := 67506543610903176559700118839594119985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (227, 1), (23497, 1), (2747811676923883312515791, 1)], hprime := hprime_11996, heq := rfl },
  { C := 3380195, D := 1824768, P := 2430597218057, Q := 2251218977280, lo := 676876, hi := 1353750, k := 12137976360965, N0 := 67500990339122979595697150633992458235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (193, 1), (3930992773129, 1), (527066342617183591, 1)], hprime := hprime_11997, heq := rfl },
  { C := 3380195, D := 1824768, P := 2430517234273, Q := 2251144896000, lo := 676939, hi := 1353874, k := 12136464832765, N0 := 67496547886163390291654521708363327235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (2032573, 1), (66793553, 1), (19880845058429513, 1)], hprime := hprime_11998, heq := rfl },
  { C := 3380195, D := 1824768, P := 2430417254543, Q := 2251052294400, lo := 677016, hi := 1354029, k := 12134575422515, N0 := 67490995025544613995550917599892161485, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (11071, 1), (1299434629, 1), (1151146435816119109, 1)], hprime := hprime_11999, heq := rfl }]
