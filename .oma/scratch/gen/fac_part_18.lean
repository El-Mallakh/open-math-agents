-- fac_part_18.lean (t387): gap-table entries 7200..7599 (400 entries).
-- hprime_7200.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_7200 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (43, 1), (53, 1), (1949, 1), (59077, 1), (1411385909, 1), (513159937639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP1949
  · exact FacP2.primeP59077
  · exact FacP11.primeP1411385909
  · exact FacP15.primeP513159937639

private theorem hprime_7201 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (367, 1), (1979, 1), (86599, 1), (1013178274649547331777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP0.primeP1979
  · exact FacP3.primeP86599
  · exact FacP23.primeP1013178274649547331777

private theorem hprime_7202 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (383, 1), (9181, 1), (16649, 1), (632844802220077564727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP0.primeP9181
  · exact FacP1.primeP16649
  · exact FacP23.primeP632844802220077564727

private theorem hprime_7203 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (733, 1), (7691, 1), (447571, 1), (9427363798872744071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP733
  · exact FacP0.primeP7691
  · exact FacP5.primeP447571
  · exact FacP22.primeP9427363798872744071

private theorem hprime_7204 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6426637934779, 1), (307178423994194513821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP6426637934779
  · exact FacP23.primeP307178423994194513821

private theorem hprime_7205 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (89, 1), (661994547911, 1), (71441204842467839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP89
  · exact FacP15.primeP661994547911
  · exact FacP20.primeP71441204842467839

private theorem hprime_7206 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1573933, 1), (281882911, 1), (4449062409294701953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1573933
  · exact FacP10.primeP281882911
  · exact FacP22.primeP4449062409294701953

private theorem hprime_7207 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 2), (2864641155568090852839322787131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP2864641155568090852839322787131

private theorem hprime_7208 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (171846973, 1), (25603279319, 1), (1388749502909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP10.primeP171846973
  · exact FacP13.primeP25603279319
  · exact FacP15.primeP1388749502909

private theorem hprime_7209 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1987, 1), (10211, 1), (16359829, 1), (4566069658666976113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1987
  · exact FacP1.primeP10211
  · exact FacP8.primeP16359829
  · exact FacP22.primeP4566069658666976113

private theorem hprime_7210 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2029, 1), (138952643265128443320193603003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2029
  · exact FacP28.primeP138952643265128443320193603003

private theorem hprime_7211 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (293339, 1), (9829553922959, 1), (684278107238459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP293339
  · exact FacP16.primeP9829553922959
  · exact FacP18.primeP684278107238459

private theorem hprime_7212 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13679, 1), (60016913773, 1), (2403160182203149267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP13679
  · exact FacP14.primeP60016913773
  · exact FacP21.primeP2403160182203149267

private theorem hprime_7213 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (50913803, 1), (3262721807, 1), (11872725834753379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP50913803
  · exact FacP12.primeP3262721807
  · exact FacP19.primeP11872725834753379

private theorem hprime_7214 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (2069374390233453103552366247263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP28.primeP2069374390233453103552366247263

private theorem hprime_7215 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (263641049359, 1), (241271578208259006971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP15.primeP263641049359
  · exact FacP23.primeP241271578208259006971

private theorem hprime_7216 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (38763061, 1), (171064519, 1), (15647577622444379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP9.primeP38763061
  · exact FacP10.primeP171064519
  · exact FacP20.primeP15647577622444379

private theorem hprime_7217 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (51691, 1), (224449, 1), (5859102351009549134849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP51691
  · exact FacP4.primeP224449
  · exact FacP24.primeP5859102351009549134849

private theorem hprime_7218 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (14177, 1), (14020646571817, 1), (762852217491677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP14177
  · exact FacP17.primeP14020646571817
  · exact FacP18.primeP762852217491677

private theorem hprime_7219 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (3392614146022929603038704167239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP29.primeP3392614146022929603038704167239

private theorem hprime_7220 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (42307, 1), (204653615057, 1), (2557731083702849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP2.primeP42307
  · exact FacP14.primeP204653615057
  · exact FacP19.primeP2557731083702849

private theorem hprime_7221 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (64937, 1), (109885036215743, 1), (276186968576479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP64937
  · exact FacP18.primeP109885036215743
  · exact FacP18.primeP276186968576479

private theorem hprime_7222 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (1381, 1), (2206344709, 1), (4119231173376695353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP1381
  · exact FacP12.primeP2206344709
  · exact FacP21.primeP4119231173376695353

private theorem hprime_7223 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (46591, 1), (154691, 1), (172709, 1), (1582979400734796991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP46591
  · exact FacP3.primeP154691
  · exact FacP4.primeP172709
  · exact FacP21.primeP1582979400734796991

private theorem hprime_7224 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (439, 1), (1758732842693, 1), (15281568411963521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP439
  · exact FacP15.primeP1758732842693
  · exact FacP19.primeP15281568411963521

private theorem hprime_7225 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1970065461994945639340537704669909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1970065461994945639340537704669909

private theorem hprime_7226 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1886136445189, 1), (54970336612862287849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP16.primeP1886136445189
  · exact FacP22.primeP54970336612862287849

private theorem hprime_7227 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1969447306795527745941473447425589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1969447306795527745941473447425589

private theorem hprime_7228 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2753, 1), (715312078891176450185319925763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2753
  · exact FacP28.primeP715312078891176450185319925763

private theorem hprime_7229 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (19, 1), (53, 1), (25561, 1), (44557459099076491996019681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP25561
  · exact FacP26.primeP44557459099076491996019681

private theorem hprime_7230 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (11113, 1), (16879, 1), (2595023, 1), (91032315422086471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP1.primeP11113
  · exact FacP1.primeP16879
  · exact FacP6.primeP2595023
  · exact FacP20.primeP91032315422086471

private theorem hprime_7231 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (2908395500811523615703277545017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP29.primeP2908395500811523615703277545017

private theorem hprime_7232 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (367, 1), (821, 1), (3831974857, 1), (74127641030280017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP0.primeP821
  · exact FacP12.primeP3831974857
  · exact FacP20.primeP74127641030280017

private theorem hprime_7233 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (1483, 1), (1877, 1), (5398164647861861224807309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP1483
  · exact FacP0.primeP1877
  · exact FacP26.primeP5398164647861861224807309

private theorem hprime_7234 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1553083267258296408090527754785659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1553083267258296408090527754785659

private theorem hprime_7235 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (113, 1), (72313, 1), (949631, 1), (19510960950269038687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP3.primeP72313
  · exact FacP5.primeP949631
  · exact FacP22.primeP19510960950269038687

private theorem hprime_7236 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3899381, 1), (9051070424177, 1), (55759189167107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3899381
  · exact FacP16.primeP9051070424177
  · exact FacP17.primeP55759189167107

private theorem hprime_7237 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (89, 1), (5578247581, 1), (92164159794401958647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP12.primeP5578247581
  · exact FacP23.primeP92164159794401958647

private theorem hprime_7238 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (63460791207703582655228137705819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP63460791207703582655228137705819

private theorem hprime_7239 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1033, 1), (17029, 1), (23677, 1), (4723267164618393819731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1033
  · exact FacP1.primeP17029
  · exact FacP1.primeP23677
  · exact FacP24.primeP4723267164618393819731

private theorem hprime_7240 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (5282623121, 1), (1104847678721623054657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP12.primeP5282623121
  · exact FacP23.primeP1104847678721623054657

private theorem hprime_7241 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1033, 1), (49222781, 1), (197192669, 1), (11914213409569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1033
  · exact FacP9.primeP49222781
  · exact FacP10.primeP197192669
  · exact FacP16.primeP11914213409569

private theorem hprime_7242 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (72550369, 1), (141712651, 1), (1001456576742221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP9.primeP72550369
  · exact FacP10.primeP141712651
  · exact FacP18.primeP1001456576742221

private theorem hprime_7243 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (11417881, 1), (25629559, 1), (163905946710370801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP8.primeP11417881
  · exact FacP8.primeP25629559
  · exact FacP20.primeP163905946710370801

private theorem hprime_7244 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (960229, 1), (25728850494947, 1), (79596314854493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP960229
  · exact FacP17.primeP25728850494947
  · exact FacP17.primeP79596314854493

private theorem hprime_7245 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67805447783936028881054424068441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP67805447783936028881054424068441

private theorem hprime_7246 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (11587, 1), (1504434745753, 1), (14418844620688033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP11587
  · exact FacP15.primeP1504434745753
  · exact FacP19.primeP14418844620688033

private theorem hprime_7247 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (503, 1), (6733, 1), (9187, 1), (5539322197, 1), (1629119587367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP0.primeP6733
  · exact FacP0.primeP9187
  · exact FacP12.primeP5539322197
  · exact FacP15.primeP1629119587367

private theorem hprime_7248 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1964582724145640708672591437158089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1964582724145640708672591437158089

private theorem hprime_7249 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (12512528497225059969028868229287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP29.primeP12512528497225059969028868229287

private theorem hprime_7250 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (122203, 1), (311747, 1), (210137680817, 1), (245380240087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP122203
  · exact FacP4.primeP311747
  · exact FacP14.primeP210137680817
  · exact FacP14.primeP245380240087

private theorem hprime_7251 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (1545769, 1), (25934535211303567190197589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1545769
  · exact FacP26.primeP25934535211303567190197589

private theorem hprime_7252 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (526067, 1), (21265278523757, 1), (175586025210511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP526067
  · exact FacP17.primeP21265278523757
  · exact FacP18.primeP175586025210511

private theorem hprime_7253 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (440551, 1), (72237241, 1), (171909196339595381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP5.primeP440551
  · exact FacP9.primeP72237241
  · exact FacP20.primeP171909196339595381

private theorem hprime_7254 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (89, 1), (1297932944604503278987765472543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP28.primeP1297932944604503278987765472543

private theorem hprime_7255 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9491, 1), (105229, 1), (35160443, 1), (55917374541645817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP9491
  · exact FacP3.primeP105229
  · exact FacP9.primeP35160443
  · exact FacP20.primeP55917374541645817

private theorem hprime_7256 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (26139969815117, 1), (75098718665460180367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP26139969815117
  · exact FacP22.primeP75098718665460180367

private theorem hprime_7257 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (454891, 1), (510677, 1), (4978428713, 1), (1697229123929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP454891
  · exact FacP5.primeP510677
  · exact FacP12.primeP4978428713
  · exact FacP15.primeP1697229123929

private theorem hprime_7258 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2460547, 1), (3060974503369, 1), (260586772417423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2460547
  · exact FacP16.primeP3060974503369
  · exact FacP18.primeP260586772417423

private theorem hprime_7259 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (45640425769096733030736462567013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP45640425769096733030736462567013

private theorem hprime_7260 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (204518267, 1), (7591848134964764351287577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP204518267
  · exact FacP26.primeP7591848134964764351287577

private theorem hprime_7261 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1487, 1), (1319615581990969512340243744447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1487
  · exact FacP28.primeP1319615581990969512340243744447

private theorem hprime_7262 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (691, 1), (19431164363929, 1), (16519431935342093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP17.primeP19431164363929
  · exact FacP20.primeP16519431935342093

private theorem hprime_7263 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (280274476429571886541242838467377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP280274476429571886541242838467377

private theorem hprime_7264 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (6333233, 1), (6654125729, 1), (135635139122239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6333233
  · exact FacP12.primeP6654125729
  · exact FacP18.primeP135635139122239

private theorem hprime_7265 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (241, 1), (42331, 1), (8355469552054416620618683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP2.primeP42331
  · exact FacP26.primeP8355469552054416620618683

private theorem hprime_7266 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (6397, 1), (46633, 1), (73836629296084117201601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP6397
  · exact FacP2.primeP46633
  · exact FacP24.primeP73836629296084117201601

private theorem hprime_7267 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (653020499, 1), (3001427860764905535949361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP653020499
  · exact FacP25.primeP3001427860764905535949361

private theorem hprime_7268 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (17981242024749793758889384973021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP29.primeP17981242024749793758889384973021

private theorem hprime_7269 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (499, 1), (29483, 1), (13834487, 1), (1375530321880324663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP2.primeP29483
  · exact FacP8.primeP13834487
  · exact FacP21.primeP1375530321880324663

private theorem hprime_7270 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (1172079719, 1), (2639309036228769046771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP11.primeP1172079719
  · exact FacP23.primeP2639309036228769046771

private theorem hprime_7271 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (27077159, 1), (76426130549504124248633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP8.primeP27077159
  · exact FacP24.primeP76426130549504124248633

private theorem hprime_7272 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1959261749761308131424514769409509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1959261749761308131424514769409509

private theorem hprime_7273 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1959146156540257701238995337121159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1959146156540257701238995337121159

private theorem hprime_7274 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (943213, 1), (10514893, 1), (197530934478976181851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP943213
  · exact FacP8.primeP10514893
  · exact FacP23.primeP197530934478976181851

private theorem hprime_7275 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67552778163076304596558794089341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP67552778163076304596558794089341

private theorem hprime_7276 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 2), (53, 1), (89501, 1), (131441, 1), (152953, 1), (1708866598212959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP89501
  · exact FacP3.primeP131441
  · exact FacP3.primeP152953
  · exact FacP19.primeP1708866598212959

private theorem hprime_7277 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (70373, 1), (902389, 1), (73605071995965773863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP3.primeP70373
  · exact FacP5.primeP902389
  · exact FacP22.primeP73605071995965773863

private theorem hprime_7278 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (347239, 1), (4985051, 1), (9027307, 1), (649380818701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP4.primeP347239
  · exact FacP7.primeP4985051
  · exact FacP8.primeP9027307
  · exact FacP15.primeP649380818701

private theorem hprime_7279 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (47977, 1), (77573, 1), (1570927, 1), (334942830182842667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP47977
  · exact FacP3.primeP77573
  · exact FacP6.primeP1570927
  · exact FacP21.primeP334942830182842667

private theorem hprime_7280 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3571, 1), (2248087, 1), (16651704359, 1), (770986129567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP3571
  · exact FacP6.primeP2248087
  · exact FacP13.primeP16651704359
  · exact FacP15.primeP770986129567

private theorem hprime_7281 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3746269, 1), (4293023089, 1), (4197911632756031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP7.primeP3746269
  · exact FacP12.primeP4293023089
  · exact FacP19.primeP4197911632756031

private theorem hprime_7282 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (23, 1), (53, 1), (719, 1), (20707, 1), (48046754589866055959809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP719
  · exact FacP1.primeP20707
  · exact FacP24.primeP48046754589866055959809

private theorem hprime_7283 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (68851613, 1), (28435032029283876255490493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP68851613
  · exact FacP26.primeP28435032029283876255490493

private theorem hprime_7284 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (191, 1), (228773, 1), (1006463161513, 1), (3424229287117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP4.primeP228773
  · exact FacP15.primeP1006463161513
  · exact FacP16.primeP3424229287117

private theorem hprime_7285 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (525807938501, 1), (3723115631456722781389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP525807938501
  · exact FacP24.primeP3723115631456722781389

private theorem hprime_7286 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (279619377324614988807927595193287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP279619377324614988807927595193287

private theorem hprime_7287 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (2657, 1), (2566445431333576945640043221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP2657
  · exact FacP27.primeP2566445431333576945640043221

private theorem hprime_7288 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (907, 1), (6266124597221, 1), (273122930026342637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP907
  · exact FacP16.primeP6266124597221
  · exact FacP21.primeP273122930026342637

private theorem hprime_7289 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193707511, 1), (69541489181, 1), (145240201202479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP193707511
  · exact FacP14.primeP69541489181
  · exact FacP18.primeP145240201202479

private theorem hprime_7290 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (2190481, 1), (444033924709, 1), (154706982412117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2190481
  · exact FacP15.primeP444033924709
  · exact FacP18.primeP154706982412117

private theorem hprime_7291 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (354262806749, 1), (5521508019735870940691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP354262806749
  · exact FacP24.primeP5521508019735870940691

private theorem hprime_7292 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (86585435483867, 1), (22589820317362969067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP86585435483867
  · exact FacP22.primeP22589820317362969067

private theorem hprime_7293 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (82100477356237, 1), (23821973994084665957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP82100477356237
  · exact FacP22.primeP23821973994084665957

private theorem hprime_7294 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (571, 1), (2901297580661, 1), (168647499738642317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP16.primeP2901297580661
  · exact FacP20.primeP168647499738642317

private theorem hprime_7295 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (29, 1), (53, 1), (61, 1), (6541588854604216738646361619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP27.primeP6541588854604216738646361619

private theorem hprime_7296 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (85009478955558809205876664146733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP85009478955558809205876664146733

private theorem hprime_7297 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (691, 1), (2829269987584477414954190960899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP29.primeP2829269987584477414954190960899

private theorem hprime_7298 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (113, 1), (45180802237, 1), (7070095102495036333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP14.primeP45180802237
  · exact FacP22.primeP7070095102495036333

private theorem hprime_7299 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (1117, 1), (246947, 1), (1296209, 1), (19733489811005027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP1117
  · exact FacP4.primeP246947
  · exact FacP6.primeP1296209
  · exact FacP20.primeP19733489811005027

private theorem hprime_7300 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (31, 1), (53, 1), (1901, 1), (33641, 1), (80911, 1), (668609, 1), (63040937389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1901
  · exact FacP2.primeP33641
  · exact FacP3.primeP80911
  · exact FacP5.primeP668609
  · exact FacP14.primeP63040937389

private theorem hprime_7301 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (857, 1), (16361, 1), (413271841922746541055941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP0.primeP857
  · exact FacP1.primeP16361
  · exact FacP25.primeP413271841922746541055941

private theorem hprime_7302 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (150206029117716227433045280528403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP150206029117716227433045280528403

private theorem hprime_7303 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (759935719, 1), (2569227285181537511901581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP759935719
  · exact FacP25.primeP2569227285181537511901581

private theorem hprime_7304 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (937, 1), (2849927, 1), (388735509667, 1), (1880543540423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP937
  · exact FacP6.primeP2849927
  · exact FacP15.primeP388735509667
  · exact FacP16.primeP1880543540423

private theorem hprime_7305 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18547349, 1), (105245471835211586355471641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP18547349
  · exact FacP26.primeP105245471835211586355471641

private theorem hprime_7306 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (6679, 1), (280459145513, 1), (12554529753573979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP6679
  · exact FacP15.primeP280459145513
  · exact FacP19.primeP12554529753573979

private theorem hprime_7307 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (44123, 1), (18003893, 1), (39869517342466440449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP44123
  · exact FacP8.primeP18003893
  · exact FacP22.primeP39869517342466440449

private theorem hprime_7308 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 2), (334212505378787898674373931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP27.primeP334212505378787898674373931

private theorem hprime_7309 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (23, 1), (53, 1), (2199104153047, 1), (424026717150959609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP16.primeP2199104153047
  · exact FacP21.primeP424026717150959609

private theorem hprime_7310 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (263849, 1), (20601886985652042374213449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP4.primeP263849
  · exact FacP26.primeP20601886985652042374213449

private theorem hprime_7311 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (311, 1), (419, 1), (479, 1), (50873, 1), (36148063058285035139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP419
  · exact FacP0.primeP479
  · exact FacP2.primeP50873
  · exact FacP22.primeP36148063058285035139

private theorem hprime_7312 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (25969, 1), (64937, 1), (119513, 1), (744716618043968837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP25969
  · exact FacP2.primeP64937
  · exact FacP3.primeP119513
  · exact FacP21.primeP744716618043968837

private theorem hprime_7313 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (167, 1), (36180660698503, 1), (3890453775221873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP167
  · exact FacP17.primeP36180660698503
  · exact FacP19.primeP3890453775221873

private theorem hprime_7314 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (581909, 1), (45927580057, 1), (2516909775691457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP5.primeP581909
  · exact FacP14.primeP45927580057
  · exact FacP19.primeP2516909775691457

private theorem hprime_7315 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8405333, 1), (6352377553, 1), (36528730221487541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP8405333
  · exact FacP12.primeP6352377553
  · exact FacP20.primeP36528730221487541

private theorem hprime_7316 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (149, 1), (10201533514957, 1), (465065166796697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP149
  · exact FacP16.primeP10201533514957
  · exact FacP18.primeP465065166796697

private theorem hprime_7317 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (7895460864615833118777959275387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP7895460864615833118777959275387

private theorem hprime_7318 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (149, 1), (291173, 1), (1321711, 1), (45699767, 1), (32351827217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP4.primeP291173
  · exact FacP6.primeP1321711
  · exact FacP9.primeP45699767
  · exact FacP13.primeP32351827217

private theorem hprime_7319 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (178799, 1), (2524117, 1), (4319792501610789395383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP178799
  · exact FacP6.primeP2524117
  · exact FacP24.primeP4319792501610789395383

private theorem hprime_7320 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (1003241, 1), (922018481, 1), (3998886958977917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP5.primeP1003241
  · exact FacP11.primeP922018481
  · exact FacP19.primeP3998886958977917

private theorem hprime_7321 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (62047, 1), (115211, 1), (272691339026187223193677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP62047
  · exact FacP3.primeP115211
  · exact FacP25.primeP272691339026187223193677

private theorem hprime_7322 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (211873, 1), (32995849, 1), (227611829, 1), (6033693161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP4.primeP211873
  · exact FacP9.primeP32995849
  · exact FacP10.primeP227611829
  · exact FacP12.primeP6033693161

private theorem hprime_7323 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (48409, 1), (5940581, 1), (111082863762949437781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP2.primeP48409
  · exact FacP7.primeP5940581
  · exact FacP23.primeP111082863762949437781

private theorem hprime_7324 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (4795261291, 1), (1774218466234113935381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP12.primeP4795261291
  · exact FacP23.primeP1774218466234113935381

private theorem hprime_7325 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (31, 1), (53, 1), (1376237, 1), (501802525632777706723717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP6.primeP1376237
  · exact FacP25.primeP501802525632777706723717

private theorem hprime_7326 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (56803740833513, 1), (34446223338544151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP17.primeP56803740833513
  · exact FacP20.primeP34446223338544151

private theorem hprime_7327 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18143, 1), (61613, 1), (2649979, 1), (657549087348905099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP18143
  · exact FacP2.primeP61613
  · exact FacP6.primeP2649979
  · exact FacP21.primeP657549087348905099

private theorem hprime_7328 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (251938361153, 1), (454689175137118888909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP14.primeP251938361153
  · exact FacP23.primeP454689175137118888909

private theorem hprime_7329 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (97039, 1), (1961931893, 1), (1967131253, 1), (4143034619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP97039
  · exact FacP12.primeP1961931893
  · exact FacP12.primeP1967131253
  · exact FacP12.primeP4143034619

private theorem hprime_7330 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1576009721736833, 1), (1235416138718487673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1576009721736833
  · exact FacP21.primeP1235416138718487673

private theorem hprime_7331 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (89, 1), (397, 1), (822431452165932728400523019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP89
  · exact FacP0.primeP397
  · exact FacP27.primeP822431452165932728400523019

private theorem hprime_7332 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2549, 1), (763794669772638526000312415311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2549
  · exact FacP28.primeP763794669772638526000312415311

private theorem hprime_7333 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1176899, 1), (85676208911, 1), (2758238699004133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1176899
  · exact FacP14.primeP85676208911
  · exact FacP19.primeP2758238699004133

private theorem hprime_7334 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1987, 1), (875503, 1), (159851161810122459869267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1987
  · exact FacP5.primeP875503
  · exact FacP25.primeP159851161810122459869267

private theorem hprime_7335 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (857, 1), (24593, 1), (92354885302618084945445989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP857
  · exact FacP1.primeP24593
  · exact FacP26.primeP92354885302618084945445989

private theorem hprime_7336 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2039, 1), (31542067, 1), (1043507118323429780017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2039
  · exact FacP9.primeP31542067
  · exact FacP23.primeP1043507118323429780017

private theorem hprime_7337 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (521, 1), (241463, 1), (26259976876215728020147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP4.primeP241463
  · exact FacP24.primeP26259976876215728020147

private theorem hprime_7338 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (197, 1), (20509, 1), (5801618272804831173098321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP197
  · exact FacP1.primeP20509
  · exact FacP26.primeP5801618272804831173098321

private theorem hprime_7339 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (218141552483, 1), (8917602834087225258973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP218141552483
  · exact FacP24.primeP8917602834087225258973

private theorem hprime_7340 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1873, 1), (60200870342731, 1), (1327018296579431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1873
  · exact FacP17.primeP60200870342731
  · exact FacP19.primeP1327018296579431

private theorem hprime_7341 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (467, 1), (9662118604281589537003262407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP0.primeP467
  · exact FacP27.primeP9662118604281589537003262407

private theorem hprime_7342 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1155104869, 1), (1683590736991999140331661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1155104869
  · exact FacP25.primeP1683590736991999140331661

private theorem hprime_7343 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (191, 1), (1831, 1), (84736573, 1), (2262686946323647087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP1831
  · exact FacP9.primeP84736573
  · exact FacP21.primeP2262686946323647087

private theorem hprime_7344 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (1553, 1), (5769765556935878114426706089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1553
  · exact FacP27.primeP5769765556935878114426706089

private theorem hprime_7345 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (45121, 1), (616313, 1), (6628508683, 1), (46465790513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP2.primeP45121
  · exact FacP5.primeP616313
  · exact FacP12.primeP6628508683
  · exact FacP14.primeP46465790513

private theorem hprime_7346 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3041, 1), (4089345541, 1), (156311350146359879519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3041
  · exact FacP12.primeP4089345541
  · exact FacP23.primeP156311350146359879519

private theorem hprime_7347 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3089, 1), (9912996970703, 1), (63471364662878027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3089
  · exact FacP16.primeP9912996970703
  · exact FacP20.primeP63471364662878027

private theorem hprime_7348 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6367, 1), (305227029214722052986463523677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6367
  · exact FacP28.primeP305227029214722052986463523677

private theorem hprime_7349 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (169243, 1), (1537395077, 1), (7467658556401280399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP169243
  · exact FacP11.primeP1537395077
  · exact FacP22.primeP7467658556401280399

private theorem hprime_7350 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (988274159, 1), (1965700931928662395626571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP988274159
  · exact FacP25.primeP1965700931928662395626571

private theorem hprime_7351 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (12863970862746226272759922037989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP29.primeP12863970862746226272759922037989

private theorem hprime_7352 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2287, 1), (33349, 1), (338697361, 1), (3268525265198581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2287
  · exact FacP2.primeP33349
  · exact FacP10.primeP338697361
  · exact FacP19.primeP3268525265198581

private theorem hprime_7353 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (811, 1), (9835543, 1), (4967910057574431834857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP811
  · exact FacP8.primeP9835543
  · exact FacP24.primeP4967910057574431834857

private theorem hprime_7354 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (5839, 1), (65574617, 1), (655796603682621185557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5839
  · exact FacP9.primeP65574617
  · exact FacP23.primeP655796603682621185557

private theorem hprime_7355 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2131, 1), (53593698726904822557742764257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP2131
  · exact FacP28.primeP53593698726904822557742764257

private theorem hprime_7356 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (100957, 1), (57049396674281864531975521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP3.primeP100957
  · exact FacP26.primeP57049396674281864531975521

private theorem hprime_7357 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3673, 1), (356848881535297, 1), (1480385475983669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3673
  · exact FacP18.primeP356848881535297
  · exact FacP19.primeP1480385475983669

private theorem hprime_7358 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (220478625220129, 1), (517653222880072063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP18.primeP220478625220129
  · exact FacP21.primeP517653222880072063

private theorem hprime_7359 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1453181, 1), (9761916687823, 1), (136759219329743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1453181
  · exact FacP16.primeP9761916687823
  · exact FacP18.primeP136759219329743

private theorem hprime_7360 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1123, 1), (19051504679, 1), (90672717688593362627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1123
  · exact FacP13.primeP19051504679
  · exact FacP23.primeP90672717688593362627

private theorem hprime_7361 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (662773, 1), (11807747027, 1), (2785082506516231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP5.primeP662773
  · exact FacP13.primeP11807747027
  · exact FacP19.primeP2785082506516231

private theorem hprime_7362 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (20369, 1), (193920123145724373087779591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP1.primeP20369
  · exact FacP26.primeP193920123145724373087779591

private theorem hprime_7363 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (11593, 1), (235692228719, 1), (4250101864253881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP1.primeP11593
  · exact FacP14.primeP235692228719
  · exact FacP19.primeP4250101864253881

private theorem hprime_7364 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1226728351, 1), (1580696208603536265226109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1226728351
  · exact FacP25.primeP1580696208603536265226109

private theorem hprime_7365 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (67896637, 1), (262002165903425514874183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP9.primeP67896637
  · exact FacP25.primeP262002165903425514874183

private theorem hprime_7366 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (197, 1), (175349, 1), (8017898773751899215141229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP4.primeP175349
  · exact FacP26.primeP8017898773751899215141229

private theorem hprime_7367 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (41627, 1), (472062888029, 1), (4288920962559521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP2.primeP41627
  · exact FacP15.primeP472062888029
  · exact FacP19.primeP4288920962559521

private theorem hprime_7368 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1061483, 1), (1825830776965933167071157533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1061483
  · exact FacP27.primeP1825830776965933167071157533

private theorem hprime_7369 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (2919686291, 1), (893387711757022611953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP12.primeP2919686291
  · exact FacP23.primeP893387711757022611953

private theorem hprime_7370 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17971, 1), (107830397851629100878775506179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP17971
  · exact FacP28.primeP107830397851629100878775506179

private theorem hprime_7371 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (100069, 1), (15498190912608222326689000031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP100069
  · exact FacP27.primeP15498190912608222326689000031

private theorem hprime_7372 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (151, 1), (399899, 1), (4582918517987100632693213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP5.primeP399899
  · exact FacP26.primeP4582918517987100632693213

private theorem hprime_7373 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (107, 2), (587, 1), (821, 1), (34261, 1), (24899131, 1), (6746103943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP107
  · exact FacP0.primeP587
  · exact FacP0.primeP821
  · exact FacP2.primeP34261
  · exact FacP8.primeP24899131
  · exact FacP12.primeP6746103943

private theorem hprime_7374 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (39233, 1), (52163, 1), (89381, 1), (9151066536203173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP2.primeP39233
  · exact FacP2.primeP52163
  · exact FacP3.primeP89381
  · exact FacP19.primeP9151066536203173

private theorem hprime_7375 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (263, 1), (53526923, 1), (19649928487117267830823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP9.primeP53526923
  · exact FacP24.primeP19649928487117267830823

private theorem hprime_7376 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (31, 1), (43, 1), (53, 1), (208470087653, 1), (142186027665130159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP14.primeP208470087653
  · exact FacP20.primeP142186027665130159

private theorem hprime_7377 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1377881, 1), (10962869, 1), (23991329, 1), (5342191759439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1377881
  · exact FacP8.primeP10962869
  · exact FacP8.primeP23991329
  · exact FacP16.primeP5342191759439

private theorem hprime_7378 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (12596586823, 1), (2898337414395267117431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP12596586823
  · exact FacP24.primeP2898337414395267117431

private theorem hprime_7379 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1934947128792898938563651416830059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1934947128792898938563651416830059

private theorem hprime_7380 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (13031235823343006317776595708031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP13031235823343006317776595708031

private theorem hprime_7381 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (555084010583, 1), (31978501083368854087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP15.primeP555084010583
  · exact FacP22.primeP31978501083368854087

private theorem hprime_7382 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (4132897, 1), (7352437, 1), (1043700808332066641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP7.primeP4132897
  · exact FacP7.primeP7352437
  · exact FacP21.primeP1043700808332066641

private theorem hprime_7383 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1667, 1), (47533, 1), (82039, 1), (297575785181745084191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1667
  · exact FacP2.primeP47533
  · exact FacP3.primeP82039
  · exact FacP23.primeP297575785181745084191

private theorem hprime_7384 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (98411197, 1), (19654078269890398144065247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP98411197
  · exact FacP26.primeP19654078269890398144065247

private theorem hprime_7385 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (571, 1), (660589, 1), (996571, 1), (47196418147375199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP571
  · exact FacP5.primeP660589
  · exact FacP5.primeP996571
  · exact FacP20.primeP47196418147375199

private theorem hprime_7386 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (31, 1), (53, 1), (2297, 1), (122879397185810446660576897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP2297
  · exact FacP26.primeP122879397185810446660576897

private theorem hprime_7387 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (299435505653, 1), (922537655511703349659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP299435505653
  · exact FacP23.primeP922537655511703349659

private theorem hprime_7388 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (61, 1), (113, 1), (131, 1), (283273470421, 1), (184359074015503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP113
  · exact FacP0.primeP131
  · exact FacP15.primeP283273470421
  · exact FacP18.primeP184359074015503

private theorem hprime_7389 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (367, 1), (859, 1), (492609311, 1), (44938115361233629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP367
  · exact FacP0.primeP859
  · exact FacP11.primeP492609311
  · exact FacP20.primeP44938115361233629

private theorem hprime_7390 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (676037, 1), (1600721, 1), (61592717811665197433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP5.primeP676037
  · exact FacP6.primeP1600721
  · exact FacP22.primeP61592717811665197433

private theorem hprime_7391 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (62339854741504977152826022581419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP62339854741504977152826022581419

private theorem hprime_7392 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2221, 1), (10501, 1), (82857354503129864601064129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2221
  · exact FacP1.primeP10501
  · exact FacP26.primeP82857354503129864601064129

private theorem hprime_7393 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1579, 1), (235783, 1), (29976893, 1), (173121752262075839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1579
  · exact FacP4.primeP235783
  · exact FacP9.primeP29976893
  · exact FacP20.primeP173121752262075839

private theorem hprime_7394 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7820783, 1), (247034060787638915764904423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP7820783
  · exact FacP26.primeP247034060787638915764904423

private theorem hprime_7395 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (1217, 1), (3046634229787, 1), (1802796587059319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1217
  · exact FacP16.primeP3046634229787
  · exact FacP19.primeP1802796587059319

private theorem hprime_7396 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1529053, 1), (27079600631, 1), (46650495840472063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1529053
  · exact FacP13.primeP27079600631
  · exact FacP20.primeP46650495840472063

private theorem hprime_7397 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (898328881090957, 1), (2150106093108507587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP898328881090957
  · exact FacP21.primeP2150106093108507587

private theorem hprime_7398 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4497986083363067, 1), (429372408288245327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP4497986083363067
  · exact FacP21.primeP429372408288245327

private theorem hprime_7399 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2207, 1), (2470051, 1), (25563196301, 1), (13856980684487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2207
  · exact FacP6.primeP2470051
  · exact FacP13.primeP25563196301
  · exact FacP17.primeP13856980684487

private theorem hprime_7400 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1930966830111526997298203677429339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1930966830111526997298203677429339

private theorem hprime_7401 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (3319, 1), (44381, 1), (362053, 1), (103738146958559833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP0.primeP3319
  · exact FacP2.primeP44381
  · exact FacP4.primeP362053
  · exact FacP20.primeP103738146958559833

private theorem hprime_7402 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (229, 1), (48274267398947, 1), (1919245917578723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP17.primeP48274267398947
  · exact FacP19.primeP1919245917578723

private theorem hprime_7403 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (17, 1), (53, 1), (1613, 1), (1436757900374155004460780221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1613
  · exact FacP27.primeP1436757900374155004460780221

private theorem hprime_7404 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1405252329713, 1), (1373698549301875850453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP1405252329713
  · exact FacP23.primeP1373698549301875850453

private theorem hprime_7405 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1153, 1), (70684331, 1), (1821862189988820805171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1153
  · exact FacP9.primeP70684331
  · exact FacP23.primeP1821862189988820805171

private theorem hprime_7406 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (941, 1), (836847527003, 1), (949382172528793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP941
  · exact FacP15.primeP836847527003
  · exact FacP18.primeP949382172528793

private theorem hprime_7407 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (27617, 1), (5485187, 1), (7762496779, 1), (1640723578349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP27617
  · exact FacP7.primeP5485187
  · exact FacP12.primeP7762496779
  · exact FacP15.primeP1640723578349

private theorem hprime_7408 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (278428173479, 1), (533004708210779634107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP278428173479
  · exact FacP23.primeP533004708210779634107

private theorem hprime_7409 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (856343, 1), (5882100531011976196963511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP5.primeP856343
  · exact FacP26.primeP5882100531011976196963511

private theorem hprime_7410 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (523124058209, 1), (4662089182937844061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP15.primeP523124058209
  · exact FacP22.primeP4662089182937844061

private theorem hprime_7411 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (749452108481, 1), (2574004256597778697969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP749452108481
  · exact FacP23.primeP2574004256597778697969

private theorem hprime_7412 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (397, 1), (975677051, 1), (711388537117236528541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP11.primeP975677051
  · exact FacP23.primeP711388537117236528541

private theorem hprime_7413 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (245650687, 1), (1374568751, 1), (5711700153914857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP245650687
  · exact FacP11.primeP1374568751
  · exact FacP19.primeP5711700153914857

private theorem hprime_7414 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (439, 1), (691, 1), (64679, 1), (5781882187382936456777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP0.primeP691
  · exact FacP2.primeP64679
  · exact FacP24.primeP5781882187382936456777

private theorem hprime_7415 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (869768441503939, 1), (16925124211454351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP18.primeP869768441503939
  · exact FacP20.primeP16925124211454351

private theorem hprime_7416 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (263, 1), (1117, 1), (230189, 1), (214405464470932984507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP0.primeP1117
  · exact FacP4.primeP230189
  · exact FacP23.primeP214405464470932984507

private theorem hprime_7417 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1928098965704429715340323411852589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1928098965704429715340323411852589

private theorem hprime_7418 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (337, 1), (817321213187849236004129422901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP28.primeP817321213187849236004129422901

private theorem hprime_7419 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (29, 1), (43, 1), (53, 1), (6629740479647, 1), (596400394931911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP16.primeP6629740479647
  · exact FacP18.primeP596400394931911

private theorem hprime_7420 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (1663159694505606105199662187901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP28.primeP1663159694505606105199662187901

private theorem hprime_7421 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (111611, 1), (40952859611, 1), (14540404591268371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP3.primeP111611
  · exact FacP13.primeP40952859611
  · exact FacP19.primeP14540404591268371

private theorem hprime_7422 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (360545189, 1), (15859203971931921654173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP10.primeP360545189
  · exact FacP24.primeP15859203971931921654173

private theorem hprime_7423 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (503, 1), (123568240188255537533678399473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP28.primeP123568240188255537533678399473

private theorem hprime_7424 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (83, 1), (49417, 1), (1099959459573129420614647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP83
  · exact FacP2.primeP49417
  · exact FacP25.primeP1099959459573129420614647

private theorem hprime_7425 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (9343, 1), (546875233608194129312951819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP9343
  · exact FacP27.primeP546875233608194129312951819

private theorem hprime_7426 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (101376317646294172931119053310261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP101376317646294172931119053310261

private theorem hprime_7427 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (887, 1), (3793, 1), (18007572859, 1), (31790885663566181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP887
  · exact FacP0.primeP3793
  · exact FacP13.primeP18007572859
  · exact FacP20.primeP31790885663566181

private theorem hprime_7428 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3677, 1), (562963, 1), (9725347, 1), (51666403, 1), (1851582199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3677
  · exact FacP5.primeP562963
  · exact FacP8.primeP9725347
  · exact FacP9.primeP51666403
  · exact FacP12.primeP1851582199

private theorem hprime_7429 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2521, 1), (7687, 1), (54154937, 1), (4023251845694843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2521
  · exact FacP0.primeP7687
  · exact FacP9.primeP54154937
  · exact FacP19.primeP4023251845694843

private theorem hprime_7430 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (8747, 1), (14177, 1), (18443, 1), (1429341826302732253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP8747
  · exact FacP1.primeP14177
  · exact FacP1.primeP18443
  · exact FacP21.primeP1429341826302732253

private theorem hprime_7431 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (386963, 1), (4975435957553146052994043393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP386963
  · exact FacP27.primeP4975435957553146052994043393

private theorem hprime_7432 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1925080453313824483550607289934039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1925080453313824483550607289934039

private theorem hprime_7433 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (22691, 1), (1935262331, 1), (44623226726693969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP1.primeP22691
  · exact FacP12.primeP1935262331
  · exact FacP20.primeP44623226726693969

private theorem hprime_7434 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 2), (6373, 1), (4446052747111, 1), (26158130667829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6373
  · exact FacP16.primeP4446052747111
  · exact FacP17.primeP26158130667829

private theorem hprime_7435 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (751, 1), (1216239251, 1), (19692976736992042327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP751
  · exact FacP11.primeP1216239251
  · exact FacP22.primeP19692976736992042327

private theorem hprime_7436 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5220053, 1), (2747086487, 1), (134206138940498699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5220053
  · exact FacP12.primeP2747086487
  · exact FacP20.primeP134206138940498699

private theorem hprime_7437 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (121171, 1), (512320820186778951806896609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP3.primeP121171
  · exact FacP27.primeP512320820186778951806896609

private theorem hprime_7438 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (41, 1), (53, 1), (2297, 1), (422311, 1), (238310360701909055149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP2297
  · exact FacP5.primeP422311
  · exact FacP23.primeP238310360701909055149

private theorem hprime_7439 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (28714305039676203508074112974877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP28714305039676203508074112974877

private theorem hprime_7440 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (250910995375215387262480112880677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP29.primeP250910995375215387262480112880677

private theorem hprime_7441 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (83, 1), (7547, 1), (18167897339579998543184761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP7547
  · exact FacP26.primeP18167897339579998543184761

private theorem hprime_7442 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (2593, 1), (13018038641, 1), (434909188686077713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP2593
  · exact FacP13.primeP13018038641
  · exact FacP21.primeP434909188686077713

private theorem hprime_7443 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (43, 1), (53, 1), (61, 1), (34476671447359, 1), (733237397503763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP17.primeP34476671447359
  · exact FacP18.primeP733237397503763

private theorem hprime_7444 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (797, 1), (12247094165851672276804919501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP797
  · exact FacP27.primeP12247094165851672276804919501

private theorem hprime_7445 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (4481823438629, 1), (8094867577240119457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP4481823438629
  · exact FacP22.primeP8094867577240119457

private theorem hprime_7446 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (3069119, 1), (541482784251675122120333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP7.primeP3069119
  · exact FacP25.primeP541482784251675122120333

private theorem hprime_7447 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (113, 1), (6553, 1), (4468475674637442377997401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP113
  · exact FacP0.primeP6553
  · exact FacP26.primeP4468475674637442377997401

private theorem hprime_7448 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (113060361273110625975218591575367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP113060361273110625975218591575367

private theorem hprime_7449 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (1283, 1), (39382287126103, 1), (166106869689109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP1283
  · exact FacP17.primeP39382287126103
  · exact FacP18.primeP166106869689109

private theorem hprime_7450 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15083, 1), (2853101, 1), (79200107629, 1), (563856090587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15083
  · exact FacP6.primeP2853101
  · exact FacP14.primeP79200107629
  · exact FacP15.primeP563856090587

private theorem hprime_7451 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (43, 1), (53, 1), (67, 1), (109, 1), (10519442027, 1), (44739344640365971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP109
  · exact FacP13.primeP10519442027
  · exact FacP20.primeP44739344640365971

private theorem hprime_7452 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (355721, 1), (15745218094897381951175753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP355721
  · exact FacP26.primeP15745218094897381951175753

private theorem hprime_7453 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (191, 1), (411466579, 1), (1286536600085648259979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP10.primeP411466579
  · exact FacP23.primeP1286536600085648259979

private theorem hprime_7454 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (79141639, 1), (150751280273240073805591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP9.primeP79141639
  · exact FacP25.primeP150751280273240073805591

private theorem hprime_7455 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (588239, 1), (81893597, 1), (39861970549402512233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP588239
  · exact FacP9.primeP81893597
  · exact FacP22.primeP39861970549402512233

private theorem hprime_7456 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (241, 1), (44809, 1), (11370679, 1), (103543294510403509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP241
  · exact FacP2.primeP44809
  · exact FacP8.primeP11370679
  · exact FacP20.primeP103543294510403509

private theorem hprime_7457 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (47950597, 1), (11110981361, 1), (1305975315863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP9.primeP47950597
  · exact FacP13.primeP11110981361
  · exact FacP15.primeP1305975315863

private theorem hprime_7458 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (7853, 1), (2944587724777750548582187441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP7853
  · exact FacP27.primeP2944587724777750548582187441

private theorem hprime_7459 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1549, 1), (2579, 1), (387893886368823231152387129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1549
  · exact FacP0.primeP2579
  · exact FacP27.primeP387893886368823231152387129

private theorem hprime_7460 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (347, 1), (291050809762516023304052916163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP28.primeP291050809762516023304052916163

private theorem hprime_7461 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 3), (5454927199, 1), (7366079074371273187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP12.primeP5454927199
  · exact FacP22.primeP7366079074371273187

private theorem hprime_7462 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (227, 1), (197023, 1), (10731113, 1), (173772535577012341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP4.primeP197023
  · exact FacP8.primeP10731113
  · exact FacP20.primeP173772535577012341

private theorem hprime_7463 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (113, 1), (998508803287262071937111419579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP28.primeP998508803287262071937111419579

private theorem hprime_7464 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6455129, 1), (80013737, 1), (121933771, 1), (30452668223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6455129
  · exact FacP9.primeP80013737
  · exact FacP10.primeP121933771
  · exact FacP13.primeP30452668223

private theorem hprime_7465 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2099, 1), (37396357, 1), (1285667112912044099267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP2099
  · exact FacP9.primeP37396357
  · exact FacP23.primeP1285667112912044099267

private theorem hprime_7466 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (379, 1), (64998685691, 1), (2683944029490378569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP14.primeP64998685691
  · exact FacP21.primeP2683944029490378569

private theorem hprime_7467 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3701, 1), (41983, 1), (10716889, 1), (1151404837289797957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3701
  · exact FacP2.primeP41983
  · exact FacP8.primeP10716889
  · exact FacP21.primeP1151404837289797957

private theorem hprime_7468 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (273872310241925954517830568423787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP273872310241925954517830568423787

private theorem hprime_7469 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (10091, 1), (1158669158630257557116743297849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP10091
  · exact FacP28.primeP1158669158630257557116743297849

private theorem hprime_7470 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1453, 1), (5701, 1), (10487, 1), (22063072264178752741069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1453
  · exact FacP0.primeP5701
  · exact FacP1.primeP10487
  · exact FacP24.primeP22063072264178752741069

private theorem hprime_7471 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16111, 1), (118958133658068975989566234969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16111
  · exact FacP28.primeP118958133658068975989566234969

private theorem hprime_7472 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (2343994615897751876081971930999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP28.primeP2343994615897751876081971930999

private theorem hprime_7473 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (89, 1), (157, 1), (571, 1), (919, 1), (25469, 1), (50549354461074101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP157
  · exact FacP0.primeP571
  · exact FacP0.primeP919
  · exact FacP1.primeP25469
  · exact FacP20.primeP50549354461074101

private theorem hprime_7474 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9439, 1), (202995784350310781337376411201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP9439
  · exact FacP28.primeP202995784350310781337376411201

private theorem hprime_7475 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (80849, 1), (23695213077783491611409510261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP80849
  · exact FacP28.primeP23695213077783491611409510261

private theorem hprime_7476 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (149, 1), (353, 1), (958549, 1), (1310247510875255372047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP353
  · exact FacP5.primeP958549
  · exact FacP23.primeP1310247510875255372047

private theorem hprime_7477 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15339739, 1), (6517799408339, 1), (19158250417279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP15339739
  · exact FacP16.primeP6517799408339
  · exact FacP17.primeP19158250417279

private theorem hprime_7478 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (349, 1), (4003, 1), (1107347, 1), (1836763, 1), (6627629, 1), (7823471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP0.primeP4003
  · exact FacP6.primeP1107347
  · exact FacP6.primeP1836763
  · exact FacP7.primeP6627629
  · exact FacP7.primeP7823471

private theorem hprime_7479 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (216217, 1), (145180495420696919829898657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP4.primeP216217
  · exact FacP26.primeP145180495420696919829898657

private theorem hprime_7480 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (241, 1), (72043, 1), (8481488571212935210604131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP3.primeP72043
  · exact FacP26.primeP8481488571212935210604131

private theorem hprime_7481 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1914134364917671645805920454541409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1914134364917671645805920454541409

private theorem hprime_7482 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (5009, 1), (56983, 1), (6681190163, 1), (9208095695011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP5009
  · exact FacP2.primeP56983
  · exact FacP12.primeP6681190163
  · exact FacP16.primeP9208095695011

private theorem hprime_7483 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (61, 1), (67, 1), (16633, 1), (574498333735661537670641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP67
  · exact FacP1.primeP16633
  · exact FacP25.primeP574498333735661537670641

private theorem hprime_7484 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1913563127890062328423794175710859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1913563127890062328423794175710859

private theorem hprime_7485 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (118191097, 1), (16187517293232023093543737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP118191097
  · exact FacP26.primeP16187517293232023093543737

private theorem hprime_7486 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (524503227518099, 1), (27844338524428511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP18.primeP524503227518099
  · exact FacP20.primeP27844338524428511

private theorem hprime_7487 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (41, 1), (43, 1), (53, 1), (8158966046631361422384168221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP41
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP27.primeP8158966046631361422384168221

private theorem hprime_7488 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (71, 1), (211, 1), (6959, 1), (2207587, 1), (50792922516725885857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP71
  · exact FacP0.primeP211
  · exact FacP0.primeP6959
  · exact FacP6.primeP2207587
  · exact FacP22.primeP50792922516725885857

private theorem hprime_7489 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (158647, 1), (251792925551, 1), (3683566178496299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP158647
  · exact FacP14.primeP251792925551
  · exact FacP19.primeP3683566178496299

private theorem hprime_7490 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (49741, 1), (126032226293, 1), (13261166232381811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP2.primeP49741
  · exact FacP14.primeP126032226293
  · exact FacP19.primeP13261166232381811

private theorem hprime_7491 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1091, 1), (383963, 1), (652055950446186483773789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1091
  · exact FacP4.primeP383963
  · exact FacP25.primeP652055950446186483773789

private theorem hprime_7492 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (25703126752932721, 1), (74376074919127409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP25703126752932721
  · exact FacP20.primeP74376074919127409

private theorem hprime_7493 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1483, 1), (3229, 1), (399194066156025000527152637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1483
  · exact FacP0.primeP3229
  · exact FacP27.primeP399194066156025000527152637

private theorem hprime_7494 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (44927, 1), (141497, 1), (1381174681, 1), (31101023330743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP44927
  · exact FacP3.primeP141497
  · exact FacP11.primeP1381174681
  · exact FacP17.primeP31101023330743

private theorem hprime_7495 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1911355146825725776360189785994439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1911355146825725776360189785994439

private theorem hprime_7496 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1911164863305621688775914590578389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1911164863305621688775914590578389

private theorem hprime_7497 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (439, 1), (327497596861, 1), (1408064909366701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP439
  · exact FacP15.primeP327497596861
  · exact FacP19.primeP1408064909366701

private theorem hprime_7498 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (507110161, 1), (198330885221692025581171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP11.primeP507110161
  · exact FacP25.primeP198330885221692025581171

private theorem hprime_7499 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1036671730353109, 1), (141792417639652127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP1036671730353109
  · exact FacP20.primeP141792417639652127

private theorem hprime_7500 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1319541283, 1), (49933348424242714455127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP11.primeP1319541283
  · exact FacP24.primeP49933348424242714455127

private theorem hprime_7501 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (2178791, 1), (885886545457, 1), (3631255896817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP6.primeP2178791
  · exact FacP15.primeP885886545457
  · exact FacP16.primeP3631255896817

private theorem hprime_7502 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (199079488495177, 1), (1370911034264240681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP199079488495177
  · exact FacP21.primeP1370911034264240681

private theorem hprime_7503 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (159389, 1), (11981736880550090123031655231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP159389
  · exact FacP27.primeP11981736880550090123031655231

private theorem hprime_7504 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (1049, 1), (7682557, 1), (1043825089730992410319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP1049
  · exact FacP7.primeP7682557
  · exact FacP23.primeP1043825089730992410319

private theorem hprime_7505 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (63313, 1), (2319871966211891950522105181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP63313
  · exact FacP27.primeP2319871966211891950522105181

private theorem hprime_7506 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (3373, 1), (729059, 1), (19124267, 1), (456145274235179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP3373
  · exact FacP5.primeP729059
  · exact FacP8.primeP19124267
  · exact FacP18.primeP456145274235179

private theorem hprime_7507 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 2), (31, 1), (53, 1), (467, 1), (9223566865815669888760931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP26.primeP9223566865815669888760931

private theorem hprime_7508 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (229, 1), (751, 1), (600189901, 1), (2641114203624379663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP751
  · exact FacP11.primeP600189901
  · exact FacP21.primeP2641114203624379663

private theorem hprime_7509 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (347188560767339, 1), (5496032578452587581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP347188560767339
  · exact FacP22.primeP5496032578452587581

private theorem hprime_7510 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1861, 1), (64439, 1), (548628378789465292606699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1861
  · exact FacP2.primeP64439
  · exact FacP25.primeP548628378789465292606699

private theorem hprime_7511 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (9698321, 1), (10722073, 1), (25730368147783991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP8.primeP9698321
  · exact FacP8.primeP10722073
  · exact FacP20.primeP25730368147783991

private theorem hprime_7512 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (953, 1), (276738425071, 1), (1033254152113649429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP15.primeP276738425071
  · exact FacP21.primeP1033254152113649429

private theorem hprime_7513 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1907171097470338291157323231609339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1907171097470338291157323231609339

private theorem hprime_7514 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1069, 1), (688881169, 1), (2589447068497576164569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1069
  · exact FacP11.primeP688881169
  · exact FacP23.primeP2589447068497576164569

private theorem hprime_7515 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (44338671869623581214326108944273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP44338671869623581214326108944273

private theorem hprime_7516 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (257, 1), (499, 1), (521, 1), (12328703, 1), (34534857371273563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP257
  · exact FacP0.primeP499
  · exact FacP0.primeP521
  · exact FacP8.primeP12328703
  · exact FacP20.primeP34534857371273563

private theorem hprime_7517 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (155663, 1), (1610684460449555919417048841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP155663
  · exact FacP27.primeP1610684460449555919417048841

private theorem hprime_7518 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (331, 1), (198537844130060348665420657591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP28.primeP198537844130060348665420657591

private theorem hprime_7519 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (272235823092284409089946447313277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP272235823092284409089946447313277

private theorem hprime_7520 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (869916763, 1), (2190525394862557422333493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP869916763
  · exact FacP25.primeP2190525394862557422333493

private theorem hprime_7521 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (40433, 1), (33869256829, 1), (1391392686281527627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP40433
  · exact FacP13.primeP33869256829
  · exact FacP21.primeP1391392686281527627

private theorem hprime_7522 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1061, 1), (510709, 1), (21172319279, 1), (4050644970319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP1061
  · exact FacP5.primeP510709
  · exact FacP13.primeP21172319279
  · exact FacP16.primeP4050644970319

private theorem hprime_7523 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (1613, 1), (3583, 1), (58451, 1), (8067767, 1), (6186473147971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP1613
  · exact FacP0.primeP3583
  · exact FacP2.primeP58451
  · exact FacP7.primeP8067767
  · exact FacP16.primeP6186473147971

private theorem hprime_7524 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (975595381, 1), (2171081203694945692411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP11.primeP975595381
  · exact FacP23.primeP2171081203694945692411

private theorem hprime_7525 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1903599269904690390044845595409359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1903599269904690390044845595409359

private theorem hprime_7526 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 2), (53, 1), (113, 1), (419, 1), (487, 1), (2207, 1), (20227654868038925717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP419
  · exact FacP0.primeP487
  · exact FacP0.primeP2207
  · exact FacP22.primeP20227654868038925717

private theorem hprime_7527 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (8851393, 1), (6935964983109178210822783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP8.primeP8851393
  · exact FacP26.primeP6935964983109178210822783

private theorem hprime_7528 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (379837, 1), (22068818767564420899700241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP4.primeP379837
  · exact FacP26.primeP22068818767564420899700241

private theorem hprime_7529 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2274463, 1), (119508637667874380528925649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2274463
  · exact FacP26.primeP119508637667874380528925649

private theorem hprime_7530 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (521, 1), (116073281, 1), (624476420542274702279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP10.primeP116073281
  · exact FacP23.primeP624476420542274702279

private theorem hprime_7531 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (7139273, 1), (5158308931, 1), (119841597537703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP7.primeP7139273
  · exact FacP12.primeP5158308931
  · exact FacP18.primeP119841597537703

private theorem hprime_7532 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (619303, 1), (50348573876457804879320383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP5.primeP619303
  · exact FacP26.primeP50348573876457804879320383

private theorem hprime_7533 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5281, 1), (588697396853, 1), (611693533366204463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5281
  · exact FacP15.primeP588697396853
  · exact FacP21.primeP611693533366204463

private theorem hprime_7534 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (7919, 1), (247529, 1), (3223076227794259970339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP7919
  · exact FacP4.primeP247529
  · exact FacP24.primeP3223076227794259970339

private theorem hprime_7535 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (397, 1), (17290990769830293059227165231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP397
  · exact FacP27.primeP17290990769830293059227165231

private theorem hprime_7536 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2467643, 1), (45323581829936559525818789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP6.primeP2467643
  · exact FacP26.primeP45323581829936559525818789

private theorem hprime_7537 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (8783, 1), (14285057, 1), (76919840906835903787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP8783
  · exact FacP8.primeP14285057
  · exact FacP22.primeP76919840906835903787

private theorem hprime_7538 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (127322869963, 1), (14931279761952211167953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP127322869963
  · exact FacP24.primeP14931279761952211167953

private theorem hprime_7539 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (67, 1), (5953, 1), (104851, 1), (745155653028674622949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP67
  · exact FacP0.primeP5953
  · exact FacP3.primeP104851
  · exact FacP23.primeP745155653028674622949

private theorem hprime_7540 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1873, 1), (831108449, 1), (71823021802679827021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1873
  · exact FacP11.primeP831108449
  · exact FacP22.primeP71823021802679827021

private theorem hprime_7541 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (2151119, 1), (4311533, 1), (7054409, 1), (266500955057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP6.primeP2151119
  · exact FacP7.primeP4311533
  · exact FacP7.primeP7054409
  · exact FacP15.primeP266500955057

private theorem hprime_7542 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (30853, 1), (3360793, 1), (2617773751630393578503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP30853
  · exact FacP7.primeP3360793
  · exact FacP23.primeP2617773751630393578503

private theorem hprime_7543 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8963, 1), (37199, 1), (13830983, 1), (412016166061427579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8963
  · exact FacP2.primeP37199
  · exact FacP8.primeP13830983
  · exact FacP21.primeP412016166061427579

private theorem hprime_7544 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (257, 1), (105491, 1), (281653, 1), (50004887, 1), (21724729753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP257
  · exact FacP3.primeP105491
  · exact FacP4.primeP281653
  · exact FacP9.primeP50004887
  · exact FacP13.primeP21724729753

private theorem hprime_7545 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (911, 1), (1699393136999694596942615791349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP911
  · exact FacP28.primeP1699393136999694596942615791349

private theorem hprime_7546 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1009892753, 1), (1880704562789374376810453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1009892753
  · exact FacP25.primeP1880704562789374376810453

private theorem hprime_7547 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (28211, 1), (1770200478501189112514530549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP28211
  · exact FacP27.primeP1770200478501189112514530549

private theorem hprime_7548 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379422123271, 1), (5004796598669838745079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP379422123271
  · exact FacP24.primeP5004796598669838745079

private theorem hprime_7549 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1301, 1), (75619, 1), (19300778567801395140414781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1301
  · exact FacP3.primeP75619
  · exact FacP26.primeP19300778567801395140414781

private theorem hprime_7550 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (17, 3), (53, 1), (1901, 1), (4148974271227841815104907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1901
  · exact FacP25.primeP4148974271227841815104907

private theorem hprime_7551 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (5011, 1), (5406494999, 1), (534861579540194771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP5011
  · exact FacP12.primeP5406494999
  · exact FacP21.primeP534861579540194771

private theorem hprime_7552 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (53380841225170698209040479953121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP53380841225170698209040479953121

private theorem hprime_7553 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (14389344309647, 1), (349886482868039581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP17.primeP14389344309647
  · exact FacP21.primeP349886482868039581

private theorem hprime_7554 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9371, 1), (15919, 1), (261773, 1), (48601339334380165667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9371
  · exact FacP1.primeP15919
  · exact FacP4.primeP261773
  · exact FacP22.primeP48601339334380165667

private theorem hprime_7555 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (400679, 1), (4736441664963206177533295971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP400679
  · exact FacP27.primeP4736441664963206177533295971

private theorem hprime_7556 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (271096992059674774581307771200977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP271096992059674774581307771200977

private theorem hprime_7557 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (109, 1), (12799, 1), (2505007, 1), (64501391, 1), (495155017001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP1.primeP12799
  · exact FacP6.primeP2505007
  · exact FacP9.primeP64501391
  · exact FacP15.primeP495155017001

private theorem hprime_7558 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6833, 1), (43207, 1), (5905499, 1), (1088234512428829361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6833
  · exact FacP2.primeP43207
  · exact FacP7.primeP5905499
  · exact FacP21.primeP1088234512428829361

private theorem hprime_7559 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1896920595175182906560838019174639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1896920595175182906560838019174639

private theorem hprime_7560 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (263, 1), (3745163, 1), (81137701300187217750419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP7.primeP3745163
  · exact FacP24.primeP81137701300187217750419

private theorem hprime_7561 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (684567489684371, 1), (24518487398761283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP18.primeP684567489684371
  · exact FacP20.primeP24518487398761283

private theorem hprime_7562 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (479, 1), (751, 1), (53862203, 1), (1075368251988804827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP0.primeP751
  · exact FacP9.primeP53862203
  · exact FacP21.primeP1075368251988804827

private theorem hprime_7563 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3709, 1), (885803, 1), (576978982929030867852517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3709
  · exact FacP5.primeP885803
  · exact FacP25.primeP576978982929030867852517

private theorem hprime_7564 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (32059, 1), (59116468495753785575364446071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP32059
  · exact FacP28.primeP59116468495753785575364446071

private theorem hprime_7565 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (99740172633877372925057015927111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP99740172633877372925057015927111

private theorem hprime_7566 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8243, 1), (1549392043, 1), (148374656407502016161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8243
  · exact FacP11.primeP1549392043
  · exact FacP23.primeP148374656407502016161

private theorem hprime_7567 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (66499, 1), (10405963, 1), (4848024901, 1), (27139696891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP3.primeP66499
  · exact FacP8.primeP10405963
  · exact FacP12.primeP4848024901
  · exact FacP13.primeP27139696891

private theorem hprime_7568 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (83, 1), (7660748465047, 1), (175300064729772727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP16.primeP7660748465047
  · exact FacP20.primeP175300064729772727

private theorem hprime_7569 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (31, 1), (53, 1), (301090120976794114919686585313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP28.primeP301090120976794114919686585313

private theorem hprime_7570 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131, 1), (37571, 1), (2372791516484709640680033071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP2.primeP37571
  · exact FacP27.primeP2372791516484709640680033071

private theorem hprime_7571 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 2), (571, 1), (883, 1), (408345151733, 1), (580695182623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP0.primeP883
  · exact FacP15.primeP408345151733
  · exact FacP15.primeP580695182623

private theorem hprime_7572 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (4670104189, 1), (57952053542015981163533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP4670104189
  · exact FacP24.primeP57952053542015981163533

private theorem hprime_7573 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (151174717, 1), (305642009837970045024287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP10.primeP151174717
  · exact FacP25.primeP305642009837970045024287

private theorem hprime_7574 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2044179749, 1), (19440876919, 1), (6305869514177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP2044179749
  · exact FacP13.primeP19440876919
  · exact FacP16.primeP6305869514177

private theorem hprime_7575 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (54881, 1), (34507624638703462345016922139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP54881
  · exact FacP28.primeP34507624638703462345016922139

private theorem hprime_7576 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (167, 1), (10141, 1), (345478760101, 1), (462375030394141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP1.primeP10141
  · exact FacP15.primeP345478760101
  · exact FacP18.primeP462375030394141

private theorem hprime_7577 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (191, 1), (2753, 1), (15467, 1), (4425610609078705134943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP2753
  · exact FacP1.primeP15467
  · exact FacP24.primeP4425610609078705134943

private theorem hprime_7578 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (29, 1), (53, 1), (39217, 1), (303650232187, 1), (111878676565151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP39217
  · exact FacP15.primeP303650232187
  · exact FacP18.primeP111878676565151

private theorem hprime_7579 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (26755257269053, 1), (5442873132621963551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP26755257269053
  · exact FacP22.primeP5442873132621963551

private theorem hprime_7580 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (197, 1), (565225962410938888737582293761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP28.primeP565225962410938888737582293761

private theorem hprime_7581 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1892714511595243080472359257004889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1892714511595243080472359257004889

private theorem hprime_7582 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (227, 1), (5351, 1), (2601367, 1), (127423133, 1), (52807728683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP227
  · exact FacP0.primeP5351
  · exact FacP6.primeP2601367
  · exact FacP10.primeP127423133
  · exact FacP14.primeP52807728683

private theorem hprime_7583 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (193, 1), (1553302943, 1), (8426568802672545059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP193
  · exact FacP11.primeP1553302943
  · exact FacP22.primeP8426568802672545059

private theorem hprime_7584 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (191, 1), (147849721331437274413100468297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP191
  · exact FacP28.primeP147849721331437274413100468297

private theorem hprime_7585 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (61, 1), (140320024839256917319705385689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP28.primeP140320024839256917319705385689

private theorem hprime_7586 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (4449334765907, 1), (13711638794018407967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP16.primeP4449334765907
  · exact FacP22.primeP13711638794018407967

private theorem hprime_7587 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (59729, 1), (1862343617179277218384205623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP2.primeP59729
  · exact FacP27.primeP1862343617179277218384205623

private theorem hprime_7588 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (12923, 1), (71837, 1), (24540209959555378320173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP1.primeP12923
  · exact FacP3.primeP71837
  · exact FacP24.primeP24540209959555378320173

private theorem hprime_7589 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3329, 1), (114013, 1), (2675161, 1), (1862263414023094387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3329
  · exact FacP3.primeP114013
  · exact FacP6.primeP2675161
  · exact FacP21.primeP1862263414023094387

private theorem hprime_7590 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (36229, 1), (841259, 1), (7497384263, 1), (1182082900909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP36229
  · exact FacP5.primeP841259
  · exact FacP12.primeP7497384263
  · exact FacP15.primeP1182082900909

private theorem hprime_7591 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (104021, 1), (18175485197780298225657982759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP104021
  · exact FacP27.primeP18175485197780298225657982759

private theorem hprime_7592 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (571, 1), (3310559284872466120848515366329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP29.primeP3310559284872466120848515366329

private theorem hprime_7593 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (156157, 1), (226807799, 1), (53369354526942648863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP156157
  · exact FacP10.primeP226807799
  · exact FacP22.primeP53369354526942648863

private theorem hprime_7594 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (46091748246106863059861227378949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP29.primeP46091748246106863059861227378949

private theorem hprime_7595 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (15880032237115218399003277984981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP15880032237115218399003277984981

private theorem hprime_7596 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (26759, 1), (70613051030744856435641743271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP26759
  · exact FacP28.primeP70613051030744856435641743271

private theorem hprime_7597 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (28201444670617436699794575846317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP28201444670617436699794575846317

private theorem hprime_7598 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (487, 1), (4649, 1), (37511, 1), (1170851782049624208367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP0.primeP4649
  · exact FacP2.primeP37511
  · exact FacP23.primeP1170851782049624208367

private theorem hprime_7599 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2617, 1), (12820552321, 1), (56306356047635334677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2617
  · exact FacP13.primeP12820552321
  · exact FacP22.primeP56306356047635334677

def facTablePart_18 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 2042095983223, Q := 1891387680000, lo := 1439228, hi := 2878453, k := 4796106011515, N0 := 47647060624256635648776281153026788485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (43, 1), (53, 1), (1949, 1), (59077, 1), (1411385909, 1), (513159937639, 1)], hprime := hprime_7200, heq := rfl },
  { C := 3380195, D := 1824768, P := 2041916019709, Q := 1891220997120, lo := 1440122, hi := 2880242, k := 4792705073065, N0 := 47638663001726701371979056748607848535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (367, 1), (1979, 1), (86599, 1), (1013178274649547331777, 1)], hprime := hprime_7201, heq := rfl },
  { C := 3380195, D := 1824768, P := 1790526986597, Q := 1658383534080, lo := 144199443, hi := 288398883, k := 41971940465, N0 := 36630703130909531254379631115158094735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (383, 1), (9181, 1), (16649, 1), (632844802220077564727, 1)], hprime := hprime_7202, heq := rfl },
  { C := 3380195, D := 1824768, P := 2041316141329, Q := 1890665387520, lo := 1443113, hi := 2886222, k := 4781368611565, N0 := 47610676271725389132013375329907830035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (733, 1), (7691, 1), (447571, 1), (9427363798872744071, 1)], hprime := hprime_7203, heq := rfl },
  { C := 3380195, D := 1824768, P := 2041216161599, Q := 1890572785920, lo := 1443612, hi := 2887222, k := 4779479201315, N0 := 47606012616205710612934525282322680285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6426637934779, 1), (307178423994194513821, 1)], hprime := hprime_7204, heq := rfl },
  { C := 3380195, D := 1824768, P := 2041196165653, Q := 1890554265600, lo := 1443712, hi := 2887422, k := 4779101319265, N0 := 47605079912512536286978712879281016735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (89, 1), (661994547911, 1), (71441204842467839, 1)], hprime := hprime_7205, heq := rfl },
  { C := 3380195, D := 1824768, P := 2041096185923, Q := 1890461664000, lo := 1444213, hi := 2888422, k := 4777211909015, N0 := 47600416531100471546499438896449530985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1573933, 1), (281882911, 1), (4449062409294701953, 1)], hprime := hprime_7206, heq := rfl },
  { C := 3380195, D := 1824768, P := 2041016202139, Q := 1890387582720, lo := 1444613, hi := 2889223, k := 4775700380815, N0 := 47596685990435388021275765349036540785, pe := [(5, 1), (7, 1), (13, 2), (53, 2), (2864641155568090852839322787131, 1)], hprime := hprime_7207, heq := rfl },
  { C := 3380195, D := 1824768, P := 2040956214301, Q := 1890332021760, lo := 1444914, hi := 2889825, k := 4774566734665, N0 := 47593888180874240199867861811140580535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (171846973, 1), (25603279319, 1), (1388749502909, 1)], hprime := hprime_7208, heq := rfl },
  { C := 3380195, D := 1824768, P := 1788527391997, Q := 1656531502080, lo := 1445017594, hi := 2890035184, k := 4183735465, N0 := 36548932946528179804012187550964859735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1987, 1), (10211, 1), (16359829, 1), (4566069658666976113, 1)], hprime := hprime_7209, heq := rfl },
  { C := 3380195, D := 1824768, P := 2040916222409, Q := 1890294981120, lo := 1445114, hi := 2890225, k := 4773810970565, N0 := 47592023020184743948695855463335551035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2029, 1), (138952643265128443320193603003, 1)], hprime := hprime_7210, heq := rfl },
  { C := 3380195, D := 1824768, P := 2040656275111, Q := 1890054216960, lo := 1446419, hi := 2892834, k := 4768898503915, N0 := 47579900366552763096526436413052267285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (293339, 1), (9829553922959, 1), (684278107238459, 1)], hprime := hprime_7211, heq := rfl },
  { C := 3380195, D := 1824768, P := 2040596287273, Q := 1889998656000, lo := 1446720, hi := 2893437, k := 4767764857765, N0 := 47577103050385320076597769791712902235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13679, 1), (60016913773, 1), (2403160182203149267, 1)], hprime := hprime_7212, heq := rfl },
  { C := 3380195, D := 1824768, P := 2040256356191, Q := 1889683810560, lo := 1448431, hi := 2896858, k := 4761340862915, N0 := 47561253145379621042399589971060596285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (50913803, 1), (3262721807, 1), (11872725834753379, 1)], hprime := hprime_7213, heq := rfl },
  { C := 3380195, D := 1824768, P := 2040176372407, Q := 1889609729280, lo := 1448834, hi := 2897664, k := 4759829334715, N0 := 47557524139717174677333542386268124485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (2069374390233453103552366247263, 1)], hprime := hprime_7214, heq := rfl },
  { C := 3380195, D := 1824768, P := 2040056396731, Q := 1889498607360, lo := 1449439, hi := 2898875, k := 4757562042415, N0 := 47551930905331118908334047073833080785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (263641049359, 1), (241271578208259006971, 1)], hprime := hprime_7215, heq := rfl },
  { C := 3380195, D := 1824768, P := 2039816445379, Q := 1889276363520, lo := 1450651, hi := 2901299, k := 4753027457815, N0 := 47540745423346416973293530282076183785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (38763061, 1), (171064519, 1), (15647577622444379, 1)], hprime := hprime_7216, heq := rfl },
  { C := 3380195, D := 1824768, P := 2039776453487, Q := 1889239322880, lo := 1450853, hi := 2901704, k := 4752271693715, N0 := 47538881304265853080799912980335077485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (51691, 1), (224449, 1), (5859102351009549134849, 1)], hprime := hprime_7217, heq := rfl },
  { C := 3380195, D := 1824768, P := 2039716465649, Q := 1889183761920, lo := 1451157, hi := 2902311, k := 4751138047565, N0 := 47536085194171910686709381043911834035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (14177, 1), (14020646571817, 1), (762852217491677, 1)], hprime := hprime_7218, heq := rfl },
  { C := 3380195, D := 1824768, P := 2039656477811, Q := 1889128200960, lo := 1451460, hi := 2902918, k := 4750004401415, N0 := 47533289166310252426198721926914689785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (3392614146022929603038704167239, 1)], hprime := hprime_7219, heq := rfl },
  { C := 3380195, D := 1824768, P := 2039576494027, Q := 1889054119680, lo := 1451866, hi := 2903728, k := 4748492873215, N0 := 47529561257078261175530978601136873985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (42307, 1), (204653615057, 1), (2557731083702849, 1)], hprime := hprime_7220, heq := rfl },
  { C := 3380195, D := 1824768, P := 2039476514297, Q := 1888961518080, lo := 1452372, hi := 2904742, k := 4746603462965, N0 := 47524901576118982446145981492479852235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (64937, 1), (109885036215743, 1), (276186968576479, 1)], hprime := hprime_7221, heq := rfl },
  { C := 3380195, D := 1824768, P := 2039356538621, Q := 1888850396160, lo := 1452981, hi := 2905959, k := 4744336170665, N0 := 47519310260486223127343518633320456535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (1381, 1), (2206344709, 1), (4119231173376695353, 1)], hprime := hprime_7222, heq := rfl },
  { C := 3380195, D := 1824768, P := 2039296550783, Q := 1888794835200, lo := 1453285, hi := 2906568, k := 4743202524515, N0 := 47516514726018269668312096432879907485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (46591, 1), (154691, 1), (172709, 1), (1582979400734796991, 1)], hprime := hprime_7223, heq := rfl },
  { C := 3380195, D := 1824768, P := 2039276554837, Q := 1888776314880, lo := 1453387, hi := 2906771, k := 4742824642465, N0 := 47515582899469459433874927437049968735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (439, 1), (1758732842693, 1), (15281568411963521, 1)], hprime := hprime_7224, heq := rfl },
  { C := 3380195, D := 1824768, P := 2039116587269, Q := 1888628152320, lo := 1454200, hi := 2908397, k := 4739801586065, N0 := 47508128616008114092697066748114855535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1970065461994945639340537704669909, 1)], hprime := hprime_7225, heq := rfl },
  { C := 3380195, D := 1824768, P := 2039056599431, Q := 1888572591360, lo := 1454505, hi := 2909007, k := 4738667939915, N0 := 47505333410469297167985135825378703285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1886136445189, 1), (54970336612862287849, 1)], hprime := hprime_7226, heq := rfl },
  { C := 3380195, D := 1824768, P := 2038796652133, Q := 1888331827200, lo := 1455829, hi := 2911655, k := 4733755473265, N0 := 47493221803374151593378632184668078735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1969447306795527745941473447425589, 1)], hprime := hprime_7227, heq := rfl },
  { C := 3380195, D := 1824768, P := 2038696672403, Q := 1888239225600, lo := 1456339, hi := 2912674, k := 4731866063015, N0 := 47488563904114362424890879496909872985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2753, 1), (715312078891176450185319925763, 1)], hprime := hprime_7228, heq := rfl },
  { C := 3380195, D := 1824768, P := 2038676676457, Q := 1888220705280, lo := 1456441, hi := 2912878, k := 4731488180965, N0 := 47487632351673165969053286565833598235, pe := [(5, 1), (7, 2), (13, 2), (19, 1), (53, 1), (25561, 1), (44557459099076491996019681, 1)], hprime := hprime_7229, heq := rfl },
  { C := 3380195, D := 1824768, P := 76144073443, Q := 70524579840, lo := 1456776, hi := 2913548, k := 176679292855, N0 := 66245444852222378460173066730729545, pe := [(5, 1), (13, 1), (23, 1), (11113, 1), (16879, 1), (2595023, 1), (91032315422086471, 1)], hprime := hprime_7230, heq := rfl },
  { C := 3380195, D := 1824768, P := 2038556700781, Q := 1888109583360, lo := 1457053, hi := 2914103, k := 4729220888665, N0 := 47482043228901316879047432224703514535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (2908395500811523615703277545017, 1)], hprime := hprime_7231, heq := rfl },
  { C := 3380195, D := 1824768, P := 2038316749429, Q := 1887887339520, lo := 1458280, hi := 2916557, k := 4724686304065, N0 := 47470865970145028301994197375556537535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (367, 1), (821, 1), (3831974857, 1), (74127641030280017, 1)], hprime := hprime_7232, heq := rfl },
  { C := 3380195, D := 1824768, P := 2038276757537, Q := 1887850298880, lo := 1458485, hi := 2916966, k := 4723930539965, N0 := 47469003221602533302498460397583751235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (1483, 1), (1877, 1), (5398164647861861224807309, 1)], hprime := hprime_7233, heq := rfl },
  { C := 3380195, D := 1824768, P := 1810502936651, Q := 1676885333760, lo := 14589278, hi := 29178553, k := 419476108415, N0 := 37452602989933817881103076806656166785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1553083267258296408090527754785659, 1)], hprime := hprime_7234, heq := rfl },
  { C := 3380195, D := 1824768, P := 2038156781861, Q := 1887739176960, lo := 1459099, hi := 2918195, k := 4721663247665, N0 := 47463415195261139326890910315468323535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (113, 1), (72313, 1), (949631, 1), (19510960950269038687, 1)], hprime := hprime_7235, heq := rfl },
  { C := 3380195, D := 1824768, P := 2038016810239, Q := 1887609534720, lo := 1459817, hi := 2919630, k := 4719018073315, N0 := 47456896246926060586224792251210048285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3899381, 1), (9051070424177, 1), (55759189167107, 1)], hprime := hprime_7236, heq := rfl },
  { C := 3380195, D := 1824768, P := 2037796854833, Q := 1887405811200, lo := 1460946, hi := 2921889, k := 4714861370765, N0 := 47446653089811776605985207735348421235, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (89, 1), (5578247581, 1), (92164159794401958647, 1)], hprime := hprime_7237, heq := rfl },
  { C := 3380195, D := 1824768, P := 2037676879157, Q := 1887294689280, lo := 1461563, hi := 2923123, k := 4712594078465, N0 := 47441066379186928767655622764050580735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (63460791207703582655228137705819, 1)], hprime := hprime_7238, heq := rfl },
  { C := 3380195, D := 1824768, P := 2037656883211, Q := 1887276168960, lo := 1461666, hi := 2923328, k := 4712216196415, N0 := 47440135292728675735437309143055534785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1033, 1), (17029, 1), (23677, 1), (4723267164618393819731, 1)], hprime := hprime_7239, heq := rfl },
  { C := 3380195, D := 1824768, P := 2037476919697, Q := 1887109486080, lo := 1462592, hi := 2925181, k := 4708815257965, N0 := 47431755925765819113371850651230617235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (5282623121, 1), (1104847678721623054657, 1)], hprime := hprime_7240, heq := rfl },
  { C := 3380195, D := 1824768, P := 1810442948813, Q := 1676829772800, lo := 14628328, hi := 29256653, k := 418342462265, N0 := 37450121171629834029286460716784065735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1033, 1), (49222781, 1), (197192669, 1), (11914213409569, 1)], hprime := hprime_7241, heq := rfl },
  { C := 3380195, D := 1824768, P := 2037316952129, Q := 1886961323520, lo := 1463417, hi := 2926831, k := 4705792201565, N0 := 47424308220887204458583815516383440035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (72550369, 1), (141712651, 1), (1001456576742221, 1)], hprime := hprime_7242, heq := rfl },
  { C := 3380195, D := 1824768, P := 2037296956183, Q := 1886942803200, lo := 1463520, hi := 2927037, k := 4705414319515, N0 := 47423377298893519693525247534240592485, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (11417881, 1), (25629559, 1), (163905946710370801, 1)], hprime := hprime_7243, heq := rfl },
  { C := 3380195, D := 1824768, P := 2037256964291, Q := 1886905762560, lo := 1463726, hi := 2927450, k := 4704658555415, N0 := 47421515482316911541268069176430263785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (960229, 1), (25728850494947, 1), (79596314854493, 1)], hprime := hprime_7244, heq := rfl },
  { C := 3380195, D := 1824768, P := 2037196976453, Q := 1886850201600, lo := 1464036, hi := 2928069, k := 4703524909265, N0 := 47418722825978902757532195655903186735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67805447783936028881054424068441, 1)], hprime := hprime_7245, heq := rfl },
  { C := 3380195, D := 1824768, P := 133074072797, Q := 123253099200, lo := 1464515, hi := 2929026, k := 307143915785, N0 := 202334855846590654183973055290132215, pe := [(5, 1), (7, 1), (23, 1), (11587, 1), (1504434745753, 1), (14418844620688033, 1)], hprime := hprime_7246, heq := rfl },
  { C := 3380195, D := 1824768, P := 2036717073749, Q := 1886405713920, lo := 1466519, hi := 2933035, k := 4694455740065, N0 := 47396384535637061296520628991026141535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (503, 1), (6733, 1), (9187, 1), (5539322197, 1), (1629119587367, 1)], hprime := hprime_7247, heq := rfl },
  { C := 3380195, D := 1824768, P := 2036277162937, Q := 1885998266880, lo := 1468803, hi := 2937603, k := 4686142334965, N0 := 47375912392772125689639542507067316235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1964582724145640708672591437158089, 1)], hprime := hprime_7248, heq := rfl },
  { C := 3380195, D := 1824768, P := 2036217175099, Q := 1885942705920, lo := 1469115, hi := 2938228, k := 4685008688815, N0 := 47373121079561424421041591703833192785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (12512528497225059969028868229287, 1)], hprime := hprime_7249, heq := rfl },
  { C := 3380195, D := 1824768, P := 2036177183207, Q := 1885905665280, lo := 1469324, hi := 2938644, k := 4684252924715, N0 := 47371260249772225871742887179136054485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (122203, 1), (311747, 1), (210137680817, 1), (245380240087, 1)], hprime := hprime_7250, heq := rfl },
  { C := 3380195, D := 1824768, P := 2036157187261, Q := 1885887144960, lo := 1469428, hi := 2938852, k := 4683875042665, N0 := 47370329848583007286023513720025168535, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (1545769, 1), (25934535211303567190197589, 1)], hprime := hprime_7251, heq := rfl },
  { C := 3380195, D := 1824768, P := 2036117195369, Q := 1885850104320, lo := 1469636, hi := 2939269, k := 4683119278565, N0 := 47368469073615331492444724408278763035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (526067, 1), (21265278523757, 1), (175586025210511, 1)], hprime := hprime_7252, heq := rfl },
  { C := 3380195, D := 1824768, P := 2035997219693, Q := 1885738982400, lo := 1470261, hi := 2940519, k := 4680851986265, N0 := 47362886967998395134588017324842477735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (440551, 1), (72237241, 1), (171909196339595381, 1)], hprime := hprime_7253, heq := rfl },
  { C := 3380195, D := 1824768, P := 2035857248071, Q := 1885609340160, lo := 1470991, hi := 2941980, k := 4678206811915, N0 := 47356374927175183614631216092376535285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (89, 1), (1297932944604503278987765472543, 1)], hprime := hprime_7254, heq := rfl },
  { C := 3380195, D := 1824768, P := 2035757268341, Q := 1885516738560, lo := 1471513, hi := 2943024, k := 4676317401665, N0 := 47351723743551932021833076991083097535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9491, 1), (105229, 1), (35160443, 1), (55917374541645817, 1)], hprime := hprime_7255, heq := rfl },
  { C := 3380195, D := 1824768, P := 2035497321043, Q := 1885275974400, lo := 1472873, hi := 2945742, k := 4671404935015, N0 := 47339631735151171617096261980259448985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (26139969815117, 1), (75098718665460180367, 1)], hprime := hprime_7256, heq := rfl },
  { C := 3380195, D := 1824768, P := 2035377345367, Q := 1885164852480, lo := 1473501, hi := 2946999, k := 4669137642715, N0 := 47334051329001440686556926498295880485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (454891, 1), (510677, 1), (4978428713, 1), (1697229123929, 1)], hprime := hprime_7257, heq := rfl },
  { C := 3380195, D := 1824768, P := 2035277365637, Q := 1885072250880, lo := 1474025, hi := 2948047, k := 4667248232465, N0 := 47329401241808644208157091656017098735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2460547, 1), (3060974503369, 1), (260586772417423, 1)], hprime := hprime_7258, heq := rfl },
  { C := 3380195, D := 1824768, P := 2035217377799, Q := 1885016689920, lo := 1474340, hi := 2948677, k := 4666114586315, N0 := 47326611299136011832557021176551295285, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (45640425769096733030736462567013, 1)], hprime := hprime_7259, heq := rfl },
  { C := 3380195, D := 1824768, P := 1810262985299, Q := 1676663089920, lo := 14746759, hi := 29493514, k := 414941523815, N0 := 37442676210111587275315849363724357785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (204518267, 1), (7591848134964764351287577, 1)], hprime := hprime_7260, heq := rfl },
  { C := 3380195, D := 1824768, P := 2035077406177, Q := 1884887047680, lo := 1475075, hi := 2950146, k := 4663469411965, N0 := 47320101752692085697856362133343695235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1487, 1), (1319615581990969512340243744447, 1)], hprime := hprime_7261, heq := rfl },
  { C := 3380195, D := 1824768, P := 1810242989353, Q := 1676644569600, lo := 14760038, hi := 29520072, k := 414563641765, N0 := 37441849037849717710196821890843334235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (691, 1), (19431164363929, 1), (16519431935342093, 1)], hprime := hprime_7262, heq := rfl },
  { C := 3380195, D := 1824768, P := 2034897442663, Q := 1884720364800, lo := 1476021, hi := 2952038, k := 4660068473515, N0 := 47311732993693882307594497347485574485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (280274476429571886541242838467377, 1)], hprime := hprime_7263, heq := rfl },
  { C := 3380195, D := 1824768, P := 2034197584553, Q := 1884072153600, lo := 1479713, hi := 2959422, k := 4646842601765, N0 := 47279194855240733885076364397825814235, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (6333233, 1), (6654125729, 1), (135635139122239, 1)], hprime := hprime_7264, heq := rfl },
  { C := 3380195, D := 1824768, P := 2034177588607, Q := 1884053633280, lo := 1479818, hi := 2959634, k := 4646464719715, N0 := 47278265358606640768735591952402019485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (241, 1), (42331, 1), (8355469552054416620618683, 1)], hprime := hprime_7265, heq := rfl },
  { C := 3380195, D := 1824768, P := 2034077608877, Q := 1883961031680, lo := 1480348, hi := 2960692, k := 4644575309465, N0 := 47273618012489982076331517757659877735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (6397, 1), (46633, 1), (73836629296084117201601, 1)], hprime := hprime_7266, heq := rfl },
  { C := 3380195, D := 1824768, P := 2033897645363, Q := 1883794348800, lo := 1481301, hi := 2962600, k := 4641174371015, N0 := 47265253365105985365063293943106716985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (653020499, 1), (3001427860764905535949361, 1)], hprime := hprime_7267, heq := rfl },
  { C := 3380195, D := 1824768, P := 2033877649417, Q := 1883775828480, lo := 1481407, hi := 2962812, k := 4640796488965, N0 := 47264324005525699138022309530059754235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (17981242024749793758889384973021, 1)], hprime := hprime_7268, heq := rfl },
  { C := 3380195, D := 1824768, P := 2033777669687, Q := 1883683226880, lo := 1481938, hi := 2963873, k := 4638907078715, N0 := 47259677344678074892117175497201772485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (499, 1), (29483, 1), (13834487, 1), (1375530321880324663, 1)], hprime := hprime_7269, heq := rfl },
  { C := 3380195, D := 1824768, P := 1790466998759, Q := 1658327973120, lo := 148197366, hi := 296394729, k := 40838294315, N0 := 36628248695956163884660663894177027285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (1172079719, 1), (2639309036228769046771, 1)], hprime := hprime_7270, heq := rfl },
  { C := 3380195, D := 1824768, P := 2033757673741, Q := 1883664706560, lo := 1482044, hi := 2964085, k := 4638529196665, N0 := 47258748039919311420796106297105542535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (27077159, 1), (76426130549504124248633, 1)], hprime := hprime_7271, heq := rfl },
  { C := 3380195, D := 1824768, P := 2033517722389, Q := 1883442462720, lo := 1483319, hi := 2966635, k := 4633994612065, N0 := 47247597095493945589302173664310309535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1959261749761308131424514769409509, 1)], hprime := hprime_7272, heq := rfl },
  { C := 3380195, D := 1824768, P := 2033457734551, Q := 1883386901760, lo := 1483638, hi := 2967274, k := 4632860965915, N0 := 47244809564968314465378372554676749285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1959146156540257701238995337121159, 1)], hprime := hprime_7273, heq := rfl },
  { C := 3380195, D := 1824768, P := 2033417742659, Q := 1883349861120, lo := 1483851, hi := 2967700, k := 4632105201815, N0 := 47242951256969162679195767825713319785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (943213, 1), (10514893, 1), (197530934478976181851, 1)], hprime := hprime_7274, heq := rfl },
  { C := 3380195, D := 1824768, P := 2033397746713, Q := 1883331340800, lo := 1483958, hi := 2967913, k := 4631727319765, N0 := 47242022116674967475034444264469288235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67552778163076304596558794089341, 1)], hprime := hprime_7275, heq := rfl },
  { C := 3380195, D := 1824768, P := 2033217783199, Q := 1883164657920, lo := 1484917, hi := 2969831, k := 4628326381315, N0 := 47233660265188631305481896310403500285, pe := [(5, 1), (7, 3), (13, 2), (53, 1), (89501, 1), (131441, 1), (152953, 1), (1708866598212959, 1)], hprime := hprime_7276, heq := rfl },
  { C := 3380195, D := 1824768, P := 2033117803469, Q := 1883072056320, lo := 1485450, hi := 2970897, k := 4626436971065, N0 := 47229015111932882841874430633690670535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (70373, 1), (902389, 1), (73605071995965773863, 1)], hprime := hprime_7277, heq := rfl },
  { C := 3380195, D := 1824768, P := 2033097807523, Q := 1883053536000, lo := 1485557, hi := 2971111, k := 4626059089015, N0 := 47228086108692494527012895104823470985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (347239, 1), (4985051, 1), (9027307, 1), (649380818701, 1)], hprime := hprime_7278, heq := rfl },
  { C := 3380195, D := 1824768, P := 2032997827793, Q := 1882960934400, lo := 1486091, hi := 2972179, k := 4624169678765, N0 := 47223441229544359842005005492864305235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (47977, 1), (77573, 1), (1570927, 1), (334942830182842667, 1)], hprime := hprime_7279, heq := rfl },
  { C := 3380195, D := 1824768, P := 2032977831847, Q := 1882942414080, lo := 1486198, hi := 2972392, k := 4623791796715, N0 := 47222512281125494282863385176947838485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (3571, 1), (2248087, 1), (16651704359, 1), (770986129567, 1)], hprime := hprime_7280, heq := rfl },
  { C := 3380195, D := 1824768, P := 2032817864279, Q := 1882794251520, lo := 1487053, hi := 2974103, k := 4620768740315, N0 := 47215081022703706344049913927320501285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3746269, 1), (4293023089, 1), (4197911632756031, 1)], hprime := hprime_7281, heq := rfl },
  { C := 3380195, D := 1824768, P := 2032797868333, Q := 1882775731200, lo := 1487160, hi := 2974317, k := 4620390858265, N0 := 47214152156517124918488166430830133735, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (23, 1), (53, 1), (719, 1), (20707, 1), (48046754589866055959809, 1)], hprime := hprime_7282, heq := rfl },
  { C := 3380195, D := 1824768, P := 2032757876441, Q := 1882738690560, lo := 1487374, hi := 2974745, k := 4619635094165, N0 := 47212294451554723445224629044324765035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (68851613, 1), (28435032029283876255490493, 1)], hprime := hprime_7283, heq := rfl },
  { C := 3380195, D := 1824768, P := 2032697888603, Q := 1882683129600, lo := 1487695, hi := 2975387, k := 4618501448015, N0 := 47209507962638024679979216980755127985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (191, 1), (228773, 1), (1006463161513, 1), (3424229287117, 1)], hprime := hprime_7284, heq := rfl },
  { C := 3380195, D := 1824768, P := 2032677892657, Q := 1882664609280, lo := 1487802, hi := 2975601, k := 4618123565965, N0 := 47208579151272966010137384697215493235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (525807938501, 1), (3723115631456722781389, 1)], hprime := hprime_7285, heq := rfl },
  { C := 3380195, D := 1824768, P := 2032517925089, Q := 1882516446720, lo := 1488660, hi := 2977316, k := 4615100509565, N0 := 47201148989281633185722217706602812035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (279619377324614988807927595193287, 1)], hprime := hprime_7286, heq := rfl },
  { C := 3380195, D := 1824768, P := 2032377953467, Q := 1882386804480, lo := 1489411, hi := 2978819, k := 4612455335215, N0 := 47194648077227541076908204703135627985, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (2657, 1), (2566445431333576945640043221, 1)], hprime := hprime_7287, heq := rfl },
  { C := 3380195, D := 1824768, P := 1810023033947, Q := 1676440846080, lo := 14907719, hi := 29815435, k := 410406939215, N0 := 37432750746005902806806587031610135985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (907, 1), (6266124597221, 1), (273122930026342637, 1)], hprime := hprime_7288, heq := rfl },
  { C := 3380195, D := 1824768, P := 2032078014277, Q := 1882108999680, lo := 1491023, hi := 2982044, k := 4606787104465, N0 := 47180719058989219483175845194708242735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193707511, 1), (69541489181, 1), (145240201202479, 1)], hprime := hprime_7289, heq := rfl },
  { C := 3380195, D := 1824768, P := 2031918046709, Q := 1881960837120, lo := 1491885, hi := 2983767, k := 4603764048065, N0 := 47173291089858796887557286722124873535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (2190481, 1), (444033924709, 1), (154706982412117, 1)], hprime := hprime_7290, heq := rfl },
  { C := 3380195, D := 1824768, P := 2031858058871, Q := 1881905276160, lo := 1492208, hi := 2984414, k := 4602630401915, N0 := 47170505752194075992430094130520625285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (354262806749, 1), (5521508019735870940691, 1)], hprime := hprime_7291, heq := rfl },
  { C := 3380195, D := 1824768, P := 2031798071033, Q := 1881849715200, lo := 1492532, hi := 2985061, k := 4601496755765, N0 := 47167720496761639230882774358342476235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (86585435483867, 1), (22589820317362969067, 1)], hprime := hprime_7292, heq := rfl },
  { C := 3380195, D := 1824768, P := 2031718087249, Q := 1881775633920, lo := 1492964, hi := 2985924, k := 4599985227565, N0 := 47164006950768609978832816825656654035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (82100477356237, 1), (23821973994084665957, 1)], hprime := hprime_7293, heq := rfl },
  { C := 3380195, D := 1824768, P := 2031678095357, Q := 1881738593280, lo := 1493179, hi := 2986356, k := 4599229463465, N0 := 47162150232593618108527753272264475735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (571, 1), (2901297580661, 1), (168647499738642317, 1)], hprime := hprime_7294, heq := rfl },
  { C := 3380195, D := 1824768, P := 2031658099411, Q := 1881720072960, lo := 1493287, hi := 2986572, k := 4598851581415, N0 := 47161221887211502862305200298806069785, pe := [(5, 1), (7, 1), (13, 3), (29, 1), (53, 1), (61, 1), (6541588854604216738646361619, 1)], hprime := hprime_7295, heq := rfl },
  { C := 3380195, D := 1824768, P := 2031418148059, Q := 1881497829120, lo := 1494585, hi := 2989167, k := 4594316996815, N0 := 47150082455305915731993462385664724785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (85009478955558809205876664146733, 1)], hprime := hprime_7296, heq := rfl },
  { C := 3380195, D := 1824768, P := 2031318168329, Q := 1881405227520, lo := 1495126, hi := 2990249, k := 4592427586565, N0 := 47145441413664373947379637680256855035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (691, 1), (2829269987584477414954190960899, 1)], hprime := hprime_7297, heq := rfl },
  { C := 3380195, D := 1824768, P := 1809943050163, Q := 1676366764800, lo := 14962166, hi := 29924329, k := 408895411015, N0 := 37429442550352129347809714056642636985, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (113, 1), (45180802237, 1), (7070095102495036333, 1)], hprime := hprime_7298, heq := rfl },
  { C := 3380195, D := 1824768, P := 2030998233193, Q := 1881108902400, lo := 1496861, hi := 2993720, k := 4586381473765, N0 := 47130591615414077396773024585572190235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (1117, 1), (246947, 1), (1296209, 1), (19733489811005027, 1)], hprime := hprime_7299, heq := rfl },
  { C := 3380195, D := 1824768, P := 2030758281841, Q := 1880886658560, lo := 1498166, hi := 2996328, k := 4581846889165, N0 := 47119455801728992143975690727179210035, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (31, 1), (53, 1), (1901, 1), (33641, 1), (80911, 1), (668609, 1), (63040937389, 1)], hprime := hprime_7300, heq := rfl },
  { C := 3380195, D := 1824768, P := 2030158403461, Q := 1880331048960, lo := 1501438, hi := 3002873, k := 4570510427665, N0 := 47091622023776168362573453441023703535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (857, 1), (16361, 1), (413271841922746541055941, 1)], hprime := hprime_7301, heq := rfl },
  { C := 3380195, D := 1824768, P := 2030098415623, Q := 1880275488000, lo := 1501766, hi := 3003529, k := 4569376781515, N0 := 47088839098258448719122530219251698485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (150206029117716227433045280528403, 1)], hprime := hprime_7302, heq := rfl },
  { C := 3380195, D := 1824768, P := 2029978439947, Q := 1880164366080, lo := 1502423, hi := 3004843, k := 4567109489215, N0 := 47083273493919861832960302233985985985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (759935719, 1), (2569227285181537511901581, 1)], hprime := hprime_7303, heq := rfl },
  { C := 3380195, D := 1824768, P := 2029818472379, Q := 1880016203520, lo := 1503300, hi := 3006596, k := 4564086432815, N0 := 47075853199802625038129873574505208785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (937, 1), (2849927, 1), (388735509667, 1), (1880543540423, 1)], hprime := hprime_7304, heq := rfl },
  { C := 3380195, D := 1824768, P := 2029758484541, Q := 1879960642560, lo := 1503629, hi := 3007254, k := 4562952786665, N0 := 47073070740267848818298229662814432535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18547349, 1), (105245471835211586355471641, 1)], hprime := hprime_7305, heq := rfl },
  { C := 3380195, D := 1824768, P := 2029698496703, Q := 1879905081600, lo := 1503958, hi := 3007913, k := 4561819140515, N0 := 47070288362965356732046458570549755485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (6679, 1), (280459145513, 1), (12554529753573979, 1)], hprime := hprime_7306, heq := rfl },
  { C := 3380195, D := 1824768, P := 1809823074487, Q := 1676255642880, lo := 15044595, hi := 30089188, k := 406628118715, N0 := 37424480530979082937913980658945052485, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (44123, 1), (18003893, 1), (39869517342466440449, 1)], hprime := hprime_7307, heq := rfl },
  { C := 3380195, D := 1824768, P := 9566975443, Q := 8860924800, lo := 1504572, hi := 3009141, k := 21493341415, N0 := 1045762626767915592528569633186585, pe := [(5, 1), (7, 1), (13, 2), (23, 2), (334212505378787898674373931, 1)], hprime := hprime_7308, heq := rfl },
  { C := 3380195, D := 1824768, P := 2029578521027, Q := 1879793959680, lo := 1504617, hi := 3009230, k := 4559551848215, N0 := 47064723855057224960282534844298698985, pe := [(5, 1), (7, 2), (13, 2), (23, 1), (53, 1), (2199104153047, 1), (424026717150959609, 1)], hprime := hprime_7309, heq := rfl },
  { C := 3380195, D := 1824768, P := 2029458545351, Q := 1879682837760, lo := 1505276, hi := 3010550, k := 4557284555915, N0 := 47059159676078229722838102395752039285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (263849, 1), (20601886985652042374213449, 1)], hprime := hprime_7310, heq := rfl },
  { C := 3380195, D := 1824768, P := 2029398557513, Q := 1879627276800, lo := 1505606, hi := 3011210, k := 4556150909765, N0 := 47056377709937158304485695400617858235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (311, 1), (419, 1), (479, 1), (50873, 1), (36148063058285035139, 1)], hprime := hprime_7311, heq := rfl },
  { C := 3380195, D := 1824768, P := 2029318573729, Q := 1879553195520, lo := 1506047, hi := 3012090, k := 4554639381565, N0 := 47052668549665949510028954903990660035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (25969, 1), (64937, 1), (119513, 1), (744716618043968837, 1)], hprime := hprime_7312, heq := rfl },
  { C := 3380195, D := 1824768, P := 2029258585891, Q := 1879497634560, lo := 1506377, hi := 3012751, k := 4553505735415, N0 := 47049886775400207736696251154184043785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (167, 1), (36180660698503, 1), (3890453775221873, 1)], hprime := hprime_7313, heq := rfl },
  { C := 3380195, D := 1824768, P := 2029078622377, Q := 1879330951680, lo := 1507369, hi := 3014736, k := 4550104796965, N0 := 47041541945996687218177376821320790235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (581909, 1), (45927580057, 1), (2516909775691457, 1)], hprime := hprime_7314, heq := rfl },
  { C := 3380195, D := 1824768, P := 2028918654809, Q := 1879182789120, lo := 1508253, hi := 3016502, k := 4547081740565, N0 := 47034124941170815766541860938883981035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8405333, 1), (6352377553, 1), (36528730221487541, 1)], hprime := hprime_7315, heq := rfl },
  { C := 3380195, D := 1824768, P := 2028898658863, Q := 1879164268800, lo := 1508363, hi := 3016723, k := 4546703858515, N0 := 47033197856683723901877357863292429485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (149, 1), (10201533514957, 1), (465065166796697, 1)], hprime := hprime_7316, heq := rfl },
  { C := 3380195, D := 1824768, P := 2028798679133, Q := 1879071667200, lo := 1508916, hi := 3017828, k := 4544814448265, N0 := 47028562571302071467854630517711503735, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (7895460864615833118777959275387, 1)], hprime := hprime_7317, heq := rfl },
  { C := 3380195, D := 1824768, P := 2028658707511, Q := 1878942024960, lo := 1509690, hi := 3019378, k := 4542169273915, N0 := 47022073555518417350262218724553337285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (149, 1), (291173, 1), (1321711, 1), (45699767, 1), (32351827217, 1)], hprime := hprime_7318, heq := rfl },
  { C := 3380195, D := 1824768, P := 2028478743997, Q := 1878775342080, lo := 1510687, hi := 3021372, k := 4538768335465, N0 := 47013731193083420839139528974473059735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (178799, 1), (2524117, 1), (4319792501610789395383, 1)], hprime := hprime_7319, heq := rfl },
  { C := 3380195, D := 1824768, P := 2028378764267, Q := 1878682740480, lo := 1511242, hi := 3022481, k := 4536878925215, N0 := 47009096867078416630215317855529957985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (1003241, 1), (922018481, 1), (3998886958977917, 1)], hprime := hprime_7320, heq := rfl },
  { C := 3380195, D := 1824768, P := 2028358768321, Q := 1878664220160, lo := 1511353, hi := 3022703, k := 4536501043165, N0 := 47008170029288177166290433238216704035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (62047, 1), (115211, 1), (272691339026187223193677, 1)], hprime := hprime_7321, heq := rfl },
  { C := 3380195, D := 1824768, P := 2028178804807, Q := 1878497537280, lo := 1512353, hi := 3024703, k := 4533100104715, N0 := 46999828900337442658865835779527914485, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (211873, 1), (32995849, 1), (227611829, 1), (6033693161, 1)], hprime := hprime_7322, heq := rfl },
  { C := 3380195, D := 1824768, P := 2027998841293, Q := 1878330854400, lo := 1513354, hi := 3026705, k := 4529699166265, N0 := 46991488511477265353660093695674017735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (48409, 1), (5940581, 1), (111082863762949437781, 1)], hprime := hprime_7323, heq := rfl },
  { C := 3380195, D := 1824768, P := 2027818877779, Q := 1878164171520, lo := 1514357, hi := 3028710, k := 4526298227815, N0 := 46983148862707645250673206986655013785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (4795261291, 1), (1774218466234113935381, 1)], hprime := hprime_7324, heq := rfl },
  { C := 3380195, D := 1824768, P := 2027758889941, Q := 1878108610560, lo := 1514691, hi := 3029380, k := 4525164581665, N0 := 46980369144249006816837323722500877535, pe := [(5, 1), (7, 2), (13, 2), (31, 1), (53, 1), (1376237, 1), (501802525632777706723717, 1)], hprime := hprime_7325, heq := rfl },
  { C := 3380195, D := 1824768, P := 1809663106919, Q := 1676107480320, lo := 15155942, hi := 30311880, k := 403605062315, N0 := 37417865016815900111438878116221779285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (56803740833513, 1), (34446223338544151, 1)], hprime := hprime_7326, heq := rfl },
  { C := 3380195, D := 1824768, P := 2027578926427, Q := 1877941927680, lo := 1515696, hi := 3031389, k := 4521763643215, N0 := 46972030482266796316808910846595063985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18143, 1), (61613, 1), (2649979, 1), (657549087348905099, 1)], hprime := hprime_7327, heq := rfl },
  { C := 3380195, D := 1824768, P := 2027358971021, Q := 1877738204160, lo := 1516926, hi := 3033849, k := 4517606940665, N0 := 46961839789349789560528185124584726535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (251938361153, 1), (454689175137118888909, 1)], hprime := hprime_7328, heq := rfl },
  { C := 3380195, D := 1824768, P := 1809643110973, Q := 1676088960000, lo := 15169977, hi := 30339952, k := 403227180265, N0 := 37417038118661644324919426708094419735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (97039, 1), (1961931893, 1), (1967131253, 1), (4143034619, 1)], hprime := hprime_7329, heq := rfl },
  { C := 3380195, D := 1824768, P := 2027159011561, Q := 1877553000960, lo := 1518046, hi := 3036089, k := 4513828120165, N0 := 46952576482438249825371496149394971035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1576009721736833, 1), (1235416138718487673, 1)], hprime := hprime_7330, heq := rfl },
  { C := 3380195, D := 1824768, P := 2027119019669, Q := 1877515960320, lo := 1518270, hi := 3036538, k := 4513072356065, N0 := 46950723930698987389779988780258485535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (89, 1), (397, 1), (822431452165932728400523019, 1)], hprime := hprime_7331, heq := rfl },
  { C := 3380195, D := 1824768, P := 2027099023723, Q := 1877497440000, lo := 1518383, hi := 3036762, k := 4512694474015, N0 := 46949797668534736860914213898927925985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2549, 1), (763794669772638526000312415311, 1)], hprime := hprime_7332, heq := rfl },
  { C := 3380195, D := 1824768, P := 2027059031831, Q := 1877460399360, lo := 1518607, hi := 3037211, k := 4511938709915, N0 := 46947945171616997181042621742742173285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1176899, 1), (85676208911, 1), (2758238699004133, 1)], hprime := hprime_7333, heq := rfl },
  { C := 3380195, D := 1824768, P := 2026919060209, Q := 1877330757120, lo := 1519393, hi := 3038783, k := 4509293535565, N0 := 46941461720217902769021604064083386035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1987, 1), (875503, 1), (159851161810122459869267, 1)], hprime := hprime_7334, heq := rfl },
  { C := 3380195, D := 1824768, P := 2026879068317, Q := 1877293716480, lo := 1519618, hi := 3039232, k := 4508537771465, N0 := 46939609387764731356309757546749831735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (857, 1), (24593, 1), (92354885302618084945445989, 1)], hprime := hprime_7335, heq := rfl },
  { C := 3380195, D := 1824768, P := 2026759092641, Q := 1877182594560, lo := 1520292, hi := 3040581, k := 4506270479165, N0 := 46934052609691308141053878846552100035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2039, 1), (31542067, 1), (1043507118323429780017, 1)], hprime := hprime_7336, heq := rfl },
  { C := 3380195, D := 1824768, P := 2026519141289, Q := 1876960350720, lo := 1521643, hi := 3043284, k := 4501735894565, N0 := 46922940040331871313500595279269827035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (521, 1), (241463, 1), (26259976876215728020147, 1)], hprime := hprime_7337, heq := rfl },
  { C := 3380195, D := 1824768, P := 2026379169667, Q := 1876830708480, lo := 1522433, hi := 3044863, k := 4499090720215, N0 := 46916458315810743706656906808559122985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (197, 1), (20509, 1), (5801618272804831173098321, 1)], hprime := hprime_7338, heq := rfl },
  { C := 3380195, D := 1824768, P := 2026259193991, Q := 1876719586560, lo := 1523110, hi := 3046218, k := 4496823427915, N0 := 46910902908275389384398908432129711285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (218141552483, 1), (8917602834087225258973, 1)], hprime := hprime_7339, heq := rfl },
  { C := 3380195, D := 1824768, P := 2026199206153, Q := 1876664025600, lo := 1523449, hi := 3046895, k := 4495689781765, N0 := 46908125327856138423639718473054154235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1873, 1), (60200870342731, 1), (1327018296579431, 1)], hprime := hprime_7340, heq := rfl },
  { C := 3380195, D := 1824768, P := 2025979250747, Q := 1876460302080, lo := 1524694, hi := 3049384, k := 4491533079215, N0 := 46897941569861760265928267189311515985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (467, 1), (9662118604281589537003262407, 1)], hprime := hprime_7341, heq := rfl },
  { C := 3380195, D := 1824768, P := 2025959254801, Q := 1876441781760, lo := 1524807, hi := 3049611, k := 4491155197165, N0 := 46897015828501975916401686831012918035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1155104869, 1), (1683590736991999140331661, 1)], hprime := hprime_7342, heq := rfl },
  { C := 3380195, D := 1824768, P := 2025859275071, Q := 1876349180160, lo := 1525373, hi := 3050744, k := 4489265786915, N0 := 46892387258756861058068573071896760285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (191, 1), (1831, 1), (84736573, 1), (2262686946323647087, 1)], hprime := hprime_7343, heq := rfl },
  { C := 3380195, D := 1824768, P := 2025799287233, Q := 1876293619200, lo := 1525713, hi := 3051424, k := 4488132140765, N0 := 46889610226552837654508535242328531235, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (1553, 1), (5769765556935878114426706089, 1)], hprime := hprime_7344, heq := rfl },
  { C := 3380195, D := 1824768, P := 2025719303449, Q := 1876219537920, lo := 1526167, hi := 3052331, k := 4486620612565, N0 := 46885907644864359546441620299789269035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (45121, 1), (616313, 1), (6628508683, 1), (46465790513, 1)], hprime := hprime_7345, heq := rfl },
  { C := 3380195, D := 1824768, P := 2025499348043, Q := 1876015814400, lo := 1527417, hi := 3054830, k := 4482463910015, N0 := 46875726299016982640406438385878873985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3041, 1), (4089345541, 1), (156311350146359879519, 1)], hprime := hprime_7346, heq := rfl },
  { C := 3380195, D := 1824768, P := 2025359376421, Q := 1875886172160, lo := 1528213, hi := 3056423, k := 4479818735665, N0 := 46869247836376458998897705085736771535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3089, 1), (9912996970703, 1), (63471364662878027, 1)], hprime := hprime_7347, heq := rfl },
  { C := 3380195, D := 1824768, P := 2025259396691, Q := 1875793570560, lo := 1528782, hi := 3057561, k := 4477929325415, N0 := 46864620637169413033562471650388933785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6367, 1), (305227029214722052986463523677, 1)], hprime := hprime_7348, heq := rfl },
  { C := 3380195, D := 1824768, P := 2025079433177, Q := 1875626887680, lo := 1529808, hi := 3059613, k := 4474528386965, N0 := 46856292254222719231018161202745520235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (169243, 1), (1537395077, 1), (7467658556401280399, 1)], hprime := hprime_7349, heq := rfl },
  { C := 3380195, D := 1824768, P := 2024879473717, Q := 1875441684480, lo := 1530950, hi := 3061897, k := 4470749566465, N0 := 46847039363400503082645362688194996735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (988274159, 1), (1965700931928662395626571, 1)], hprime := hprime_7350, heq := rfl },
  { C := 3380195, D := 1824768, P := 2024779493987, Q := 1875349082880, lo := 1531522, hi := 3063040, k := 4468860156215, N0 := 46842413260623912231708433511861814985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (12863970862746226272759922037989, 1)], hprime := hprime_7351, heq := rfl },
  { C := 3380195, D := 1824768, P := 2024519546689, Q := 1875108318720, lo := 1533010, hi := 3066017, k := 4463947689565, N0 := 46830386462424469755810764305934832035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2287, 1), (33349, 1), (338697361, 1), (3268525265198581, 1)], hprime := hprime_7352, heq := rfl },
  { C := 3380195, D := 1824768, P := 2024399571013, Q := 1874997196800, lo := 1533698, hi := 3067394, k := 4461680397265, N0 := 46824836153290731715504880733923570735, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (811, 1), (9835543, 1), (4967910057574431834857, 1)], hprime := hprime_7353, heq := rfl },
  { C := 3380195, D := 1824768, P := 133007994181, Q := 123191893440, lo := 1533785, hi := 3067566, k := 293126798545, N0 := 202133958673417740381385770895934255, pe := [(5, 1), (7, 1), (23, 1), (5839, 1), (65574617, 1), (655796603682621185557, 1)], hprime := hprime_7354, heq := rfl },
  { C := 3380195, D := 1824768, P := 2024299591283, Q := 1874904595200, lo := 1534272, hi := 3068542, k := 4459790987015, N0 := 46820211146944595978966255816605044985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2131, 1), (53593698726904822557742764257, 1)], hprime := hprime_7355, heq := rfl },
  { C := 3380195, D := 1824768, P := 2023999652093, Q := 1874626790400, lo := 1535997, hi := 3071991, k := 4454122756265, N0 := 46806337498444257662348261388417787735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (100957, 1), (57049396674281864531975521, 1)], hprime := hprime_7356, heq := rfl },
  { C := 3380195, D := 1824768, P := 2023679716957, Q := 1874330465280, lo := 1537842, hi := 3075681, k := 4448076643465, N0 := 46791541206000170694378896133648335735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3673, 1), (356848881535297, 1), (1480385475983669, 1)], hprime := hprime_7357, heq := rfl },
  { C := 3380195, D := 1824768, P := 2023619729119, Q := 1874274904320, lo := 1538188, hi := 3076374, k := 4446942997315, N0 := 46788767161569137477554237409895044285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (220478625220129, 1), (517653222880072063, 1)], hprime := hprime_7358, heq := rfl },
  { C := 3380195, D := 1824768, P := 2023519749389, Q := 1874182302720, lo := 1538766, hi := 3077529, k := 4445053587065, N0 := 46784143936922491301912856913475334535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1453181, 1), (9761916687823, 1), (136759219329743, 1)], hprime := hprime_7359, heq := rfl },
  { C := 3380195, D := 1824768, P := 2023459761551, Q := 1874126741760, lo := 1539113, hi := 3078223, k := 4443919940915, N0 := 46781370111777549107967859041524974285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1123, 1), (19051504679, 1), (90672717688593362627, 1)], hprime := hprime_7360, heq := rfl },
  { C := 3380195, D := 1824768, P := 2023399773713, Q := 1874071180800, lo := 1539460, hi := 3078917, k := 4442786294765, N0 := 46778596368864891047602733989000713235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (662773, 1), (11807747027, 1), (2785082506516231, 1)], hprime := hprime_7361, heq := rfl },
  { C := 3380195, D := 1824768, P := 2023199814253, Q := 1873885977600, lo := 1540618, hi := 3081234, k := 4439007474265, N0 := 46769351153055860700018065287552781735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (20369, 1), (193920123145724373087779591, 1)], hprime := hprime_7362, heq := rfl },
  { C := 3380195, D := 1824768, P := 2023159822361, Q := 1873848936960, lo := 1540850, hi := 3081698, k := 4438251710165, N0 := 46767502219537100141940961973164661035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (11593, 1), (235692228719, 1), (4250101864253881, 1)], hprime := hprime_7363, heq := rfl },
  { C := 3380195, D := 1824768, P := 2023019850739, Q := 1873719294720, lo := 1541662, hi := 3083322, k := 4435606535815, N0 := 46761031240034432656200655240797585785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1226728351, 1), (1580696208603536265226109, 1)], hprime := hprime_7364, heq := rfl },
  { C := 3380195, D := 1824768, P := 2022979858847, Q := 1873682254080, lo := 1541895, hi := 3083786, k := 4434850771715, N0 := 46759182470980240365283297565261663485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (67896637, 1), (262002165903425514874183, 1)], hprime := hprime_7365, heq := rfl },
  { C := 3380195, D := 1824768, P := 2022859883171, Q := 1873571132160, lo := 1542592, hi := 3085181, k := 4432583479415, N0 := 46753636383103754515410885390456827785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (197, 1), (175349, 1), (8017898773751899215141229, 1)], hprime := hprime_7366, heq := rfl },
  { C := 3380195, D := 1824768, P := 2022679919657, Q := 1873404449280, lo := 1543639, hi := 3087275, k := 4429182540965, N0 := 46745317868031156742451313273945318235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (41627, 1), (472062888029, 1), (4288920962559521, 1)], hprime := hprime_7367, heq := rfl },
  { C := 3380195, D := 1824768, P := 2022499956143, Q := 1873237766400, lo := 1544688, hi := 3089373, k := 4425781602515, N0 := 46737000093049116171710596532268701485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1061483, 1), (1825830776965933167071157533, 1)], hprime := hprime_7368, heq := rfl },
  { C := 3380195, D := 1824768, P := 2022479960197, Q := 1873219246080, lo := 1544804, hi := 3089606, k := 4425403720465, N0 := 46736075941513491738061557349541354735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (2919686291, 1), (893387711757022611953, 1)], hprime := hprime_7369, heq := rfl },
  { C := 3380195, D := 1824768, P := 2022359984521, Q := 1873108124160, lo := 1545505, hi := 3091006, k := 4423136428165, N0 := 46730531224175074781187025498504839035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17971, 1), (107830397851629100878775506179, 1)], hprime := hprime_7370, heq := rfl },
  { C := 3380195, D := 1824768, P := 1809223196107, Q := 1675700033280, lo := 15470926, hi := 30941848, k := 395291657215, N0 := 37399675368050898903227682836023081985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (100069, 1), (15498190912608222326689000031, 1)], hprime := hprime_7371, heq := rfl },
  { C := 3380195, D := 1824768, P := 2022020053439, Q := 1872793278720, lo := 1547492, hi := 3094982, k := 4416712433315, N0 := 46714822977984176527249755942546088285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (151, 1), (399899, 1), (4582918517987100632693213, 1)], hprime := hprime_7372, heq := rfl },
  { C := 3380195, D := 1824768, P := 2021900077763, Q := 1872682156800, lo := 1548195, hi := 3096388, k := 4414445141015, N0 := 46709279521540782951933273989376426985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (107, 2), (587, 1), (821, 1), (34261, 1), (24899131, 1), (6746103943, 1)], hprime := hprime_7373, heq := rfl },
  { C := 3380195, D := 1824768, P := 2021780102087, Q := 1872571034880, lo := 1548899, hi := 3097795, k := 4412177848715, N0 := 46703736394026525910936283313911162485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (39233, 1), (52163, 1), (89381, 1), (9151066536203173, 1)], hprime := hprime_7374, heq := rfl },
  { C := 3380195, D := 1824768, P := 2021600138573, Q := 1872404352000, lo := 1549956, hi := 3099909, k := 4408776910265, N0 := 46695422319497271351289843446409009735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (263, 1), (53526923, 1), (19649928487117267830823, 1)], hprime := hprime_7375, heq := rfl },
  { C := 3380195, D := 1824768, P := 2021460166951, Q := 1872274709760, lo := 1550779, hi := 3101555, k := 4406131735915, N0 := 46688956328753174636061821092558619285, pe := [(5, 1), (7, 3), (13, 1), (31, 1), (43, 1), (53, 1), (208470087653, 1), (142186027665130159, 1)], hprime := hprime_7376, heq := rfl },
  { C := 3380195, D := 1824768, P := 2021420175059, Q := 1872237669120, lo := 1551014, hi := 3102026, k := 4405375971815, N0 := 46687108985058573993862258953741749785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1377881, 1), (10962869, 1), (23991329, 1), (5342191759439, 1)], hprime := hprime_7377, heq := rfl },
  { C := 3380195, D := 1824768, P := 2020880284517, Q := 1871737620480, lo := 1554200, hi := 3108396, k := 4395173156465, N0 := 46662173422285825134892637724749326735, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (12596586823, 1), (2898337414395267117431, 1)], hprime := hprime_7378, heq := rfl },
  { C := 3380195, D := 1824768, P := 2020860288571, Q := 1871719100160, lo := 1554318, hi := 3108633, k := 4394795274415, N0 := 46661250010840757903462453916856872785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1934947128792898938563651416830059, 1)], hprime := hprime_7379, heq := rfl },
  { C := 3380195, D := 1824768, P := 1809123216377, Q := 1675607431680, lo := 15544369, hi := 31088736, k := 393402246965, N0 := 37395541973710075085028730054400940235, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (13031235823343006317776595708031, 1)], hprime := hprime_7380, heq := rfl },
  { C := 3380195, D := 1824768, P := 2020800300733, Q := 1871663539200, lo := 1554673, hi := 3109342, k := 4393661628265, N0 := 46658479831327078964891817706130243735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (555084010583, 1), (31978501083368854087, 1)], hprime := hprime_7381, heq := rfl },
  { C := 3380195, D := 1824768, P := 2020680325057, Q := 1871552417280, lo := 1555383, hi := 3110763, k := 4391394335965, N0 := 46652939718996573488490163742955283235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (4132897, 1), (7352437, 1), (1043700808332066641, 1)], hprime := hprime_7382, heq := rfl },
  { C := 3380195, D := 1824768, P := 2020580345327, Q := 1871459815680, lo := 1555976, hi := 3111948, k := 4389504925715, N0 := 46648323209986464888538396833000341485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1667, 1), (47533, 1), (82039, 1), (297575785181745084191, 1)], hprime := hprime_7383, heq := rfl },
  { C := 3380195, D := 1824768, P := 2020460369651, Q := 1871348693760, lo := 1556687, hi := 3113371, k := 4387237633415, N0 := 46642783700692709725055810212283441785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (98411197, 1), (19654078269890398144065247, 1)], hprime := hprime_7384, heq := rfl },
  { C := 3380195, D := 1824768, P := 2020260410191, Q := 1871163490560, lo := 1557875, hi := 3115747, k := 4383458812915, N0 := 46633551916156754528850368683765046285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (571, 1), (660589, 1), (996571, 1), (47196418147375199, 1)], hprime := hprime_7385, heq := rfl },
  { C := 3380195, D := 1824768, P := 2020220418299, Q := 1871126449920, lo := 1558113, hi := 3116223, k := 4382703048815, N0 := 46631705668892609001049110803962832785, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (31, 1), (53, 1), (2297, 1), (122879397185810446660576897, 1)], hprime := hprime_7386, heq := rfl },
  { C := 3380195, D := 1824768, P := 2020200422353, Q := 1871107929600, lo := 1558232, hi := 3116460, k := 4382325166765, N0 := 46630782558965916926078460667299409235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (299435505653, 1), (922537655511703349659, 1)], hprime := hprime_7387, heq := rfl },
  { C := 3380195, D := 1824768, P := 2020080446677, Q := 1870996807680, lo := 1558946, hi := 3117888, k := 4380057874465, N0 := 46625244091281094121274263092646432735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (61, 1), (113, 1), (131, 1), (283273470421, 1), (184359074015503, 1)], hprime := hprime_7388, heq := rfl },
  { C := 3380195, D := 1824768, P := 2019900483163, Q := 1870830124800, lo := 1560018, hi := 3120033, k := 4376656936015, N0 := 46616937006495990915917012876362711985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (367, 1), (859, 1), (492609311, 1), (44938115361233629, 1)], hprime := hprime_7389, heq := rfl },
  { C := 3380195, D := 1824768, P := 2019800503433, Q := 1870737523200, lo := 1560615, hi := 3121226, k := 4374767525765, N0 := 46612322279185371876862490387306586235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (676037, 1), (1600721, 1), (61592717811665197433, 1)], hprime := hprime_7390, heq := rfl },
  { C := 3380195, D := 1824768, P := 2019600543973, Q := 1870552320000, lo := 1561809, hi := 3123615, k := 4370988705265, N0 := 46603093509833168245252385571078494735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (62339854741504977152826022581419, 1)], hprime := hprime_7391, heq := rfl },
  { C := 3380195, D := 1824768, P := 2019560552081, Q := 1870515279360, lo := 1562048, hi := 3124094, k := 4370232941165, N0 := 46601247865605773030370195033734342035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2221, 1), (10501, 1), (82857354503129864601064129, 1)], hprime := hprime_7392, heq := rfl },
  { C := 3380195, D := 1824768, P := 2019380588567, Q := 1870348596480, lo := 1563126, hi := 3126248, k := 4366832002715, N0 := 46592942918860057298089638122529200485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1579, 1), (235783, 1), (29976893, 1), (173121752262075839, 1)], hprime := hprime_7393, heq := rfl },
  { C := 3380195, D := 1824768, P := 2019320600729, Q := 1870293035520, lo := 1563485, hi := 3126967, k := 4365698356565, N0 := 46590174767742720321155864790979685035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7820783, 1), (247034060787638915764904423, 1)], hprime := hprime_7394, heq := rfl },
  { C := 3380195, D := 1824768, P := 2019200625053, Q := 1870181913600, lo := 1564204, hi := 3128406, k := 4363431064265, N0 := 46584638712204898768027936586158951735, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (1217, 1), (3046634229787, 1), (1802796587059319, 1)], hprime := hprime_7395, heq := rfl },
  { C := 3380195, D := 1824768, P := 2019120641269, Q := 1870107832320, lo := 1564685, hi := 3129366, k := 4361919536065, N0 := 46580948191251426918342368492780905535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1529053, 1), (27079600631, 1), (46650495840472063, 1)], hprime := hprime_7396, heq := rfl },
  { C := 3380195, D := 1824768, P := 2019060653431, Q := 1870052271360, lo := 1565045, hi := 3130087, k := 4360785889915, N0 := 46578180396473987853588044045411153285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (898328881090957, 1), (2150106093108507587, 1)], hprime := hprime_7397, heq := rfl },
  { C := 3380195, D := 1824768, P := 2018960673701, Q := 1869959669760, lo := 1565646, hi := 3131288, k := 4358896479665, N0 := 46573567587916665264730554009630675535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4497986083363067, 1), (429372408288245327, 1)], hprime := hprime_7398, heq := rfl },
  { C := 3380195, D := 1824768, P := 2018820702079, Q := 1869830027520, lo := 1566488, hi := 3132972, k := 4356251305315, N0 := 46567110039687072930369474450193136285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2207, 1), (2470051, 1), (25563196301, 1), (13856980684487, 1)], hprime := hprime_7399, heq := rfl },
  { C := 3380195, D := 1824768, P := 2018780710187, Q := 1869792986880, lo := 1566728, hi := 3133454, k := 4355495541215, N0 := 46565265108139473539846181681208509985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1930966830111526997298203677429339, 1)], hprime := hprime_7400, heq := rfl },
  { C := 3380195, D := 1824768, P := 2018700726403, Q := 1869718905600, lo := 1567210, hi := 3134418, k := 4353984013015, N0 := 46561575354687320270239426569140722985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (3319, 1), (44381, 1), (362053, 1), (103738146958559833, 1)], hprime := hprime_7401, heq := rfl },
  { C := 3380195, D := 1824768, P := 2018660734511, Q := 1869681864960, lo := 1567451, hi := 3134900, k := 4353228248915, N0 := 46559730532782766391155964226057562285, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (229, 1), (48274267398947, 1), (1919245917578723, 1)], hprime := hprime_7402, heq := rfl },
  { C := 3380195, D := 1824768, P := 2018520762889, Q := 1869552222720, lo := 1568296, hi := 3136588, k := 4350583074565, N0 := 46553273943929822281893400893257847035, pe := [(5, 1), (7, 3), (13, 1), (17, 1), (53, 1), (1613, 1), (1436757900374155004460780221, 1)], hprime := hprime_7403, heq := rfl },
  { C := 3380195, D := 1824768, P := 2018480770997, Q := 1869515182080, lo := 1568537, hi := 3137071, k := 4349827310465, N0 := 46551429286489836669969684189026884735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1405252329713, 1), (1373698549301875850453, 1)], hprime := hprime_7404, heq := rfl },
  { C := 3380195, D := 1824768, P := 2018400787213, Q := 1869441100800, lo := 1569020, hi := 3138037, k := 4348315782265, N0 := 46547740081252910957562081206466425735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1153, 1), (70684331, 1), (1821862189988820805171, 1)], hprime := hprime_7405, heq := rfl },
  { C := 3380195, D := 1824768, P := 2018060856131, Q := 1869126255360, lo := 1571077, hi := 3142151, k := 4341891787415, N0 := 46532062589936278662497246115868775785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (941, 1), (836847527003, 1), (949382172528793, 1)], hprime := hprime_7406, heq := rfl },
  { C := 3380195, D := 1824768, P := 2017920884509, Q := 1868996613120, lo := 1571926, hi := 3143848, k := 4339246613065, N0 := 46525607919836631003431715236344708535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (27617, 1), (5485187, 1), (7762496779, 1), (1640723578349, 1)], hprime := hprime_7407, heq := rfl },
  { C := 3380195, D := 1824768, P := 2017880892617, Q := 1868959572480, lo := 1572168, hi := 3144333, k := 4338490848965, N0 := 46523763810611872948707150661621074235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (278428173479, 1), (533004708210779634107, 1)], hprime := hprime_7408, heq := rfl },
  { C := 3380195, D := 1824768, P := 2017860896671, Q := 1868941052160, lo := 1572290, hi := 3144576, k := 4338112966915, N0 := 46522841769704874610274847177496940285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (856343, 1), (5882100531011976196963511, 1)], hprime := hprime_7409, heq := rfl },
  { C := 3380195, D := 1824768, P := 2017820904779, Q := 1868904011520, lo := 1572532, hi := 3145062, k := 4337357202815, N0 := 46520997715301639311270197815724038785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (523124058209, 1), (4662089182937844061, 1)], hprime := hprime_7410, heq := rfl },
  { C := 3380195, D := 1824768, P := 2017800908833, Q := 1868885491200, lo := 1572654, hi := 3145305, k := 4336979320765, N0 := 46520075701805402350697851938075271235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (749452108481, 1), (2574004256597778697969, 1)], hprime := hprime_7411, heq := rfl },
  { C := 3380195, D := 1824768, P := 2017680933157, Q := 1868774369280, lo := 1573383, hi := 3146763, k := 4334712028465, N0 := 46514543812703310232283479917510230735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (397, 1), (975677051, 1), (711388537117236528541, 1)], hprime := hprime_7412, heq := rfl },
  { C := 3380195, D := 1824768, P := 2017560957481, Q := 1868663247360, lo := 1574113, hi := 3148222, k := 4332444736165, N0 := 46509012252530354648188599174649587035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (245650687, 1), (1374568751, 1), (5711700153914857, 1)], hprime := hprime_7413, heq := rfl },
  { C := 3380195, D := 1824768, P := 2017500969643, Q := 1868607686400, lo := 1574478, hi := 3148953, k := 4331311090015, N0 := 46506246595792303056510968032358413985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (439, 1), (691, 1), (64679, 1), (5781882187382936456777, 1)], hprime := hprime_7414, heq := rfl },
  { C := 3380195, D := 1824768, P := 2017460977751, Q := 1868570645760, lo := 1574721, hi := 3149440, k := 4330555325915, N0 := 46504402870318204291825809948289909285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (869768441503939, 1), (16925124211454351, 1)], hprime := hprime_7415, heq := rfl },
  { C := 3380195, D := 1824768, P := 2017400989913, Q := 1868515084800, lo := 1575087, hi := 3150171, k := 4329421679765, N0 := 46501637350633959589447966838375568235, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (263, 1), (1117, 1), (230189, 1), (214405464470932984507, 1)], hprime := hprime_7416, heq := rfl },
  { C := 3380195, D := 1824768, P := 2017281014237, Q := 1868403962880, lo := 1575818, hi := 3151634, k := 4327154387465, N0 := 46496106557962322585431899076825183735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1928098965704429715340323411852589, 1)], hprime := hprime_7417, heq := rfl },
  { C := 3380195, D := 1824768, P := 2017261018291, Q := 1868385442560, lo := 1575940, hi := 3151878, k := 4326776505415, N0 := 46495184791162938025599171657454713785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (337, 1), (817321213187849236004129422901, 1)], hprime := hprime_7418, heq := rfl },
  { C := 3380195, D := 1824768, P := 2017161038561, Q := 1868292840960, lo := 1576551, hi := 3153099, k := 4324887095165, N0 := 46490576094219822115735322592979196035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (29, 1), (43, 1), (53, 1), (6629740479647, 1), (596400394931911, 1)], hprime := hprime_7419, heq := rfl },
  { C := 3380195, D := 1824768, P := 2017021066939, Q := 1868163198720, lo := 1577406, hi := 3154809, k := 4322241920815, N0 := 46484124302250119131965340393368600785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (1663159694505606105199662187901, 1)], hprime := hprime_7420, heq := rfl },
  { C := 3380195, D := 1824768, P := 2016901091263, Q := 1868052076800, lo := 1578140, hi := 3156277, k := 4319974628515, N0 := 46478594551187414486627661677882139485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (111611, 1), (40952859611, 1), (14540404591268371, 1)], hprime := hprime_7421, heq := rfl },
  { C := 3380195, D := 1824768, P := 2016681135857, Q := 1867848353280, lo := 1579488, hi := 3158973, k := 4315817925965, N0 := 46468457528541185580143929434639213235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (360545189, 1), (15859203971931921654173, 1)], hprime := hprime_7422, heq := rfl },
  { C := 3380195, D := 1824768, P := 2016601152073, Q := 1867774272000, lo := 1579979, hi := 3159954, k := 4314306397765, N0 := 46464771612595625210931239229122722235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (503, 1), (123568240188255537533678399473, 1)], hprime := hprime_7423, heq := rfl },
  { C := 3380195, D := 1824768, P := 2016421188559, Q := 1867607589120, lo := 1581084, hi := 3162165, k := 4310905459315, N0 := 46456478836227961248471859592980262285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (83, 1), (49417, 1), (1099959459573129420614647, 1)], hprime := hprime_7424, heq := rfl },
  { C := 3380195, D := 1824768, P := 2016321208829, Q := 1867514987520, lo := 1581699, hi := 3163395, k := 4309016049065, N0 := 46451872058038141788805042981780392535, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (9343, 1), (546875233608194129312951819, 1)], hprime := hprime_7425, heq := rfl },
  { C := 3380195, D := 1824768, P := 2016261220991, Q := 1867459426560, lo := 1582068, hi := 3164133, k := 4307882402915, N0 := 46449108100767295624444783440961936285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (101376317646294172931119053310261, 1)], hprime := hprime_7426, heq := rfl },
  { C := 3380195, D := 1824768, P := 2016201233153, Q := 1867403865600, lo := 1582437, hi := 3164872, k := 4306748756765, N0 := 46446344225728733593664396719569579235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (887, 1), (3793, 1), (18007572859, 1), (31790885663566181, 1)], hprime := hprime_7427, heq := rfl },
  { C := 3380195, D := 1824768, P := 2016121249369, Q := 1867329784320, lo := 1582930, hi := 3165857, k := 4305237228565, N0 := 46442659186927537315970349921264813035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3677, 1), (562963, 1), (9725347, 1), (51666403, 1), (1851582199, 1)], hprime := hprime_7428, heq := rfl },
  { C := 3380195, D := 1824768, P := 17247600011, Q := 15974703360, lo := 15831883, hi := 31663763, k := 3682458815, N0 := 3398919518568073825351696450200385, pe := [(5, 1), (7, 1), (23, 1), (2521, 1), (7687, 1), (54154937, 1), (4023251845694843, 1)], hprime := hprime_7429, heq := rfl },
  { C := 3380195, D := 1824768, P := 2015881298017, Q := 1867107540480, lo := 1584410, hi := 3168818, k := 4300702643965, N0 := 46431604947668312574406852933562239235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (8747, 1), (14177, 1), (18443, 1), (1429341826302732253, 1)], hprime := hprime_7430, heq := rfl },
  { C := 3380195, D := 1824768, P := 2015821310179, Q := 1867051979520, lo := 1584781, hi := 3169559, k := 4299568997815, N0 := 46428841593434216722965660735201843785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (386963, 1), (4975435957553146052994043393, 1)], hprime := hprime_7431, heq := rfl },
  { C := 3380195, D := 1824768, P := 2015701334503, Q := 1866940857600, lo := 1585523, hi := 3171043, k := 4297301705515, N0 := 46423315131662877420822894796759350485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1925080453313824483550607289934039, 1)], hprime := hprime_7432, heq := rfl },
  { C := 3380195, D := 1824768, P := 1808703301511, Q := 1675218504960, lo := 15860696, hi := 31721389, k := 385466723915, N0 := 37378184211857900433849270560846287285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (22691, 1), (1935262331, 1), (44623226726693969, 1)], hprime := hprime_7433, heq := rfl },
  { C := 3380195, D := 1824768, P := 2015581358827, Q := 1866829735680, lo := 1586265, hi := 3172528, k := 4295034413215, N0 := 46417788998820674652999620136021253985, pe := [(5, 1), (7, 3), (13, 1), (53, 2), (6373, 1), (4446052747111, 1), (26158130667829, 1)], hprime := hprime_7434, heq := rfl },
  { C := 3380195, D := 1824768, P := 2015481379097, Q := 1866737134080, lo := 1586885, hi := 3173767, k := 4293145002965, N0 := 46413184139384151643529835978097032235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (751, 1), (1216239251, 1), (19692976736992042327, 1)], hprime := hprime_7435, heq := rfl },
  { C := 3380195, D := 1824768, P := 2015401395313, Q := 1866663052800, lo := 1587381, hi := 3174758, k := 4291633474765, N0 := 46409500416299501503113754290609853235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5220053, 1), (2747086487, 1), (134206138940498699, 1)], hprime := hprime_7436, heq := rfl },
  { C := 3380195, D := 1824768, P := 2015361403421, Q := 1866626012160, lo := 1587629, hi := 3175255, k := 4290877710665, N0 := 46407658609578699188625628659816996535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (121171, 1), (512320820186778951806896609, 1)], hprime := hprime_7437, heq := rfl },
  { C := 3380195, D := 1824768, P := 2015161443961, Q := 1866440808960, lo := 1588871, hi := 3177738, k := 4287098890165, N0 := 46398450124189915173384152635360041035, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (41, 1), (53, 1), (2297, 1), (422311, 1), (238310360701909055149, 1)], hprime := hprime_7438, heq := rfl },
  { C := 3380195, D := 1824768, P := 2015061464231, Q := 1866348207360, lo := 1589492, hi := 3178981, k := 4285209479915, N0 := 46393846224130040389012884704073643285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (28714305039676203508074112974877, 1)], hprime := hprime_7439, heq := rfl },
  { C := 3380195, D := 1824768, P := 132958435219, Q := 123145989120, lo := 1590247, hi := 3180490, k := 282613960615, N0 := 201983351277048386746296490868944985, pe := [(5, 1), (7, 1), (23, 1), (250910995375215387262480112880677, 1)], hprime := hprime_7440, heq := rfl },
  { C := 3380195, D := 1824768, P := 2014761525041, Q := 1866070402560, lo := 1591361, hi := 3182718, k := 4279541249165, N0 := 46380035894488484928896961233982770035, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (83, 1), (7547, 1), (18167897339579998543184761, 1)], hprime := hprime_7441, heq := rfl },
  { C := 3380195, D := 1824768, P := 2014701537203, Q := 1866014841600, lo := 1591735, hi := 3183467, k := 4278407603015, N0 := 46377274075257026237613394998242892985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (2593, 1), (13018038641, 1), (434909188686077713, 1)], hprime := hprime_7442, heq := rfl },
  { C := 3380195, D := 1824768, P := 2014581561527, Q := 1865903719680, lo := 1592484, hi := 3184965, k := 4276140310715, N0 := 46371750683490961255785880985041436485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (43, 1), (53, 1), (61, 1), (34476671447359, 1), (733237397503763, 1)], hprime := hprime_7443, heq := rfl },
  { C := 3380195, D := 1824768, P := 2014561565581, Q := 1865885199360, lo := 1592609, hi := 3185215, k := 4275762428665, N0 := 46370830150175838699651245857062454535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (797, 1), (12247094165851672276804919501, 1)], hprime := hprime_7444, heq := rfl },
  { C := 3380195, D := 1824768, P := 2014521573689, Q := 1865848158720, lo := 1592859, hi := 3185715, k := 4275006664565, N0 := 46368989110956354965241933207579857035, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (4481823438629, 1), (8094867577240119457, 1)], hprime := hprime_7445, heq := rfl },
  { C := 3380195, D := 1824768, P := 2014501577743, Q := 1865829638400, lo := 1592984, hi := 3185965, k := 4274628782515, N0 := 46368068605051993786967255686076241485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (3069119, 1), (541482784251675122120333, 1)], hprime := hprime_7446, heq := rfl },
  { C := 3380195, D := 1824768, P := 2014321614229, Q := 1865662955520, lo := 1594110, hi := 3188217, k := 4271227844065, N0 := 46359784463074163850394522089674197535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (113, 1), (6553, 1), (4468475674637442377997401, 1)], hprime := hprime_7447, heq := rfl },
  { C := 3380195, D := 1824768, P := 2014101658823, Q := 1865459232000, lo := 1595488, hi := 3190974, k := 4267071141515, N0 := 46349660405718066671670737709279578485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (113060361273110625975218591575367, 1)], hprime := hprime_7448, heq := rfl },
  { C := 3380195, D := 1824768, P := 2014081662877, Q := 1865440711680, lo := 1595614, hi := 3191225, k := 4266693259465, N0 := 46348740091689035138415763433103527735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (1283, 1), (39382287126103, 1), (166106869689109, 1)], hprime := hprime_7449, heq := rfl },
  { C := 3380195, D := 1824768, P := 2013961687201, Q := 1865329589760, lo := 1596367, hi := 3192731, k := 4264425967165, N0 := 46343218399390175583905621021374788035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15083, 1), (2853101, 1), (79200107629, 1), (563856090587, 1)], hprime := hprime_7450, heq := rfl },
  { C := 3380195, D := 1824768, P := 2013721735849, Q := 1865107345920, lo := 1597876, hi := 3195749, k := 4259891382565, N0 := 46332176001579866077843810031030499035, pe := [(5, 1), (7, 1), (13, 2), (43, 1), (53, 1), (67, 1), (109, 1), (10519442027, 1), (44739344640365971, 1)], hprime := hprime_7451, heq := rfl },
  { C := 3380195, D := 1824768, P := 2013621756119, Q := 1865014744320, lo := 1598506, hi := 3197008, k := 4258001972315, N0 := 46327575390811356636667454876788069285, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (355721, 1), (15745218094897381951175753, 1)], hprime := hprime_7452, heq := rfl },
  { C := 3380195, D := 1824768, P := 2013601760173, Q := 1864996224000, lo := 1598632, hi := 3197260, k := 4257624090265, N0 := 46326655296068416126292141452414949735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (191, 1), (411466579, 1), (1286536600085648259979, 1)], hprime := hprime_7453, heq := rfl },
  { C := 3380195, D := 1824768, P := 2013481784497, Q := 1864885102080, lo := 1599388, hi := 3198773, k := 4255356797965, N0 := 46321134919486102709059964151503797235, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (79141639, 1), (150751280273240073805591, 1)], hprime := hprime_7454, heq := rfl },
  { C := 3380195, D := 1824768, P := 2013181845307, Q := 1864607297280, lo := 1601283, hi := 3202563, k := 4249688567215, N0 := 46307335417095291503627295239182651985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (588239, 1), (81893597, 1), (39861970549402512233, 1)], hprime := hprime_7455, heq := rfl },
  { C := 3380195, D := 1824768, P := 2012961889901, Q := 1864403573760, lo := 1602676, hi := 3205348, k := 4245531864665, N0 := 46297217088588322297634650612139610535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (241, 1), (44809, 1), (11370679, 1), (103543294510403509, 1)], hprime := hprime_7456, heq := rfl },
  { C := 3380195, D := 1824768, P := 2012881906117, Q := 1864329492480, lo := 1603183, hi := 3206362, k := 4244020336465, N0 := 46293537970511583637691446812513986735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (47950597, 1), (11110981361, 1), (1305975315863, 1)], hprime := hprime_7457, heq := rfl },
  { C := 3380195, D := 1824768, P := 2012661950711, Q := 1864125768960, lo := 1604579, hi := 3209155, k := 4239863633915, N0 := 46283421149596490213996470541616097285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (7853, 1), (2944587724777750548582187441, 1)], hprime := hprime_7458, heq := rfl },
  { C := 3380195, D := 1824768, P := 1808463350159, Q := 1674996261120, lo := 16047371, hi := 32094739, k := 380932139315, N0 := 37368267299909765857646781449046382285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1549, 1), (2579, 1), (387893886368823231152387129, 1)], hprime := hprime_7459, heq := rfl },
  { C := 3380195, D := 1824768, P := 2012461991251, Q := 1863940565760, lo := 1605851, hi := 3211699, k := 4236084813415, N0 := 46274224999050326235735917431074021785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (347, 1), (291050809762516023304052916163, 1)], hprime := hprime_7460, heq := rfl },
  { C := 3380195, D := 1824768, P := 2012402003413, Q := 1863885004800, lo := 1606233, hi := 3212463, k := 4234951167265, N0 := 46271466332056425998347475940001280735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 3), (5454927199, 1), (7366079074371273187, 1)], hprime := hprime_7461, heq := rfl },
  { C := 3380195, D := 1824768, P := 2012102064223, Q := 1863607200000, lo := 1608146, hi := 3216289, k := 4229282936515, N0 := 46257674230571186815103360776029063485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (227, 1), (197023, 1), (10731113, 1), (173772535577012341, 1)], hprime := hprime_7462, heq := rfl },
  { C := 3380195, D := 1824768, P := 2012062072331, Q := 1863570159360, lo := 1608401, hi := 3216800, k := 4228527172415, N0 := 46255835439034136065210571857526510785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (113, 1), (998508803287262071937111419579, 1)], hprime := hprime_7463, heq := rfl },
  { C := 3380195, D := 1824768, P := 2011922100709, Q := 1863440517120, lo := 1609296, hi := 3218589, k := 4225881998065, N0 := 46249399956467452908115365510758923535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6455129, 1), (80013737, 1), (121933771, 1), (30452668223, 1)], hprime := hprime_7464, heq := rfl },
  { C := 3380195, D := 1824768, P := 2011702145303, Q := 1863236793600, lo := 1610704, hi := 3221406, k := 4221725295515, N0 := 46239287959846361987772927979525520485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2099, 1), (37396357, 1), (1285667112912044099267, 1)], hprime := hprime_7465, heq := rfl },
  { C := 3380195, D := 1824768, P := 2011682149357, Q := 1863218273280, lo := 1610833, hi := 3221662, k := 4221347413465, N0 := 46238368742247785568916257962364125735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (379, 1), (64998685691, 1), (2683944029490378569, 1)], hprime := hprime_7466, heq := rfl },
  { C := 3380195, D := 1824768, P := 2011622161519, Q := 1863162712320, lo := 1611217, hi := 3222432, k := 4220213767315, N0 := 46235611144273579068066163123830674285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3701, 1), (41983, 1), (10716889, 1), (1151404837289797957, 1)], hprime := hprime_7467, heq := rfl },
  { C := 3380195, D := 1824768, P := 2011522181789, Q := 1863070110720, lo := 1611859, hi := 3223715, k := 4218324357065, N0 := 46231015330388310752382389102777364535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (273872310241925954517830568423787, 1)], hprime := hprime_7468, heq := rfl },
  { C := 3380195, D := 1824768, P := 189251338259, Q := 175284426240, lo := 1613483, hi := 3226963, k := 396475844135, N0 := 409224566790827515310276981650799065, pe := [(5, 1), (7, 1), (10091, 1), (1158669158630257557116743297849, 1)], hprime := hprime_7469, heq := rfl },
  { C := 3380195, D := 1824768, P := 2011262234491, Q := 1862829346560, lo := 1613530, hi := 3227056, k := 4213411890415, N0 := 46219067283306306868142923300578048785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1453, 1), (5701, 1), (10487, 1), (22063072264178752741069, 1)], hprime := hprime_7470, heq := rfl },
  { C := 3380195, D := 1824768, P := 2011222242599, Q := 1862792305920, lo := 1613787, hi := 3227571, k := 4212656126315, N0 := 46217229259270574698328947363385755285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16111, 1), (118958133658068975989566234969, 1)], hprime := hprime_7471, heq := rfl },
  { C := 3380195, D := 1824768, P := 1808343374483, Q := 1674885139200, lo := 16142385, hi := 32284767, k := 378664847015, N0 := 37363309337329403371024773809703024985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (2343994615897751876081971930999, 1)], hprime := hprime_7472, heq := rfl },
  { C := 3380195, D := 1824768, P := 2011102266923, Q := 1862681184000, lo := 1614560, hi := 3229116, k := 4210388834015, N0 := 46211715406449469211766680403611805985, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (89, 1), (157, 1), (571, 1), (919, 1), (25469, 1), (50549354461074101, 1)], hprime := hprime_7473, heq := rfl },
  { C := 3380195, D := 1824768, P := 2010982291247, Q := 1862570062080, lo := 1615333, hi := 3230663, k := 4208121541715, N0 := 46206201882557500259523904721542253485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9439, 1), (202995784350310781337376411201, 1)], hprime := hprime_7474, heq := rfl },
  { C := 3380195, D := 1824768, P := 2010802327733, Q := 1862403379200, lo := 1616495, hi := 3232987, k := 4204720603265, N0 := 46197932213461677833008787344133668735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (80849, 1), (23695213077783491611409510261, 1)], hprime := hprime_7475, heq := rfl },
  { C := 3380195, D := 1824768, P := 2010782331787, Q := 1862384858880, lo := 1616624, hi := 3233246, k := 4204342721215, N0 := 46197013407024522082051481424102769985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (149, 1), (353, 1), (958549, 1), (1310247510875255372047, 1)], hprime := hprime_7476, heq := rfl },
  { C := 3380195, D := 1824768, P := 2010662356111, Q := 1862273736960, lo := 1617400, hi := 3234797, k := 4202075428915, N0 := 46191500760276917221327349149244942285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15339739, 1), (6517799408339, 1), (19158250417279, 1)], hprime := hprime_7477, heq := rfl },
  { C := 3380195, D := 1824768, P := 2010602368273, Q := 1862218176000, lo := 1617788, hi := 3235574, k := 4200941782765, N0 := 46188744560251540991335092240955177235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (349, 1), (4003, 1), (1107347, 1), (1836763, 1), (6627629, 1), (7823471, 1)], hprime := hprime_7478, heq := rfl },
  { C := 3380195, D := 1824768, P := 2010322425029, Q := 1861958891520, lo := 1619603, hi := 3239202, k := 4195651434065, N0 := 46175883380759986573149545059125807535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (216217, 1), (145180495420696919829898657, 1)], hprime := hprime_7479, heq := rfl },
  { C := 3380195, D := 1824768, P := 2010082473677, Q := 1861736647680, lo := 1621161, hi := 3242320, k := 4191116849465, N0 := 46164860937983960149136871582848257735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (241, 1), (72043, 1), (8481488571212935210604131, 1)], hprime := hprime_7480, heq := rfl },
  { C := 3380195, D := 1824768, P := 2009962498001, Q := 1861625525760, lo := 1621942, hi := 3243881, k := 4188849557165, N0 := 46159350209989651738609771761266078035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1914134364917671645805920454541409, 1)], hprime := hprime_7481, heq := rfl },
  { C := 3380195, D := 1824768, P := 2009902510163, Q := 1861569964800, lo := 1622333, hi := 3244663, k := 4187715911015, N0 := 46156594969340923733716031079614136985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (5009, 1), (56983, 1), (6681190163, 1), (9208095695011, 1)], hprime := hprime_7482, heq := rfl },
  { C := 3380195, D := 1824768, P := 2009702550703, Q := 1861384761600, lo := 1623636, hi := 3247270, k := 4183937090515, N0 := 46147411427744993571035976947740605485, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (61, 1), (67, 1), (16633, 1), (574498333735661537670641, 1)], hprime := hprime_7483, heq := rfl },
  { C := 3380195, D := 1824768, P := 2009662558811, Q := 1861347720960, lo := 1623897, hi := 3247792, k := 4183181326415, N0 := 46145574829068853049939796547267364785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1913563127890062328423794175710859, 1)], hprime := hprime_7484, heq := rfl },
  { C := 3380195, D := 1824768, P := 2009482595297, Q := 1861181038080, lo := 1625073, hi := 3250143, k := 4179780387965, N0 := 46137310587303783439696285251981327235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (118191097, 1), (16187517293232023093543737, 1)], hprime := hprime_7485, heq := rfl },
  { C := 3380195, D := 1824768, P := 2009462599351, Q := 1861162517760, lo := 1625204, hi := 3250405, k := 4179402505915, N0 := 46136392383903378001658046674408489285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (524503227518099, 1), (27844338524428511, 1)], hprime := hprime_7486, heq := rfl },
  { C := 3380195, D := 1824768, P := 2009422607459, Q := 1861125477120, lo := 1625466, hi := 3250928, k := 4178646741815, N0 := 46134556004513328503441527125738179785, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (41, 1), (43, 1), (53, 1), (8158966046631361422384168221, 1)], hprime := hprime_7487, heq := rfl },
  { C := 3380195, D := 1824768, P := 189232823233, Q := 175267276800, lo := 1626040, hi := 3252078, k := 393375494365, N0 := 409144497416002971599453382611193635, pe := [(5, 1), (7, 1), (71, 1), (211, 1), (6959, 1), (2207587, 1), (50792922516725885857, 1)], hprime := hprime_7488, heq := rfl },
  { C := 3380195, D := 1824768, P := 2009302631783, Q := 1861014355200, lo := 1626251, hi := 3252499, k := 4176379449515, N0 := 46129047085629271031671629331530182485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (158647, 1), (251792925551, 1), (3683566178496299, 1)], hprime := hprime_7489, heq := rfl },
  { C := 3380195, D := 1824768, P := 2008882716917, Q := 1860625428480, lo := 1629006, hi := 3258010, k := 4168443926465, N0 := 46109768459852020088242980863724316735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (49741, 1), (126032226293, 1), (13261166232381811, 1)], hprime := hprime_7490, heq := rfl },
  { C := 3380195, D := 1824768, P := 2008862720971, Q := 1860606908160, lo := 1629138, hi := 3258273, k := 4168066044415, N0 := 46108850530559228428804318350905142785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1091, 1), (383963, 1), (652055950446186483773789, 1)], hprime := hprime_7491, heq := rfl },
  { C := 3380195, D := 1824768, P := 2008682757457, Q := 1860440225280, lo := 1630322, hi := 3260641, k := 4164665105965, N0 := 46100589578085524161755719832663073235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (25703126752932721, 1), (74376074919127409, 1)], hprime := hprime_7492, heq := rfl },
  { C := 3380195, D := 1824768, P := 2008622769619, Q := 1860384664320, lo := 1630717, hi := 3261432, k := 4163531459815, N0 := 46097836091725524339899265965434581785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1483, 1), (3229, 1), (399194066156025000527152637, 1)], hprime := hprime_7493, heq := rfl },
  { C := 3380195, D := 1824768, P := 2008582777727, Q := 1860347623680, lo := 1630981, hi := 3261959, k := 4162775695715, N0 := 46096000479836793421761559398074531485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (44927, 1), (141497, 1), (1381174681, 1), (31101023330743, 1)], hprime := hprime_7494, heq := rfl },
  { C := 3380195, D := 1824768, P := 2008502793943, Q := 1860273542400, lo := 1631508, hi := 3263014, k := 4161264167515, N0 := 46092329365702377096925976689255896485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1911355146825725776360189785994439, 1)], hprime := hprime_7495, heq := rfl },
  { C := 3380195, D := 1824768, P := 2008402814213, Q := 1860180940800, lo := 1632168, hi := 3264333, k := 4159374757265, N0 := 46087740678615067024831180351797850735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1911164863305621688775914590578389, 1)], hprime := hprime_7496, heq := rfl },
  { C := 3380195, D := 1824768, P := 59354299727, Q := 54973900800, lo := 1632934, hi := 3265864, k := 122864322035, N0 := 40252063292267882000998402440509965, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (439, 1), (327497596861, 1), (1408064909366701, 1)], hprime := hprime_7497, heq := rfl },
  { C := 3380195, D := 1824768, P := 2008282838537, Q := 1860069818880, lo := 1632961, hi := 3265919, k := 4157107464965, N0 := 46082234555628670094776958418077226235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (507110161, 1), (198330885221692025581171, 1)], hprime := hprime_7498, heq := rfl },
  { C := 3380195, D := 1824768, P := 2008262842591, Q := 1860051298560, lo := 1633093, hi := 3266183, k := 4156729582915, N0 := 46081316900443492213937871970011716285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1036671730353109, 1), (141792417639652127, 1)], hprime := hprime_7499, heq := rfl },
  { C := 3380195, D := 1824768, P := 2008202854753, Q := 1859995737600, lo := 1633490, hi := 3266977, k := 4155595936765, N0 := 46078563989709481327140527838765919235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1319541283, 1), (49933348424242714455127, 1)], hprime := hprime_7500, heq := rfl },
  { C := 3380195, D := 1824768, P := 1808103423131, Q := 1674662895360, lo := 16335868, hi := 32671734, k := 374130262415, N0 := 37353394398956088000739232364129500785, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (2178791, 1), (885886545457, 1), (3631255896817, 1)], hprime := hprime_7501, heq := rfl },
  { C := 3380195, D := 1824768, P := 2008022891239, Q := 1859829054720, lo := 1634681, hi := 3269359, k := 4152194998315, N0 := 46070305750901153468227732361585123285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (199079488495177, 1), (1370911034264240681, 1)], hprime := hprime_7502, heq := rfl },
  { C := 3380195, D := 1824768, P := 2007662964211, Q := 1859495688960, lo := 1637070, hi := 3274137, k := 4145393121415, N0 := 46053791493556169357058707531728209785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (159389, 1), (11981736880550090123031655231, 1)], hprime := hprime_7503, heq := rfl },
  { C := 3380195, D := 1824768, P := 2007562984481, Q := 1859403087360, lo := 1637735, hi := 3275467, k := 4143503711165, N0 := 46049204725222155735160943647545812035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (1049, 1), (7682557, 1), (1043825089730992410319, 1)], hprime := hprime_7504, heq := rfl },
  { C := 3380195, D := 1824768, P := 2007483000697, Q := 1859329006080, lo := 1638267, hi := 3276532, k := 4141992182965, N0 := 46045535475019513104802478179052092235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (63313, 1), (2319871966211891950522105181, 1)], hprime := hprime_7505, heq := rfl },
  { C := 3380195, D := 1824768, P := 2007383020967, Q := 1859236404480, lo := 1638933, hi := 3277864, k := 4140102772715, N0 := 46040949117846920150804078392000190485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (3373, 1), (729059, 1), (19124267, 1), (456145274235179, 1)], hprime := hprime_7506, heq := rfl },
  { C := 3380195, D := 1824768, P := 2007303037183, Q := 1859162323200, lo := 1639467, hi := 3278930, k := 4138591244515, N0 := 46037280196573414054765104201210867485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 2), (31, 1), (53, 1), (467, 1), (9223566865815669888760931, 1)], hprime := hprime_7507, heq := rfl },
  { C := 3380195, D := 1824768, P := 2006903118263, Q := 1858791916800, lo := 1642139, hi := 3284274, k := 4131033603515, N0 := 46018937783066793803366841765293564485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (229, 1), (751, 1), (600189901, 1), (2641114203624379663, 1)], hprime := hprime_7508, heq := rfl },
  { C := 3380195, D := 1824768, P := 2006823134479, Q := 1858717835520, lo := 1642674, hi := 3285346, k := 4129522075315, N0 := 46015269738937651798846510981715966285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (347188560767339, 1), (5496032578452587581, 1)], hprime := hprime_7509, heq := rfl },
  { C := 3380195, D := 1824768, P := 2006723154749, Q := 1858625233920, lo := 1643344, hi := 3286686, k := 4127632665065, N0 := 46010684889356934627145779550809216535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1861, 1), (64439, 1), (548628378789465292606699, 1)], hprime := hprime_7510, heq := rfl },
  { C := 3380195, D := 1824768, P := 2006583183127, Q := 1858495591680, lo := 1644283, hi := 3288564, k := 4124987490715, N0 := 46004266483694589876804162038194896485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (9698321, 1), (10722073, 1), (25730368147783991, 1)], hprime := hprime_7511, heq := rfl },
  { C := 3380195, D := 1824768, P := 2006483203397, Q := 1858402990080, lo := 1644955, hi := 3289907, k := 4123098080465, N0 := 45999682182329100262302582736795474735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (953, 1), (276738425071, 1), (1033254152113649429, 1)], hprime := hprime_7512, heq := rfl },
  { C := 3380195, D := 1824768, P := 2006303239883, Q := 1858236307200, lo := 1646165, hi := 3292328, k := 4119697142015, N0 := 45991431015497207891258849730259209985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1907171097470338291157323231609339, 1)], hprime := hprime_7513, heq := rfl },
  { C := 3380195, D := 1824768, P := 2006163268261, Q := 1858106664960, lo := 1647108, hi := 3294213, k := 4117051967665, N0 := 45985013952962170656055154934937843535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1069, 1), (688881169, 1), (2589447068497576164569, 1)], hprime := hprime_7514, heq := rfl },
  { C := 3380195, D := 1824768, P := 2005983304747, Q := 1857939982080, lo := 1648322, hi := 3296641, k := 4113651029215, N0 := 45976764101846824422289387039219165985, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (44338671869623581214326108944273, 1)], hprime := hprime_7515, heq := rfl },
  { C := 3380195, D := 1824768, P := 2005683365557, Q := 1857662177280, lo := 1650349, hi := 3300696, k := 4107982798465, N0 := 45963015994633596704277230268210020735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (257, 1), (499, 1), (521, 1), (12328703, 1), (34534857371273563, 1)], hprime := hprime_7516, heq := rfl },
  { C := 3380195, D := 1824768, P := 132908876257, Q := 123100084800, lo := 1651071, hi := 3302139, k := 272101122685, N0 := 201832800009402174582793939357949315, pe := [(5, 1), (7, 1), (23, 1), (155663, 1), (1610684460449555919417048841, 1)], hprime := hprime_7517, heq := rfl },
  { C := 3380195, D := 1824768, P := 2005563389881, Q := 1857551055360, lo := 1651162, hi := 3302321, k := 4105715506165, N0 := 45957517327374294552131477295789057035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (331, 1), (198537844130060348665420657591, 1)], hprime := hprime_7518, heq := rfl },
  { C := 3380195, D := 1824768, P := 2005503402043, Q := 1857495494400, lo := 1651569, hi := 3303134, k := 4104581860015, N0 := 45954768117093069676428410038717723985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (272235823092284409089946447313277, 1)], hprime := hprime_7519, heq := rfl },
  { C := 3380195, D := 1824768, P := 2005463410151, Q := 1857458453760, lo := 1651840, hi := 3303677, k := 4103826095915, N0 := 45952935355923522055726294544795779285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (869916763, 1), (2190525394862557422333493, 1)], hprime := hprime_7520, heq := rfl },
  { C := 3380195, D := 1824768, P := 2005383426367, Q := 1857384372480, lo := 1652383, hi := 3304762, k := 4102314567715, N0 := 45949269943227472325761893982853355485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (40433, 1), (33869256829, 1), (1391392686281527627, 1)], hprime := hprime_7521, heq := rfl },
  { C := 3380195, D := 1824768, P := 2005323438529, Q := 1857328811520, lo := 1652790, hi := 3305577, k := 4101180921565, N0 := 45946520979643099850798445184060320035, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1061, 1), (510709, 1), (21172319279, 1), (4050644970319, 1)], hprime := hprime_7522, heq := rfl },
  { C := 3380195, D := 1824768, P := 2005283446637, Q := 1857291770880, lo := 1653062, hi := 3306120, k := 4100425157465, N0 := 45944688382938120497256075328990573735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (1613, 1), (3583, 1), (58451, 1), (8067767, 1), (6186473147971, 1)], hprime := hprime_7523, heq := rfl },
  { C := 3380195, D := 1824768, P := 2004723560149, Q := 1856773201920, lo := 1656875, hi := 3313748, k := 4089844460065, N0 := 45919035866575002448056962264565421535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (975595381, 1), (2171081203694945692411, 1)], hprime := hprime_7524, heq := rfl },
  { C := 3380195, D := 1824768, P := 2004423620959, Q := 1856495397120, lo := 1658927, hi := 3317850, k := 4084176229315, N0 := 45905296393751608755931451533296692285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1903599269904690390044845595409359, 1)], hprime := hprime_7525, heq := rfl },
  { C := 3380195, D := 1824768, P := 2004263653391, Q := 1856347234560, lo := 1660023, hi := 3320043, k := 4081153172915, N0 := 45897969515509147707836545741864606285, pe := [(5, 1), (7, 1), (13, 1), (43, 2), (53, 1), (113, 1), (419, 1), (487, 1), (2207, 1), (20227654868038925717, 1)], hprime := hprime_7526, heq := rfl },
  { C := 3380195, D := 1824768, P := 2004203665553, Q := 1856291673600, lo := 1660435, hi := 3320866, k := 4080019526765, N0 := 45895222086927412393030722905692089235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (8851393, 1), (6935964983109178210822783, 1)], hprime := hprime_7527, heq := rfl },
  { C := 3380195, D := 1824768, P := 2004023702039, Q := 1856124990720, lo := 1661671, hi := 3323338, k := 4076618588315, N0 := 45886980294575911250092491313731133285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (379837, 1), (22068818767564420899700241, 1)], hprime := hprime_7528, heq := rfl },
  { C := 3380195, D := 1824768, P := 2003963714201, Q := 1856069429760, lo := 1662083, hi := 3324163, k := 4075484942165, N0 := 45884233194923312469606159755263013035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2274463, 1), (119508637667874380528925649, 1)], hprime := hprime_7529, heq := rfl },
  { C := 3380195, D := 1824768, P := 1807743496103, Q := 1674329529600, lo := 16635050, hi := 33270097, k := 367328385515, N0 := 37338524458364638952707104778552190485, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (521, 1), (116073281, 1), (624476420542274702279, 1)], hprime := hprime_7530, heq := rfl },
  { C := 3380195, D := 1824768, P := 2003663775011, Q := 1855791624960, lo := 1664149, hi := 3328294, k := 4069816711415, N0 := 45870498930144580570872594254313899785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (7139273, 1), (5158308931, 1), (119841597537703, 1)], hprime := hprime_7531, heq := rfl },
  { C := 3380195, D := 1824768, P := 2003603787173, Q := 1855736064000, lo := 1664563, hi := 3329122, k := 4068683065265, N0 := 45867752323885686591865499612402374735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (619303, 1), (50348573876457804879320383, 1)], hprime := hprime_7532, heq := rfl },
  { C := 3380195, D := 1824768, P := 2003423823659, Q := 1855569381120, lo := 1665805, hi := 3331608, k := 4065282126815, N0 := 45859512998502709456323452603224394785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5281, 1), (588697396853, 1), (611693533366204463, 1)], hprime := hprime_7533, heq := rfl },
  { C := 3380195, D := 1824768, P := 2003403827713, Q := 1855550860800, lo := 1665944, hi := 3331884, k := 4064904244765, N0 := 45858597563589203182140932279663563235, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (7919, 1), (247529, 1), (3223076227794259970339, 1)], hprime := hprime_7534, heq := rfl },
  { C := 3380195, D := 1824768, P := 2003303847983, Q := 1855458259200, lo := 1666635, hi := 3333268, k := 4063014834515, N0 := 45854020526075478700528118694236237485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (397, 1), (17290990769830293059227165231, 1)], hprime := hprime_7535, heq := rfl },
  { C := 3380195, D := 1824768, P := 2003223864199, Q := 1855384177920, lo := 1667189, hi := 3334375, k := 4061503306315, N0 := 45850359060529067382397613464746575285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2467643, 1), (45323581829936559525818789, 1)], hprime := hprime_7536, heq := rfl },
  { C := 3380195, D := 1824768, P := 2003163876361, Q := 1855328616960, lo := 1667604, hi := 3335206, k := 4060369660165, N0 := 45847613057306923716309586165293111035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (8783, 1), (14285057, 1), (76919840906835903787, 1)], hprime := hprime_7537, heq := rfl },
  { C := 3380195, D := 1824768, P := 2003103888523, Q := 1855273056000, lo := 1668020, hi := 3336037, k := 4059236014015, N0 := 45844867136317064183801431685265745985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (127322869963, 1), (14931279761952211167953, 1)], hprime := hprime_7538, heq := rfl },
  { C := 3380195, D := 1824768, P := 2003003908793, Q := 1855180454400, lo := 1668714, hi := 3337424, k := 4057346603765, N0 := 45840290784072374148687558261722580235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (67, 1), (5953, 1), (104851, 1), (745155653028674622949, 1)], hprime := hprime_7539, heq := rfl },
  { C := 3380195, D := 1824768, P := 2002883933117, Q := 1855069332480, lo := 1669547, hi := 3339090, k := 4055079311465, N0 := 45834799462897121263010443824699811735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1873, 1), (831108449, 1), (71823021802679827021, 1)], hprime := hprime_7540, heq := rfl },
  { C := 3380195, D := 1824768, P := 2002823945279, Q := 1855013771520, lo := 1669964, hi := 3339924, k := 4053945665315, N0 := 45832053925657921020541695835327576285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (2151119, 1), (4311533, 1), (7054409, 1), (266500955057, 1)], hprime := hprime_7541, heq := rfl },
  { C := 3380195, D := 1824768, P := 2002563997981, Q := 1854773007360, lo := 1671773, hi := 3343542, k := 4049033198665, N0 := 45820157547861114402322318239193924535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (30853, 1), (3360793, 1), (2617773751630393578503, 1)], hprime := hprime_7542, heq := rfl },
  { C := 3380195, D := 1824768, P := 2002524006089, Q := 1854735966720, lo := 1672051, hi := 3344100, k := 4048277434565, N0 := 45818327472946181811896048179857887035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8963, 1), (37199, 1), (13830983, 1), (412016166061427579, 1)], hprime := hprime_7543, heq := rfl },
  { C := 3380195, D := 1824768, P := 2002324046629, Q := 1854550763520, lo := 1673446, hi := 3346890, k := 4044498614065, N0 := 45809177646586746416963850012685027535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (257, 1), (105491, 1), (281653, 1), (50004887, 1), (21724729753, 1)], hprime := hprime_7544, heq := rfl },
  { C := 3380195, D := 1824768, P := 1807623520427, Q := 1674218407680, lo := 16737255, hi := 33474507, k := 365061093215, N0 := 37333568469359095672002044805435213985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (911, 1), (1699393136999694596942615791349, 1)], hprime := hprime_7545, heq := rfl },
  { C := 3380195, D := 1824768, P := 2002164079061, Q := 1854402600960, lo := 1674564, hi := 3349126, k := 4041475557665, N0 := 45801858443357471169657074034355533535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1009892753, 1), (1880704562789374376810453, 1)], hprime := hprime_7546, heq := rfl },
  { C := 3380195, D := 1824768, P := 1807603524481, Q := 1674199887360, lo := 16754412, hi := 33508822, k := 364683211165, N0 := 37332742503170726732721152017470312035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (28211, 1), (1770200478501189112514530549, 1)], hprime := hprime_7547, heq := rfl },
  { C := 3380195, D := 1824768, P := 2001964119601, Q := 1854217397760, lo := 1675964, hi := 3351925, k := 4037696737165, N0 := 45792710261643718446322332255704658035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379422123271, 1), (5004796598669838745079, 1)], hprime := hprime_7548, heq := rfl },
  { C := 3380195, D := 1824768, P := 2001904131763, Q := 1854161836800, lo := 1676385, hi := 3352766, k := 4036563091015, N0 := 45789965985299541585411634164199276985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1301, 1), (75619, 1), (19300778567801395140414781, 1)], hprime := hprime_7549, heq := rfl },
  { C := 3380195, D := 1824768, P := 2001864139871, Q := 1854124796160, lo := 1676665, hi := 3353327, k := 4035807326915, N0 := 45788136513421359307904431447321300285, pe := [(5, 1), (7, 3), (13, 1), (17, 3), (53, 1), (1901, 1), (4148974271227841815104907, 1)], hprime := hprime_7550, heq := rfl },
  { C := 3380195, D := 1824768, P := 2001604192573, Q := 1853884032000, lo := 1678490, hi := 3356978, k := 4030894860265, N0 := 45776245837062919284556235998063859735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (5011, 1), (5406494999, 1), (534861579540194771, 1)], hprime := hprime_7551, heq := rfl },
  { C := 3380195, D := 1824768, P := 1807563532589, Q := 1674162846720, lo := 16788835, hi := 33577666, k := 363927447065, N0 := 37331090598204750232019324048015874535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (53380841225170698209040479953121, 1)], hprime := hprime_7552, heq := rfl },
  { C := 3380195, D := 1824768, P := 2001504212843, Q := 1853791430400, lo := 1679194, hi := 3358384, k := 4029005450015, N0 := 45771672911163401481937063383941493985, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (14389344309647, 1), (349886482868039581, 1)], hprime := hprime_7553, heq := rfl },
  { C := 3380195, D := 1824768, P := 2001424229059, Q := 1853717349120, lo := 1679757, hi := 3359511, k := 4027493921815, N0 := 45768014734908355507001470931495799785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9371, 1), (15919, 1), (261773, 1), (48601339334380165667, 1)], hprime := hprime_7554, heq := rfl },
  { C := 3380195, D := 1824768, P := 2001364241221, Q := 1853661788160, lo := 1680179, hi := 3360356, k := 4026360275665, N0 := 45765271198654735848309628214825311535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (400679, 1), (4736441664963206177533295971, 1)], hprime := hprime_7555, heq := rfl },
  { C := 3380195, D := 1824768, P := 2001304253383, Q := 1853606227200, lo := 1680602, hi := 3361201, k := 4025226629515, N0 := 45762527744633400323197658317580922485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (271096992059674774581307771200977, 1)], hprime := hprime_7556, heq := rfl },
  { C := 3380195, D := 1824768, P := 2001184277707, Q := 1853495105280, lo := 1681449, hi := 3362894, k := 4022959337215, N0 := 45757041083287581673713336981370441985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (109, 1), (12799, 1), (2505007, 1), (64501391, 1), (495155017001, 1)], hprime := hprime_7557, heq := rfl },
  { C := 3380195, D := 1824768, P := 2001124289869, Q := 1853439544320, lo := 1681872, hi := 3363741, k := 4021825691065, N0 := 45754297875963098549340985542404350535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6833, 1), (43207, 1), (5905499, 1), (1088234512428829361, 1)], hprime := hprime_7558, heq := rfl },
  { C := 3380195, D := 1824768, P := 2000904334463, Q := 1853235820800, lo := 1683427, hi := 3366851, k := 4017668988515, N0 := 45744240152649535791714608832396419485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1896920595175182906560838019174639, 1)], hprime := hprime_7559, heq := rfl },
  { C := 3380195, D := 1824768, P := 1790207051461, Q := 1658087208960, lo := 168437288, hi := 336874573, k := 35925827665, N0 := 36617613761397966381690336294405103535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (263, 1), (3745163, 1), (81137701300187217750419, 1)], hprime := hprime_7560, heq := rfl },
  { C := 3380195, D := 1824768, P := 2000764362841, Q := 1853106178560, lo := 1684418, hi := 3368834, k := 4015023814165, N0 := 45737840358894166608284206116555885035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (684567489684371, 1), (24518487398761283, 1)], hprime := hprime_7561, heq := rfl },
  { C := 3380195, D := 1824768, P := 2000464423651, Q := 1852828373760, lo := 1686547, hi := 3373091, k := 4009355583415, N0 := 45724128022724536997516725795899891785, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (479, 1), (751, 1), (53862203, 1), (1075368251988804827, 1)], hprime := hprime_7562, heq := rfl },
  { C := 3380195, D := 1824768, P := 2000224472299, Q := 1852606129920, lo := 1688254, hi := 3376505, k := 4004820998815, N0 := 45713159633969947713340452289044882785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3709, 1), (885803, 1), (576978982929030867852517, 1)], hprime := hprime_7563, heq := rfl },
  { C := 3380195, D := 1824768, P := 2000004516893, Q := 1852402406400, lo := 1689822, hi := 3379641, k := 4000664296265, N0 := 45703106433432012302607080647472407735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (32059, 1), (59116468495753785575364446071, 1)], hprime := hprime_7564, heq := rfl },
  { C := 3380195, D := 1824768, P := 1999924533109, Q := 1852328325120, lo := 1690393, hi := 3380784, k := 3999152768065, N0 := 45699450998253104113667248842563353535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (99740172633877372925057015927111, 1)], hprime := hprime_7565, heq := rfl },
  { C := 3380195, D := 1824768, P := 1999884541217, Q := 1852291284480, lo := 1690679, hi := 3381355, k := 3998397003965, N0 := 45697623335485172774917248153059559235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8243, 1), (1549392043, 1), (148374656407502016161, 1)], hprime := hprime_7566, heq := rfl },
  { C := 3380195, D := 1824768, P := 1807423560967, Q := 1674033204480, lo := 16910447, hi := 33820890, k := 361282272715, N0 := 37325309218636826947092481022916690485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (66499, 1), (10405963, 1), (4848024901, 1), (27139696891, 1)], hprime := hprime_7567, heq := rfl },
  { C := 3380195, D := 1824768, P := 1999824553379, Q := 1852235723520, lo := 1691108, hi := 3382212, k := 3997263357815, N0 := 45694881909860179211442141134992283785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (83, 1), (7660748465047, 1), (175300064729772727, 1)], hprime := hprime_7568, heq := rfl },
  { C := 3380195, D := 1824768, P := 1999764565541, Q := 1852180162560, lo := 1691537, hi := 3383070, k := 3996129711665, N0 := 45692140566467469781546906936351107535, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (31, 1), (53, 1), (301090120976794114919686585313, 1)], hprime := hprime_7569, heq := rfl },
  { C := 3380195, D := 1824768, P := 189140248103, Q := 175181529600, lo := 1691918, hi := 3383834, k := 377873745515, N0 := 408744268051908613797301960710830485, pe := [(5, 1), (7, 1), (131, 1), (37571, 1), (2372791516484709640680033071, 1)], hprime := hprime_7570, heq := rfl },
  { C := 3380195, D := 1824768, P := 1999684581757, Q := 1852106081280, lo := 1692109, hi := 3384215, k := 3994618183465, N0 := 45688485569860743638366396835047915735, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 2), (571, 1), (883, 1), (408345151733, 1), (580695182623, 1)], hprime := hprime_7571, heq := rfl },
  { C := 3380195, D := 1824768, P := 1999624593919, Q := 1852050520320, lo := 1692539, hi := 3385074, k := 3993484537315, N0 := 45685744418343363853490865881734304285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (4670104189, 1), (57952053542015981163533, 1)], hprime := hprime_7572, heq := rfl },
  { C := 3380195, D := 1824768, P := 1999584602027, Q := 1852013479680, lo := 1692825, hi := 3385647, k := 3992728773215, N0 := 45683917029683046293340441256984173985, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (151174717, 1), (305642009837970045024287, 1)], hprime := hprime_7573, heq := rfl },
  { C := 3380195, D := 1824768, P := 132875836949, Q := 123069481920, lo := 1694301, hi := 3388599, k := 265092564065, N0 := 201732463680262000624673754192837535, pe := [(5, 1), (7, 1), (23, 1), (2044179749, 1), (19440876919, 1), (6305869514177, 1)], hprime := hprime_7574, heq := rfl },
  { C := 3380195, D := 1824768, P := 1999264666891, Q := 1851717154560, lo := 1695121, hi := 3390239, k := 3986682660415, N0 := 45669299236117051949415009369800718785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (54881, 1), (34507624638703462345016922139, 1)], hprime := hprime_7575, heq := rfl },
  { C := 3380195, D := 1824768, P := 1999204679053, Q := 1851661593600, lo := 1695553, hi := 3391102, k := 3985549014265, N0 := 45666558660225661099598588152469801735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (167, 1), (10141, 1), (345478760101, 1), (462375030394141, 1)], hprime := hprime_7576, heq := rfl },
  { C := 3380195, D := 1824768, P := 1807363573129, Q := 1673977643520, lo := 16963113, hi := 33926223, k := 360148626565, N0 := 37322831621590095285709336330251015035, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (191, 1), (2753, 1), (15467, 1), (4425610609078705134943, 1)], hprime := hprime_7577, heq := rfl },
  { C := 3380195, D := 1824768, P := 1998924735809, Q := 1851402309120, lo := 1697568, hi := 3395134, k := 3980258665565, N0 := 45653770393359371788900274195115056035, pe := [(5, 1), (7, 3), (13, 1), (29, 1), (53, 1), (39217, 1), (303650232187, 1), (111878676565151, 1)], hprime := hprime_7578, heq := rfl },
  { C := 3380195, D := 1824768, P := 1998904739863, Q := 1851383788800, lo := 1697713, hi := 3395422, k := 3979880783515, N0 := 45652857014252968854214574357206704485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (26755257269053, 1), (5442873132621963551, 1)], hprime := hprime_7579, heq := rfl },
  { C := 3380195, D := 1824768, P := 1998804760133, Q := 1851291187200, lo := 1698434, hi := 3396865, k := 3977991373265, N0 := 45648290255774761070085863200041778735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (197, 1), (565225962410938888737582293761, 1)], hprime := hprime_7580, heq := rfl },
  { C := 3380195, D := 1824768, P := 1998684784457, Q := 1851180065280, lo := 1699301, hi := 3398598, k := 3975724080965, N0 := 45642810447119286885590943482672898235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1892714511595243080472359257004889, 1)], hprime := hprime_7581, heq := rfl },
  { C := 3380195, D := 1824768, P := 1998484824997, Q := 1850994862080, lo := 1700747, hi := 3401491, k := 3971945260465, N0 := 45633678163647133321031613459734534735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (227, 1), (5351, 1), (2601367, 1), (127423133, 1), (52807728683, 1)], hprime := hprime_7582, heq := rfl },
  { C := 3380195, D := 1824768, P := 1998364849321, Q := 1850883740160, lo := 1701616, hi := 3403230, k := 3969677968165, N0 := 45628199232136023228055337149577379035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (193, 1), (1553302943, 1), (8426568802672545059, 1)], hprime := hprime_7583, heq := rfl },
  { C := 3380195, D := 1824768, P := 1998324857429, Q := 1850846699520, lo := 1701906, hi := 3403810, k := 3968922204065, N0 := 45626372994727683538023131996792637535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (191, 1), (147849721331437274413100468297, 1)], hprime := hprime_7584, heq := rfl },
  { C := 3380195, D := 1824768, P := 1998124897969, Q := 1850661496320, lo := 1703358, hi := 3406713, k := 3965143383565, N0 := 45617242355901212645061258362376258035, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (61, 1), (140320024839256917319705385689, 1)], hprime := hprime_7585, heq := rfl },
  { C := 3380195, D := 1824768, P := 1997904942563, Q := 1850457772800, lo := 1704958, hi := 3409912, k := 3960986681015, N0 := 45607199708506407710411565213819846985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (4449334765907, 1), (13711638794018407967, 1)], hprime := hprime_7586, heq := rfl },
  { C := 3380195, D := 1824768, P := 1997784966887, Q := 1850346650880, lo := 1705832, hi := 3411660, k := 3958719388715, N0 := 45601722366819457533312830079233942485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (59729, 1), (1862343617179277218384205623, 1)], hprime := hprime_7587, heq := rfl },
  { C := 3380195, D := 1824768, P := 1997724979049, Q := 1850291089920, lo := 1706269, hi := 3412535, k := 3957585742565, N0 := 45598983819324408645133271741080139035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (12923, 1), (71837, 1), (24540209959555378320173, 1)], hprime := hprime_7588, heq := rfl },
  { C := 3380195, D := 1824768, P := 1997704983103, Q := 1850272569600, lo := 1706415, hi := 3412827, k := 3957207860515, N0 := 45598070988433233267646724032679115485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3329, 1), (114013, 1), (2675161, 1), (1862263414023094387, 1)], hprime := hprime_7589, heq := rfl },
  { C := 3380195, D := 1824768, P := 1997664991211, Q := 1850235528960, lo := 1706707, hi := 3413410, k := 3956452096415, N0 := 45596245354061643890533586222352434785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (36229, 1), (841259, 1), (7497384263, 1), (1182082900909, 1)], hprime := hprime_7590, heq := rfl },
  { C := 3380195, D := 1824768, P := 1997585007427, Q := 1850161447680, lo := 1707291, hi := 3414578, k := 3954940568215, N0 := 45592594194961510647747141027600538985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (104021, 1), (18175485197780298225657982759, 1)], hprime := hprime_7591, heq := rfl },
  { C := 3380195, D := 1824768, P := 1997425039859, Q := 1850013285120, lo := 1708460, hi := 3416917, k := 3951917511815, N0 := 45585292315333426207933572341702609785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (571, 1), (3310559284872466120848515366329, 1)], hprime := hprime_7592, heq := rfl },
  { C := 3380195, D := 1824768, P := 1997365052021, Q := 1849957724160, lo := 1708899, hi := 3417794, k := 3950783865665, N0 := 45582554261232082121233250920105401535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (156157, 1), (226807799, 1), (53369354526942648863, 1)], hprime := hprime_7593, heq := rfl },
  { C := 3380195, D := 1824768, P := 1997125100669, Q := 1849735480320, lo := 1710657, hi := 3421311, k := 3946249281065, N0 := 45571602867149547110230693427977560535, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (46091748246106863059861227378949, 1)], hprime := hprime_7594, heq := rfl },
  { C := 3380195, D := 1824768, P := 1997105104723, Q := 1849716960000, lo := 1710804, hi := 3421604, k := 3945871399015, N0 := 45570690310365985511343721784330200985, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (15880032237115218399003277984981, 1)], hprime := hprime_7595, heq := rfl },
  { C := 3380195, D := 1824768, P := 1997005124993, Q := 1849624358400, lo := 1711537, hi := 3423072, k := 3943981988765, N0 := 45566127663501984406208651598470235235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (26759, 1), (70613051030744856435641743271, 1)], hprime := hprime_7596, heq := rfl },
  { C := 3380195, D := 1824768, P := 1996985129047, Q := 1849605838080, lo := 1711684, hi := 3423366, k := 3943604106715, N0 := 45565215161539945563041595167773608485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (28201444670617436699794575846317, 1)], hprime := hprime_7597, heq := rfl },
  { C := 3380195, D := 1824768, P := 1996885149317, Q := 1849513236480, lo := 1712419, hi := 3424835, k := 3941714696465, N0 := 45560652788783558236506101046667306735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (487, 1), (4649, 1), (37511, 1), (1170851782049624208367, 1)], hprime := hprime_7598, heq := rfl },
  { C := 3380195, D := 1824768, P := 1996805165533, Q := 1849439155200, lo := 1713007, hi := 3426012, k := 3940203168265, N0 := 45557003055043016642437451388634463735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2617, 1), (12820552321, 1), (56306356047635334677, 1)], hprime := hprime_7599, heq := rfl }]
