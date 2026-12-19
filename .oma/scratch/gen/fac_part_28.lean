-- fac_part_28.lean (t387): gap-table entries 11200..11599 (400 entries).
-- hprime_11200.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_11200 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (3025793, 1), (43276386329677068023252231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP7.primeP3025793
  · exact FacP26.primeP43276386329677068023252231

private theorem hprime_11201 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (5113155097013828777786558760001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP5113155097013828777786558760001

private theorem hprime_11202 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1019, 1), (3347, 1), (4057, 1), (78137, 1), (2785428129228722207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1019
  · exact FacP0.primeP3347
  · exact FacP0.primeP4057
  · exact FacP3.primeP78137
  · exact FacP21.primeP2785428129228722207

private theorem hprime_11203 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (165457, 1), (1051571, 1), (13230827, 1), (1308133866227761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP165457
  · exact FacP6.primeP1051571
  · exact FacP8.primeP13230827
  · exact FacP19.primeP1308133866227761

private theorem hprime_11204 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (953, 1), (2029, 1), (178621, 1), (1874723, 1), (113426316836249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP0.primeP2029
  · exact FacP4.primeP178621
  · exact FacP6.primeP1874723
  · exact FacP18.primeP113426316836249

private theorem hprime_11205 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (252095442406019, 1), (11943997556753751961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP252095442406019
  · exact FacP22.primeP11943997556753751961

private theorem hprime_11206 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (526944838139, 1), (62790562512378540911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP526944838139
  · exact FacP22.primeP62790562512378540911

private theorem hprime_11207 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (149, 1), (5659, 1), (24631, 1), (1035706099, 1), (4825334968079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP5659
  · exact FacP1.primeP24631
  · exact FacP11.primeP1035706099
  · exact FacP16.primeP4825334968079

private theorem hprime_11208 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1277, 1), (2356694593420291595215895504807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1277
  · exact FacP28.primeP2356694593420291595215895504807

private theorem hprime_11209 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (616769, 1), (692192833, 1), (25078035663269857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP5.primeP616769
  · exact FacP11.primeP692192833
  · exact FacP20.primeP25078035663269857

private theorem hprime_11210 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (13996388849029, 1), (385878610026224113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP17.primeP13996388849029
  · exact FacP21.primeP385878610026224113

private theorem hprime_11211 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (601, 1), (32503, 1), (76781, 1), (3639797813425519313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP601
  · exact FacP2.primeP32503
  · exact FacP3.primeP76781
  · exact FacP21.primeP3639797813425519313

private theorem hprime_11212 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (751567, 1), (1756919, 1), (325423771471528539119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP751567
  · exact FacP6.primeP1756919
  · exact FacP23.primeP325423771471528539119

private theorem hprime_11213 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (3089, 1), (70183, 1), (78080521, 1), (353235929583469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP0.primeP3089
  · exact FacP3.primeP70183
  · exact FacP9.primeP78080521
  · exact FacP18.primeP353235929583469

private theorem hprime_11214 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (2060716037, 1), (3621096967441790006069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP12.primeP2060716037
  · exact FacP24.primeP3621096967441790006069

private theorem hprime_11215 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (197, 1), (5791, 1), (20533, 1), (334973, 1), (7820669002594477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP5791
  · exact FacP1.primeP20533
  · exact FacP4.primeP334973
  · exact FacP19.primeP7820669002594477

private theorem hprime_11216 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1069, 1), (2812790502018183855008829365081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1069
  · exact FacP29.primeP2812790502018183855008829365081

private theorem hprime_11217 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (191, 1), (1202042841390816971987075366647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP28.primeP1202042841390816971987075366647

private theorem hprime_11218 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (241, 1), (281, 1), (12642857, 1), (3702078749, 1), (15548739023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP241
  · exact FacP0.primeP281
  · exact FacP8.primeP12642857
  · exact FacP12.primeP3702078749
  · exact FacP13.primeP15548739023

private theorem hprime_11219 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (9307135623045034473494621254643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP9307135623045034473494621254643

private theorem hprime_11220 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3967, 1), (50383, 1), (15040609839279379418985599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3967
  · exact FacP2.primeP50383
  · exact FacP26.primeP15040609839279379418985599

private theorem hprime_11221 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3313, 1), (152584967379907, 1), (5945695086799099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3313
  · exact FacP18.primeP152584967379907
  · exact FacP19.primeP5945695086799099

private theorem hprime_11222 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (557, 1), (283974112002346998755077127773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP28.primeP283974112002346998755077127773

private theorem hprime_11223 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (1981361, 1), (3913935731389, 1), (16848518570327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP6.primeP1981361
  · exact FacP16.primeP3913935731389
  · exact FacP17.primeP16848518570327

private theorem hprime_11224 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (1877, 1), (760147, 1), (1346805979, 1), (5645551860017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP1877
  · exact FacP5.primeP760147
  · exact FacP11.primeP1346805979
  · exact FacP16.primeP5645551860017

private theorem hprime_11225 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (15209542319, 1), (28223975670433927979123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP15209542319
  · exact FacP24.primeP28223975670433927979123

private theorem hprime_11226 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (107, 1), (52974229879, 1), (3136675945771773127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP14.primeP52974229879
  · exact FacP21.primeP3136675945771773127

private theorem hprime_11227 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (9660115617745359260684558609599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP29.primeP9660115617745359260684558609599

private theorem hprime_11228 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (599, 1), (911, 1), (5505334596401849863776510781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP599
  · exact FacP0.primeP911
  · exact FacP27.primeP5505334596401849863776510781

private theorem hprime_11229 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 3), (12109, 1), (21713, 1), (140249972911191001007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP12109
  · exact FacP1.primeP21713
  · exact FacP23.primeP140249972911191001007

private theorem hprime_11230 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4481, 1), (46863389, 1), (98531968127, 1), (145164476063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4481
  · exact FacP9.primeP46863389
  · exact FacP14.primeP98531968127
  · exact FacP14.primeP145164476063

private theorem hprime_11231 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (397, 1), (2457563, 1), (233353873, 1), (1884651378713659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP6.primeP2457563
  · exact FacP10.primeP233353873
  · exact FacP19.primeP1884651378713659

private theorem hprime_11232 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (181, 1), (12862133, 1), (2762117631932640071203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP181
  · exact FacP8.primeP12862133
  · exact FacP23.primeP2762117631932640071203

private theorem hprime_11233 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (9176207, 1), (7610824462010063409916289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP8.primeP9176207
  · exact FacP26.primeP7610824462010063409916289

private theorem hprime_11234 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (51307969, 1), (221727226529, 1), (263935266174539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP51307969
  · exact FacP14.primeP221727226529
  · exact FacP18.primeP263935266174539

private theorem hprime_11235 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (167, 1), (1789, 1), (20717209, 1), (212375011, 1), (17174387509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP1789
  · exact FacP8.primeP20717209
  · exact FacP10.primeP212375011
  · exact FacP13.primeP17174387509

private theorem hprime_11236 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (4931, 1), (18033088279, 1), (4822748609921768423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4931
  · exact FacP13.primeP18033088279
  · exact FacP22.primeP4822748609921768423

private theorem hprime_11237 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (28793409020370419, 1), (55808671295092081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP28793409020370419
  · exact FacP20.primeP55808671295092081

private theorem hprime_11238 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (31845372447143, 1), (104602929349589663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP17.primeP31845372447143
  · exact FacP20.primeP104602929349589663

private theorem hprime_11239 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5113, 1), (41959, 1), (189668471, 1), (73742080699075487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5113
  · exact FacP2.primeP41959
  · exact FacP10.primeP189668471
  · exact FacP20.primeP73742080699075487

private theorem hprime_11240 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1439, 1), (42463, 1), (619160533, 1), (79307820401868869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1439
  · exact FacP2.primeP42463
  · exact FacP11.primeP619160533
  · exact FacP20.primeP79307820401868869

private theorem hprime_11241 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (3331, 1), (17431243, 1), (1054408388689842449377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3331
  · exact FacP8.primeP17431243
  · exact FacP23.primeP1054408388689842449377

private theorem hprime_11242 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (67, 1), (5082593, 1), (40591933043372684217217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP7.primeP5082593
  · exact FacP24.primeP40591933043372684217217

private theorem hprime_11243 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2039, 1), (8831, 1), (12497, 1), (3528388499, 1), (3777598620667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2039
  · exact FacP0.primeP8831
  · exact FacP1.primeP12497
  · exact FacP12.primeP3528388499
  · exact FacP16.primeP3777598620667

private theorem hprime_11244 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (26573321, 1), (112857631760861489373096859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP26573321
  · exact FacP26.primeP112857631760861489373096859

private theorem hprime_11245 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16837091387, 1), (178096123999905161427257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP16837091387
  · exact FacP25.primeP178096123999905161427257

private theorem hprime_11246 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 2), (53, 1), (1693, 1), (1777, 1), (961739, 1), (16892299, 1), (16568017603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1693
  · exact FacP0.primeP1777
  · exact FacP5.primeP961739
  · exact FacP8.primeP16892299
  · exact FacP13.primeP16568017603

private theorem hprime_11247 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (14831, 1), (224879561554960539411008131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP14831
  · exact FacP26.primeP224879561554960539411008131

private theorem hprime_11248 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2304300629855083, 1), (1301170084300546583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2304300629855083
  · exact FacP21.primeP1301170084300546583

private theorem hprime_11249 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (131, 1), (133808300780603, 1), (773716005579703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP18.primeP133808300780603
  · exact FacP18.primeP773716005579703

private theorem hprime_11250 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (157744377477710922060369306752831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP157744377477710922060369306752831

private theorem hprime_11251 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (116816699, 1), (562855452787, 1), (24436882777553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP116816699
  · exact FacP15.primeP562855452787
  · exact FacP17.primeP24436882777553

private theorem hprime_11252 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (691, 1), (54714833, 1), (144375229, 1), (4858375542389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP691
  · exact FacP9.primeP54714833
  · exact FacP10.primeP144375229
  · exact FacP16.primeP4858375542389

private theorem hprime_11253 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (587, 1), (164676538441138500012765896387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP28.primeP164676538441138500012765896387

private theorem hprime_11254 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3557, 1), (49553920418248141461631296061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP3557
  · exact FacP28.primeP49553920418248141461631296061

private theorem hprime_11255 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12553, 1), (68144990497, 1), (3502745808835541899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12553
  · exact FacP14.primeP68144990497
  · exact FacP21.primeP3502745808835541899

private theorem hprime_11256 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (2196749, 1), (84629579, 1), (264198292710022169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP6.primeP2196749
  · exact FacP9.primeP84629579
  · exact FacP21.primeP264198292710022169

private theorem hprime_11257 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (10918129, 1), (49284743, 1), (157153429567497163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP8.primeP10918129
  · exact FacP9.primeP49284743
  · exact FacP20.primeP157153429567497163

private theorem hprime_11258 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11257, 1), (236468971, 1), (1125498476528015284847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11257
  · exact FacP10.primeP236468971
  · exact FacP23.primeP1125498476528015284847

private theorem hprime_11259 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1061, 1), (34301, 1), (82314838634159575175828849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1061
  · exact FacP2.primeP34301
  · exact FacP26.primeP82314838634159575175828849

private theorem hprime_11260 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (194197, 1), (48095659369, 1), (390637743726863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP821
  · exact FacP4.primeP194197
  · exact FacP14.primeP48095659369
  · exact FacP18.primeP390637743726863

private theorem hprime_11261 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (83, 1), (1361, 1), (8205184891, 1), (140503034445206401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP1361
  · exact FacP13.primeP8205184891
  · exact FacP20.primeP140503034445206401

private theorem hprime_11262 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (37571, 1), (2571597276852304262314892509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP2.primeP37571
  · exact FacP27.primeP2571597276852304262314892509

private theorem hprime_11263 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (527124469, 1), (5681858488906248445704961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP527124469
  · exact FacP26.primeP5681858488906248445704961

private theorem hprime_11264 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3329, 1), (16257847, 1), (7905111463961539032599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3329
  · exact FacP8.primeP16257847
  · exact FacP24.primeP7905111463961539032599

private theorem hprime_11265 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (191, 1), (16827536801, 1), (6169771776649519399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP191
  · exact FacP13.primeP16827536801
  · exact FacP22.primeP6169771776649519399

private theorem hprime_11266 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (29, 1), (53, 1), (345310711296758924296603952479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP28.primeP345310711296758924296603952479

private theorem hprime_11267 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (449, 1), (36299, 1), (7889551, 1), (1369671117739054967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP2.primeP36299
  · exact FacP7.primeP7889551
  · exact FacP21.primeP1369671117739054967

private theorem hprime_11268 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (170907518603719, 1), (17518238353951216031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP170907518603719
  · exact FacP22.primeP17518238353951216031

private theorem hprime_11269 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (7853, 1), (454373071721661327397189127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP839
  · exact FacP0.primeP7853
  · exact FacP27.primeP454373071721661327397189127

private theorem hprime_11270 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (648671, 1), (167417923, 1), (14793926409494038333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP648671
  · exact FacP10.primeP167417923
  · exact FacP22.primeP14793926409494038333

private theorem hprime_11271 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2594131, 1), (373755211, 1), (3087081283645800149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2594131
  · exact FacP10.primeP373755211
  · exact FacP21.primeP3087081283645800149

private theorem hprime_11272 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (4028261726666683082689390540513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP29.primeP4028261726666683082689390540513

private theorem hprime_11273 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1873, 1), (1131479, 1), (6731639, 1), (13130699, 1), (1228778069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1873
  · exact FacP6.primeP1131479
  · exact FacP7.primeP6731639
  · exact FacP8.primeP13130699
  · exact FacP11.primeP1228778069

private theorem hprime_11274 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (387642701, 1), (248997911539888157263439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP10.primeP387642701
  · exact FacP25.primeP248997911539888157263439

private theorem hprime_11275 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (641, 1), (5689, 1), (13859, 1), (22937940004136933929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP641
  · exact FacP0.primeP5689
  · exact FacP1.primeP13859
  · exact FacP22.primeP22937940004136933929

private theorem hprime_11276 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (82963, 1), (3466496084917, 1), (20845370835571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP3.primeP82963
  · exact FacP16.primeP3466496084917
  · exact FacP17.primeP20845370835571

private theorem hprime_11277 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (57021437812277, 1), (52451426829627238417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP57021437812277
  · exact FacP22.primeP52451426829627238417

private theorem hprime_11278 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (131, 1), (227, 1), (47648252484947, 1), (68087738231371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP227
  · exact FacP17.primeP47648252484947
  · exact FacP17.primeP68087738231371

private theorem hprime_11279 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (4417456047045005604477862954967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP29.primeP4417456047045005604477862954967

private theorem hprime_11280 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3547, 1), (29068241371737504743267336693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP3547
  · exact FacP28.primeP29068241371737504743267336693

private theorem hprime_11281 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (67, 1), (940501, 1), (143104859, 1), (19504448032166189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP5.primeP940501
  · exact FacP10.primeP143104859
  · exact FacP20.primeP19504448032166189

private theorem hprime_11282 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (593227, 1), (31111057, 1), (135875539, 1), (8964552313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP5.primeP593227
  · exact FacP9.primeP31111057
  · exact FacP10.primeP135875539
  · exact FacP13.primeP8964552313

private theorem hprime_11283 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16369, 1), (206951, 1), (79368433, 1), (11118257984314067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16369
  · exact FacP4.primeP206951
  · exact FacP9.primeP79368433
  · exact FacP19.primeP11118257984314067

private theorem hprime_11284 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (9137, 1), (389016207496617986524702867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP9137
  · exact FacP27.primeP389016207496617986524702867

private theorem hprime_11285 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (47722760633, 1), (62633572503129292516433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP47722760633
  · exact FacP24.primeP62633572503129292516433

private theorem hprime_11286 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (13682269, 1), (11497782837120488568441449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP8.primeP13682269
  · exact FacP26.primeP11497782837120488568441449

private theorem hprime_11287 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (147787, 1), (843063530501, 1), (141934268779553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP147787
  · exact FacP15.primeP843063530501
  · exact FacP18.primeP141934268779553

private theorem hprime_11288 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (9001, 1), (15443, 1), (22637, 1), (38189, 1), (3552924343681873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9001
  · exact FacP1.primeP15443
  · exact FacP1.primeP22637
  · exact FacP2.primeP38189
  · exact FacP19.primeP3552924343681873

private theorem hprime_11289 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7457, 1), (400761151477578217144112452337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7457
  · exact FacP28.primeP400761151477578217144112452337

private theorem hprime_11290 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (597660067079, 1), (22026673551797568583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP15.primeP597660067079
  · exact FacP22.primeP22026673551797568583

private theorem hprime_11291 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (9733054173231978306539933439277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP29.primeP9733054173231978306539933439277

private theorem hprime_11292 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (241, 1), (57269, 1), (678581, 1), (27751049, 1), (28527112303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP2.primeP57269
  · exact FacP5.primeP678581
  · exact FacP8.primeP27751049
  · exact FacP13.primeP28527112303

private theorem hprime_11293 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (27411534829516582037554786284971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP29.primeP27411534829516582037554786284971

private theorem hprime_11294 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (257, 1), (10359752833, 1), (9429504531699650501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP13.primeP10359752833
  · exact FacP22.primeP9429504531699650501

private theorem hprime_11295 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1049, 1), (5138687, 1), (357985968583, 1), (1548068273041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1049
  · exact FacP7.primeP5138687
  · exact FacP15.primeP357985968583
  · exact FacP15.primeP1548068273041

private theorem hprime_11296 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (157220588025273719499877469730961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP157220588025273719499877469730961

private theorem hprime_11297 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (125595383, 1), (12134141666201868726430373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP125595383
  · exact FacP26.primeP12134141666201868726430373

private theorem hprime_11298 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (708161, 1), (5527344669269789128299763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP5.primeP708161
  · exact FacP26.primeP5527344669269789128299763

private theorem hprime_11299 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (4620976969800761, 1), (49708844885279323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP4620976969800761
  · exact FacP20.primeP49708844885279323

private theorem hprime_11300 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (971, 1), (5347, 1), (5564670589, 1), (103347611088065863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP971
  · exact FacP0.primeP5347
  · exact FacP12.primeP5564670589
  · exact FacP20.primeP103347611088065863

private theorem hprime_11301 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1040940997, 1), (21407777263, 1), (133983361554599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1040940997
  · exact FacP13.primeP21407777263
  · exact FacP18.primeP133983361554599

private theorem hprime_11302 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151013, 1), (564949670573, 1), (34993700529443611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP151013
  · exact FacP15.primeP564949670573
  · exact FacP20.primeP34993700529443611

private theorem hprime_11303 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (17875978266059830238511695318677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP29.primeP17875978266059830238511695318677

private theorem hprime_11304 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1789, 1), (620659343, 1), (2688492395925592042757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1789
  · exact FacP11.primeP620659343
  · exact FacP23.primeP2688492395925592042757

private theorem hprime_11305 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (18223, 1), (32200387, 1), (10319000778323716013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP18223
  · exact FacP9.primeP32200387
  · exact FacP22.primeP10319000778323716013

private theorem hprime_11306 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (32801, 1), (133855459, 1), (679863303920718610621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP32801
  · exact FacP10.primeP133855459
  · exact FacP23.primeP679863303920718610621

private theorem hprime_11307 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (10111, 1), (42168712660268658887162579717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10111
  · exact FacP28.primeP42168712660268658887162579717

private theorem hprime_11308 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (72777113822678466986589921585199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP29.primeP72777113822678466986589921585199

private theorem hprime_11309 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (21701, 1), (2052057519828363769189059227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP1.primeP21701
  · exact FacP27.primeP2052057519828363769189059227

private theorem hprime_11310 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (21377, 1), (139556115485292748655381752207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP21377
  · exact FacP28.primeP139556115485292748655381752207

private theorem hprime_11311 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (337, 1), (1307, 1), (520969358130241222300200467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP0.primeP1307
  · exact FacP27.primeP520969358130241222300200467

private theorem hprime_11312 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (26398281488396278161632078986243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP29.primeP26398281488396278161632078986243

private theorem hprime_11313 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (4967, 1), (15197671, 1), (5645091897851720540441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4967
  · exact FacP8.primeP15197671
  · exact FacP24.primeP5645091897851720540441

private theorem hprime_11314 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (149, 1), (1553, 1), (239354156500451036440339393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP1553
  · exact FacP26.primeP239354156500451036440339393

private theorem hprime_11315 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (288137, 1), (305917, 1), (33837329450137688459591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP288137
  · exact FacP4.primeP305917
  · exact FacP24.primeP33837329450137688459591

private theorem hprime_11316 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (9908896760642311181071053708989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP9908896760642311181071053708989

private theorem hprime_11317 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (677, 1), (35081, 1), (118457, 1), (34190456503604771641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP2.primeP35081
  · exact FacP3.primeP118457
  · exact FacP22.primeP34190456503604771641

private theorem hprime_11318 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (11057, 1), (5087107576609401350804244809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11057
  · exact FacP27.primeP5087107576609401350804244809

private theorem hprime_11319 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (275593, 1), (17671378748861, 1), (329791312859033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP275593
  · exact FacP17.primeP17671378748861
  · exact FacP18.primeP329791312859033

private theorem hprime_11320 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2619997, 1), (10523533, 1), (108108395165815273739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2619997
  · exact FacP8.primeP10523533
  · exact FacP23.primeP108108395165815273739

private theorem hprime_11321 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (96149324756926623136828990068289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP96149324756926623136828990068289

private theorem hprime_11322 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (117497, 1), (1290302623991, 1), (1156357650818551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP3.primeP117497
  · exact FacP15.primeP1290302623991
  · exact FacP19.primeP1156357650818551

private theorem hprime_11323 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (155833, 1), (10200175892297, 1), (1874782168506589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP155833
  · exact FacP16.primeP10200175892297
  · exact FacP19.primeP1874782168506589

private theorem hprime_11324 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (6299, 1), (456960661, 1), (651522976430870179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP6299
  · exact FacP11.primeP456960661
  · exact FacP21.primeP651522976430870179

private theorem hprime_11325 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (157049, 1), (98306869947611035266470377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP3.primeP157049
  · exact FacP26.primeP98306869947611035266470377

private theorem hprime_11326 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (327739, 1), (22528423, 1), (348761606862927521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP4.primeP327739
  · exact FacP8.primeP22528423
  · exact FacP21.primeP348761606862927521

private theorem hprime_11327 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2979203477697701147791946119863859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2979203477697701147791946119863859

private theorem hprime_11328 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (102724600856089117086457442174791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP102724600856089117086457442174791

private theorem hprime_11329 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (67, 1), (1933076501720692182942855015049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP28.primeP1933076501720692182942855015049

private theorem hprime_11330 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (167, 1), (78540368911, 1), (286383705771810799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP167
  · exact FacP14.primeP78540368911
  · exact FacP21.primeP286383705771810799

private theorem hprime_11331 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (919, 1), (9497, 1), (573383, 1), (1395665081, 1), (9917445767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP919
  · exact FacP1.primeP9497
  · exact FacP5.primeP573383
  · exact FacP11.primeP1395665081
  · exact FacP13.primeP9917445767

private theorem hprime_11332 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (84551, 1), (169501091, 1), (29684097394575720007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP84551
  · exact FacP10.primeP169501091
  · exact FacP22.primeP29684097394575720007

private theorem hprime_11333 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (8609, 1), (15581, 1), (10046249209, 1), (129988610795647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP8609
  · exact FacP1.primeP15581
  · exact FacP13.primeP10046249209
  · exact FacP18.primeP129988610795647

private theorem hprime_11334 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (113, 1), (57745973, 1), (15735241807839205022009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP9.primeP57745973
  · exact FacP24.primeP15735241807839205022009

private theorem hprime_11335 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (425369745932408182955259134771177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP425369745932408182955259134771177

private theorem hprime_11336 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (7022848788289582509618815961617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP7022848788289582509618815961617

private theorem hprime_11337 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (227393, 1), (214642709043336657398401183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP4.primeP227393
  · exact FacP26.primeP214642709043336657398401183

private theorem hprime_11338 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (857, 1), (59094109, 1), (58786454846101868891953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP857
  · exact FacP9.primeP59094109
  · exact FacP24.primeP58786454846101868891953

private theorem hprime_11339 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (4248751477801, 1), (1858480587493807657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP16.primeP4248751477801
  · exact FacP21.primeP1858480587493807657

private theorem hprime_11340 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (296287, 1), (947729, 1), (1608479923, 1), (6590638779271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP296287
  · exact FacP5.primeP947729
  · exact FacP11.primeP1608479923
  · exact FacP16.primeP6590638779271

private theorem hprime_11341 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6014808608770123, 1), (494861264954780683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP6014808608770123
  · exact FacP21.primeP494861264954780683

private theorem hprime_11342 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (156650174798174814890062005409561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP156650174798174814890062005409561

private theorem hprime_11343 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (109, 1), (10771, 1), (20772276179, 1), (3936727823335799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP1.primeP10771
  · exact FacP13.primeP20772276179
  · exact FacP19.primeP3936727823335799

private theorem hprime_11344 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (7793, 1), (158500536197, 1), (15346202027821397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP7793
  · exact FacP14.primeP158500536197
  · exact FacP20.primeP15346202027821397

private theorem hprime_11345 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3907, 1), (9080189, 1), (83867504158762466848633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3907
  · exact FacP8.primeP9080189
  · exact FacP24.primeP83867504158762466848633

private theorem hprime_11346 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (39119, 1), (552553, 1), (49881035151964270103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP2.primeP39119
  · exact FacP5.primeP552553
  · exact FacP22.primeP49881035151964270103

private theorem hprime_11347 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (623973737844571, 1), (4766040793804932329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP623973737844571
  · exact FacP22.primeP4766040793804932329

private theorem hprime_11348 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (919, 1), (55381, 1), (136798465059054452295403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP919
  · exact FacP2.primeP55381
  · exact FacP25.primeP136798465059054452295403

private theorem hprime_11349 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (8093, 1), (62303, 1), (137443, 1), (90121847, 1), (1725543899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP8093
  · exact FacP2.primeP62303
  · exact FacP3.primeP137443
  · exact FacP9.primeP90121847
  · exact FacP11.primeP1725543899

private theorem hprime_11350 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 2), (53, 1), (241, 1), (10091, 1), (9636481, 1), (199081376331830327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP1.primeP10091
  · exact FacP8.primeP9636481
  · exact FacP20.primeP199081376331830327

private theorem hprime_11351 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2971890818333511068134130182795439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2971890818333511068134130182795439

private theorem hprime_11352 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2957, 1), (27431, 1), (36635760433427894539664167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2957
  · exact FacP1.primeP27431
  · exact FacP26.primeP36635760433427894539664167

private theorem hprime_11353 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (76911264248587, 1), (1331920946524977793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP17.primeP76911264248587
  · exact FacP21.primeP1331920946524977793

private theorem hprime_11354 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (4607431, 1), (24841111, 1), (291616338831988661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP7.primeP4607431
  · exact FacP8.primeP24841111
  · exact FacP21.primeP291616338831988661

private theorem hprime_11355 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (43, 1), (53, 1), (22511, 1), (9241747, 1), (10710875132381185669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP1.primeP22511
  · exact FacP8.primeP9241747
  · exact FacP22.primeP10710875132381185669

private theorem hprime_11356 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (7369944858764064177588324358753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP7369944858764064177588324358753

private theorem hprime_11357 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (116269, 1), (1386691778917, 1), (18419457982307693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP116269
  · exact FacP15.primeP1386691778917
  · exact FacP20.primeP18419457982307693

private theorem hprime_11358 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (431, 1), (15685181, 1), (8964726143889047976581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP8.primeP15685181
  · exact FacP24.primeP8964726143889047976581

private theorem hprime_11359 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (31, 1), (53, 1), (61, 1), (1061, 1), (3013319, 1), (2418834480081024127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP1061
  · exact FacP7.primeP3013319
  · exact FacP21.primeP2418834480081024127

private theorem hprime_11360 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (39503, 1), (769145963, 1), (5746507736751624343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP2.primeP39503
  · exact FacP11.primeP769145963
  · exact FacP22.primeP5746507736751624343

private theorem hprime_11361 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1153, 1), (12907, 1), (490543, 1), (21393485401091689937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1153
  · exact FacP1.primeP12907
  · exact FacP5.primeP490543
  · exact FacP22.primeP21393485401091689937

private theorem hprime_11362 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (782231, 1), (949654417, 1), (3994343496048717607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP782231
  · exact FacP11.primeP949654417
  · exact FacP21.primeP3994343496048717607

private theorem hprime_11363 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (33333404401032279376742754257051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP29.primeP33333404401032279376742754257051

private theorem hprime_11364 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (307, 1), (743269485046232456282944094449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP28.primeP743269485046232456282944094449

private theorem hprime_11365 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (499398034039, 1), (10016102115354209257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP15.primeP499398034039
  · exact FacP22.primeP10016102115354209257

private theorem hprime_11366 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (311, 1), (1137613, 1), (2092817, 1), (75581826198639463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP6.primeP1137613
  · exact FacP6.primeP2092817
  · exact FacP20.primeP75581826198639463

private theorem hprime_11367 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1605491504923408247188263577343209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1605491504923408247188263577343209

private theorem hprime_11368 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6883, 1), (430739029035935399910475655633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6883
  · exact FacP28.primeP430739029035935399910475655633

private theorem hprime_11369 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (937, 1), (4933720683343, 1), (641170733208558779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP937
  · exact FacP16.primeP4933720683343
  · exact FacP21.primeP641170733208558779

private theorem hprime_11370 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3613, 1), (820284158546418946014773101393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3613
  · exact FacP28.primeP820284158546418946014773101393

private theorem hprime_11371 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (983, 1), (2089, 1), (27229748175858421918487869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP983
  · exact FacP0.primeP2089
  · exact FacP26.primeP27229748175858421918487869

private theorem hprime_11372 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (67, 1), (203795024160735922411872447781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP28.primeP203795024160735922411872447781

private theorem hprime_11373 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (569, 1), (42062891389, 1), (360889282720051003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP569
  · exact FacP13.primeP42062891389
  · exact FacP21.primeP360889282720051003

private theorem hprime_11374 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (12619, 1), (556383797, 1), (707909546729958751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP12619
  · exact FacP11.primeP556383797
  · exact FacP21.primeP707909546729958751

private theorem hprime_11375 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2274007, 1), (1149496457, 1), (1133228651715884761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2274007
  · exact FacP11.primeP1149496457
  · exact FacP21.primeP1133228651715884761

private theorem hprime_11376 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (23719, 1), (27059, 1), (6690767, 1), (18669433, 1), (105855611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP1.primeP23719
  · exact FacP1.primeP27059
  · exact FacP7.primeP6690767
  · exact FacP8.primeP18669433
  · exact FacP9.primeP105855611

private theorem hprime_11377 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (193, 1), (774073, 1), (861850271680728415985747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP5.primeP774073
  · exact FacP25.primeP861850271680728415985747

private theorem hprime_11378 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1240979647, 1), (76975353659156707962127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP11.primeP1240979647
  · exact FacP24.primeP76975353659156707962127

private theorem hprime_11379 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (65102621, 1), (256853217377, 1), (410875593607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP9.primeP65102621
  · exact FacP15.primeP256853217377
  · exact FacP15.primeP410875593607

private theorem hprime_11380 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4021211, 1), (573555701, 1), (1283860369277477969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4021211
  · exact FacP11.primeP573555701
  · exact FacP21.primeP1283860369277477969

private theorem hprime_11381 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (5861632616663, 1), (29714053195784368079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP16.primeP5861632616663
  · exact FacP22.primeP29714053195784368079

private theorem hprime_11382 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (571, 1), (723043, 1), (3045549877, 1), (2354738145365519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP5.primeP723043
  · exact FacP12.primeP3045549877
  · exact FacP19.primeP2354738145365519

private theorem hprime_11383 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (32900663, 1), (11038377299, 1), (74792541606823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP9.primeP32900663
  · exact FacP13.primeP11038377299
  · exact FacP17.primeP74792541606823

private theorem hprime_11384 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (19793, 1), (35491, 1), (85248221341, 1), (1704640691987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP19793
  · exact FacP2.primeP35491
  · exact FacP14.primeP85248221341
  · exact FacP15.primeP1704640691987

private theorem hprime_11385 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (227709861433459514656938885498143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP227709861433459514656938885498143

private theorem hprime_11386 : ∀ q e, (q, e) ∈ [(5, 3), (7, 2), (3467, 1), (76638659, 1), (261739165040009031311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3467
  · exact FacP9.primeP76638659
  · exact FacP23.primeP261739165040009031311

private theorem hprime_11387 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67, 1), (83, 1), (503, 1), (24113, 1), (78007, 1), (2009713, 1), (9029448271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP83
  · exact FacP0.primeP503
  · exact FacP1.primeP24113
  · exact FacP3.primeP78007
  · exact FacP6.primeP2009713
  · exact FacP13.primeP9029448271

private theorem hprime_11388 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2959423092248665038443826442343209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2959423092248665038443826442343209

private theorem hprime_11389 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (907, 1), (14197, 1), (162490140871, 1), (3731900140349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP0.primeP907
  · exact FacP1.primeP14197
  · exact FacP14.primeP162490140871
  · exact FacP16.primeP3731900140349

private theorem hprime_11390 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (8867, 1), (2943671, 1), (43278671, 1), (5609568235291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP0.primeP8867
  · exact FacP7.primeP2943671
  · exact FacP9.primeP43278671
  · exact FacP16.primeP5609568235291

private theorem hprime_11391 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11417214591515549, 1), (259153182488254291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP11417214591515549
  · exact FacP21.primeP259153182488254291

private theorem hprime_11392 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3697826918131547, 1), (800122034021326697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP3697826918131547
  · exact FacP21.primeP800122034021326697

private theorem hprime_11393 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (479, 1), (69391741014421207681157116889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP479
  · exact FacP28.primeP69391741014421207681157116889

private theorem hprime_11394 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (24763, 1), (1701761, 1), (70192348548726167383273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP24763
  · exact FacP6.primeP1701761
  · exact FacP24.primeP70192348548726167383273

private theorem hprime_11395 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9551, 1), (426011, 1), (726804596642506740057449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP9551
  · exact FacP5.primeP426011
  · exact FacP25.primeP726804596642506740057449

private theorem hprime_11396 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (599, 1), (1269391, 1), (129680497, 1), (147726912531481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP599
  · exact FacP6.primeP1269391
  · exact FacP10.primeP129680497
  · exact FacP18.primeP147726912531481

private theorem hprime_11397 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (27126780610038387798710806029551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP29.primeP27126780610038387798710806029551

private theorem hprime_11398 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107033357, 1), (947776471, 1), (29146457526994637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP107033357
  · exact FacP11.primeP947776471
  · exact FacP20.primeP29146457526994637

private theorem hprime_11399 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2731367, 1), (154641408641588847476472661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2731367
  · exact FacP26.primeP154641408641588847476472661

private theorem hprime_11400 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9697532990187811, 1), (304879851249105019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP9697532990187811
  · exact FacP21.primeP304879851249105019

private theorem hprime_11401 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (353, 1), (1361, 1), (12907, 1), (49823, 1), (562838144199219929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP0.primeP1361
  · exact FacP1.primeP12907
  · exact FacP2.primeP49823
  · exact FacP21.primeP562838144199219929

private theorem hprime_11402 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2459, 1), (343639, 1), (14485283, 1), (10499867109963151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2459
  · exact FacP4.primeP343639
  · exact FacP8.primeP14485283
  · exact FacP19.primeP10499867109963151

private theorem hprime_11403 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (54407481234151, 1), (890544267220670749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP17.primeP54407481234151
  · exact FacP21.primeP890544267220670749

private theorem hprime_11404 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2955257233189059851501167339118009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2955257233189059851501167339118009

private theorem hprime_11405 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (3037, 1), (1020699311, 1), (11484497338902896519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP3037
  · exact FacP11.primeP1020699311
  · exact FacP22.primeP11484497338902896519

private theorem hprime_11406 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (213247, 1), (283642511797, 1), (48845302532508301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP213247
  · exact FacP15.primeP283642511797
  · exact FacP20.primeP48845302532508301

private theorem hprime_11407 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (279104542177, 1), (10584283494617033658857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP279104542177
  · exact FacP24.primeP10584283494617033658857

private theorem hprime_11408 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (229, 1), (678887089082652651969283414259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP28.primeP678887089082652651969283414259

private theorem hprime_11409 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (61, 1), (67, 1), (2590501, 1), (4889384623910521757551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP61
  · exact FacP0.primeP67
  · exact FacP6.primeP2590501
  · exact FacP24.primeP4889384623910521757551

private theorem hprime_11410 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (461653, 1), (38310667468381493583431609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP5.primeP461653
  · exact FacP26.primeP38310667468381493583431609

private theorem hprime_11411 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (379, 1), (811, 1), (3001109106113, 1), (3675961708547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP379
  · exact FacP0.primeP811
  · exact FacP16.primeP3001109106113
  · exact FacP16.primeP3675961708547

private theorem hprime_11412 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (77349281501, 1), (5453986367254571265737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP77349281501
  · exact FacP24.primeP5453986367254571265737

private theorem hprime_11413 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (115679477, 1), (184029821, 1), (500672383791101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP10.primeP115679477
  · exact FacP10.primeP184029821
  · exact FacP18.primeP500672383791101

private theorem hprime_11414 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (3209, 1), (5813, 1), (820029930116596334034719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP0.primeP3209
  · exact FacP0.primeP5813
  · exact FacP25.primeP820029930116596334034719

private theorem hprime_11415 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (5171, 1), (14467390393, 1), (258478033751868691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP5171
  · exact FacP13.primeP14467390393
  · exact FacP21.primeP258478033751868691

private theorem hprime_11416 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (12553695281, 1), (5468588771283239455333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP13.primeP12553695281
  · exact FacP24.primeP5468588771283239455333

private theorem hprime_11417 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (263, 1), (2713, 1), (878833, 1), (228625807, 1), (2941293508333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP0.primeP2713
  · exact FacP5.primeP878833
  · exact FacP10.primeP228625807
  · exact FacP16.primeP2941293508333

private theorem hprime_11418 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (197, 1), (3463, 1), (224251, 1), (665094364876680745711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP3463
  · exact FacP4.primeP224251
  · exact FacP23.primeP665094364876680745711

private theorem hprime_11419 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (420037, 1), (19566072417587986957649023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP5.primeP420037
  · exact FacP26.primeP19566072417587986957649023

private theorem hprime_11420 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6565717, 1), (449354994746554489193222917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6565717
  · exact FacP27.primeP449354994746554489193222917

private theorem hprime_11421 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (6188029, 1), (2120321537, 1), (431577767226223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP7.primeP6188029
  · exact FacP12.primeP2120321537
  · exact FacP18.primeP431577767226223

private theorem hprime_11422 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (337, 1), (949226197, 1), (1317296656943963681933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP11.primeP949226197
  · exact FacP23.primeP1317296656943963681933

private theorem hprime_11423 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (61709878981, 1), (57921143306857997681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP14.primeP61709878981
  · exact FacP22.primeP57921143306857997681

private theorem hprime_11424 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (431, 1), (2777, 1), (5011, 1), (79911721, 1), (23397038400299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP0.primeP431
  · exact FacP0.primeP2777
  · exact FacP0.primeP5011
  · exact FacP9.primeP79911721
  · exact FacP17.primeP23397038400299

private theorem hprime_11425 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (229, 1), (2139290220703, 1), (463072691923421969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP16.primeP2139290220703
  · exact FacP21.primeP463072691923421969

private theorem hprime_11426 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (15439863592017238197958979130799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP29.primeP15439863592017238197958979130799

private theorem hprime_11427 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (163101304661, 1), (368961915191232286801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP163101304661
  · exact FacP23.primeP368961915191232286801

private theorem hprime_11428 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4967, 1), (7369, 1), (34063723, 1), (2364973625076547421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4967
  · exact FacP0.primeP7369
  · exact FacP9.primeP34063723
  · exact FacP21.primeP2364973625076547421

private theorem hprime_11429 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (95106609656652502600485502965989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP95106609656652502600485502965989

private theorem hprime_11430 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (371071, 1), (496211, 1), (16011612340226198198819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP371071
  · exact FacP5.primeP496211
  · exact FacP24.primeP16011612340226198198819

private theorem hprime_11431 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (7177, 1), (9013, 1), (68954923, 1), (1346146786871113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP0.primeP7177
  · exact FacP0.primeP9013
  · exact FacP9.primeP68954923
  · exact FacP19.primeP1346146786871113

private theorem hprime_11432 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4706552203, 1), (626224783922179969156153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP4706552203
  · exact FacP25.primeP626224783922179969156153

private theorem hprime_11433 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (7423246423406199382387353725537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP29.primeP7423246423406199382387353725537

private theorem hprime_11434 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (1028418968853259, 1), (11149268171670353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP18.primeP1028418968853259
  · exact FacP19.primeP11149268171670353

private theorem hprime_11435 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (4493, 1), (185589951586453, 1), (504839911508503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4493
  · exact FacP18.primeP185589951586453
  · exact FacP18.primeP504839911508503

private theorem hprime_11436 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (1439, 1), (1060513451, 1), (3504290457652822031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1439
  · exact FacP11.primeP1060513451
  · exact FacP21.primeP3504290457652822031

private theorem hprime_11437 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (1093541, 1), (24719871434659533328442111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP6.primeP1093541
  · exact FacP26.primeP24719871434659533328442111

private theorem hprime_11438 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (201696221, 1), (779316385613, 1), (18744562698793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP201696221
  · exact FacP15.primeP779316385613
  · exact FacP17.primeP18744562698793

private theorem hprime_11439 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (360323, 1), (54878428187177876346546857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP4.primeP360323
  · exact FacP26.primeP54878428187177876346546857

private theorem hprime_11440 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (84459170458198274207444220460511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP84459170458198274207444220460511

private theorem hprime_11441 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (25686417820132183, 1), (114683187992018623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP25686417820132183
  · exact FacP20.primeP114683187992018623

private theorem hprime_11442 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1553, 1), (988582895263, 1), (147579705603479137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1553
  · exact FacP15.primeP988582895263
  · exact FacP20.primeP147579705603479137

private theorem hprime_11443 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4932437, 1), (597134405176928449395830257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4932437
  · exact FacP27.primeP597134405176928449395830257

private theorem hprime_11444 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (721891, 1), (25339690556645335178839409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP5.primeP721891
  · exact FacP26.primeP25339690556645335178839409

private theorem hprime_11445 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1459, 1), (15242899489, 1), (132399201294039568139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1459
  · exact FacP13.primeP15242899489
  · exact FacP23.primeP132399201294039568139

private theorem hprime_11446 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (34313, 1), (355261, 1), (1599496403775379436023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP2.primeP34313
  · exact FacP4.primeP355261
  · exact FacP23.primeP1599496403775379436023

private theorem hprime_11447 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (797, 1), (781163, 1), (5259748230082554967981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP797
  · exact FacP5.primeP781163
  · exact FacP24.primeP5259748230082554967981

private theorem hprime_11448 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (631, 1), (10564176761, 1), (589599211658017721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP631
  · exact FacP13.primeP10564176761
  · exact FacP21.primeP589599211658017721

private theorem hprime_11449 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1051, 1), (2556235271, 1), (9031612063, 1), (121297345633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1051
  · exact FacP12.primeP2556235271
  · exact FacP13.primeP9031612063
  · exact FacP14.primeP121297345633

private theorem hprime_11450 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (38699, 1), (76035399671700573003971059591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP38699
  · exact FacP28.primeP76035399671700573003971059591

private theorem hprime_11451 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (729679, 1), (3204870131, 1), (96786771076046657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP729679
  · exact FacP12.primeP3204870131
  · exact FacP20.primeP96786771076046657

private theorem hprime_11452 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (101445769487617271428596035222521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP101445769487617271428596035222521

private theorem hprime_11453 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (53, 1), (63199, 1), (47066456224879589625593099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP2.primeP63199
  · exact FacP26.primeP47066456224879589625593099

private theorem hprime_11454 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5351, 1), (20201, 1), (575257, 1), (3817739, 1), (12390824612633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5351
  · exact FacP1.primeP20201
  · exact FacP5.primeP575257
  · exact FacP7.primeP3817739
  · exact FacP16.primeP12390824612633

private theorem hprime_11455 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (659, 1), (1553, 1), (32292999588297067886809013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP659
  · exact FacP0.primeP1553
  · exact FacP26.primeP32292999588297067886809013

private theorem hprime_11456 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (4013, 1), (2553655933085640849896282569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP4013
  · exact FacP27.primeP2553655933085640849896282569

private theorem hprime_11457 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (431, 1), (859, 1), (13381, 1), (34919151738533654531623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP0.primeP859
  · exact FacP1.primeP13381
  · exact FacP24.primeP34919151738533654531623

private theorem hprime_11458 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19286815431244679, 1), (152472026455657991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP19286815431244679
  · exact FacP20.primeP152472026455657991

private theorem hprime_11459 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (43, 1), (53, 1), (336785770218615532065009606571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP28.primeP336785770218615532065009606571

private theorem hprime_11460 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4583, 1), (641406720330999689756019686423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4583
  · exact FacP28.primeP641406720330999689756019686423

private theorem hprime_11461 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (166031, 1), (571117559006445826702790599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP4.primeP166031
  · exact FacP27.primeP571117559006445826702790599

private theorem hprime_11462 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (521231, 1), (49743193583, 1), (321161766022211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP5.primeP521231
  · exact FacP14.primeP49743193583
  · exact FacP18.primeP321161766022211

private theorem hprime_11463 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (774929, 1), (42253911247726527108396029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP774929
  · exact FacP26.primeP42253911247726527108396029

private theorem hprime_11464 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (324188771, 1), (9065562213157602069215029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP324188771
  · exact FacP26.primeP9065562213157602069215029

private theorem hprime_11465 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (257, 1), (72835983276572589453677457191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP257
  · exact FacP28.primeP72835983276572589453677457191

private theorem hprime_11466 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (107, 1), (149, 1), (797, 1), (59473, 1), (479441447, 1), (623922575893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP149
  · exact FacP0.primeP797
  · exact FacP2.primeP59473
  · exact FacP11.primeP479441447
  · exact FacP15.primeP623922575893

private theorem hprime_11467 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1223, 1), (65183, 1), (4459202989, 1), (8266314063225089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1223
  · exact FacP2.primeP65183
  · exact FacP12.primeP4459202989
  · exact FacP19.primeP8266314063225089

private theorem hprime_11468 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (48168734796165445889823454847599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP48168734796165445889823454847599

private theorem hprime_11469 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (31, 1), (53, 1), (167, 1), (100517, 1), (27810679880563486303057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP3.primeP100517
  · exact FacP24.primeP27810679880563486303057

private theorem hprime_11470 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4341778307, 1), (676520489878554207754187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP4341778307
  · exact FacP25.primeP676520489878554207754187

private theorem hprime_11471 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (617, 1), (1937017, 1), (1098211973, 1), (63286774541821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP617
  · exact FacP6.primeP1937017
  · exact FacP11.primeP1098211973
  · exact FacP17.primeP63286774541821

private theorem hprime_11472 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (89, 1), (250354927733, 1), (1107607093045179703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP14.primeP250354927733
  · exact FacP21.primeP1107607093045179703

private theorem hprime_11473 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (25439, 1), (115418162629823346464489319481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP25439
  · exact FacP28.primeP115418162629823346464489319481

private theorem hprime_11474 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (2273, 1), (106217, 1), (229447813836871242424093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2273
  · exact FacP3.primeP106217
  · exact FacP25.primeP229447813836871242424093

private theorem hprime_11475 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (569, 1), (68771, 1), (979949, 1), (1780446131781438923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP569
  · exact FacP3.primeP68771
  · exact FacP5.primeP979949
  · exact FacP21.primeP1780446131781438923

private theorem hprime_11476 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2934283329027376705913314142209889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2934283329027376705913314142209889

private theorem hprime_11477 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (2087, 1), (467477, 1), (4858562144081973272339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP619
  · exact FacP0.primeP2087
  · exact FacP5.primeP467477
  · exact FacP24.primeP4858562144081973272339

private theorem hprime_11478 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2933906105876511820578972832117009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2933906105876511820578972832117009

private theorem hprime_11479 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2087, 1), (21704603, 1), (512501779, 1), (18053920196183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2087
  · exact FacP8.primeP21704603
  · exact FacP11.primeP512501779
  · exact FacP17.primeP18053920196183

private theorem hprime_11480 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (59795707, 1), (49063131797180930609242537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP59795707
  · exact FacP26.primeP49063131797180930609242537

private theorem hprime_11481 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (6053, 1), (511211, 1), (32225642591, 1), (187380869359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP6053
  · exact FacP5.primeP511211
  · exact FacP13.primeP32225642591
  · exact FacP14.primeP187380869359

private theorem hprime_11482 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (76994947, 1), (209422987, 1), (181918085694228601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP76994947
  · exact FacP10.primeP209422987
  · exact FacP20.primeP181918085694228601

private theorem hprime_11483 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (29437, 1), (352511, 1), (913327, 1), (27013243, 1), (11457404017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP29437
  · exact FacP4.primeP352511
  · exact FacP5.primeP913327
  · exact FacP8.primeP27013243
  · exact FacP13.primeP11457404017

private theorem hprime_11484 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (127528336187894233819152674729143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP127528336187894233819152674729143

private theorem hprime_11485 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 2), (53, 1), (83, 1), (3089, 1), (3092907669771362118153659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP3089
  · exact FacP25.primeP3092907669771362118153659

private theorem hprime_11486 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (373, 1), (5573, 1), (16183, 1), (3396739, 1), (154997537, 1), (686643613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP373
  · exact FacP0.primeP5573
  · exact FacP1.primeP16183
  · exact FacP7.primeP3396739
  · exact FacP10.primeP154997537
  · exact FacP11.primeP686643613

private theorem hprime_11487 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1459, 1), (89724391, 1), (115610293, 1), (193792655280967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1459
  · exact FacP9.primeP89724391
  · exact FacP10.primeP115610293
  · exact FacP18.primeP193792655280967

private theorem hprime_11488 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (17419, 1), (1891666246380605222199477329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP1.primeP17419
  · exact FacP27.primeP1891666246380605222199477329

private theorem hprime_11489 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (64499, 1), (83208091, 1), (226997577588054593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP2.primeP64499
  · exact FacP9.primeP83208091
  · exact FacP20.primeP226997577588054593

private theorem hprime_11490 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (229, 1), (213237221, 1), (291973291, 1), (947749475243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP10.primeP213237221
  · exact FacP10.primeP291973291
  · exact FacP15.primeP947749475243

private theorem hprime_11491 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (28624157, 1), (6025392661203887483113061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP8.primeP28624157
  · exact FacP26.primeP6025392661203887483113061

private theorem hprime_11492 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (3767, 1), (2394500579, 1), (507040357321172093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP641
  · exact FacP0.primeP3767
  · exact FacP12.primeP2394500579
  · exact FacP21.primeP507040357321172093

private theorem hprime_11493 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (157, 1), (455406982517247297706820325397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP28.primeP455406982517247297706820325397

private theorem hprime_11494 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3901268704362781, 1), (411182002147641919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP3901268704362781
  · exact FacP21.primeP411182002147641919

private theorem hprime_11495 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (83, 1), (167, 1), (641, 1), (5566488077, 1), (884613509445401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP83
  · exact FacP0.primeP167
  · exact FacP0.primeP641
  · exact FacP12.primeP5566488077
  · exact FacP18.primeP884613509445401

private theorem hprime_11496 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 2), (53, 1), (691, 1), (10016509, 1), (209342769368179645447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP8.primeP10016509
  · exact FacP23.primeP209342769368179645447

private theorem hprime_11497 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7141073574169, 1), (410387374844521170461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP7141073574169
  · exact FacP23.primeP410387374844521170461

private theorem hprime_11498 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (313464862237, 1), (15872282021697916873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP15.primeP313464862237
  · exact FacP22.primeP15872282021697916873

private theorem hprime_11499 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (29, 1), (53, 1), (449, 1), (719, 1), (929843, 1), (14791883, 1), (66343929473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP0.primeP719
  · exact FacP5.primeP929843
  · exact FacP8.primeP14791883
  · exact FacP14.primeP66343929473

private theorem hprime_11500 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (307, 1), (59277310123198828587414502117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP28.primeP59277310123198828587414502117

private theorem hprime_11501 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (9213465800017, 1), (2917354764305696263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP16.primeP9213465800017
  · exact FacP21.primeP2917354764305696263

private theorem hprime_11502 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (41, 1), (53, 1), (113, 1), (137393, 1), (10387888517, 1), (34079979385591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP3.primeP137393
  · exact FacP13.primeP10387888517
  · exact FacP17.primeP34079979385591

private theorem hprime_11503 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7537, 1), (32701025962543, 1), (11885460527344879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7537
  · exact FacP17.primeP32701025962543
  · exact FacP19.primeP11885460527344879

private theorem hprime_11504 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2928957299783409981534690547682359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2928957299783409981534690547682359

private theorem hprime_11505 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2928344881065849177695694732421109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2928344881065849177695694732421109

private theorem hprime_11506 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (50449081596937, 1), (58038084087012951997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP50449081596937
  · exact FacP22.primeP58038084087012951997

private theorem hprime_11507 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (2161, 1), (93365710027, 1), (296156380693408913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2161
  · exact FacP14.primeP93365710027
  · exact FacP21.primeP296156380693408913

private theorem hprime_11508 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (106307, 1), (1174603, 1), (414369270791636576389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP3.primeP106307
  · exact FacP6.primeP1174603
  · exact FacP23.primeP414369270791636576389

private theorem hprime_11509 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (68084612177926620990996294274013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP68084612177926620990996294274013

private theorem hprime_11510 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1925919731, 1), (5345102891, 1), (9806278248421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP12.primeP1925919731
  · exact FacP12.primeP5345102891
  · exact FacP16.primeP9806278248421

private theorem hprime_11511 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (73709, 1), (2068144396177, 1), (1129546825150169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP3.primeP73709
  · exact FacP16.primeP2068144396177
  · exact FacP19.primeP1129546825150169

private theorem hprime_11512 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (21169, 1), (1039586489779877187310787717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP21169
  · exact FacP27.primeP1039586489779877187310787717

private theorem hprime_11513 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2926837661638452178753419549347509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2926837661638452178753419549347509

private theorem hprime_11514 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (102059, 1), (178523651, 1), (357753804241867799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP3.primeP102059
  · exact FacP10.primeP178523651
  · exact FacP21.primeP357753804241867799

private theorem hprime_11515 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (4322759245357646645953011171907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP29.primeP4322759245357646645953011171907

private theorem hprime_11516 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (277, 1), (593, 1), (10093, 1), (705013879, 1), (357655025422781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP593
  · exact FacP1.primeP10093
  · exact FacP11.primeP705013879
  · exact FacP18.primeP357655025422781

private theorem hprime_11517 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (2789, 1), (25585360750155855767832011591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP2789
  · exact FacP28.primeP25585360750155855767832011591

private theorem hprime_11518 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (44683, 1), (2257681246440762871611009187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP44683
  · exact FacP27.primeP2257681246440762871611009187

private theorem hprime_11519 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2339, 1), (3127158357707, 1), (399952919914613833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2339
  · exact FacP16.primeP3127158357707
  · exact FacP21.primeP399952919914613833

private theorem hprime_11520 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (114451, 1), (25555565481597254419593643339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP114451
  · exact FacP28.primeP25555565481597254419593643339

private theorem hprime_11521 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (89, 1), (2557, 1), (35594776482860260785052603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP2557
  · exact FacP26.primeP35594776482860260785052603

private theorem hprime_11522 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1223, 1), (10567951, 1), (4079585717, 1), (55457453334149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1223
  · exact FacP8.primeP10567951
  · exact FacP12.primeP4079585717
  · exact FacP17.primeP55457453334149

private theorem hprime_11523 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (13475249, 1), (981861378989849633491921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP8.primeP13475249
  · exact FacP25.primeP981861378989849633491921

private theorem hprime_11524 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (20323, 1), (3508856656339280660935215923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP1.primeP20323
  · exact FacP27.primeP3508856656339280660935215923

private theorem hprime_11525 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 2), (29, 1), (53, 1), (67, 1), (20849, 1), (2045317, 1), (14452387, 1), (355002239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP1.primeP20849
  · exact FacP6.primeP2045317
  · exact FacP8.primeP14452387
  · exact FacP10.primeP355002239

private theorem hprime_11526 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2966803871, 1), (16477865947, 1), (59796749643097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2966803871
  · exact FacP13.primeP16477865947
  · exact FacP17.primeP59796749643097

private theorem hprime_11527 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1456456327, 1), (2006942599145083687526557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1456456327
  · exact FacP25.primeP2006942599145083687526557

private theorem hprime_11528 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (322807, 1), (162769864486259626819065463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP4.primeP322807
  · exact FacP26.primeP162769864486259626819065463

private theorem hprime_11529 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (153813658288044136925789020647361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP153813658288044136925789020647361

private theorem hprime_11530 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (1592329, 1), (11399054803206719228841581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP6.primeP1592329
  · exact FacP26.primeP11399054803206719228841581

private theorem hprime_11531 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (150852431, 1), (667936612113265549823011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP10.primeP150852431
  · exact FacP25.primeP667936612113265549823011

private theorem hprime_11532 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (83880253, 1), (2048867912932583632690139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP9.primeP83880253
  · exact FacP25.primeP2048867912932583632690139

private theorem hprime_11533 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2138977645193, 1), (1365738043002536621713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP2138977645193
  · exact FacP23.primeP1365738043002536621713

private theorem hprime_11534 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4678319722059007, 1), (624399820644084677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP4678319722059007
  · exact FacP21.primeP624399820644084677

private theorem hprime_11535 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2920483350711087803493923627750959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2920483350711087803493923627750959

private theorem hprime_11536 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (4931, 1), (52544257, 1), (6228636961, 1), (19885617377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4931
  · exact FacP9.primeP52544257
  · exact FacP12.primeP6228636961
  · exact FacP13.primeP19885617377

private theorem hprime_11537 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1049, 1), (434311, 1), (3519985910305679184027631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1049
  · exact FacP5.primeP434311
  · exact FacP25.primeP3519985910305679184027631

private theorem hprime_11538 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (521, 1), (19471, 1), (12515607870014278740692873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP1.primeP19471
  · exact FacP26.primeP12515607870014278740692873

private theorem hprime_11539 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3271, 1), (3373, 1), (151681, 1), (35319971, 1), (49399479842183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3271
  · exact FacP0.primeP3373
  · exact FacP3.primeP151681
  · exact FacP9.primeP35319971
  · exact FacP17.primeP49399479842183

private theorem hprime_11540 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (661, 1), (232484890708997384644531862551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP28.primeP232484890708997384644531862551

private theorem hprime_11541 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (713318833, 1), (314858740883825238388091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP713318833
  · exact FacP25.primeP314858740883825238388091

private theorem hprime_11542 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3271, 1), (1036630109, 1), (860903496024677751781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3271
  · exact FacP11.primeP1036630109
  · exact FacP23.primeP860903496024677751781

private theorem hprime_11543 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7331, 1), (19081, 1), (20866975035183802019826719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7331
  · exact FacP1.primeP19081
  · exact FacP26.primeP20866975035183802019826719

private theorem hprime_11544 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3677, 1), (793745422363630367780857684267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3677
  · exact FacP28.primeP793745422363630367780857684267

private theorem hprime_11545 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2918319755415817975605503780935139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2918319755415817975605503780935139

private theorem hprime_11546 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (3659, 1), (65203, 1), (82076464016282868911083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP3659
  · exact FacP2.primeP65203
  · exact FacP24.primeP82076464016282868911083

private theorem hprime_11547 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (31, 1), (53, 1), (48794323, 1), (6674197619450226254177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP9.primeP48794323
  · exact FacP24.primeP6674197619450226254177

private theorem hprime_11548 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1603573683221533180616391751465859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1603573683221533180616391751465859

private theorem hprime_11549 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (58431697636043, 1), (1721628317661191087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP17.primeP58431697636043
  · exact FacP21.primeP1721628317661191087

private theorem hprime_11550 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (67, 1), (65353, 1), (88211, 1), (397497337528891718021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP2.primeP65353
  · exact FacP3.primeP88211
  · exact FacP23.primeP397497337528891718021

private theorem hprime_11551 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (619, 1), (51787, 1), (1332893, 1), (9753021294901803703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP619
  · exact FacP2.primeP51787
  · exact FacP6.primeP1332893
  · exact FacP22.primeP9753021294901803703

private theorem hprime_11552 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (50588467, 1), (3391629952173161055935681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP9.primeP50588467
  · exact FacP25.primeP3391629952173161055935681

private theorem hprime_11553 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (131, 1), (157, 1), (525439, 1), (1612786037, 1), (990218851201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP157
  · exact FacP5.primeP525439
  · exact FacP11.primeP1612786037
  · exact FacP15.primeP990218851201

private theorem hprime_11554 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (31167883, 1), (759789439, 1), (6481324092196463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP9.primeP31167883
  · exact FacP11.primeP759789439
  · exact FacP19.primeP6481324092196463

private theorem hprime_11555 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (323249, 1), (8856929, 1), (1540927062450738889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP4.primeP323249
  · exact FacP8.primeP8856929
  · exact FacP21.primeP1540927062450738889

private theorem hprime_11556 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (8563087956151, 1), (3533163732915570053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP8563087956151
  · exact FacP21.primeP3533163732915570053

private theorem hprime_11557 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (109, 1), (2137, 1), (150810566884953079112169101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP109
  · exact FacP0.primeP2137
  · exact FacP26.primeP150810566884953079112169101

private theorem hprime_11558 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2915639890867044219943219691583209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2915639890867044219943219691583209

private theorem hprime_11559 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (347, 1), (467, 1), (811, 1), (2304103, 1), (19527868855826519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP0.primeP467
  · exact FacP0.primeP811
  · exact FacP6.primeP2304103
  · exact FacP20.primeP19527868855826519

private theorem hprime_11560 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5328084347049899, 1), (547097545188789911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP5328084347049899
  · exact FacP21.primeP547097545188789911

private theorem hprime_11561 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (94022576750371535925334956136639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP94022576750371535925334956136639

private theorem hprime_11562 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (30313, 1), (96148810430916656594832905803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP30313
  · exact FacP28.primeP96148810430916656594832905803

private theorem hprime_11563 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5021, 1), (580436349532890202168053539479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5021
  · exact FacP28.primeP580436349532890202168053539479

private theorem hprime_11564 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (167, 1), (2487601, 1), (539614073791269764296279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP6.primeP2487601
  · exact FacP25.primeP539614073791269764296279

private theorem hprime_11565 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (41, 1), (53, 1), (971, 1), (213405494971738882631866643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP971
  · exact FacP26.primeP213405494971738882631866643

private theorem hprime_11566 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (16737155483, 1), (6003273625838176441027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP13.primeP16737155483
  · exact FacP24.primeP6003273625838176441027

private theorem hprime_11567 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (126681132240973501831906913188483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP126681132240973501831906913188483

private theorem hprime_11568 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1307, 1), (2393, 1), (931492713741887765828152739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1307
  · exact FacP0.primeP2393
  · exact FacP27.primeP931492713741887765828152739

private theorem hprime_11569 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (937, 1), (13219, 1), (29669, 1), (7926465925154110898477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP937
  · exact FacP1.primeP13219
  · exact FacP2.primeP29669
  · exact FacP24.primeP7926465925154110898477

private theorem hprime_11570 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (83, 1), (94332307, 1), (21883975744360529781017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP9.primeP94332307
  · exact FacP24.primeP21883975744360529781017

private theorem hprime_11571 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3441315489019, 1), (846399104498950564711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP3441315489019
  · exact FacP23.primeP846399104498950564711

private theorem hprime_11572 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16603, 1), (17443, 1), (10057381649942472482561891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16603
  · exact FacP1.primeP17443
  · exact FacP26.primeP10057381649942472482561891

private theorem hprime_11573 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (86381, 1), (363757, 1), (419956681, 1), (7609243928173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP3.primeP86381
  · exact FacP4.primeP363757
  · exact FacP11.primeP419956681
  · exact FacP16.primeP7609243928173

private theorem hprime_11574 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 2), (53, 1), (3029710660412561280215831542019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP3029710660412561280215831542019

private theorem hprime_11575 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (175162439, 1), (55220845314023738647901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP10.primeP175162439
  · exact FacP24.primeP55220845314023738647901

private theorem hprime_11576 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (367, 1), (417445492068661473111772360433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP28.primeP417445492068661473111772360433

private theorem hprime_11577 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (109, 1), (462277339, 1), (4443292887294261105803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP11.primeP462277339
  · exact FacP24.primeP4443292887294261105803

private theorem hprime_11578 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1291223, 1), (7540242359393, 1), (298915744913651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1291223
  · exact FacP16.primeP7540242359393
  · exact FacP18.primeP298915744913651

private theorem hprime_11579 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (72733, 1), (40010023698497262634475501983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP72733
  · exact FacP28.primeP40010023698497262634475501983

private theorem hprime_11580 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3868427, 1), (9940451, 1), (75672623411400799717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3868427
  · exact FacP8.primeP9940451
  · exact FacP22.primeP75672623411400799717

private theorem hprime_11581 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (50101, 1), (120779, 1), (6671747, 1), (17501663, 1), (95759977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP2.primeP50101
  · exact FacP3.primeP120779
  · exact FacP7.primeP6671747
  · exact FacP8.primeP17501663
  · exact FacP9.primeP95759977

private theorem hprime_11582 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (157, 1), (26251, 1), (547215769, 1), (11834708503243097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP157
  · exact FacP1.primeP26251
  · exact FacP11.primeP547215769
  · exact FacP19.primeP11834708503243097

private theorem hprime_11583 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (8831, 1), (440543, 1), (24119328026208065797943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP8831
  · exact FacP5.primeP440543
  · exact FacP24.primeP24119328026208065797943

private theorem hprime_11584 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (75133, 1), (5598109063, 1), (9232410491737079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP3.primeP75133
  · exact FacP12.primeP5598109063
  · exact FacP19.primeP9232410491737079

private theorem hprime_11585 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (9473787156664670364814489600277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP29.primeP9473787156664670364814489600277

private theorem hprime_11586 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (61, 1), (926309, 1), (249803311, 1), (1549117596623497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP5.primeP926309
  · exact FacP10.primeP249803311
  · exact FacP19.primeP1549117596623497

private theorem hprime_11587 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (4283, 1), (133669, 1), (957331, 1), (31768702230179891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP4283
  · exact FacP3.primeP133669
  · exact FacP5.primeP957331
  · exact FacP20.primeP31768702230179891

private theorem hprime_11588 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (89, 2), (1979, 1), (8609, 1), (1179281, 1), (3290473, 1), (61013543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP1979
  · exact FacP0.primeP8609
  · exact FacP6.primeP1179281
  · exact FacP7.primeP3290473
  · exact FacP9.primeP61013543

private theorem hprime_11589 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (606422333798899, 1), (4794458752940235311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP606422333798899
  · exact FacP22.primeP4794458752940235311

private theorem hprime_11590 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1399883, 1), (122162821875521835265509649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP6.primeP1399883
  · exact FacP26.primeP122162821875521835265509649

private theorem hprime_11591 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3639403, 1), (444949451, 1), (1795017861367381663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3639403
  · exact FacP11.primeP444949451
  · exact FacP21.primeP1795017861367381663

private theorem hprime_11592 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (8167, 1), (4202117, 1), (8192641, 1), (9538759, 1), (154821047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8167
  · exact FacP7.primeP4202117
  · exact FacP7.primeP8192641
  · exact FacP8.primeP9538759
  · exact FacP10.primeP154821047

private theorem hprime_11593 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3473773, 1), (836625362343164809797043933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3473773
  · exact FacP27.primeP836625362343164809797043933

private theorem hprime_11594 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (67, 1), (1885857112754117704932277970879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP28.primeP1885857112754117704932277970879

private theorem hprime_11595 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (7666958648693081357481527219471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP29.primeP7666958648693081357481527219471

private theorem hprime_11596 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (1069, 1), (9249839, 1), (779462228999768860387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1069
  · exact FacP8.primeP9249839
  · exact FacP23.primeP779462228999768860387

private theorem hprime_11597 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (864679, 1), (1853966261963484825182961841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP864679
  · exact FacP27.primeP1853966261963484825182961841

private theorem hprime_11598 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (883, 1), (37740503, 1), (29852926897, 1), (171805500539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP883
  · exact FacP9.primeP37740503
  · exact FacP13.primeP29852926897
  · exact FacP14.primeP171805500539

private theorem hprime_11599 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (106243301, 1), (27340059375756111264333539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP106243301
  · exact FacP26.primeP27340059375756111264333539

def facTablePart_28 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 2521218845329, Q := 2335153067520, lo := 615300, hi := 1230596, k := 13850537811565, N0 := 72628204073684393839867368420354630035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (3025793, 1), (43276386329677068023252231, 1)], hprime := hprime_11200, heq := rfl },
  { C := 3380195, D := 1824768, P := 2521178853437, Q := 2335116026880, lo := 615324, hi := 1230644, k := 13849782047465, N0 := 72625900011883715295054167188982803735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (5113155097013828777786558760001, 1)], hprime := hprime_11201, heq := rfl },
  { C := 3380195, D := 1824768, P := 2521118865599, Q := 2335060465920, lo := 615359, hi := 1230716, k := 13848648401315, N0 := 72622443987709600922484259358113480285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1019, 1), (3347, 1), (4057, 1), (78137, 1), (2785428129228722207, 1)], hprime := hprime_11202, heq := rfl },
  { C := 3380195, D := 1824768, P := 2521058877761, Q := 2335004904960, lo := 615395, hi := 1230787, k := 13847514755165, N0 := 72618988045767770683494224346670256035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (165457, 1), (1051571, 1), (13230827, 1), (1308133866227761, 1)], hprime := hprime_11203, heq := rfl },
  { C := 3380195, D := 1824768, P := 2520998889923, Q := 2334949344000, lo := 615431, hi := 1230858, k := 13846381109015, N0 := 72615532186058224578084062154653130985, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (953, 1), (2029, 1), (178621, 1), (1874723, 1), (113426316836249, 1)], hprime := hprime_11204, heq := rfl },
  { C := 3380195, D := 1824768, P := 2520918906139, Q := 2334875262720, lo := 615478, hi := 1230954, k := 13844869580815, N0 := 72610924501029049534216981395515340785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (252095442406019, 1), (11943997556753751961, 1)], hprime := hprime_11205, heq := rfl },
  { C := 3380195, D := 1824768, P := 2520878914247, Q := 2334838222080, lo := 615502, hi := 1231001, k := 13844113816715, N0 := 72608620713335984768003356228897178485, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (526944838139, 1), (62790562512378540911, 1)], hprime := hprime_11206, heq := rfl },
  { C := 3380195, D := 1824768, P := 2520498991273, Q := 2334486336000, lo := 615729, hi := 1231455, k := 13836934057765, N0 := 72586736553067501116661097976636502235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (149, 1), (5659, 1), (24631, 1), (1035706099, 1), (4825334968079, 1)], hprime := hprime_11207, heq := rfl },
  { C := 3380195, D := 1824768, P := 2520279035867, Q := 2334282612480, lo := 615860, hi := 1231717, k := 13832777355215, N0 := 72574068283661833732392195765683367985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1277, 1), (2356694593420291595215895504807, 1)], hprime := hprime_11208, heq := rfl },
  { C := 3380195, D := 1824768, P := 2519859121001, Q := 2333893685760, lo := 616111, hi := 1232219, k := 13824841832165, N0 := 72549886475710833955466816197286603035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (616769, 1), (692192833, 1), (25078035663269857, 1)], hprime := hprime_11209, heq := rfl },
  { C := 3380195, D := 1824768, P := 2519779137217, Q := 2333819604480, lo := 616159, hi := 1232314, k := 13823330303965, N0 := 72545280873899523628956513530276659235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (13996388849029, 1), (385878610026224113, 1)], hprime := hprime_11210, heq := rfl },
  { C := 3380195, D := 1824768, P := 2519659161541, Q := 2333708482560, lo := 616230, hi := 1232458, k := 13821063011665, N0 := 72538372745290171917790635594515407535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (601, 1), (32503, 1), (76781, 1), (3639797813425519313, 1)], hprime := hprime_11211, heq := rfl },
  { C := 3380195, D := 1824768, P := 2519619169649, Q := 2333671441920, lo := 616254, hi := 1232506, k := 13820307247565, N0 := 72536070108849085021695229899862634035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (751567, 1), (1756919, 1), (325423771471528539119, 1)], hprime := hprime_11212, heq := rfl },
  { C := 3380195, D := 1824768, P := 2519499193973, Q := 2333560320000, lo := 616326, hi := 1232649, k := 13818039955265, N0 := 72529162418811915356288673667707244735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (3089, 1), (70183, 1), (78080521, 1), (353235929583469, 1)], hprime := hprime_11213, heq := rfl },
  { C := 3380195, D := 1824768, P := 2519319230459, Q := 2333393637120, lo := 616434, hi := 1232865, k := 13814639016815, N0 := 72518801500498291860027885465169904785, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (2060716037, 1), (3621096967441790006069, 1)], hprime := hprime_11214, heq := rfl },
  { C := 3380195, D := 1824768, P := 2519199254783, Q := 2333282515200, lo := 616506, hi := 1233008, k := 13812371724515, N0 := 72511894632783963530420057427275507485, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (197, 1), (5791, 1), (20533, 1), (334973, 1), (7820669002594477, 1)], hprime := hprime_11215, heq := rfl },
  { C := 3380195, D := 1824768, P := 2519179258837, Q := 2333263994880, lo := 616518, hi := 1233032, k := 13811993842465, N0 := 72510743520144130416322036628514368735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1069, 1), (2812790502018183855008829365081, 1)], hprime := hprime_11216, heq := rfl },
  { C := 3380195, D := 1824768, P := 1841736604303, Q := 1705814073600, lo := 6165454, hi := 12330904, k := 1009727870515, N0 := 38755970791626580060649147137967745485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (191, 1), (1202042841390816971987075366647, 1)], hprime := hprime_11217, heq := rfl },
  { C := 3380195, D := 1824768, P := 2518959303431, Q := 2333060271360, lo := 616649, hi := 1233296, k := 13807837139915, N0 := 72498081884142716474162875184599903285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (241, 1), (281, 1), (12642857, 1), (3702078749, 1), (15548739023, 1)], hprime := hprime_11218, heq := rfl },
  { C := 3380195, D := 1824768, P := 2518899315593, Q := 2333004710400, lo := 616685, hi := 1233368, k := 13806703493765, N0 := 72494628902563115044048261672496250235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (9307135623045034473494621254643, 1)], hprime := hprime_11219, heq := rfl },
  { C := 3380195, D := 1824768, P := 2518879319647, Q := 2332986190080, lo := 616697, hi := 1233392, k := 13806325611715, N0 := 72493477926977088819250028906111943485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3967, 1), (50383, 1), (15040609839279379418985599, 1)], hprime := hprime_11220, heq := rfl },
  { C := 3380195, D := 1824768, P := 2518659364241, Q := 2332782466560, lo := 616829, hi := 1233655, k := 13802168909165, N0 := 72480817798567550659388535818342630035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3313, 1), (152584967379907, 1), (5945695086799099, 1)], hprime := hprime_11221, heq := rfl },
  { C := 3380195, D := 1824768, P := 2518519392619, Q := 2332652824320, lo := 616913, hi := 1233823, k := 13799523734815, N0 := 72472761928842015310899422680290306785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (557, 1), (283974112002346998755077127773, 1)], hprime := hprime_11222, heq := rfl },
  { C := 3380195, D := 1824768, P := 2518459404781, Q := 2332597263360, lo := 616949, hi := 1233895, k := 13798390088665, N0 := 72469309550299164193703876510644714535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (1981361, 1), (3913935731389, 1), (16848518570327, 1)], hprime := hprime_11223, heq := rfl },
  { C := 3380195, D := 1824768, P := 2518419412889, Q := 2332560222720, lo := 616973, hi := 1233943, k := 13797634324565, N0 := 72467008010288532412006775075006597035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (1877, 1), (760147, 1), (1346805979, 1), (5645551860017, 1)], hprime := hprime_11224, heq := rfl },
  { C := 3380195, D := 1824768, P := 2518359425051, Q := 2332504661760, lo := 617009, hi := 1234015, k := 13796500678415, N0 := 72463555768799488184111016937737836785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (15209542319, 1), (28223975670433927979123, 1)], hprime := hprime_11225, heq := rfl },
  { C := 3380195, D := 1824768, P := 2518279441267, Q := 2332430580480, lo := 617057, hi := 1234111, k := 13794989150215, N0 := 72458952908064315643596474918264532985, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (107, 1), (52974229879, 1), (3136675945771773127, 1)], hprime := hprime_11226, heq := rfl },
  { C := 3380195, D := 1824768, P := 2518099477753, Q := 2332263897600, lo := 617165, hi := 1234327, k := 13791588211765, N0 := 72448597005920024295707928700719244235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (9660115617745359260684558609599, 1)], hprime := hprime_11227, heq := rfl },
  { C := 3380195, D := 1824768, P := 2518059485861, Q := 2332226856960, lo := 617189, hi := 1234375, k := 13790832447665, N0 := 72446295794838529048330318542785523535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (599, 1), (911, 1), (5505334596401849863776510781, 1)], hprime := hprime_11228, heq := rfl },
  { C := 3380195, D := 1824768, P := 2517919514239, Q := 2332097214720, lo := 617273, hi := 1234544, k := 13788187273315, N0 := 72438241843866290150038237858008848285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 3), (12109, 1), (21713, 1), (140249972911191001007, 1)], hprime := hprime_11229, heq := rfl },
  { C := 3380195, D := 1824768, P := 2517819534509, Q := 2332004613120, lo := 617333, hi := 1234664, k := 13786297863065, N0 := 72432489295850876144143470576493458535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4481, 1), (46863389, 1), (98531968127, 1), (145164476063, 1)], hprime := hprime_11230, heq := rfl },
  { C := 3380195, D := 1824768, P := 2517799538563, Q := 2331986092800, lo := 617345, hi := 1234688, k := 13785919981015, N0 := 72431338813658554720824474726665746985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (397, 1), (2457563, 1), (233353873, 1), (1884651378713659, 1)], hprime := hprime_11231, heq := rfl },
  { C := 3380195, D := 1824768, P := 76743990937, Q := 71080289280, lo := 617390, hi := 1234777, k := 420172481365, N0 := 67293477816224372767869107167345835, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (181, 1), (12862133, 1), (2762117631932640071203, 1)], hprime := hprime_11232, heq := rfl },
  { C := 3380195, D := 1824768, P := 2517579583157, Q := 2331782369280, lo := 617478, hi := 1234952, k := 13781763278465, N0 := 72418684112579769377234587721018980735, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (9176207, 1), (7610824462010063409916289, 1)], hprime := hprime_11233, heq := rfl },
  { C := 3380195, D := 1824768, P := 2517399619643, Q := 2331615686400, lo := 617586, hi := 1235169, k := 13778362340015, N0 := 72408331088565422704641590183387163985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (51307969, 1), (221727226529, 1), (263935266174539, 1)], hprime := hprime_11234, heq := rfl },
  { C := 3380195, D := 1824768, P := 2517379623697, Q := 2331597166080, lo := 617598, hi := 1235193, k := 13777984457965, N0 := 72407180798248430926342297578887017235, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (167, 1), (1789, 1), (20717209, 1), (212375011, 1), (17174387509, 1)], hprime := hprime_11235, heq := rfl },
  { C := 3380195, D := 1824768, P := 2517099680453, Q := 2331337881600, lo := 617766, hi := 1235530, k := 13772694109265, N0 := 72391077693187194255250717342522786735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (4931, 1), (18033088279, 1), (4822748609921768423, 1)], hprime := hprime_11236, heq := rfl },
  { C := 3380195, D := 1824768, P := 1841616628627, Q := 1705702951680, lo := 6178926, hi := 12357850, k := 1007460578215, N0 := 38750921606032352056088225148605008985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (28793409020370419, 1), (55808671295092081, 1)], hprime := hprime_11237, heq := rfl },
  { C := 3380195, D := 1824768, P := 2516859729101, Q := 2331115637760, lo := 617911, hi := 1235819, k := 13768159524665, N0 := 72377276457065725900175729819501070535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (31845372447143, 1), (104602929349589663, 1)], hprime := hprime_11238, heq := rfl },
  { C := 3380195, D := 1824768, P := 2516559789911, Q := 2330837832960, lo := 618092, hi := 1236181, k := 13762491293915, N0 := 72360026762140283461879133852811157285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5113, 1), (41959, 1), (189668471, 1), (73742080699075487, 1)], hprime := hprime_11239, heq := rfl },
  { C := 3380195, D := 1824768, P := 2516499802073, Q := 2330782272000, lo := 618128, hi := 1236253, k := 13761357647765, N0 := 72356577069852047374959433117751472235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1439, 1), (42463, 1), (619160533, 1), (79307820401868869, 1)], hprime := hprime_11240, heq := rfl },
  { C := 3380195, D := 1824768, P := 2516259850721, Q := 2330560028160, lo := 618273, hi := 1236543, k := 13756823063165, N0 := 72342779123021944363079358371773724035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (3331, 1), (17431243, 1), (1054408388689842449377, 1)], hprime := hprime_11241, heq := rfl },
  { C := 3380195, D := 1824768, P := 2516119879099, Q := 2330430385920, lo := 618357, hi := 1236712, k := 13754177888815, N0 := 72334730928309594815378375046823992785, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (67, 1), (5082593, 1), (40591933043372684217217, 1)], hprime := hprime_11242, heq := rfl },
  { C := 3380195, D := 1824768, P := 2516019899369, Q := 2330337784320, lo := 618418, hi := 1236832, k := 13752288478565, N0 := 72328982491908387488477248736613563035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2039, 1), (8831, 1), (12497, 1), (3528388499, 1), (3777598620667, 1)], hprime := hprime_11243, heq := rfl },
  { C := 3380195, D := 1824768, P := 2515879927747, Q := 2330208142080, lo := 618502, hi := 1237002, k := 13749643304215, N0 := 72320935064697356520855078392974090985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (26573321, 1), (112857631760861489373096859, 1)], hprime := hprime_11244, heq := rfl },
  { C := 3380195, D := 1824768, P := 2515719960179, Q := 2330059979520, lo := 618599, hi := 1237195, k := 13746620247815, N0 := 72311738553242834400771750129750593785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16837091387, 1), (178096123999905161427257, 1)], hprime := hprime_11245, heq := rfl },
  { C := 3380195, D := 1824768, P := 2515699964233, Q := 2330041459200, lo := 618611, hi := 1237219, k := 13746242365765, N0 := 72310589030427161202551270506560706235, pe := [(5, 1), (7, 2), (13, 1), (23, 2), (53, 1), (1693, 1), (1777, 1), (961739, 1), (16892299, 1), (16568017603, 1)], hprime := hprime_11246, heq := rfl },
  { C := 3380195, D := 1824768, P := 2515599984503, Q := 2329948857600, lo := 618671, hi := 1237340, k := 13744352955515, N0 := 72304841553402602100748660422988100485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (14831, 1), (224879561554960539411008131, 1)], hprime := hprime_11247, heq := rfl },
  { C := 3380195, D := 1824768, P := 2515579988557, Q := 2329930337280, lo := 618684, hi := 1237364, k := 13743975073465, N0 := 72303692085408451658248096012748945735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2304300629855083, 1), (1301170084300546583, 1)], hprime := hprime_11248, heq := rfl },
  { C := 3380195, D := 1824768, P := 2515160073691, Q := 2329541410560, lo := 618938, hi := 1237872, k := 13736039550415, N0 := 72279555368159918460952979096329908785, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (131, 1), (133808300780603, 1), (773716005579703, 1)], hprime := hprime_11249, heq := rfl },
  { C := 3380195, D := 1824768, P := 2515100085853, Q := 2329485849600, lo := 618974, hi := 1237945, k := 13734905904265, N0 := 72276107594624978824230310814545871735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (157744377477710922060369306752831, 1)], hprime := hprime_11250, heq := rfl },
  { C := 3380195, D := 1824768, P := 1841516648897, Q := 1705610350080, lo := 6190200, hi := 12380397, k := 1005571167965, N0 := 38746714202635808016003734883493587235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (116816699, 1), (562855452787, 1), (24436882777553, 1)], hprime := hprime_11251, heq := rfl },
  { C := 3380195, D := 1824768, P := 2514920122339, Q := 2329319166720, lo := 619083, hi := 1238163, k := 13731504965815, N0 := 72265764767413864715541542885750355785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (691, 1), (54714833, 1), (144375229, 1), (4858375542389, 1)], hprime := hprime_11252, heq := rfl },
  { C := 3380195, D := 1824768, P := 2514880130447, Q := 2329282126080, lo := 619107, hi := 1238211, k := 13730749201715, N0 := 72263466461873075521319439014205473485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (587, 1), (164676538441138500012765896387, 1)], hprime := hprime_11253, heq := rfl },
  { C := 3380195, D := 1824768, P := 2514820142609, Q := 2329226565120, lo := 619144, hi := 1238284, k := 13729615555565, N0 := 72260019072088795174636177223076566035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (3557, 1), (49553920418248141461631296061, 1)], hprime := hprime_11254, heq := rfl },
  { C := 3380195, D := 1824768, P := 2514760154771, Q := 2329171004160, lo := 619180, hi := 1238357, k := 13728481909415, N0 := 72256571764536798961532788251373757785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12553, 1), (68144990497, 1), (3502745808835541899, 1)], hprime := hprime_11255, heq := rfl },
  { C := 3380195, D := 1824768, P := 2514680170987, Q := 2329096922880, lo := 619228, hi := 1238454, k := 13726970381215, N0 := 72251975482384357107408071785988389985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (2196749, 1), (84629579, 1), (264198292710022169, 1)], hprime := hprime_11256, heq := rfl },
  { C := 3380195, D := 1824768, P := 1841496652951, Q := 1705591829760, lo := 6192460, hi := 12384917, k := 1005193285915, N0 := 38745872749367260585846794436946669285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (10918129, 1), (49284743, 1), (157153429567497163, 1)], hprime := hprime_11257, heq := rfl },
  { C := 3380195, D := 1824768, P := 2514620183149, Q := 2329041361920, lo := 619265, hi := 1238527, k := 13725836735065, N0 := 72248528366707690539324386059613146535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11257, 1), (236468971, 1), (1125498476528015284847, 1)], hprime := hprime_11258, heq := rfl },
  { C := 3380195, D := 1824768, P := 2514500207473, Q := 2328930240000, lo := 619338, hi := 1238672, k := 13723569442765, N0 := 72241634382051209803896633065140957235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1061, 1), (34301, 1), (82314838634159575175828849, 1)], hprime := hprime_11259, heq := rfl },
  { C := 3380195, D := 1824768, P := 2514400227743, Q := 2328837638400, lo := 619398, hi := 1238793, k := 13721680032515, N0 := 72235889646102788488089783629104991485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (194197, 1), (48095659369, 1), (390637743726863, 1)], hprime := hprime_11260, heq := rfl },
  { C := 3380195, D := 1824768, P := 2514320243959, Q := 2328763557120, lo := 619447, hi := 1238890, k := 13720168504315, N0 := 72231294021808619702604049719128417285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (83, 1), (1361, 1), (8205184891, 1), (140503034445206401, 1)], hprime := hprime_11261, heq := rfl },
  { C := 3380195, D := 1824768, P := 2514260256121, Q := 2328707996160, lo := 619483, hi := 1238963, k := 13719034858165, N0 := 72227847399525657935999600909309769035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (37571, 1), (2571597276852304262314892509, 1)], hprime := hprime_11262, heq := rfl },
  { C := 3380195, D := 1824768, P := 2514220264229, Q := 2328670955520, lo := 619507, hi := 1239012, k := 13718279094065, N0 := 72225549697021619054696564380222947535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (527124469, 1), (5681858488906248445704961, 1)], hprime := hprime_11263, heq := rfl },
  { C := 3380195, D := 1824768, P := 2514160276391, Q := 2328615394560, lo := 619544, hi := 1239085, k := 13717145447915, N0 := 72222103211792464177391903602781131285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3329, 1), (16257847, 1), (7905111463961539032599, 1)], hprime := hprime_11264, heq := rfl },
  { C := 3380195, D := 1824768, P := 2513920325039, Q := 2328393150720, lo := 619690, hi := 1239376, k := 13712610863315, N0 := 72208318093198686003971988687274858285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (191, 1), (16827536801, 1), (6169771776649519399, 1)], hprime := hprime_11265, heq := rfl },
  { C := 3380195, D := 1824768, P := 2513860337201, Q := 2328337589760, lo := 619726, hi := 1239449, k := 13711477217165, N0 := 72204872019130951794566692006963538035, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (29, 1), (53, 1), (345310711296758924296603952479, 1)], hprime := hprime_11266, heq := rfl },
  { C := 3380195, D := 1824768, P := 2513800349363, Q := 2328282028800, lo := 619762, hi := 1239522, k := 13710343571015, N0 := 72201426027295501718741268146078316985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (449, 1), (36299, 1), (7889551, 1), (1369671117739054967, 1)], hprime := hprime_11267, heq := rfl },
  { C := 3380195, D := 1824768, P := 2513780353417, Q := 2328263508480, lo := 619775, hi := 1239546, k := 13709965688965, N0 := 72200277381624192612039431930100154235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (170907518603719, 1), (17518238353951216031, 1)], hprime := hprime_11268, heq := rfl },
  { C := 3380195, D := 1824768, P := 2513660377741, Q := 2328152386560, lo := 619848, hi := 1239692, k := 13707698396665, N0 := 72193385699471667616848117879558742535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (7853, 1), (454373071721661327397189127, 1)], hprime := hprime_11269, heq := rfl },
  { C := 3380195, D := 1824768, P := 1841436665113, Q := 1705536268800, lo := 6199250, hi := 12398497, k := 1004059639765, N0 := 38743348444383141051095888310256648235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (648671, 1), (167417923, 1), (14793926409494038333, 1)], hprime := hprime_11270, heq := rfl },
  { C := 3380195, D := 1824768, P := 2513420426389, Q := 2327930142720, lo := 619993, hi := 1239984, k := 13703163812065, N0 := 72179603321954027229423963611589109535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2594131, 1), (373755211, 1), (3087081283645800149, 1)], hprime := hprime_11271, heq := rfl },
  { C := 3380195, D := 1824768, P := 2513360438551, Q := 2327874581760, lo := 620030, hi := 1240057, k := 13702030165915, N0 := 72176157933155327466517607093161949285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (4028261726666683082689390540513, 1)], hprime := hprime_11272, heq := rfl },
  { C := 3380195, D := 1824768, P := 2513080495307, Q := 2327615297280, lo := 620200, hi := 1240398, k := 13696739817215, N0 := 72160080539388263228066261730691401985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1873, 1), (1131479, 1), (6731639, 1), (13130699, 1), (1228778069, 1)], hprime := hprime_11273, heq := rfl },
  { C := 3380195, D := 1824768, P := 2513020507469, Q := 2327559736320, lo := 620237, hi := 1240471, k := 13695606171065, N0 := 72156635616572506888779184522345470535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (387642701, 1), (248997911539888157263439, 1)], hprime := hprime_11274, heq := rfl },
  { C := 3380195, D := 1824768, P := 2512960519631, Q := 2327504175360, lo := 620273, hi := 1240544, k := 13694472524915, N0 := 72153190775989034683071980133425638285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (641, 1), (5689, 1), (13859, 1), (22937940004136933929, 1)], hprime := hprime_11275, heq := rfl },
  { C := 3380195, D := 1824768, P := 2512720568279, Q := 2327281931520, lo := 620420, hi := 1240836, k := 13689937940315, N0 := 72139412235977987196041890772007301285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (82963, 1), (3466496084917, 1), (20845370835571, 1)], hprime := hprime_11276, heq := rfl },
  { C := 3380195, D := 1824768, P := 2512460620981, Q := 2327041167360, lo := 620578, hi := 1241153, k := 13685025473665, N0 := 72124486969048927052506997647886449535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (57021437812277, 1), (52451426829627238417, 1)], hprime := hprime_11277, heq := rfl },
  { C := 3380195, D := 1824768, P := 2512400633143, Q := 2326985606400, lo := 620615, hi := 1241226, k := 13683891827515, N0 := 72121042895966773426878606240276876485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (131, 1), (227, 1), (47648252484947, 1), (68087738231371, 1)], hprime := hprime_11278, heq := rfl },
  { C := 3380195, D := 1824768, P := 2512360641251, Q := 2326948565760, lo := 620639, hi := 1241275, k := 13683136063415, N0 := 72118746892929939972892941312662771785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (4417456047045005604477862954967, 1)], hprime := hprime_11279, heq := rfl },
  { C := 3380195, D := 1824768, P := 2512120689899, Q := 2326726321920, lo := 620786, hi := 1241568, k := 13678601478815, N0 := 72104971642210257829057764728288402785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3547, 1), (29068241371737504743267336693, 1)], hprime := hprime_11280, heq := rfl },
  { C := 3380195, D := 1824768, P := 2512100693953, Q := 2326707801600, lo := 620798, hi := 1241593, k := 13678223596765, N0 := 72103823764040267302434741493620499235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (67, 1), (940501, 1), (143104859, 1), (19504448032166189, 1)], hprime := hprime_11281, heq := rfl },
  { C := 3380195, D := 1824768, P := 2512060702061, Q := 2326670760960, lo := 620822, hi := 1241641, k := 13677467832665, N0 := 72101528035111047627048652630760058535, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (593227, 1), (31111057, 1), (135875539, 1), (8964552313, 1)], hprime := hprime_11282, heq := rfl },
  { C := 3380195, D := 1824768, P := 2511820750709, Q := 2326448517120, lo := 620969, hi := 1241935, k := 13672933248065, N0 := 72087754429037048154810932434907673535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16369, 1), (206951, 1), (79368433, 1), (11118257984314067, 1)], hprime := hprime_11283, heq := rfl },
  { C := 3380195, D := 1824768, P := 2511800754763, Q := 2326429996800, lo := 620981, hi := 1241959, k := 13672555366015, N0 := 72086606687920864517487697232616601985, pe := [(5, 1), (7, 1), (13, 1), (29, 2), (53, 1), (9137, 1), (389016207496617986524702867, 1)], hprime := hprime_11284, heq := rfl },
  { C := 3380195, D := 1824768, P := 2511700775033, Q := 2326337395200, lo := 621042, hi := 1242081, k := 13670665955765, N0 := 72080868119393753220171309253538076235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (47722760633, 1), (62633572503129292516433, 1)], hprime := hprime_11285, heq := rfl },
  { C := 3380195, D := 1824768, P := 2511680779087, Q := 2326318874880, lo := 621054, hi := 1242106, k := 13670288073715, N0 := 72079720433099092338567989264197737485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (13682269, 1), (11497782837120488568441449, 1)], hprime := hprime_11286, heq := rfl },
  { C := 3380195, D := 1824768, P := 2511520811519, Q := 2326170712320, lo := 621152, hi := 1242301, k := 13667265017315, N0 := 72070539271670941820060920627179424285, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (147787, 1), (843063530501, 1), (141934268779553, 1)], hprime := hprime_11287, heq := rfl },
  { C := 3380195, D := 1824768, P := 2511500815573, Q := 2326152192000, lo := 621164, hi := 1242326, k := 13666887135265, N0 := 72069391667608565072037473457265184735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (9001, 1), (15443, 1), (22637, 1), (38189, 1), (3552924343681873, 1)], hprime := hprime_11288, heq := rfl },
  { C := 3380195, D := 1824768, P := 2511460823681, Q := 2326115151360, lo := 621189, hi := 1242375, k := 13666131371165, N0 := 72067096486894572953850536723912072035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7457, 1), (400761151477578217144112452337, 1)], hprime := hprime_11289, heq := rfl },
  { C := 3380195, D := 1824768, P := 2511400835843, Q := 2326059590400, lo := 621226, hi := 1242448, k := 13664997725015, N0 := 72063653784350488221220025640070818985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (597660067079, 1), (22026673551797568583, 1)], hprime := hprime_11290, heq := rfl },
  { C := 3380195, D := 1824768, P := 2511280860167, Q := 2325948468480, lo := 621299, hi := 1242595, k := 13662730432715, N0 := 72056768625959171156698621930666610485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (9733054173231978306539933439277, 1)], hprime := hprime_11291, heq := rfl },
  { C := 3380195, D := 1824768, P := 2511260864221, Q := 2325929948160, lo := 621311, hi := 1242619, k := 13662352550665, N0 := 72055621131539839920115005186653836535, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (241, 1), (57269, 1), (678581, 1), (27751049, 1), (28527112303, 1)], hprime := hprime_11292, heq := rfl },
  { C := 3380195, D := 1824768, P := 2511200876383, Q := 2325874387200, lo := 621348, hi := 1242693, k := 13661218904515, N0 := 72052178703103368966084070167566247485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (27411534829516582037554786284971, 1)], hprime := hprime_11293, heq := rfl },
  { C := 3380195, D := 1824768, P := 2511080900707, Q := 2325763265280, lo := 621421, hi := 1242840, k := 13658951612215, N0 := 72045294092927279458761818587669366985, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (257, 1), (10359752833, 1), (9429504531699650501, 1)], hprime := hprime_11294, heq := rfl },
  { C := 3380195, D := 1824768, P := 2510980920977, Q := 2325670663680, lo := 621483, hi := 1242962, k := 13657062201965, N0 := 72039557169045850833042886997112825235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1049, 1), (5138687, 1), (357985968583, 1), (1548068273041, 1)], hprime := hprime_11295, heq := rfl },
  { C := 3380195, D := 1824768, P := 2510920933139, Q := 2325615102720, lo := 621519, hi := 1243036, k := 13655928555815, N0 := 72036115124360039169051358468680365785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (157220588025273719499877469730961, 1)], hprime := hprime_11296, heq := rfl },
  { C := 3380195, D := 1824768, P := 1793466390659, Q := 1661106021120, lo := 62163955, hi := 124327906, k := 97520601815, N0 := 36751071178172596005953228740201919785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (125595383, 1), (12134141666201868726430373, 1)], hprime := hprime_11297, heq := rfl },
  { C := 3380195, D := 1824768, P := 2510660985841, Q := 2325374338560, lo := 621679, hi := 1243354, k := 13651016089165, N0 := 72021200547627916390899931869952410035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (708161, 1), (5527344669269789128299763, 1)], hprime := hprime_11298, heq := rfl },
  { C := 3380195, D := 1824768, P := 2510481022327, Q := 2325207655680, lo := 621789, hi := 1243575, k := 13647615150715, N0 := 72010875975983879936942929853750916485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (4620976969800761, 1), (49708844885279323, 1)], hprime := hprime_11299, heq := rfl },
  { C := 3380195, D := 1824768, P := 2510361046651, Q := 2325096533760, lo := 621863, hi := 1243722, k := 13645347858415, N0 := 72003993339382609635537625940080416785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (971, 1), (5347, 1), (5564670589, 1), (103347611088065863, 1)], hprime := hprime_11300, heq := rfl },
  { C := 3380195, D := 1824768, P := 2510301058813, Q := 2325040972800, lo := 621899, hi := 1243796, k := 13644214212265, N0 := 72000552144430400685204783212384315735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1040940997, 1), (21407777263, 1), (133983361554599, 1)], hprime := hprime_11301, heq := rfl },
  { C := 3380195, D := 1824768, P := 2510201079083, Q := 2324948371200, lo := 621961, hi := 1243918, k := 13642324802015, N0 := 71994817002248461620383096042726589985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151013, 1), (564949670573, 1), (34993700529443611, 1)], hprime := hprime_11302, heq := rfl },
  { C := 3380195, D := 1824768, P := 2510121095299, Q := 2324874289920, lo := 622010, hi := 1244017, k := 13640813273815, N0 := 71990229052967478635685491945852607785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (17875978266059830238511695318677, 1)], hprime := hprime_11303, heq := rfl },
  { C := 3380195, D := 1824768, P := 2510081103407, Q := 2324837249280, lo := 622034, hi := 1244066, k := 13640057509715, N0 := 71987935133148509899056605110366349485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1789, 1), (620659343, 1), (2688492395925592042757, 1)], hprime := hprime_11304, heq := rfl },
  { C := 3380195, D := 1824768, P := 2510061107461, Q := 2324818728960, lo := 622047, hi := 1244090, k := 13639679627665, N0 := 71986788186944406219672140495860903535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (18223, 1), (32200387, 1), (10319000778323716013, 1)], hprime := hprime_11305, heq := rfl },
  { C := 3380195, D := 1824768, P := 2510001119623, Q := 2324763168000, lo := 622083, hi := 1244164, k := 13638545981515, N0 := 71983347403153617937238661865295298485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (32801, 1), (133855459, 1), (679863303920718610621, 1)], hprime := hprime_11306, heq := rfl },
  { C := 3380195, D := 1824768, P := 2509821156109, Q := 2324596485120, lo := 622194, hi := 1244385, k := 13635145043065, N0 := 71973025545174957891417462890155078535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (10111, 1), (42168712660268658887162579717, 1)], hprime := hprime_11307, heq := rfl },
  { C := 3380195, D := 1824768, P := 2509521216919, Q := 2324318680320, lo := 622378, hi := 1244754, k := 13629476812315, N0 := 71955824093189540486646254320110029285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (72777113822678466986589921585199, 1)], hprime := hprime_11308, heq := rfl },
  { C := 3380195, D := 1824768, P := 2509421237189, Q := 2324226078720, lo := 622440, hi := 1244877, k := 13627587402065, N0 := 71950090732707090982721811571351119535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (21701, 1), (2052057519828363769189059227, 1)], hprime := hprime_11309, heq := rfl },
  { C := 3380195, D := 1824768, P := 2509281265567, Q := 2324096436480, lo := 622526, hi := 1245049, k := 13624942227715, N0 := 71942064411782320967266998213743775485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (21377, 1), (139556115485292748655381752207, 1)], hprime := hprime_11310, heq := rfl },
  { C := 3380195, D := 1824768, P := 2509181285837, Q := 2324003834880, lo := 622588, hi := 1245172, k := 13623052817465, N0 := 71936331599515099020541707594492193735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (337, 1), (1307, 1), (520969358130241222300200467, 1)], hprime := hprime_11311, heq := rfl },
  { C := 3380195, D := 1824768, P := 2509161289891, Q := 2323985314560, lo := 622600, hi := 1245197, k := 13622674935415, N0 := 71935185064472416009056607077117243785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (26398281488396278161632078986243, 1)], hprime := hprime_11312, heq := rfl },
  { C := 3380195, D := 1824768, P := 2509121297999, Q := 2323948273920, lo := 622624, hi := 1245246, k := 13621919171315, N0 := 71932892021797811363946363648842710285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (4967, 1), (15197671, 1), (5645091897851720540441, 1)], hprime := hprime_11313, heq := rfl },
  { C := 3380195, D := 1824768, P := 1841196713761, Q := 1705314024960, lo := 6226563, hi := 12453122, k := 999525055165, N0 := 38733252046769504247890991997757556035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (149, 1), (1553, 1), (239354156500451036440339393, 1)], hprime := hprime_11314, heq := rfl },
  { C := 3380195, D := 1824768, P := 2509001322323, Q := 2323837152000, lo := 622698, hi := 1245394, k := 13619651879015, N0 := 71926013113060088451495294215822040985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (288137, 1), (305917, 1), (33837329450137688459591, 1)], hprime := hprime_11315, heq := rfl },
  { C := 3380195, D := 1824768, P := 2508981326377, Q := 2323818631680, lo := 622711, hi := 1245418, k := 13619273996965, N0 := 71924866660249689573590066517873190235, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (9908896760642311181071053708989, 1)], hprime := hprime_11316, heq := rfl },
  { C := 3380195, D := 1824768, P := 2508681387187, Q := 2323540826880, lo := 622895, hi := 1245788, k := 13613605766215, N0 := 71907670964524161519409955307655084985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (677, 1), (35081, 1), (118457, 1), (34190456503604771641, 1)], hprime := hprime_11317, heq := rfl },
  { C := 3380195, D := 1824768, P := 2508381447997, Q := 2323263022080, lo := 623080, hi := 1246158, k := 13607937535465, N0 := 71890477324605736804726664583089459735, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (11057, 1), (5087107576609401350804244809, 1)], hprime := hprime_11318, heq := rfl },
  { C := 3380195, D := 1824768, P := 1841156721869, Q := 1705276984320, lo := 6231139, hi := 12462275, k := 998769291065, N0 := 38731569441750784544036644775892750535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (275593, 1), (17671378748861, 1), (329791312859033, 1)], hprime := hprime_11319, heq := rfl },
  { C := 3380195, D := 1824768, P := 2508201484483, Q := 2323096339200, lo := 623191, hi := 1246380, k := 13604536597015, N0 := 71880162127442091578875163981463274985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2619997, 1), (10523533, 1), (108108395165815273739, 1)], hprime := hprime_11320, heq := rfl },
  { C := 3380195, D := 1824768, P := 2508161492591, Q := 2323059298560, lo := 623216, hi := 1246429, k := 13603780832915, N0 := 71877869961911851025283563960400466285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (96149324756926623136828990068289, 1)], hprime := hprime_11321, heq := rfl },
  { C := 3380195, D := 1824768, P := 2508021520969, Q := 2322929656320, lo := 623303, hi := 1246602, k := 13601135658565, N0 := 71869847670369003555242518754671983035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (117497, 1), (1290302623991, 1), (1156357650818551, 1)], hprime := hprime_11322, heq := rfl },
  { C := 3380195, D := 1824768, P := 2507901545293, Q := 2322818534400, lo := 623377, hi := 1246750, k := 13598868366265, N0 := 71862971776815032207386786033941617735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (155833, 1), (10200175892297, 1), (1874782168506589, 1)], hprime := hprime_11323, heq := rfl },
  { C := 3380195, D := 1824768, P := 2507861553401, Q := 2322781493760, lo := 623401, hi := 1246800, k := 13598112602165, N0 := 71860679885392405432394762077632473035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (227, 1), (6299, 1), (456960661, 1), (651522976430870179, 1)], hprime := hprime_11324, heq := rfl },
  { C := 3380195, D := 1824768, P := 2507781569617, Q := 2322707412480, lo := 623451, hi := 1246898, k := 13596601073965, N0 := 71856096212190197393850544590915649235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (157049, 1), (98306869947611035266470377, 1)], hprime := hprime_11325, heq := rfl },
  { C := 3380195, D := 1824768, P := 2507621602049, Q := 2322559249920, lo := 623550, hi := 1247096, k := 13593578017565, N0 := 71846929304357963362521431321087864035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (327739, 1), (22528423, 1), (348761606862927521, 1)], hprime := hprime_11326, heq := rfl },
  { C := 3380195, D := 1824768, P := 2507561614211, Q := 2322503688960, lo := 623587, hi := 1247170, k := 13592444371415, N0 := 71843491864680063179002780680516959785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2979203477697701147791946119863859, 1)], hprime := hprime_11327, heq := rfl },
  { C := 3380195, D := 1824768, P := 2507481630427, Q := 2322429607680, lo := 623636, hi := 1247269, k := 13590932843215, N0 := 71838908739693082697657715323307463985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (102724600856089117086457442174791, 1)], hprime := hprime_11328, heq := rfl },
  { C := 3380195, D := 1824768, P := 2507421642589, Q := 2322374046720, lo := 623673, hi := 1247344, k := 13589799197065, N0 := 71835471491890512159158767928064124535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (67, 1), (1933076501720692182942855015049, 1)], hprime := hprime_11329, heq := rfl },
  { C := 3380195, D := 1824768, P := 2507361654751, Q := 2322318485760, lo := 623710, hi := 1247418, k := 13588665550915, N0 := 71832034326320225754239693352246884285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (167, 1), (78540368911, 1), (286383705771810799, 1)], hprime := hprime_11330, heq := rfl },
  { C := 3380195, D := 1824768, P := 2507261675021, Q := 2322225884160, lo := 623772, hi := 1247541, k := 13586776140665, N0 := 71826305899774824265107619769053926535, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (919, 1), (9497, 1), (573383, 1), (1395665081, 1), (9917445767, 1)], hprime := hprime_11331, heq := rfl },
  { C := 3380195, D := 1824768, P := 2507021723669, Q := 2322003640320, lo := 623921, hi := 1247839, k := 13582241556065, N0 := 71812558608031747538429201789553285535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (84551, 1), (169501091, 1), (29684097394575720007, 1)], hprime := hprime_11332, heq := rfl },
  { C := 3380195, D := 1824768, P := 2507001727723, Q := 2321985120000, lo := 623933, hi := 1247863, k := 13581863674015, N0 := 71811413059776474129902575105291525985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (8609, 1), (15581, 1), (10046249209, 1), (129988610795647, 1)], hprime := hprime_11333, heq := rfl },
  { C := 3380195, D := 1824768, P := 2506901747993, Q := 2321892518400, lo := 623995, hi := 1247987, k := 13579974263765, N0 := 71805685455553913976569229716359560235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (113, 1), (57745973, 1), (15735241807839205022009, 1)], hprime := hprime_11334, heq := rfl },
  { C := 3380195, D := 1824768, P := 2506881752047, Q := 2321873998080, lo := 624007, hi := 1248012, k := 13579596381715, N0 := 71804539962120163323762518245048533485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (425369745932408182955259134771177, 1)], hprime := hprime_11335, heq := rfl },
  { C := 3380195, D := 1824768, P := 1793446394713, Q := 1661087500800, lo := 62405075, hi := 124810146, k := 97142719765, N0 := 36750251680923912241622331080423488235, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (7022848788289582509618815961617, 1)], hprime := hprime_11336, heq := rfl },
  { C := 3380195, D := 1824768, P := 2506761776371, Q := 2321762876160, lo := 624082, hi := 1248161, k := 13577329089415, N0 := 71797667193392989051941952662509937785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (227393, 1), (214642709043336657398401183, 1)], hprime := hprime_11337, heq := rfl },
  { C := 3380195, D := 1824768, P := 2506701788533, Q := 2321707315200, lo := 624119, hi := 1248235, k := 13576195443265, N0 := 71794230932377828116401479100379788735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (857, 1), (59094109, 1), (58786454846101868891953, 1)], hprime := hprime_11338, heq := rfl },
  { C := 3380195, D := 1824768, P := 2506581812857, Q := 2321596193280, lo := 624193, hi := 1248384, k := 13573928150965, N0 := 71787358657044358646060150434397788235, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (4248751477801, 1), (1858480587493807657, 1)], hprime := hprime_11339, heq := rfl },
  { C := 3380195, D := 1824768, P := 2506521825019, Q := 2321540632320, lo := 624231, hi := 1248458, k := 13572794504815, N0 := 71783922642726050111259295330545936785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (296287, 1), (947729, 1), (1608479923, 1), (6590638779271, 1)], hprime := hprime_11340, heq := rfl },
  { C := 3380195, D := 1824768, P := 2506421845289, Q := 2321448030720, lo := 624293, hi := 1248582, k := 13570905094565, N0 := 71778196134933945072324254200628627035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6014808608770123, 1), (494861264954780683, 1)], hprime := hprime_11341, heq := rfl },
  { C := 3380195, D := 1824768, P := 2506361857451, Q := 2321392469760, lo := 624330, hi := 1248657, k := 13569771448415, N0 := 71774760339901727560403059948579706785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (156650174798174814890062005409561, 1)], hprime := hprime_11342, heq := rfl },
  { C := 3380195, D := 1824768, P := 2506301869613, Q := 2321336908800, lo := 624367, hi := 1248731, k := 13568637802265, N0 := 71771324627101794182061738515956885735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (109, 1), (10771, 1), (20772276179, 1), (3936727823335799, 1)], hprime := hprime_11343, heq := rfl },
  { C := 3380195, D := 1824768, P := 2506221885829, Q := 2321262827520, lo := 624417, hi := 1248830, k := 13567126274065, N0 := 71766743804618769440953112102678167535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (7793, 1), (158500536197, 1), (15346202027821397, 1)], hprime := hprime_11344, heq := rfl },
  { C := 3380195, D := 1824768, P := 2505921946639, Q := 2320985022720, lo := 624603, hi := 1249203, k := 13561458043315, N0 := 71749567022318592110143749360462878285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3907, 1), (9080189, 1), (83867504158762466848633, 1)], hprime := hprime_11345, heq := rfl },
  { C := 3380195, D := 1824768, P := 2505681995287, Q := 2320762778880, lo := 624752, hi := 1249501, k := 13556923458715, N0 := 71735827076659564649933969916360432485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (39119, 1), (552553, 1), (49881035151964270103, 1)], hprime := hprime_11346, heq := rfl },
  { C := 3380195, D := 1824768, P := 2505322068259, Q := 2320429413120, lo := 624976, hi := 1249949, k := 13550121581815, N0 := 71715219625139547467015485332989739785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (623973737844571, 1), (4766040793804932329, 1)], hprime := hprime_11347, heq := rfl },
  { C := 3380195, D := 1824768, P := 2504922149339, Q := 2320059006720, lo := 625225, hi := 1250446, k := 13542563940815, N0 := 71692325928813747348256243727235380785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (919, 1), (55381, 1), (136798465059054452295403, 1)], hprime := hprime_11348, heq := rfl },
  { C := 3380195, D := 1824768, P := 1840956762409, Q := 1705091781120, lo := 6254125, hi := 12508246, k := 994990470565, N0 := 38723156964872413581964060796076051035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (8093, 1), (62303, 1), (137443, 1), (90121847, 1), (1725543899, 1)], hprime := hprime_11349, heq := rfl },
  { C := 3380195, D := 1824768, P := 2504502234473, Q := 2319670080000, lo := 625486, hi := 1250970, k := 13534628417765, N0 := 71668291481115914946462956570408382235, pe := [(5, 1), (7, 3), (13, 2), (53, 1), (241, 1), (10091, 1), (9636481, 1), (199081376331830327, 1)], hprime := hprime_11350, heq := rfl },
  { C := 3380195, D := 1824768, P := 2504482238527, Q := 2319651559680, lo := 625499, hi := 1250995, k := 13534250535715, N0 := 71667147084112619408054549358112011485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2971890818333511068134130182795439, 1)], hprime := hprime_11351, heq := rfl },
  { C := 3380195, D := 1824768, P := 2504382258797, Q := 2319558958080, lo := 625561, hi := 1251119, k := 13532361125465, N0 := 71661425236149948605312301329006989735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2957, 1), (27431, 1), (36635760433427894539664167, 1)], hprime := hprime_11352, heq := rfl },
  { C := 3380195, D := 1824768, P := 2504002335823, Q := 2319207072000, lo := 625798, hi := 1251594, k := 13525181366515, N0 := 71639684297109664272248536910535753485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (76911264248587, 1), (1331920946524977793, 1)], hprime := hprime_11353, heq := rfl },
  { C := 3380195, D := 1824768, P := 2503902356093, Q := 2319114470400, lo := 625861, hi := 1251719, k := 13523291956265, N0 := 71633963545577448583904593140445387735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (4607431, 1), (24841111, 1), (291616338831988661, 1)], hprime := hprime_11354, heq := rfl },
  { C := 3380195, D := 1824768, P := 2503822372309, Q := 2319040389120, lo := 625911, hi := 1251819, k := 13521780428065, N0 := 71629387108816244300389183763225293535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (43, 1), (53, 1), (22511, 1), (9241747, 1), (10710875132381185669, 1)], hprime := hprime_11355, heq := rfl },
  { C := 3380195, D := 1824768, P := 2503722392579, Q := 2318947787520, lo := 625973, hi := 1251944, k := 13519891017815, N0 := 71623666768445449279944604090265423785, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (7369944858764064177588324358753, 1)], hprime := hprime_11356, heq := rfl },
  { C := 3380195, D := 1824768, P := 2503582420957, Q := 2318818145280, lo := 626061, hi := 1252118, k := 13517245843465, N0 := 71615658675676995541361599038776735735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (116269, 1), (1386691778917, 1), (18419457982307693, 1)], hprime := hprime_11357, heq := rfl },
  { C := 3380195, D := 1824768, P := 2503522433119, Q := 2318762584320, lo := 626098, hi := 1252194, k := 13516112197315, N0 := 71612226772972893685554384906229844285, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (431, 1), (15685181, 1), (8964726143889047976581, 1)], hprime := hprime_11358, heq := rfl },
  { C := 3380195, D := 1824768, P := 2503102518253, Q := 2318373657600, lo := 626361, hi := 1252719, k := 13508176674265, N0 := 71588205756548136435140324922332381735, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (31, 1), (53, 1), (61, 1), (1061, 1), (3013319, 1), (2418834480081024127, 1)], hprime := hprime_11359, heq := rfl },
  { C := 3380195, D := 1824768, P := 2502922554739, Q := 2318206974720, lo := 626474, hi := 1252944, k := 13504775735815, N0 := 71577912268707502474375248649196385785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (39503, 1), (769145963, 1), (5746507736751624343, 1)], hprime := hprime_11360, heq := rfl },
  { C := 3380195, D := 1824768, P := 2502562627711, Q := 2317873608960, lo := 626699, hi := 1253395, k := 13497973858915, N0 := 71557327513297906159501662227429072285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1153, 1), (12907, 1), (490543, 1), (21393485401091689937, 1)], hprime := hprime_11361, heq := rfl },
  { C := 3380195, D := 1824768, P := 2502502639873, Q := 2317818048000, lo := 626737, hi := 1253471, k := 13496840212765, N0 := 71553897008542634574552286025125867235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (782231, 1), (949654417, 1), (3994343496048717607, 1)], hprime := hprime_11362, heq := rfl },
  { C := 3380195, D := 1824768, P := 2502282684467, Q := 2317614324480, lo := 626875, hi := 1253747, k := 13492683510215, N0 := 71541319194649514128143485182881852985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (33333404401032279376742754257051, 1)], hprime := hprime_11363, heq := rfl },
  { C := 3380195, D := 1824768, P := 2502162708791, Q := 2317503202560, lo := 626950, hi := 1253897, k := 13490416217915, N0 := 71534459034872573671903418579011801285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (307, 1), (743269485046232456282944094449, 1)], hprime := hprime_11364, heq := rfl },
  { C := 3380195, D := 1824768, P := 2502082725007, Q := 2317429121280, lo := 627000, hi := 1253998, k := 13488904689715, N0 := 71529885777759689220143091552934209485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (499398034039, 1), (10016102115354209257, 1)], hprime := hprime_11365, heq := rfl },
  { C := 3380195, D := 1824768, P := 2502022737169, Q := 2317373560320, lo := 627038, hi := 1254073, k := 13487771043565, N0 := 71526455930862690703832697906039798035, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (311, 1), (1137613, 1), (2092817, 1), (75581826198639463, 1)], hprime := hprime_11366, heq := rfl },
  { C := 3380195, D := 1824768, P := 1840796794841, Q := 1704943618560, lo := 6272639, hi := 12545275, k := 991967414165, N0 := 38716427641227989880944976167631485035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1605491504923408247188263577343209, 1)], hprime := hprime_11367, heq := rfl },
  { C := 3380195, D := 1824768, P := 2501482846627, Q := 2316873511680, lo := 627377, hi := 1254752, k := 13477568228215, N0 := 71495591009242490068133431958164558985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6883, 1), (430739029035935399910475655633, 1)], hprime := hprime_11368, heq := rfl },
  { C := 3380195, D := 1824768, P := 2501182907437, Q := 2316595706880, lo := 627566, hi := 1255129, k := 13471899997465, N0 := 71478446708694545501373832889258453735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (937, 1), (4933720683343, 1), (641170733208558779, 1)], hprime := hprime_11369, heq := rfl },
  { C := 3380195, D := 1824768, P := 2501022939869, Q := 2316447544320, lo := 627667, hi := 1255330, k := 13468876941065, N0 := 71469303922332323986807413317753100535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3613, 1), (820284158546418946014773101393, 1)], hprime := hprime_11370, heq := rfl },
  { C := 3380195, D := 1824768, P := 2500962952031, Q := 2316391983360, lo := 627704, hi := 1255406, k := 13467743294915, N0 := 71465875528205678497074772814053108285, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (983, 1), (2089, 1), (27229748175858421918487869, 1)], hprime := hprime_11371, heq := rfl },
  { C := 3380195, D := 1824768, P := 2500723000679, Q := 2316169739520, lo := 627856, hi := 1255708, k := 13463208710315, N0 := 71452162774021937873942938993514131285, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (67, 1), (203795024160735922411872447781, 1)], hprime := hprime_11372, heq := rfl },
  { C := 3380195, D := 1824768, P := 2500583029057, Q := 2316040097280, lo := 627944, hi := 1255885, k := 13460563535965, N0 := 71444164275019966386345096208403683235, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (569, 1), (42062891389, 1), (360889282720051003, 1)], hprime := hprime_11373, heq := rfl },
  { C := 3380195, D := 1824768, P := 1840736807003, Q := 1704888057600, lo := 6279611, hi := 12559219, k := 990833768015, N0 := 38713904295620518571292586267579287985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (12619, 1), (556383797, 1), (707909546729958751, 1)], hprime := hprime_11374, heq := rfl },
  { C := 3380195, D := 1824768, P := 2500403065543, Q := 2315873414400, lo := 628057, hi := 1256112, k := 13457162597515, N0 := 71433881148447133256643995182956186485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2274007, 1), (1149496457, 1), (1133228651715884761, 1)], hprime := hprime_11375, heq := rfl },
  { C := 3380195, D := 1824768, P := 2500223102029, Q := 2315706731520, lo := 628171, hi := 1256339, k := 13453761659065, N0 := 71423598761964857329161749532343582535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (349, 1), (23719, 1), (27059, 1), (6690767, 1), (18669433, 1), (105855611, 1)], hprime := hprime_11376, heq := rfl },
  { C := 3380195, D := 1824768, P := 2500063134461, Q := 2315558568960, lo := 628272, hi := 1256541, k := 13450738602665, N0 := 71414459484180092180669903589685128535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (193, 1), (774073, 1), (861850271680728415985747, 1)], hprime := hprime_11377, heq := rfl },
  { C := 3380195, D := 1824768, P := 2500003146623, Q := 2315503008000, lo := 628310, hi := 1256617, k := 13449604956515, N0 := 71411032405769992828215228196802723485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1240979647, 1), (76975353659156707962127, 1)], hprime := hprime_11378, heq := rfl },
  { C := 3380195, D := 1824768, P := 2499983150677, Q := 2315484487680, lo := 628322, hi := 1256642, k := 13449227074465, N0 := 71409890064573800629303641470158832735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (65102621, 1), (256853217377, 1), (410875593607, 1)], hprime := hprime_11379, heq := rfl },
  { C := 3380195, D := 1824768, P := 2499923162839, Q := 2315428926720, lo := 628360, hi := 1256718, k := 13448093428315, N0 := 71406463095806746788288796503177893285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4021211, 1), (573555701, 1), (1283860369277477969, 1)], hprime := hprime_11380, heq := rfl },
  { C := 3380195, D := 1824768, P := 2499863175001, Q := 2315373365760, lo := 628398, hi := 1256793, k := 13446959782165, N0 := 71403036209271977080853824355623053035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (5861632616663, 1), (29714053195784368079, 1)], hprime := hprime_11381, heq := rfl },
  { C := 3380195, D := 1824768, P := 2499803187163, Q := 2315317804800, lo := 628436, hi := 1256869, k := 13445826136015, N0 := 71399609404969491506998725027494311985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (571, 1), (723043, 1), (3045549877, 1), (2354738145365519, 1)], hprime := hprime_11382, heq := rfl },
  { C := 3380195, D := 1824768, P := 2499763195271, Q := 2315280764160, lo := 628461, hi := 1256920, k := 13445070371915, N0 := 71397324914452436754195254819534095285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (32900663, 1), (11038377299, 1), (74792541606823, 1)], hprime := hprime_11383, heq := rfl },
  { C := 3380195, D := 1824768, P := 2499623223649, Q := 2315151121920, lo := 628550, hi := 1257097, k := 13442425197565, N0 := 71389329485455739586912663959664684035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (19793, 1), (35491, 1), (85248221341, 1), (1704640691987, 1)], hprime := hprime_11384, heq := rfl },
  { C := 3380195, D := 1824768, P := 2499563235811, Q := 2315095560960, lo := 628588, hi := 1257173, k := 13441291551415, N0 := 71385903010082390547377055909240339785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (227709861433459514656938885498143, 1)], hprime := hprime_11385, heq := rfl },
  { C := 3380195, D := 1824768, P := 193083948641, Q := 178834360320, lo := 628619, hi := 1257236, k := 1038248246525, N0 := 425967577772211414673187979656495875, pe := [(5, 3), (7, 2), (3467, 1), (76638659, 1), (261739165040009031311, 1)], hprime := hprime_11386, heq := rfl },
  { C := 3380195, D := 1824768, P := 2499383272297, Q := 2314928878080, lo := 628702, hi := 1257400, k := 13437890612965, N0 := 71375624077356048230249468674523902235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67, 1), (83, 1), (503, 1), (24113, 1), (78007, 1), (2009713, 1), (9029448271, 1)], hprime := hprime_11387, heq := rfl },
  { C := 3380195, D := 1824768, P := 2499223304729, Q := 2314780715520, lo := 628803, hi := 1257603, k := 13434867556565, N0 := 71366487869576557402072874657106485035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2959423092248665038443826442343209, 1)], hprime := hprime_11388, heq := rfl },
  { C := 3380195, D := 1824768, P := 2499203308783, Q := 2314762195200, lo := 628815, hi := 1257628, k := 13434489674515, N0 := 71365345884720263115340736814642357485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (907, 1), (14197, 1), (162490140871, 1), (3731900140349, 1)], hprime := hprime_11389, heq := rfl },
  { C := 3380195, D := 1824768, P := 2499163316891, Q := 2314725154560, lo := 628841, hi := 1257679, k := 13433733910415, N0 := 71363061942418435919736418736189468785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (8867, 1), (2943671, 1), (43278671, 1), (5609568235291, 1)], hprime := hprime_11390, heq := rfl },
  { C := 3380195, D := 1824768, P := 2498963357431, Q := 2314539951360, lo := 628967, hi := 1257932, k := 13429955089915, N0 := 71351642779124527498913980473432353285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11417214591515549, 1), (259153182488254291, 1)], hprime := hprime_11391, heq := rfl },
  { C := 3380195, D := 1824768, P := 2498923365539, Q := 2314502910720, lo := 628993, hi := 1257982, k := 13429199325815, N0 := 71349359056108791326189323246782395785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3697826918131547, 1), (800122034021326697, 1)], hprime := hprime_11392, heq := rfl },
  { C := 3380195, D := 1824768, P := 2498723406079, Q := 2314317707520, lo := 629119, hi := 1258236, k := 13425420505315, N0 := 71337940989245338019765189243039936285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (479, 1), (69391741014421207681157116889, 1)], hprime := hprime_11393, heq := rfl },
  { C := 3380195, D := 1824768, P := 2498603430403, Q := 2314206585600, lo := 629195, hi := 1258388, k := 13423153213015, N0 := 71331090587699448081670030544400322985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (24763, 1), (1701761, 1), (70192348548726167383273, 1)], hprime := hprime_11394, heq := rfl },
  { C := 3380195, D := 1824768, P := 2498303491213, Q := 2313928780800, lo := 629386, hi := 1258768, k := 13417484982265, N0 := 71313966022899695574079908137758025735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9551, 1), (426011, 1), (726804596642506740057449, 1)], hprime := hprime_11395, heq := rfl },
  { C := 3380195, D := 1824768, P := 2498203511483, Q := 2313836179200, lo := 629449, hi := 1258895, k := 13415595572015, N0 := 71308258291479134369215827443466699985, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (599, 1), (1269391, 1), (129680497, 1), (147726912531481, 1)], hprime := hprime_11396, heq := rfl },
  { C := 3380195, D := 1824768, P := 2498123527699, Q := 2313762097920, lo := 629500, hi := 1258997, k := 13414084043815, N0 := 71303692270807253672484308526885837785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (27126780610038387798710806029551, 1)], hprime := hprime_11397, heq := rfl },
  { C := 3380195, D := 1824768, P := 2498083535807, Q := 2313725057280, lo := 629525, hi := 1259048, k := 13413328279715, N0 := 71301409315292836079838464281546139485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107033357, 1), (947776471, 1), (29146457526994637, 1)], hprime := hprime_11398, heq := rfl },
  { C := 3380195, D := 1824768, P := 2498063539861, Q := 2313706536960, lo := 629538, hi := 1259073, k := 13412950397665, N0 := 71300267851241007972445520962113973535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2731367, 1), (154641408641588847476472661, 1)], hprime := hprime_11399, heq := rfl },
  { C := 3380195, D := 1824768, P := 2498023547969, Q := 2313669496320, lo := 629563, hi := 1259124, k := 13412194633565, N0 := 71297984950548113135519591929725008035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9697532990187811, 1), (304879851249105019, 1)], hprime := hprime_11400, heq := rfl },
  { C := 3380195, D := 1824768, P := 2497823588509, Q := 2313484293120, lo := 629690, hi := 1259378, k := 13408415813065, N0 := 71286570995298866508089098897287508535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (353, 1), (1361, 1), (12907, 1), (49823, 1), (562838144199219929, 1)], hprime := hprime_11401, heq := rfl },
  { C := 3380195, D := 1824768, P := 2497763600671, Q := 2313428732160, lo := 629729, hi := 1259454, k := 13407282166915, N0 := 71283146986894041475949675429646140285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2459, 1), (343639, 1), (14485283, 1), (10499867109963151, 1)], hprime := hprime_11402, heq := rfl },
  { C := 3380195, D := 1824768, P := 2497603633103, Q := 2313280569600, lo := 629830, hi := 1259657, k := 13404259110515, N0 := 71274016699839008265523924410907865485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (54407481234151, 1), (890544267220670749, 1)], hprime := hprime_11403, heq := rfl },
  { C := 3380195, D := 1824768, P := 2497463661481, Q := 2313150927360, lo := 629919, hi := 1259835, k := 13401613936165, N0 := 71266028178354178318950650382830787035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2955257233189059851501167339118009, 1)], hprime := hprime_11404, heq := rfl },
  { C := 3380195, D := 1824768, P := 2497283697967, Q := 2312984244480, lo := 630034, hi := 1260064, k := 13398212997715, N0 := 71255757880017670027709709187854765485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (3037, 1), (1020699311, 1), (11484497338902896519, 1)], hprime := hprime_11405, heq := rfl },
  { C := 3380195, D := 1824768, P := 2497123730399, Q := 2312836081920, lo := 630136, hi := 1260268, k := 13395189941315, N0 := 71246629347251365000321244983539940285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (213247, 1), (283642511797, 1), (48845302532508301, 1)], hprime := hprime_11406, heq := rfl },
  { C := 3380195, D := 1824768, P := 2496983758777, Q := 2312706439680, lo := 630225, hi := 1260446, k := 13392544766965, N0 := 71238642360769172213905596918083380235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (279104542177, 1), (10584283494617033658857, 1)], hprime := hprime_11407, heq := rfl },
  { C := 3380195, D := 1824768, P := 2496863783101, Q := 2312595317760, lo := 630301, hi := 1260599, k := 13390277474665, N0 := 71231796728695762023443061746157520535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (229, 1), (678887089082652651969283414259, 1)], hprime := hprime_11408, heq := rfl },
  { C := 3380195, D := 1824768, P := 135039911623, Q := 125073970560, lo := 630339, hi := 1260676, k := 724153153675, N0 := 208357188755186046456219504272983925, pe := [(5, 2), (7, 1), (23, 1), (61, 1), (67, 1), (2590501, 1), (4889384623910521757551, 1)], hprime := hprime_11409, heq := rfl },
  { C := 3380195, D := 1824768, P := 2496763803371, Q := 2312502716160, lo := 630365, hi := 1260727, k := 13388388064415, N0 := 71226092286566566161773893828910162785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (461653, 1), (38310667468381493583431609, 1)], hprime := hprime_11410, heq := rfl },
  { C := 3380195, D := 1824768, P := 2496703815533, Q := 2312447155200, lo := 630403, hi := 1260803, k := 13387254418265, N0 := 71222669730932094156212223504463213735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (379, 1), (811, 1), (3001109106113, 1), (3675961708547, 1)], hprime := hprime_11411, heq := rfl },
  { C := 3380195, D := 1824768, P := 2496523852019, Q := 2312280472320, lo := 630518, hi := 1261033, k := 13383853479815, N0 := 71212402557422382941006449447678961785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (77349281501, 1), (5453986367254571265737, 1)], hprime := hprime_11412, heq := rfl },
  { C := 3380195, D := 1824768, P := 2496263904721, Q := 2312039708160, lo := 630684, hi := 1261364, k := 13378941013165, N0 := 71197573502265759085922755052094174035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (115679477, 1), (184029821, 1), (500672383791101, 1)], hprime := hprime_11413, heq := rfl },
  { C := 3380195, D := 1824768, P := 2496203916883, Q := 2311984147200, lo := 630722, hi := 1261441, k := 13377807367015, N0 := 71194151631900321526860024889531384985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (3209, 1), (5813, 1), (820029930116596334034719, 1)], hprime := hprime_11414, heq := rfl },
  { C := 3380195, D := 1824768, P := 1840496855651, Q := 1704665813760, lo := 6307660, hi := 12615317, k := 986299183415, N0 := 38703811735513474668481754861631491785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (5171, 1), (14467390393, 1), (258478033751868691, 1)], hprime := hprime_11415, heq := rfl },
  { C := 3380195, D := 1824768, P := 2496083941207, Q := 2311873025280, lo := 630798, hi := 1261594, k := 13375540074715, N0 := 71187308137866298809474183022684104485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (12553695281, 1), (5468588771283239455333, 1)], hprime := hprime_11416, heq := rfl },
  { C := 3380195, D := 1824768, P := 2495963965531, Q := 2311761903360, lo := 630875, hi := 1261747, k := 13373272782415, N0 := 71180464972761412626407832433541220785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (263, 1), (2713, 1), (878833, 1), (228625807, 1), (2941293508333, 1)], hprime := hprime_11417, heq := rfl },
  { C := 3380195, D := 1824768, P := 2495564046611, Q := 2311391496960, lo := 631131, hi := 1262258, k := 13365715141415, N0 := 71157656798011111430716323030930029785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (197, 1), (3463, 1), (224251, 1), (665094364876680745711, 1)], hprime := hprime_11418, heq := rfl },
  { C := 3380195, D := 1824768, P := 2495424074989, Q := 2311261854720, lo := 631220, hi := 1262437, k := 13363069967065, N0 := 71149674800287489414812959343990154535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (420037, 1), (19566072417587986957649023, 1)], hprime := hprime_11419, heq := rfl },
  { C := 3380195, D := 1824768, P := 2495384083097, Q := 2311224814080, lo := 631246, hi := 1262489, k := 13362314202965, N0 := 71147394311741595829563299681433432235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6565717, 1), (449354994746554489193222917, 1)], hprime := hprime_11420, heq := rfl },
  { C := 3380195, D := 1824768, P := 2495324095259, Q := 2311169253120, lo := 631284, hi := 1262565, k := 13361180556815, N0 := 71143973647449658896338704203786764785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (6188029, 1), (2120321537, 1), (431577767226223, 1)], hprime := hprime_11421, heq := rfl },
  { C := 3380195, D := 1824768, P := 2495124135799, Q := 2310984049920, lo := 631412, hi := 1262821, k := 13357401736315, N0 := 71132572027043032305889134085264145285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (337, 1), (949226197, 1), (1317296656943963681933, 1)], hprime := hprime_11422, heq := rfl },
  { C := 3380195, D := 1824768, P := 1840436867813, Q := 1704610252800, lo := 6314712, hi := 12629422, k := 985165537265, N0 := 38701288801067424026728729058709790735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (61709878981, 1), (57921143306857997681, 1)], hprime := hprime_11423, heq := rfl },
  { C := 3380195, D := 1824768, P := 2494904180393, Q := 2310780326400, lo := 631553, hi := 1263103, k := 13353245033765, N0 := 71120031299910056104002974804190870235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (431, 1), (2777, 1), (5011, 1), (79911721, 1), (23397038400299, 1)], hprime := hprime_11424, heq := rfl },
  { C := 3380195, D := 1824768, P := 2494884184447, Q := 2310761806080, lo := 631566, hi := 1263129, k := 13352867151715, N0 := 71118891288628581023187784627953123485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (229, 1), (2139290220703, 1), (463072691923421969, 1)], hprime := hprime_11425, heq := rfl },
  { C := 3380195, D := 1824768, P := 2494824196609, Q := 2310706245120, lo := 631604, hi := 1263206, k := 13351733505565, N0 := 71115471309605678536462129312190616035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (15439863592017238197958979130799, 1)], hprime := hprime_11426, heq := rfl },
  { C := 3380195, D := 1824768, P := 2494704220933, Q := 2310595123200, lo := 631681, hi := 1263359, k := 13349466213265, N0 := 71108631598256725963750437138943898735, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (163101304661, 1), (368961915191232286801, 1)], hprime := hprime_11427, heq := rfl },
  { C := 3380195, D := 1824768, P := 2494664229041, Q := 2310558082560, lo := 631707, hi := 1263411, k := 13348710449165, N0 := 71106351767569105447139760031795970035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4967, 1), (7369, 1), (34063723, 1), (2364973625076547421, 1)], hprime := hprime_11428, heq := rfl },
  { C := 3380195, D := 1824768, P := 2494524257419, Q := 2310428440320, lo := 631797, hi := 1263590, k := 13346065274815, N0 := 71098372647975428106531945024769566785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (95106609656652502600485502965989, 1)], hprime := hprime_11429, heq := rfl },
  { C := 3380195, D := 1824768, P := 2494484265527, Q := 2310391399680, lo := 631822, hi := 1263641, k := 13345309510715, N0 := 71096092981752375857081013556473836485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (371071, 1), (496211, 1), (16011612340226198198819, 1)], hprime := hprime_11430, heq := rfl },
  { C := 3380195, D := 1824768, P := 2494464269581, Q := 2310372879360, lo := 631835, hi := 1263667, k := 13344931628665, N0 := 71094953162346230421285526625563654535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (7177, 1), (9013, 1), (68954923, 1), (1346146786871113, 1)], hprime := hprime_11431, heq := rfl },
  { C := 3380195, D := 1824768, P := 2494124338499, Q := 2310058033920, lo := 632053, hi := 1264103, k := 13338507633815, N0 := 71075577630390588283620086730334247785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4706552203, 1), (626224783922179969156153, 1)], hprime := hprime_11432, heq := rfl },
  { C := 3380195, D := 1824768, P := 2493984366877, Q := 2309928391680, lo := 632143, hi := 1264283, k := 13335862459465, N0 := 71067600237674877748189600931255927735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (7423246423406199382387353725537, 1)], hprime := hprime_11433, heq := rfl },
  { C := 3380195, D := 1824768, P := 2493884387147, Q := 2309835790080, lo := 632207, hi := 1264412, k := 13333973049215, N0 := 71061902374128412572910258568096505985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (1028418968853259, 1), (11149268171670353, 1)], hprime := hprime_11434, heq := rfl },
  { C := 3380195, D := 1824768, P := 2493864391201, Q := 2309817269760, lo := 632220, hi := 1264437, k := 13333595167165, N0 := 71060762828829880915714347701939988035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (4493, 1), (185589951586453, 1), (504839911508503, 1)], hprime := hprime_11435, heq := rfl },
  { C := 3380195, D := 1824768, P := 2493824399309, Q := 2309780229120, lo := 632246, hi := 1264489, k := 13332839403065, N0 := 71058483765643578979182483576102318535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (1439, 1), (1060513451, 1), (3504290457652822031, 1)], hprime := hprime_11436, heq := rfl },
  { C := 3380195, D := 1824768, P := 2493764411471, Q := 2309724668160, lo := 632284, hi := 1264566, k := 13331705756915, N0 := 71055065239391029519034581403534230285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (1093541, 1), (24719871434659533328442111, 1)], hprime := hprime_11437, heq := rfl },
  { C := 3380195, D := 1824768, P := 2493704423633, Q := 2309669107200, lo := 632323, hi := 1264643, k := 13330572110765, N0 := 71051646795370764192466552050392241235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (201696221, 1), (779316385613, 1), (18744562698793, 1)], hprime := hprime_11438, heq := rfl },
  { C := 3380195, D := 1824768, P := 2493684427687, Q := 2309650586880, lo := 632336, hi := 1264669, k := 13330194228715, N0 := 71050507332304516668850514003661822485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (360323, 1), (54878428187177876346546857, 1)], hprime := hprime_11439, heq := rfl },
  { C := 3380195, D := 1824768, P := 1840356884029, Q := 1704536171520, lo := 6324141, hi := 12648279, k := 983654009065, N0 := 38697925016389576267737830151699232535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (84459170458198274207444220460511, 1)], hprime := hprime_11440, heq := rfl },
  { C := 3380195, D := 1824768, P := 2493464472281, Q := 2309446863360, lo := 632477, hi := 1264952, k := 13326037526165, N0 := 71037973841612544221993162832085277035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (25686417820132183, 1), (114683187992018623, 1)], hprime := hprime_11441, heq := rfl },
  { C := 3380195, D := 1824768, P := 2493324500659, Q := 2309317221120, lo := 632567, hi := 1265132, k := 13323392351815, N0 := 71029998559525459781779412731610169785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1553, 1), (988582895263, 1), (147579705603479137, 1)], hprime := hprime_11442, heq := rfl },
  { C := 3380195, D := 1824768, P := 2493264512821, Q := 2309261660160, lo := 632606, hi := 1265209, k := 13322258705665, N0 := 71026580718541944768130450720926241535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4932437, 1), (597134405176928449395830257, 1)], hprime := hprime_11443, heq := rfl },
  { C := 3380195, D := 1824768, P := 2493164533091, Q := 2309169058560, lo := 632670, hi := 1265338, k := 13320369295415, N0 := 71020884499641162264448564746288803785, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (721891, 1), (25339690556645335178839409, 1)], hprime := hprime_11444, heq := rfl },
  { C := 3380195, D := 1824768, P := 2492904585793, Q := 2308928294400, lo := 632838, hi := 1265672, k := 13315456828765, N0 := 71006075399518821491414007864770755235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1459, 1), (15242899489, 1), (132399201294039568139, 1)], hprime := hprime_11445, heq := rfl },
  { C := 3380195, D := 1824768, P := 2492784610117, Q := 2308817172480, lo := 632915, hi := 1265827, k := 13313189536465, N0 := 70999240951036053467814176134794386735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (34313, 1), (355261, 1), (1599496403775379436023, 1)], hprime := hprime_11446, heq := rfl },
  { C := 3380195, D := 1824768, P := 2492664634441, Q := 2308706050560, lo := 632992, hi := 1265982, k := 13310922244165, N0 := 70992406831482421978533835682522415035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (797, 1), (781163, 1), (5259748230082554967981, 1)], hprime := hprime_11447, heq := rfl },
  { C := 3380195, D := 1824768, P := 2492604646603, Q := 2308650489600, lo := 633031, hi := 1266059, k := 13309788598015, N0 := 70988989895054032434263474685525577985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (631, 1), (10564176761, 1), (589599211658017721, 1)], hprime := hprime_11448, heq := rfl },
  { C := 3380195, D := 1824768, P := 2492364695251, Q := 2308428245760, lo := 633186, hi := 1266369, k := 13305254013415, N0 := 70975322971663315592980758891799221785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1051, 1), (2556235271, 1), (9031612063, 1), (121297345633, 1)], hprime := hprime_11449, heq := rfl },
  { C := 3380195, D := 1824768, P := 2492064756061, Q := 2308150440960, lo := 633379, hi := 1266756, k := 13299585782665, N0 := 70958241167651312546924502586728508535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (38699, 1), (76035399671700573003971059591, 1)], hprime := hprime_11450, heq := rfl },
  { C := 3380195, D := 1824768, P := 2492024764169, Q := 2308113400320, lo := 633405, hi := 1266808, k := 13298830018565, N0 := 70955963749110693281990094849412823035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (729679, 1), (3204870131, 1), (96786771076046657, 1)], hprime := hprime_11451, heq := rfl },
  { C := 3380195, D := 1824768, P := 2491824804709, Q := 2307928197120, lo := 633535, hi := 1267066, k := 13295051198065, N0 := 70944577204622824514517208292341723535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (101445769487617271428596035222521, 1)], hprime := hprime_11452, heq := rfl },
  { C := 3380195, D := 1824768, P := 2491784812817, Q := 2307891156480, lo := 633560, hi := 1267118, k := 13294295433965, N0 := 70942300005368296272462461406828969235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (53, 1), (63199, 1), (47066456224879589625593099, 1)], hprime := hprime_11453, heq := rfl },
  { C := 3380195, D := 1824768, P := 2491664837141, Q := 2307780034560, lo := 633638, hi := 1267273, k := 13292028141665, N0 := 70935468626890802569177881602093637535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5351, 1), (20201, 1), (575257, 1), (3817739, 1), (12390824612633, 1)], hprime := hprime_11454, heq := rfl },
  { C := 3380195, D := 1824768, P := 2491604849303, Q := 2307724473600, lo := 633677, hi := 1267350, k := 13290894495515, N0 := 70932053061000481917905400928865120485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (659, 1), (1553, 1), (32292999588297067886809013, 1)], hprime := hprime_11455, heq := rfl },
  { C := 3380195, D := 1824768, P := 2491484873627, Q := 2307613351680, lo := 633754, hi := 1267506, k := 13288627203215, N0 := 70925222175916693016100058040686383985, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (4013, 1), (2553655933085640849896282569, 1)], hprime := hprime_11456, heq := rfl },
  { C := 3380195, D := 1824768, P := 2491364897951, Q := 2307502229760, lo := 633832, hi := 1267661, k := 13286359910915, N0 := 70918391619762040648614206430212044285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (431, 1), (859, 1), (13381, 1), (34919151738533654531623, 1)], hprime := hprime_11457, heq := rfl },
  { C := 3380195, D := 1824768, P := 2491304910113, Q := 2307446668800, lo := 633871, hi := 1267738, k := 13285226264765, N0 := 70914976465033140665241089854114023235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19286815431244679, 1), (152472026455657991, 1)], hprime := hprime_11458, heq := rfl },
  { C := 3380195, D := 1824768, P := 2490924987139, Q := 2307094782720, lo := 634117, hi := 1268231, k := 13278046505815, N0 := 70893349061366483428121731456610415785, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (43, 1), (53, 1), (336785770218615532065009606571, 1)], hprime := hprime_11459, heq := rfl },
  { C := 3380195, D := 1824768, P := 2490825007409, Q := 2307002181120, lo := 634182, hi := 1268360, k := 13276157095565, N0 := 70887658187564169607131578744669426035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4583, 1), (641406720330999689756019686423, 1)], hprime := hprime_11460, heq := rfl },
  { C := 3380195, D := 1824768, P := 2490805011463, Q := 2306983660800, lo := 634195, hi := 1268386, k := 13275779213515, N0 := 70886520040214468220793505808756594485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (166031, 1), (571117559006445826702790599, 1)], hprime := hprime_11461, heq := rfl },
  { C := 3380195, D := 1824768, P := 2490765019571, Q := 2306946620160, lo := 634220, hi := 1268438, k := 13275023449415, N0 := 70884243772925826825977317543406297785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (521231, 1), (49743193583, 1), (321161766022211, 1)], hprime := hprime_11462, heq := rfl },
  { C := 3380195, D := 1824768, P := 1840196916461, Q := 1704388008960, lo := 6343085, hi := 12686168, k := 980630952665, N0 := 38691197885606062795515354041283978535, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (774929, 1), (42253911247726527108396029, 1)], hprime := hprime_11463, heq := rfl },
  { C := 3380195, D := 1824768, P := 2490565060111, Q := 2306761416960, lo := 634350, hi := 1268697, k := 13271244628915, N0 := 70872862984697847409095528346162142285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (324188771, 1), (9065562213157602069215029, 1)], hprime := hprime_11464, heq := rfl },
  { C := 3380195, D := 1824768, P := 2490525068219, Q := 2306724376320, lo := 634376, hi := 1268749, k := 13270488864815, N0 := 70870586936695297037159000932614776785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (257, 1), (72835983276572589453677457191, 1)], hprime := hprime_11465, heq := rfl },
  { C := 3380195, D := 1824768, P := 2490465080381, Q := 2306668815360, lo := 634415, hi := 1268827, k := 13269355218665, N0 := 70867172933218374923904103828482144535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (107, 1), (149, 1), (797, 1), (59473, 1), (479441447, 1), (623922575893, 1)], hprime := hprime_11466, heq := rfl },
  { C := 3380195, D := 1824768, P := 2490385096597, Q := 2306594734080, lo := 634467, hi := 1268931, k := 13267843690465, N0 := 70862621056499365202910709853190344735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1223, 1), (65183, 1), (4459202989, 1), (8266314063225089, 1)], hprime := hprime_11467, heq := rfl },
  { C := 3380195, D := 1824768, P := 2490285116867, Q := 2306502132480, lo := 634532, hi := 1269061, k := 13265954280215, N0 := 70856931416181313385618649432640842985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (48168734796165445889823454847599, 1)], hprime := hprime_11468, heq := rfl },
  { C := 3380195, D := 1824768, P := 2490085157407, Q := 2306316929280, lo := 634662, hi := 1269320, k := 13262175459715, N0 := 70845552820814244197533468753425999485, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (31, 1), (53, 1), (167, 1), (100517, 1), (27810679880563486303057, 1)], hprime := hprime_11469, heq := rfl },
  { C := 3380195, D := 1824768, P := 2489865202001, Q := 2306113205760, lo := 634804, hi := 1269606, k := 13258018757165, N0 := 70833037421224781138248137855591278035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4341778307, 1), (676520489878554207754187, 1)], hprime := hprime_11470, heq := rfl },
  { C := 3380195, D := 1824768, P := 57513853597, Q := 53269332480, lo := 634860, hi := 1269718, k := 306222417865, N0 := 37794545688447827233502454521313335, pe := [(5, 1), (7, 1), (13, 1), (617, 1), (1937017, 1), (1098211973, 1), (63286774541821, 1)], hprime := hprime_11471, heq := rfl },
  { C := 3380195, D := 1824768, P := 2489665242541, Q := 2305928002560, lo := 634934, hi := 1269866, k := 13254239936665, N0 := 70821660744611008400359989629652082535, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (89, 1), (250354927733, 1), (1107607093045179703, 1)], hprime := hprime_11472, heq := rfl },
  { C := 3380195, D := 1824768, P := 2489365303351, Q := 2305650197760, lo := 635130, hi := 1270256, k := 13248571705915, N0 := 70804597442862935409775117695453689285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (25439, 1), (115418162629823346464489319481, 1)], hprime := hprime_11473, heq := rfl },
  { C := 3380195, D := 1824768, P := 2489305315513, Q := 2305594636800, lo := 635169, hi := 1270334, k := 13247438059765, N0 := 70801185029210173212397761766892308235, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (2273, 1), (106217, 1), (229447813836871242424093, 1)], hprime := hprime_11474, heq := rfl },
  { C := 3380195, D := 1824768, P := 2489205335783, Q := 2305502035200, lo := 635234, hi := 1270464, k := 13245548649515, N0 := 70795497855860645402501885929125782485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (569, 1), (68771, 1), (979949, 1), (1780446131781438923, 1)], hprime := hprime_11475, heq := rfl },
  { C := 3380195, D := 1824768, P := 2488585461457, Q := 2304927905280, lo := 635638, hi := 1271272, k := 13233834305965, N0 := 70760242479495189263099570539391473235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2934283329027376705913314142209889, 1)], hprime := hprime_11476, heq := rfl },
  { C := 3380195, D := 1824768, P := 2488525473619, Q := 2304872344320, lo := 635677, hi := 1271351, k := 13232700659815, N0 := 70756831134862120802260561263369381785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (2087, 1), (467477, 1), (4858562144081973272339, 1)], hprime := hprime_11477, heq := rfl },
  { C := 3380195, D := 1824768, P := 2488425493889, Q := 2304779742720, lo := 635742, hi := 1271481, k := 13230811249565, N0 := 70751145743212082553261929846501672035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2933906105876511820578972832117009, 1)], hprime := hprime_11478, heq := rfl },
  { C := 3380195, D := 1824768, P := 2488405497943, Q := 2304761222400, lo := 635755, hi := 1271507, k := 13230433367515, N0 := 70750008692292836281322161169603496485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2087, 1), (21704603, 1), (512501779, 1), (18053920196183, 1)], hprime := hprime_11479, heq := rfl },
  { C := 3380195, D := 1824768, P := 2488365506051, Q := 2304724181760, lo := 635781, hi := 1271559, k := 13229677603415, N0 := 70747734617865105115302581422282511785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (59795707, 1), (49063131797180930609242537, 1)], hprime := hprime_11480, heq := rfl },
  { C := 3380195, D := 1824768, P := 2488285522267, Q := 2304650100480, lo := 635833, hi := 1271664, k := 13228166075215, N0 := 70743186578652688294703252353542007985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (6053, 1), (511211, 1), (32225642591, 1), (187380869359, 1)], hprime := hprime_11481, heq := rfl },
  { C := 3380195, D := 1824768, P := 2488185542537, Q := 2304557498880, lo := 635899, hi := 1271794, k := 13226276664965, N0 := 70737501735217877602903773066181626235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (76994947, 1), (209422987, 1), (181918085694228601, 1)], hprime := hprime_11482, heq := rfl },
  { C := 3380195, D := 1824768, P := 2488165546591, Q := 2304538978560, lo := 635912, hi := 1271821, k := 13225898782915, N0 := 70736364793941676842403834815184916285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (29437, 1), (352511, 1), (913327, 1), (27013243, 1), (11457404017, 1)], hprime := hprime_11483, heq := rfl },
  { C := 3380195, D := 1824768, P := 2488105558753, Q := 2304483417600, lo := 635951, hi := 1271899, k := 13224765136765, N0 := 70732954024934597316623935275145519235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (127528336187894233819152674729143, 1)], hprime := hprime_11484, heq := rfl },
  { C := 3380195, D := 1824768, P := 1840056944839, Q := 1704258366720, lo := 6359758, hi := 12719513, k := 977985778315, N0 := 38685312125858812619869945557989543285, pe := [(5, 1), (7, 2), (13, 1), (17, 2), (53, 1), (83, 1), (3089, 1), (3092907669771362118153659, 1)], hprime := hprime_11485, heq := rfl },
  { C := 3380195, D := 1824768, P := 193009888537, Q := 178765762560, lo := 635975, hi := 1271946, k := 1025846847445, N0 := 425640860723359070622125366786086955, pe := [(5, 1), (7, 1), (373, 1), (5573, 1), (16183, 1), (3396739, 1), (154997537, 1), (686643613, 1)], hprime := hprime_11486, heq := rfl },
  { C := 3380195, D := 1824768, P := 2488005579023, Q := 2304390816000, lo := 636016, hi := 1272030, k := 13222875726515, N0 := 70727269592661207292723820084915633485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1459, 1), (89724391, 1), (115610293, 1), (193792655280967, 1)], hprime := hprime_11487, heq := rfl },
  { C := 3380195, D := 1824768, P := 2487885603347, Q := 2304279694080, lo := 636095, hi := 1272186, k := 13220608434215, N0 := 70720448575451514420503215527868800985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (17419, 1), (1891666246380605222199477329, 1)], hprime := hprime_11488, heq := rfl },
  { C := 3380195, D := 1824768, P := 2487765627671, Q := 2304168572160, lo := 636173, hi := 1272343, k := 13218341141915, N0 := 70713627887170958082602102248526365285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (64499, 1), (83208091, 1), (226997577588054593, 1)], hprime := hprime_11489, heq := rfl },
  { C := 3380195, D := 1824768, P := 2487705639833, Q := 2304113011200, lo := 636212, hi := 1272422, k := 13217207495765, N0 := 70710217666379106114021354837994296235, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (229, 1), (213237221, 1), (291973291, 1), (947749475243, 1)], hprime := hprime_11490, heq := rfl },
  { C := 3380195, D := 1824768, P := 2487625656049, Q := 2304038929920, lo := 636265, hi := 1272526, k := 13215695967565, N0 := 70705670833240189919260160454169914035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (28624157, 1), (6025392661203887483113061, 1)], hprime := hprime_11491, heq := rfl },
  { C := 3380195, D := 1824768, P := 2487465688481, Q := 2303890767360, lo := 636369, hi := 1272736, k := 13212672911165, N0 := 70696577605534539575497093390127012035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (3767, 1), (2394500579, 1), (507040357321172093, 1)], hprime := hprime_11492, heq := rfl },
  { C := 3380195, D := 1824768, P := 2487385704697, Q := 2303816686080, lo := 636422, hi := 1272840, k := 13211161382965, N0 := 70692031210967805426495220709908492235, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (157, 1), (455406982517247297706820325397, 1)], hprime := hprime_11493, heq := rfl },
  { C := 3380195, D := 1824768, P := 1840016952947, Q := 1704221326080, lo := 6364538, hi := 12729073, k := 977230014215, N0 := 38683630562449025274693987382188660985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3901268704362781, 1), (411182002147641919, 1)], hprime := hprime_11494, heq := rfl },
  { C := 3380195, D := 1824768, P := 2487325716859, Q := 2303761125120, lo := 636461, hi := 1272919, k := 13210027736815, N0 := 70688621510980419637253667822408384785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (83, 1), (167, 1), (641, 1), (5566488077, 1), (884613509445401, 1)], hprime := hprime_11495, heq := rfl },
  { C := 3380195, D := 1824768, P := 2487285724967, Q := 2303724084480, lo := 636487, hi := 1272971, k := 13209271972715, N0 := 70686348423340098074192561908200590485, pe := [(5, 1), (7, 2), (13, 1), (17, 2), (53, 1), (691, 1), (10016509, 1), (209342769368179645447, 1)], hprime := hprime_11496, heq := rfl },
  { C := 3380195, D := 1824768, P := 2487025777669, Q := 2303483320320, lo := 636657, hi := 1273312, k := 13204359506065, N0 := 70671574244527752694743995676299335535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7141073574169, 1), (410387374844521170461, 1)], hprime := hprime_11497, heq := rfl },
  { C := 3380195, D := 1824768, P := 2486985785777, Q := 2303446279680, lo := 636684, hi := 1273364, k := 13203603741965, N0 := 70669301430995044910282465826845205235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (313464862237, 1), (15872282021697916873, 1)], hprime := hprime_11498, heq := rfl },
  { C := 3380195, D := 1824768, P := 2486865810101, Q := 2303335157760, lo := 636762, hi := 1273521, k := 13201336449665, N0 := 70662483209683012579777537130285745535, pe := [(5, 1), (7, 4), (13, 1), (29, 1), (53, 1), (449, 1), (719, 1), (929843, 1), (14791883, 1), (66343929473, 1)], hprime := hprime_11499, heq := rfl },
  { C := 3380195, D := 1824768, P := 2486725838479, Q := 2303205515520, lo := 636854, hi := 1273705, k := 13198691275315, N0 := 70654529033882189091731144015842766285, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (307, 1), (59277310123198828587414502117, 1)], hprime := hprime_11500, heq := rfl },
  { C := 3380195, D := 1824768, P := 2486685846587, Q := 2303168474880, lo := 636880, hi := 1273757, k := 13197935511215, N0 := 70652256494457095085869190231142299985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (9213465800017, 1), (2917354764305696263, 1)], hprime := hprime_11501, heq := rfl },
  { C := 3380195, D := 1824768, P := 2486565870911, Q := 2303057352960, lo := 636959, hi := 1273915, k := 13195668218915, N0 := 70645439095467904091162989728843832285, pe := [(5, 1), (7, 1), (13, 2), (41, 1), (53, 1), (113, 1), (137393, 1), (10387888517, 1), (34079979385591, 1)], hprime := hprime_11502, heq := rfl },
  { C := 3380195, D := 1824768, P := 2486505883073, Q := 2303001792000, lo := 636998, hi := 1273993, k := 13194534572765, N0 := 70642030519321734794179698706833747235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7537, 1), (32701025962543, 1), (11885460527344879, 1)], hprime := hprime_11503, heq := rfl },
  { C := 3380195, D := 1824768, P := 2486325919559, Q := 2302835109120, lo := 637116, hi := 1274230, k := 13191133634315, N0 := 70631805284276931704709062557360087285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2928957299783409981534690547682359, 1)], hprime := hprime_11504, heq := rfl },
  { C := 3380195, D := 1824768, P := 2486065972261, Q := 2302594344960, lo := 637287, hi := 1274571, k := 13186221167665, N0 := 70617036806902952920131678472335043535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2928344881065849177695694732421109, 1)], hprime := hprime_11505, heq := rfl },
  { C := 3380195, D := 1824768, P := 2485906004693, Q := 2302446182400, lo := 637392, hi := 1274781, k := 13183198111265, N0 := 70607949280635669171239793555168352735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (50449081596937, 1), (58038084087012951997, 1)], hprime := hprime_11506, heq := rfl },
  { C := 3380195, D := 1824768, P := 2485886008747, Q := 2302427662080, lo := 637405, hi := 1274808, k := 13182820229215, N0 := 70606813380968400769418244350235565985, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (2161, 1), (93365710027, 1), (296156380693408913, 1)], hprime := hprime_11507, heq := rfl },
  { C := 3380195, D := 1824768, P := 1839936969163, Q := 1704147244800, lo := 6374121, hi := 12748238, k := 975718486015, N0 := 38680267545272496095781901456488361985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (106307, 1), (1174603, 1), (414369270791636576389, 1)], hprime := hprime_11508, heq := rfl },
  { C := 3380195, D := 1824768, P := 2485766033071, Q := 2302316540160, lo := 637484, hi := 1274965, k := 13180552936915, N0 := 70599998174840120003508652365966410285, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (68084612177926620990996294274013, 1)], hprime := hprime_11509, heq := rfl },
  { C := 3380195, D := 1824768, P := 2485706045233, Q := 2302260979200, lo := 637524, hi := 1275044, k := 13179419290765, N0 := 70596590695124405820923665602970981235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1925919731, 1), (5345102891, 1), (9806278248421, 1)], hprime := hprime_11510, heq := rfl },
  { C := 3380195, D := 1824768, P := 2485586069557, Q := 2302149857280, lo := 637603, hi := 1275202, k := 13177151998465, N0 := 70589775982389829856493310535258420735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (73709, 1), (2068144396177, 1), (1129546825150169, 1)], hprime := hprime_11511, heq := rfl },
  { C := 3380195, D := 1824768, P := 2485466093881, Q := 2302038735360, lo := 637681, hi := 1275360, k := 13174884706165, N0 := 70582961598584390426382446745250257035, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (21169, 1), (1039586489779877187310787717, 1)], hprime := hprime_11512, heq := rfl },
  { C := 3380195, D := 1824768, P := 2485426101989, Q := 2302001694720, lo := 637708, hi := 1275413, k := 13174128942065, N0 := 70580690210411274290638712432515179535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2926837661638452178753419549347509, 1)], hprime := hprime_11513, heq := rfl },
  { C := 3380195, D := 1824768, P := 2485366114151, Q := 2301946133760, lo := 637747, hi := 1275492, k := 13172995295915, N0 := 70577283196678503531673004979600979285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (102059, 1), (178523651, 1), (357753804241867799, 1)], hprime := hprime_11514, heq := rfl },
  { C := 3380195, D := 1824768, P := 2485286130367, Q := 2301872052480, lo := 637800, hi := 1275597, k := 13171483767715, N0 := 70572740639618362283065197205933755485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (4322759245357646645953011171907, 1)], hprime := hprime_11515, heq := rfl },
  { C := 3380195, D := 1824768, P := 2485186150637, Q := 2301779450880, lo := 637866, hi := 1275729, k := 13169594357465, N0 := 70567062648873896056255119537414973735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (277, 1), (593, 1), (10093, 1), (705013879, 1), (357655025422781, 1)], hprime := hprime_11516, heq := rfl },
  { C := 3380195, D := 1824768, P := 2484926203339, Q := 2301538686720, lo := 638037, hi := 1276071, k := 13164681890815, N0 := 70552300941957977603087264251805430785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (2789, 1), (25585360750155855767832011591, 1)], hprime := hprime_11517, heq := rfl },
  { C := 3380195, D := 1824768, P := 2484866215501, Q := 2301483125760, lo := 638077, hi := 1276150, k := 13163548244665, N0 := 70548894613494241290620496960775390535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (44683, 1), (2257681246440762871611009187, 1)], hprime := hprime_11518, heq := rfl },
  { C := 3380195, D := 1824768, P := 2484826223609, Q := 2301446085120, lo := 638103, hi := 1276203, k := 13162792480565, N0 := 70546623773536352712075914777547641035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2339, 1), (3127158357707, 1), (399952919914613833, 1)], hprime := hprime_11519, heq := rfl },
  { C := 3380195, D := 1824768, P := 2484586272257, Q := 2301223841280, lo := 638261, hi := 1276519, k := 13158257895965, N0 := 70532999501290339820887234659491403235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (114451, 1), (25555565481597254419593643339, 1)], hprime := hprime_11520, heq := rfl },
  { C := 3380195, D := 1824768, P := 2484326324959, Q := 2300983077120, lo := 638433, hi := 1276863, k := 13153345429315, N0 := 70518241357773400489513868215679492285, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (89, 1), (2557, 1), (35594776482860260785052603, 1)], hprime := hprime_11521, heq := rfl },
  { C := 3380195, D := 1824768, P := 2484266337121, Q := 2300927516160, lo := 638472, hi := 1276942, k := 13152211783165, N0 := 70514835851632505512845829118910444035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1223, 1), (10567951, 1), (4079585717, 1), (55457453334149, 1)], hprime := hprime_11522, heq := rfl },
  { C := 3380195, D := 1824768, P := 2484226345229, Q := 2300890475520, lo := 638499, hi := 1276995, k := 13151456019065, N0 := 70512565559889844491500399065190022535, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (13475249, 1), (981861378989849633491921, 1)], hprime := hprime_11523, heq := rfl },
  { C := 3380195, D := 1824768, P := 2484106369553, Q := 2300779353600, lo := 638578, hi := 1277153, k := 13149188726765, N0 := 70505754903947952450343769755831689235, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (20323, 1), (3508856656339280660935215923, 1)], hprime := hprime_11524, heq := rfl },
  { C := 3380195, D := 1824768, P := 2483966397931, Q := 2300649711360, lo := 638671, hi := 1277338, k := 13146543552415, N0 := 70497809554412292633203725926456690785, pe := [(5, 1), (7, 1), (13, 2), (23, 2), (29, 1), (53, 1), (67, 1), (20849, 1), (2045317, 1), (14452387, 1), (355002239, 1)], hprime := hprime_11525, heq := rfl },
  { C := 3380195, D := 1824768, P := 2483906410093, Q := 2300594150400, lo := 638710, hi := 1277417, k := 13145409906265, N0 := 70494404541665102458014923746244237735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2966803871, 1), (16477865947, 1), (59796749643097, 1)], hprime := hprime_11526, heq := rfl },
  { C := 3380195, D := 1824768, P := 2483806430363, Q := 2300501548800, lo := 638776, hi := 1277550, k := 13143520496015, N0 := 70488729703158194685099970822392591985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1456456327, 1), (2006942599145083687526557, 1)], hprime := hprime_11527, heq := rfl },
  { C := 3380195, D := 1824768, P := 1793326419037, Q := 1660976378880, lo := 63892130, hi := 127784257, k := 94875427465, N0 := 36745334889307139300656648367080463735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (322807, 1), (162769864486259626819065463, 1)], hprime := hprime_11528, heq := rfl },
  { C := 3380195, D := 1824768, P := 2483566479011, Q := 2300279304960, lo := 638935, hi := 1277867, k := 13138985911415, N0 := 70475111022707502877342642425311099785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (153813658288044136925789020647361, 1)], hprime := hprime_11529, heq := rfl },
  { C := 3380195, D := 1824768, P := 2483506491173, Q := 2300223744000, lo := 638975, hi := 1277947, k := 13137852265265, N0 := 70471706558175540259352992374605974735, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (1592329, 1), (11399054803206719228841581, 1)], hprime := hprime_11530, heq := rfl },
  { C := 3380195, D := 1824768, P := 2483386515497, Q := 2300112622080, lo := 639054, hi := 1278105, k := 13135584972965, N0 := 70464897875808467424113310731474022235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (150852431, 1), (667936612113265549823011, 1)], hprime := hprime_11531, heq := rfl },
  { C := 3380195, D := 1824768, P := 2483206551983, Q := 2299945939200, lo := 639173, hi := 1278344, k := 13132184034515, N0 := 70454685468999989173102834412471837485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (83880253, 1), (2048867912932583632690139, 1)], hprime := hprime_11532, heq := rfl },
  { C := 3380195, D := 1824768, P := 2483066580361, Q := 2299816296960, lo := 639266, hi := 1278529, k := 13129538860165, N0 := 70446742997594274031258339263010311035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2138977645193, 1), (1365738043002536621713, 1)], hprime := hprime_11533, heq := rfl },
  { C := 3380195, D := 1824768, P := 2483006592523, Q := 2299760736000, lo := 639306, hi := 1278609, k := 13128405214015, N0 := 70443339218331345859767629374189345985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4678319722059007, 1), (624399820644084677, 1)], hprime := hprime_11534, heq := rfl },
  { C := 3380195, D := 1824768, P := 2482726649279, Q := 2299501451520, lo := 639491, hi := 1278980, k := 13123114865315, N0 := 70427456002397882381255968283214376285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2920483350711087803493923627750959, 1)], hprime := hprime_11535, heq := rfl },
  { C := 3380195, D := 1824768, P := 2482666661441, Q := 2299445890560, lo := 639531, hi := 1279060, k := 13121981219165, N0 := 70424052689117897633384537704474640035, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (4931, 1), (52544257, 1), (6228636961, 1), (19885617377, 1)], hprime := hprime_11536, heq := rfl },
  { C := 3380195, D := 1824768, P := 1839757005649, Q := 1703980561920, lo := 6395790, hi := 12791577, k := 972317547565, N0 := 38672701291135152311498881449932334035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1049, 1), (434311, 1), (3519985910305679184027631, 1)], hprime := hprime_11537, heq := rfl },
  { C := 3380195, D := 1824768, P := 2482586677657, Q := 2299371809280, lo := 639584, hi := 1279166, k := 13120469690965, N0 := 70419515065994804399569099096373368235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (521, 1), (19471, 1), (12515607870014278740692873, 1)], hprime := hprime_11538, heq := rfl },
  { C := 3380195, D := 1824768, P := 2482486697927, Q := 2299279207680, lo := 639651, hi := 1279298, k := 13118580280715, N0 := 70413843242671648191249482884812026485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3271, 1), (3373, 1), (151681, 1), (35319971, 1), (49399479842183, 1)], hprime := hprime_11539, heq := rfl },
  { C := 3380195, D := 1824768, P := 2482426710089, Q := 2299223646720, lo := 639691, hi := 1279378, k := 13117446634565, N0 := 70410440258320799977697543583776687035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (661, 1), (232484890708997384644531862551, 1)], hprime := hprime_11540, heq := rfl },
  { C := 3380195, D := 1824768, P := 2482406714143, Q := 2299205126400, lo := 639704, hi := 1279405, k := 13117068752515, N0 := 70409305948477691491753535554415151485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (713318833, 1), (314858740883825238388091, 1)], hprime := hprime_11541, heq := rfl },
  { C := 3380195, D := 1824768, P := 2482166762791, Q := 2298982882560, lo := 639863, hi := 1279723, k := 13112534167915, N0 := 70395694943040185484784336970436251285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3271, 1), (1036630109, 1), (860903496024677751781, 1)], hprime := hprime_11542, heq := rfl },
  { C := 3380195, D := 1824768, P := 2482066783061, Q := 2298890280960, lo := 639930, hi := 1279856, k := 13110644757665, N0 := 70390024079093677501563236985512733535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7331, 1), (19081, 1), (20866975035183802019826719, 1)], hprime := hprime_11543, heq := rfl },
  { C := 3380195, D := 1824768, P := 2481926811439, Q := 2298760638720, lo := 640023, hi := 1280042, k := 13107999583315, N0 := 70382085253319225615093103497274938285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3677, 1), (793745422363630367780857684267, 1)], hprime := hprime_11544, heq := rfl },
  { C := 3380195, D := 1824768, P := 2481806835763, Q := 2298649516800, lo := 640102, hi := 1280202, k := 13105732291015, N0 := 70375280901852450481726723677250876985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2918319755415817975605503780935139, 1)], hprime := hprime_11545, heq := rfl },
  { C := 3380195, D := 1824768, P := 2481526892519, Q := 2298390232320, lo := 640289, hi := 1280574, k := 13100441942315, N0 := 70359405360932172804003192399378499285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (3659, 1), (65203, 1), (82076464016282868911083, 1)], hprime := hprime_11546, heq := rfl },
  { C := 3380195, D := 1824768, P := 2481506896573, Q := 2298371712000, lo := 640302, hi := 1280601, k := 13100064060265, N0 := 70358271462250484985958548467147459735, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (31, 1), (53, 1), (48794323, 1), (6674197619450226254177, 1)], hprime := hprime_11547, heq := rfl },
  { C := 3380195, D := 1824768, P := 1839697017811, Q := 1703925000960, lo := 6403047, hi := 12806091, k := 971183901415, N0 := 38670179370887272650564287086599189785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1603573683221533180616391751465859, 1)], hprime := hprime_11548, heq := rfl },
  { C := 3380195, D := 1824768, P := 2481386920897, Q := 2298260590080, lo := 640382, hi := 1280761, k := 13097796767965, N0 := 70351468262035687722710388119088787235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (58431697636043, 1), (1721628317661191087, 1)], hprime := hprime_11549, heq := rfl },
  { C := 3380195, D := 1824768, P := 2481286941167, Q := 2298167988480, lo := 640448, hi := 1280894, k := 13095907357715, N0 := 70345799179788669300386532555064085485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (67, 1), (65353, 1), (88211, 1), (397497337528891718021, 1)], hprime := hprime_11550, heq := rfl },
  { C := 3380195, D := 1824768, P := 2481266945221, Q := 2298149468160, lo := 640462, hi := 1280921, k := 13095529475665, N0 := 70344665390750026993781719048734511535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (619, 1), (51787, 1), (1332893, 1), (9753021294901803703, 1)], hprime := hprime_11551, heq := rfl },
  { C := 3380195, D := 1824768, P := 2481166965491, Q := 2298056866560, lo := 640528, hi := 1281054, k := 13093640065415, N0 := 70338996582610622350057439549463473785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (50588467, 1), (3391629952173161055935681, 1)], hprime := hprime_11552, heq := rfl },
  { C := 3380195, D := 1824768, P := 2481106977653, Q := 2298001305600, lo := 640568, hi := 1281134, k := 13092506419265, N0 := 70335595407370025075262702275802316735, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (131, 1), (157, 1), (525439, 1), (1612786037, 1), (990218851201, 1)], hprime := hprime_11553, heq := rfl },
  { C := 3380195, D := 1824768, P := 2480907018193, Q := 2297816102400, lo := 640702, hi := 1281400, k := 13088727598765, N0 := 70324258750467864012912659503898065235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (31167883, 1), (759789439, 1), (6481324092196463, 1)], hprime := hprime_11554, heq := rfl },
  { C := 3380195, D := 1824768, P := 2480867026301, Q := 2297779061760, lo := 640728, hi := 1281454, k := 13087971834665, N0 := 70321991528730477311882481375418680535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (323249, 1), (8856929, 1), (1540927062450738889, 1)], hprime := hprime_11555, heq := rfl },
  { C := 3380195, D := 1824768, P := 1839657025919, Q := 1703887960320, lo := 6407894, hi := 12815786, k := 970428137315, N0 := 38668498136406621839707820188502704285, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (8563087956151, 1), (3533163732915570053, 1)], hprime := hprime_11556, heq := rfl },
  { C := 3380195, D := 1824768, P := 2480687062787, Q := 2297612378880, lo := 640848, hi := 1281694, k := 13084570896215, N0 := 70311789483189799891935980304104994985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (109, 1), (2137, 1), (150810566884953079112169101, 1)], hprime := hprime_11557, heq := rfl },
  { C := 3380195, D := 1824768, P := 2480667066841, Q := 2297593858560, lo := 640862, hi := 1281720, k := 13084193014165, N0 := 70310655968258771363930742862529085035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2915639890867044219943219691583209, 1)], hprime := hprime_11558, heq := rfl },
  { C := 3380195, D := 1824768, P := 2480487103327, Q := 2297427175680, lo := 640982, hi := 1281961, k := 13080792075715, N0 := 70300454745040935279782969985476391485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (347, 1), (467, 1), (811, 1), (2304103, 1), (19527868855826519, 1)], hprime := hprime_11559, heq := rfl },
  { C := 3380195, D := 1824768, P := 2480387123597, Q := 2297334574080, lo := 641049, hi := 1282094, k := 13078902665465, N0 := 70294787718601020196955934907104169735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5328084347049899, 1), (547097545188789911, 1)], hprime := hprime_11560, heq := rfl },
  { C := 3380195, D := 1824768, P := 2480267147921, Q := 2297223452160, lo := 641129, hi := 1282254, k := 13076635373165, N0 := 70287987588391497254023026484286534035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (94022576750371535925334956136639, 1)], hprime := hprime_11561, heq := rfl },
  { C := 3380195, D := 1824768, P := 2480207160083, Q := 2297167891200, lo := 641169, hi := 1282335, k := 13075501727015, N0 := 70284587646635161982926381502016864985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (30313, 1), (96148810430916656594832905803, 1)], hprime := hprime_11562, heq := rfl },
  { C := 3380195, D := 1824768, P := 2480127176299, Q := 2297093809920, lo := 641222, hi := 1282441, k := 13073990198815, N0 := 70280054518876934718143990355875682785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5021, 1), (580436349532890202168053539479, 1)], hprime := hprime_11563, heq := rfl },
  { C := 3380195, D := 1824768, P := 2480067188461, Q := 2297038248960, lo := 641262, hi := 1282522, k := 13072856552665, N0 := 70276654768995929092067048618933578535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (167, 1), (2487601, 1), (539614073791269764296279, 1)], hprime := hprime_11564, heq := rfl },
  { C := 3380195, D := 1824768, P := 2480007200623, Q := 2296982688000, lo := 641302, hi := 1282602, k := 13071722906515, N0 := 70273255101347207599569979701417573485, pe := [(5, 1), (7, 4), (13, 1), (41, 1), (53, 1), (971, 1), (213405494971738882631866643, 1)], hprime := hprime_11565, heq := rfl },
  { C := 3380195, D := 1824768, P := 2479907220893, Q := 2296890086400, lo := 641369, hi := 1282736, k := 13069833496265, N0 := 70267589171337747631141248882060007735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (16737155483, 1), (6003273625838176441027, 1)], hprime := hprime_11566, heq := rfl },
  { C := 3380195, D := 1824768, P := 2479827237109, Q := 2296816005120, lo := 641423, hi := 1282843, k := 13068321968065, N0 := 70263056591794747923558009865426153535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (126681132240973501831906913188483, 1)], hprime := hprime_11567, heq := rfl },
  { C := 3380195, D := 1824768, P := 2479707261433, Q := 2296704883200, lo := 641503, hi := 1283003, k := 13066054675765, N0 := 70256257996587862140782727405229036235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1307, 1), (2393, 1), (931492713741887765828152739, 1)], hprime := hprime_11568, heq := rfl },
  { C := 3380195, D := 1824768, P := 2479487306027, Q := 2296501159680, lo := 641650, hi := 1283298, k := 13061897973215, N0 := 70243794759677301148996721630016573985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (937, 1), (13219, 1), (29669, 1), (7926465925154110898477, 1)], hprime := hprime_11569, heq := rfl },
  { C := 3380195, D := 1824768, P := 2479467310081, Q := 2296482639360, lo := 641664, hi := 1283324, k := 13061520091165, N0 := 70242661792961500178190636317947992035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (83, 1), (94332307, 1), (21883975744360529781017, 1)], hprime := hprime_11570, heq := rfl },
  { C := 3380195, D := 1824768, P := 2479427318189, Q := 2296445598720, lo := 641690, hi := 1283378, k := 13060764327065, N0 := 70240395886940659614438423300286194535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3441315489019, 1), (846399104498950564711, 1)], hprime := hprime_11571, heq := rfl },
  { C := 3380195, D := 1824768, P := 2479407322243, Q := 2296427078400, lo := 641704, hi := 1283405, k := 13060386445015, N0 := 70239262947635620021492295594692978985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16603, 1), (17443, 1), (10057381649942472482561891, 1)], hprime := hprime_11572, heq := rfl },
  { C := 3380195, D := 1824768, P := 2479067391161, Q := 2296112232960, lo := 641932, hi := 1283860, k := 13053962450165, N0 := 70220004377398777212265962529852001035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (86381, 1), (363757, 1), (419956681, 1), (7609243928173, 1)], hprime := hprime_11573, heq := rfl },
  { C := 3380195, D := 1824768, P := 2478927419539, Q := 2295982590720, lo := 642025, hi := 1284048, k := 13051317275815, N0 := 70212075145390807576780991307992445785, pe := [(5, 1), (7, 1), (13, 1), (31, 2), (53, 1), (3029710660412561280215831542019, 1)], hprime := hprime_11574, heq := rfl },
  { C := 3380195, D := 1824768, P := 2478887427647, Q := 2295945550080, lo := 642052, hi := 1284102, k := 13050561511715, N0 := 70209809732763671814508015206887243485, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (175162439, 1), (55220845314023738647901, 1)], hprime := hprime_11575, heq := rfl },
  { C := 3380195, D := 1824768, P := 2478627480349, Q := 2295704785920, lo := 642227, hi := 1284450, k := 13045649045065, N0 := 70195085441537034140182292760152836535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (367, 1), (417445492068661473111772360433, 1)], hprime := hprime_11576, heq := rfl },
  { C := 3380195, D := 1824768, P := 2478507504673, Q := 2295593664000, lo := 642307, hi := 1284611, k := 13043381752765, N0 := 70188290135621513700601923076999687235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (109, 1), (462277339, 1), (4443292887294261105803, 1)], hprime := hprime_11577, heq := rfl },
  { C := 3380195, D := 1824768, P := 2478387528997, Q := 2295482542080, lo := 642388, hi := 1284773, k := 13041114460465, N0 := 70181495158635129795341044671550934735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1291223, 1), (7540242359393, 1), (298915744913651, 1)], hprime := hprime_11578, heq := rfl },
  { C := 3380195, D := 1824768, P := 2478287549267, Q := 2295389940480, lo := 642455, hi := 1284907, k := 13039225050215, N0 := 70175832929078455838006590726367832985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (72733, 1), (40010023698497262634475501983, 1)], hprime := hprime_11579, heq := rfl },
  { C := 3380195, D := 1824768, P := 2478227561429, Q := 2295334379520, lo := 642495, hi := 1284988, k := 13038091404065, N0 := 70172435700987496975045748785159437535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3868427, 1), (9940451, 1), (75672623411400799717, 1)], hprime := hprime_11580, heq := rfl },
  { C := 3380195, D := 1824768, P := 2478027601969, Q := 2295149176320, lo := 642630, hi := 1285256, k := 13034312583565, N0 := 70161112201250797285475357121431058035, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (50101, 1), (120779, 1), (6671747, 1), (17501663, 1), (95759977, 1)], hprime := hprime_11581, heq := rfl },
  { C := 3380195, D := 1824768, P := 2477967614131, Q := 2295093615360, lo := 642670, hi := 1285337, k := 13033178937415, N0 := 70157715329499736334693964064402425785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (157, 1), (26251, 1), (547215769, 1), (11834708503243097, 1)], hprime := hprime_11582, heq := rfl },
  { C := 3380195, D := 1824768, P := 2477787650617, Q := 2294926932480, lo := 642791, hi := 1285579, k := 13029777998965, N0 := 70147525207640258283829021809873124235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (8831, 1), (440543, 1), (24119328026208065797943, 1)], hprime := hprime_11583, heq := rfl },
  { C := 3380195, D := 1824768, P := 2477627683049, Q := 2294778769920, lo := 642899, hi := 1285794, k := 13026754942565, N0 := 70138467942853535692330334441510939035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (75133, 1), (5598109063, 1), (9232410491737079, 1)], hprime := hprime_11584, heq := rfl },
  { C := 3380195, D := 1824768, P := 2477607687103, Q := 2294760249600, lo := 642912, hi := 1285821, k := 13026377060515, N0 := 70137335825871337435182934930178715485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (9473787156664670364814489600277, 1)], hprime := hprime_11585, heq := rfl },
  { C := 3380195, D := 1824768, P := 2477487711427, Q := 2294649127680, lo := 642993, hi := 1285983, k := 13024109768215, N0 := 70130543315853477537318241107512938985, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (61, 1), (926309, 1), (249803311, 1), (1549117596623497, 1)], hprime := hprime_11586, heq := rfl },
  { C := 3380195, D := 1824768, P := 2477307747913, Q := 2294482444800, lo := 643114, hi := 1286225, k := 13020708829765, N0 := 70120355167568818692370246519210018235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (4283, 1), (133669, 1), (957331, 1), (31768702230179891, 1)], hprime := hprime_11587, heq := rfl },
  { C := 3380195, D := 1824768, P := 2477207768183, Q := 2294389843200, lo := 643182, hi := 1286360, k := 13018819419515, N0 := 70114695404980668742431977156809892485, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (89, 2), (1979, 1), (8609, 1), (1179281, 1), (3290473, 1), (61013543, 1)], hprime := hprime_11588, heq := rfl },
  { C := 3380195, D := 1824768, P := 2477187772237, Q := 2294371322880, lo := 643195, hi := 1286387, k := 13018441537465, N0 := 70113563479873800130304280890805233735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (606422333798899, 1), (4794458752940235311, 1)], hprime := hprime_11589, heq := rfl },
  { C := 3380195, D := 1824768, P := 2477087792507, Q := 2294278721280, lo := 643262, hi := 1286522, k := 13016552127215, N0 := 70107903991393263958965587593158771985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1399883, 1), (122162821875521835265509649, 1)], hprime := hprime_11590, heq := rfl },
  { C := 3380195, D := 1824768, P := 2476887833047, Q := 2294093518080, lo := 643397, hi := 1286792, k := 13012773306715, N0 := 70096585699701226062787141159750008485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3639403, 1), (444949451, 1), (1795017861367381663, 1)], hprime := hprime_11591, heq := rfl },
  { C := 3380195, D := 1824768, P := 2476787853317, Q := 2294000916480, lo := 643465, hi := 1286927, k := 13010883896465, N0 := 70090926896489724337947388023987706735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (8167, 1), (4202117, 1), (8192641, 1), (9538759, 1), (154821047, 1)], hprime := hprime_11592, heq := rfl },
  { C := 3380195, D := 1824768, P := 2476667877641, Q := 2293889794560, lo := 643546, hi := 1287088, k := 13008616604165, N0 := 70084136634154297424599217932301975035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3473773, 1), (836625362343164809797043933, 1)], hprime := hprime_11593, heq := rfl },
  { C := 3380195, D := 1824768, P := 2476607889803, Q := 2293834233600, lo := 643586, hi := 1287169, k := 13007482958015, N0 := 70080741626335010168294942115598257985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (67, 1), (1885857112754117704932277970879, 1)], hprime := hprime_11594, heq := rfl },
  { C := 3380195, D := 1824768, P := 2476467918181, Q := 2293704591360, lo := 643681, hi := 1287359, k := 13004837783665, N0 := 70072820261215555978617803952168859535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (7666958648693081357481527219471, 1)], hprime := hprime_11595, heq := rfl },
  { C := 3380195, D := 1824768, P := 2476427926289, Q := 2293667550720, lo := 643708, hi := 1287413, k := 13004082019565, N0 := 70070557096270853200861351582043702035, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (1069, 1), (9249839, 1), (779462228999768860387, 1)], hprime := hprime_11596, heq := rfl },
  { C := 3380195, D := 1824768, P := 1839417074567, Q := 1703665716480, lo := 6437138, hi := 12874272, k := 965893552715, N0 := 38658411497024035554647831781234050485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (864679, 1), (1853966261963484825182961841, 1)], hprime := hprime_11597, heq := rfl },
  { C := 3380195, D := 1824768, P := 2476407930343, Q := 2293649030400, lo := 643721, hi := 1287440, k := 13003704137515, N0 := 70069425527503882500913104200218806485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (883, 1), (37740503, 1), (29852926897, 1), (171805500539, 1)], hprime := hprime_11598, heq := rfl },
  { C := 3380195, D := 1824768, P := 2476008011423, Q := 2293278624000, lo := 643992, hi := 1287980, k := 12996146496515, N0 := 70046796070917764952145189016996543485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (106243301, 1), (27340059375756111264333539, 1)], hprime := hprime_11599, heq := rfl }]
