-- fac_part_09.lean (t387): gap-table entries 3600..3999 (400 entries).
-- hprime_3600.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_3600 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (875579, 1), (34018487, 1), (28202996339775623867209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP875579
  · exact FacP9.primeP34018487
  · exact FacP24.primeP28202996339775623867209

private theorem hprime_3601 : ∀ q e, (q, e) ∈ [(5, 6), (7, 1), (19, 1), (41, 1), (1511, 1), (37718816653818709270557247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP41
  · exact FacP0.primeP1511
  · exact FacP26.primeP37718816653818709270557247

private theorem hprime_3602 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (138209838737805047452867069903326961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP30.primeP138209838737805047452867069903326961

private theorem hprime_3603 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (181, 1), (211, 1), (81591336494125065260545295633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP181
  · exact FacP0.primeP211
  · exact FacP28.primeP81591336494125065260545295633

private theorem hprime_3604 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (149, 1), (5429474430257, 1), (10420848511631447537159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP149
  · exact FacP16.primeP5429474430257
  · exact FacP24.primeP10420848511631447537159

private theorem hprime_3605 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1195554517, 1), (702507122714538536825263069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP1195554517
  · exact FacP27.primeP702507122714538536825263069

private theorem hprime_3606 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (67, 1), (148156633, 1), (90338821109, 1), (21780462351247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP67
  · exact FacP10.primeP148156633
  · exact FacP14.primeP90338821109
  · exact FacP17.primeP21780462351247

private theorem hprime_3607 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (197, 1), (86122415507, 1), (23240023968268310053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP14.primeP86122415507
  · exact FacP22.primeP23240023968268310053

private theorem hprime_3608 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (35509, 1), (71956229, 1), (65726961348249242854667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP35509
  · exact FacP9.primeP71956229
  · exact FacP24.primeP65726961348249242854667

private theorem hprime_3609 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2607089419892994749, 1), (3232830595124483333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP21.primeP2607089419892994749
  · exact FacP21.primeP3232830595124483333

private theorem hprime_3610 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23687, 1), (112621, 1), (67845467, 1), (1091312461570415069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP1.primeP23687
  · exact FacP3.primeP112621
  · exact FacP9.primeP67845467
  · exact FacP21.primeP1091312461570415069

private theorem hprime_3611 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (359, 1), (314149541, 1), (5136373409171645764223531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP359
  · exact FacP10.primeP314149541
  · exact FacP26.primeP5136373409171645764223531

private theorem hprime_3612 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (475865250547457, 1), (1764386244466601306869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP475865250547457
  · exact FacP23.primeP1764386244466601306869

private theorem hprime_3613 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (33829, 1), (205341602659, 1), (320883456737800993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP2.primeP33829
  · exact FacP14.primeP205341602659
  · exact FacP21.primeP320883456737800993

private theorem hprime_3614 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (1006799917548373565084994032752771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP1006799917548373565084994032752771

private theorem hprime_3615 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (137, 1), (45949, 1), (2221522360132590292133123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP137
  · exact FacP2.primeP45949
  · exact FacP25.primeP2221522360132590292133123

private theorem hprime_3616 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (839472388477730509405615408594868863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP839472388477730509405615408594868863

private theorem hprime_3617 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (13, 1), (6217867418827, 1), (1856790318831102952357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP16.primeP6217867418827
  · exact FacP23.primeP1856790318831102952357

private theorem hprime_3618 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (12254858517271, 1), (678096098698962476969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP16.primeP12254858517271
  · exact FacP23.primeP678096098698962476969

private theorem hprime_3619 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (103, 1), (1327, 1), (19031, 1), (26107, 1), (8911777066532951833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP103
  · exact FacP0.primeP1327
  · exact FacP1.primeP19031
  · exact FacP1.primeP26107
  · exact FacP22.primeP8911777066532951833

private theorem hprime_3620 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8425757095895122845293894923180813813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP8425757095895122845293894923180813813

private theorem hprime_3621 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (163, 1), (22441, 1), (88169, 1), (1536712520067662537954681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP163
  · exact FacP1.primeP22441
  · exact FacP3.primeP88169
  · exact FacP25.primeP1536712520067662537954681

private theorem hprime_3622 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (587, 1), (109950436403409445947783703319089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP587
  · exact FacP29.primeP109950436403409445947783703319089

private theorem hprime_3623 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (62989, 1), (425092169, 1), (67955347727, 1), (461067166271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP62989
  · exact FacP11.primeP425092169
  · exact FacP14.primeP67955347727
  · exact FacP15.primeP461067166271

private theorem hprime_3624 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (137, 1), (136472759, 1), (48550424765743501744289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP137
  · exact FacP10.primeP136472759
  · exact FacP24.primeP48550424765743501744289

private theorem hprime_3625 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (599, 1), (1063, 1), (6737, 1), (61049175059, 1), (3404486884359019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP599
  · exact FacP0.primeP1063
  · exact FacP0.primeP6737
  · exact FacP14.primeP61049175059
  · exact FacP19.primeP3404486884359019

private theorem hprime_3626 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (13679088127, 1), (43679350490692489858645387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP13679088127
  · exact FacP26.primeP43679350490692489858645387

private theorem hprime_3627 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (31, 1), (103128486169939770750031326593917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP29.primeP103128486169939770750031326593917

private theorem hprime_3628 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (79, 1), (3313, 1), (31153, 1), (3952605677078302424500571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP3313
  · exact FacP2.primeP31153
  · exact FacP25.primeP3952605677078302424500571

private theorem hprime_3629 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (151, 1), (24841630687270668972685190078926397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP151
  · exact FacP30.primeP24841630687270668972685190078926397

private theorem hprime_3630 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 3), (23, 1), (47, 1), (377703262351, 1), (1377660547824246643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP15.primeP377703262351
  · exact FacP21.primeP1377660547824246643

private theorem hprime_3631 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (167, 1), (619, 1), (81471716847597438760589662188359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP167
  · exact FacP0.primeP619
  · exact FacP29.primeP81471716847597438760589662188359

private theorem hprime_3632 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (1721, 1), (151248553, 1), (175118001599, 1), (448678320661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP1721
  · exact FacP10.primeP151248553
  · exact FacP14.primeP175118001599
  · exact FacP15.primeP448678320661

private theorem hprime_3633 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (967, 1), (867009936316358110783107279275851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP967
  · exact FacP30.primeP867009936316358110783107279275851

private theorem hprime_3634 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (2333, 1), (2887, 1), (33503, 1), (530389, 1), (19817321, 1), (39882984893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP0.primeP2333
  · exact FacP0.primeP2887
  · exact FacP2.primeP33503
  · exact FacP5.primeP530389
  · exact FacP8.primeP19817321
  · exact FacP13.primeP39882984893

private theorem hprime_3635 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (16273, 1), (25260343, 1), (2168617032464955562449373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP16273
  · exact FacP8.primeP25260343
  · exact FacP25.primeP2168617032464955562449373

private theorem hprime_3636 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (283, 1), (5569, 1), (6924991, 1), (571455918560001886171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP283
  · exact FacP0.primeP5569
  · exact FacP7.primeP6924991
  · exact FacP23.primeP571455918560001886171

private theorem hprime_3637 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (2281, 1), (217092485859057233754683566181513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP2281
  · exact FacP29.primeP217092485859057233754683566181513

private theorem hprime_3638 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (20443, 1), (22153, 1), (2571947591, 1), (45446376584936881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP20443
  · exact FacP1.primeP22153
  · exact FacP12.primeP2571947591
  · exact FacP20.primeP45446376584936881

private theorem hprime_3639 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1069, 1), (211083992734151, 1), (37301043913537710521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1069
  · exact FacP18.primeP211083992734151
  · exact FacP22.primeP37301043913537710521

private theorem hprime_3640 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (97, 1), (6301, 1), (16451, 1), (8461021, 1), (411194033, 1), (6460946207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP97
  · exact FacP0.primeP6301
  · exact FacP1.primeP16451
  · exact FacP7.primeP8461021
  · exact FacP10.primeP411194033
  · exact FacP12.primeP6460946207

private theorem hprime_3641 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 2), (67, 1), (160231, 1), (813377, 1), (245344043309079960881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP3.primeP160231
  · exact FacP5.primeP813377
  · exact FacP23.primeP245344043309079960881

private theorem hprime_3642 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (167525622637160662175433403449806977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP167525622637160662175433403449806977

private theorem hprime_3643 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2043169, 1), (302802443, 1), (1395880933, 1), (4340938992461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2043169
  · exact FacP10.primeP302802443
  · exact FacP11.primeP1395880933
  · exact FacP16.primeP4340938992461

private theorem hprime_3644 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (367, 1), (967, 1), (19973, 1), (163382911, 1), (1063484930893927637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP367
  · exact FacP0.primeP967
  · exact FacP1.primeP19973
  · exact FacP10.primeP163382911
  · exact FacP21.primeP1063484930893927637

private theorem hprime_3645 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (1607, 1), (2371, 1), (2253432151783, 1), (22789873703254477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP1607
  · exact FacP0.primeP2371
  · exact FacP16.primeP2253432151783
  · exact FacP20.primeP22789873703254477

private theorem hprime_3646 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (1181, 1), (7019, 1), (30118099637, 1), (164994304709242213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP1181
  · exact FacP0.primeP7019
  · exact FacP13.primeP30118099637
  · exact FacP20.primeP164994304709242213

private theorem hprime_3647 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (28307, 1), (18697665967, 1), (15895628402655933233597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP28307
  · exact FacP13.primeP18697665967
  · exact FacP24.primeP15895628402655933233597

private theorem hprime_3648 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (123757436124339550632664199083157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP29.primeP123757436124339550632664199083157

private theorem hprime_3649 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (103, 1), (16726077176671, 1), (4883216141684314650743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP17.primeP16726077176671
  · exact FacP24.primeP4883216141684314650743

private theorem hprime_3650 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (619, 1), (3049, 1), (429466969, 1), (1033004511291331568663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP619
  · exact FacP0.primeP3049
  · exact FacP11.primeP429466969
  · exact FacP23.primeP1033004511291331568663

private theorem hprime_3651 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (389, 1), (3191, 1), (6869, 1), (39659, 1), (332608681617315892171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP389
  · exact FacP0.primeP3191
  · exact FacP0.primeP6869
  · exact FacP2.primeP39659
  · exact FacP23.primeP332608681617315892171

private theorem hprime_3652 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (1215915202303849, 1), (3451109472018604301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP19.primeP1215915202303849
  · exact FacP21.primeP3451109472018604301

private theorem hprime_3653 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (733793, 1), (10695241158357820435520297399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP5.primeP733793
  · exact FacP27.primeP10695241158357820435520297399

private theorem hprime_3654 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (152567, 1), (55133001233301239689019868610471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP152567
  · exact FacP29.primeP55133001233301239689019868610471

private theorem hprime_3655 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (47, 1), (109, 1), (241, 1), (14471417927, 1), (161023985746574831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP47
  · exact FacP0.primeP109
  · exact FacP0.primeP241
  · exact FacP13.primeP14471417927
  · exact FacP20.primeP161023985746574831

private theorem hprime_3656 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (241, 1), (56230313, 1), (1512231311506103721050477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP241
  · exact FacP9.primeP56230313
  · exact FacP25.primeP1512231311506103721050477

private theorem hprime_3657 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (3493239133, 1), (47909859232816794217409521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP3493239133
  · exact FacP26.primeP47909859232816794217409521

private theorem hprime_3658 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (397, 1), (30859, 1), (99742613, 1), (3066525498921808425941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP397
  · exact FacP2.primeP30859
  · exact FacP9.primeP99742613
  · exact FacP24.primeP3066525498921808425941

private theorem hprime_3659 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (30014487761, 1), (1639836481861083612124199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP13.primeP30014487761
  · exact FacP25.primeP1639836481861083612124199

private theorem hprime_3660 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (202031, 1), (395854719937695539982380351461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP202031
  · exact FacP28.primeP395854719937695539982380351461

private theorem hprime_3661 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (125283274139, 1), (113178499749945834437593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP14.primeP125283274139
  · exact FacP25.primeP113178499749945834437593

private theorem hprime_3662 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (71, 1), (101, 1), (647, 1), (366031, 1), (4282618712402939610271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP101
  · exact FacP0.primeP647
  · exact FacP4.primeP366031
  · exact FacP24.primeP4282618712402939610271

private theorem hprime_3663 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (144536037581139791, 1), (13152011598651195671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP144536037581139791
  · exact FacP22.primeP13152011598651195671

private theorem hprime_3664 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (230863, 1), (8600213, 1), (4955132565659333229119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP4.primeP230863
  · exact FacP8.primeP8600213
  · exact FacP24.primeP4955132565659333229119

private theorem hprime_3665 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (61, 1), (127, 1), (39857, 1), (28650015077, 1), (20215577620577947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP61
  · exact FacP0.primeP127
  · exact FacP2.primeP39857
  · exact FacP13.primeP28650015077
  · exact FacP20.primeP20215577620577947

private theorem hprime_3666 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (199, 1), (211, 1), (81150177191, 1), (44538733948092238139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP199
  · exact FacP0.primeP211
  · exact FacP14.primeP81150177191
  · exact FacP22.primeP44538733948092238139

private theorem hprime_3667 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (197, 1), (277, 1), (443, 1), (1173589, 1), (22787388453105108000541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP197
  · exact FacP0.primeP277
  · exact FacP0.primeP443
  · exact FacP6.primeP1173589
  · exact FacP24.primeP22787388453105108000541

private theorem hprime_3668 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1283, 1), (2473, 1), (9730758482321, 1), (27074140214390537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1283
  · exact FacP0.primeP2473
  · exact FacP16.primeP9730758482321
  · exact FacP20.primeP27074140214390537

private theorem hprime_3669 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (281, 1), (309976529379860620458132468962129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP281
  · exact FacP29.primeP309976529379860620458132468962129

private theorem hprime_3670 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (1217, 1), (209039, 1), (117772254979305532407830887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1217
  · exact FacP4.primeP209039
  · exact FacP26.primeP117772254979305532407830887

private theorem hprime_3671 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1709, 1), (110119, 1), (308773, 1), (229615273, 1), (133452560389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1709
  · exact FacP3.primeP110119
  · exact FacP4.primeP308773
  · exact FacP10.primeP229615273
  · exact FacP14.primeP133452560389

private theorem hprime_3672 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (31, 1), (545588179, 1), (1270152513273632257496039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP11.primeP545588179
  · exact FacP25.primeP1270152513273632257496039

private theorem hprime_3673 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (370627896778087007, 1), (450892142226287681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP21.primeP370627896778087007
  · exact FacP21.primeP450892142226287681

private theorem hprime_3674 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (617, 1), (406787551, 1), (3328889617969976876310041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP617
  · exact FacP10.primeP406787551
  · exact FacP25.primeP3328889617969976876310041

private theorem hprime_3675 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (661, 1), (2111, 1), (2296324739, 1), (260744365660090538657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP661
  · exact FacP0.primeP2111
  · exact FacP12.primeP2296324739
  · exact FacP23.primeP260744365660090538657

private theorem hprime_3676 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (19037, 1), (27997, 1), (5900714777, 1), (18351758746090571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP1.primeP19037
  · exact FacP1.primeP27997
  · exact FacP12.primeP5900714777
  · exact FacP20.primeP18351758746090571

private theorem hprime_3677 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (285469, 1), (2092292273275346434763532195187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP285469
  · exact FacP28.primeP2092292273275346434763532195187

private theorem hprime_3678 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (423527207, 1), (28878217733273, 1), (68299073800933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP423527207
  · exact FacP17.primeP28878217733273
  · exact FacP17.primeP68299073800933

private theorem hprime_3679 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (1386767, 1), (189093867587, 1), (409670563204320031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1386767
  · exact FacP14.primeP189093867587
  · exact FacP21.primeP409670563204320031

private theorem hprime_3680 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (65168687, 1), (4263635993, 1), (107149712011498531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP9.primeP65168687
  · exact FacP12.primeP4263635993
  · exact FacP20.primeP107149712011498531

private theorem hprime_3681 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (11933, 1), (13187, 1), (162787, 1), (32603591478544879100587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP11933
  · exact FacP1.primeP13187
  · exact FacP4.primeP162787
  · exact FacP24.primeP32603591478544879100587

private theorem hprime_3682 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (23, 1), (41, 1), (54959, 1), (2965062365011246147205642731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP2.primeP54959
  · exact FacP27.primeP2965062365011246147205642731

private theorem hprime_3683 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8647, 1), (283181, 1), (3429641620754653554915782867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP8647
  · exact FacP4.primeP283181
  · exact FacP27.primeP3429641620754653554915782867

private theorem hprime_3684 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (47, 1), (1272629, 1), (69274441, 1), (1317824186335074487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP6.primeP1272629
  · exact FacP9.primeP69274441
  · exact FacP21.primeP1317824186335074487

private theorem hprime_3685 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (10553629, 1), (57235030093, 1), (17496911892777631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP8.primeP10553629
  · exact FacP14.primeP57235030093
  · exact FacP20.primeP17496911892777631

private theorem hprime_3686 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (31, 1), (23623, 1), (128102717, 1), (5265131475456783813031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP1.primeP23623
  · exact FacP10.primeP128102717
  · exact FacP24.primeP5265131475456783813031

private theorem hprime_3687 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (1770583, 1), (2235297277, 1), (7904280919169501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP6.primeP1770583
  · exact FacP12.primeP2235297277
  · exact FacP19.primeP7904280919169501

private theorem hprime_3688 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (9629, 1), (100469, 1), (986199827, 1), (874960242418682807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP9629
  · exact FacP3.primeP100469
  · exact FacP11.primeP986199827
  · exact FacP21.primeP874960242418682807

private theorem hprime_3689 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (349, 1), (2796797, 1), (13156867178244697336328447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP349
  · exact FacP6.primeP2796797
  · exact FacP26.primeP13156867178244697336328447

private theorem hprime_3690 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (293, 1), (11370965732026533732379555422839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP293
  · exact FacP29.primeP11370965732026533732379555422839

private theorem hprime_3691 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (6521, 1), (156057997, 1), (820179902250456539433049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP6521
  · exact FacP10.primeP156057997
  · exact FacP25.primeP820179902250456539433049

private theorem hprime_3692 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (6554239839497039, 1), (4912217019178184263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP19.primeP6554239839497039
  · exact FacP22.primeP4912217019178184263

private theorem hprime_3693 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (29, 1), (1892595239, 1), (661058712671463837069373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP12.primeP1892595239
  · exact FacP25.primeP661058712671463837069373

private theorem hprime_3694 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (534661154425126774161196830832175441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP534661154425126774161196830832175441

private theorem hprime_3695 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (5247294903121, 1), (159017625575261497866047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP16.primeP5247294903121
  · exact FacP25.primeP159017625575261497866047

private theorem hprime_3696 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (67, 1), (6113039, 1), (99835150643, 1), (4080866710630999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP7.primeP6113039
  · exact FacP14.primeP99835150643
  · exact FacP19.primeP4080866710630999

private theorem hprime_3697 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (90173, 1), (591127, 1), (1579312187, 1), (3215949703663721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP3.primeP90173
  · exact FacP5.primeP591127
  · exact FacP11.primeP1579312187
  · exact FacP19.primeP3215949703663721

private theorem hprime_3698 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (941, 1), (8484001, 1), (267353527316063028100206641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP941
  · exact FacP7.primeP8484001
  · exact FacP27.primeP267353527316063028100206641

private theorem hprime_3699 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (191487539, 1), (4355951120164298762241843047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP191487539
  · exact FacP27.primeP4355951120164298762241843047

private theorem hprime_3700 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (8597943809195219362833406078983341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP30.primeP8597943809195219362833406078983341

private theorem hprime_3701 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (547, 1), (160701547, 1), (215470702840896851749787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP547
  · exact FacP10.primeP160701547
  · exact FacP25.primeP215470702840896851749787

private theorem hprime_3702 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (11928128273, 1), (703386010951683348404176051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP11928128273
  · exact FacP27.primeP703386010951683348404176051

private theorem hprime_3703 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (1997, 1), (47111, 1), (246277, 1), (1439420611834718274163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1997
  · exact FacP2.primeP47111
  · exact FacP4.primeP246277
  · exact FacP23.primeP1439420611834718274163

private theorem hprime_3704 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (71, 1), (701, 1), (2341, 1), (7149521, 1), (34510905292165761577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP71
  · exact FacP0.primeP701
  · exact FacP0.primeP2341
  · exact FacP7.primeP7149521
  · exact FacP22.primeP34510905292165761577

private theorem hprime_3705 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (109, 1), (3907, 1), (377581, 1), (33607169, 1), (30782402147699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP109
  · exact FacP0.primeP3907
  · exact FacP4.primeP377581
  · exact FacP9.primeP33607169
  · exact FacP17.primeP30782402147699

private theorem hprime_3706 : ∀ q e, (q, e) ∈ [(7, 1), (13, 1), (17, 1), (23, 1), (29201, 1), (2647929398202514389929390329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP2.primeP29201
  · exact FacP27.primeP2647929398202514389929390329

private theorem hprime_3707 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (83, 1), (6761, 1), (8707, 1), (153127392230979864766748359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP0.primeP6761
  · exact FacP0.primeP8707
  · exact FacP26.primeP153127392230979864766748359

private theorem hprime_3708 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (17827, 1), (30593, 1), (358847, 1), (4259339252188049400551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP17827
  · exact FacP2.primeP30593
  · exact FacP4.primeP358847
  · exact FacP24.primeP4259339252188049400551

private theorem hprime_3709 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (1193, 1), (7649, 1), (961480048571580025808298679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP1193
  · exact FacP0.primeP7649
  · exact FacP27.primeP961480048571580025808298679

private theorem hprime_3710 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (1367, 1), (465410419503031, 1), (39459593882911421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1367
  · exact FacP18.primeP465410419503031
  · exact FacP20.primeP39459593882911421

private theorem hprime_3711 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (83, 1), (38993, 1), (1155713826268011473838671223469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP2.primeP38993
  · exact FacP28.primeP1155713826268011473838671223469

private theorem hprime_3712 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1549, 1), (5414012439737299790684485049161133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1549
  · exact FacP30.primeP5414012439737299790684485049161133

private theorem hprime_3713 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (13043, 1), (1060949, 1), (60215497780107303226623917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP13043
  · exact FacP6.primeP1060949
  · exact FacP26.primeP60215497780107303226623917

private theorem hprime_3714 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (113, 1), (241261, 1), (9306116117, 1), (2008520396359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP113
  · exact FacP4.primeP241261
  · exact FacP13.primeP9306116117
  · exact FacP16.primeP2008520396359

private theorem hprime_3715 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (739, 1), (2798167, 1), (1031772410348450528077217297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP739
  · exact FacP6.primeP2798167
  · exact FacP27.primeP1031772410348450528077217297

private theorem hprime_3716 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (41, 1), (944561, 1), (6309509, 1), (128622490755687001109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP5.primeP944561
  · exact FacP7.primeP6309509
  · exact FacP23.primeP128622490755687001109

private theorem hprime_3717 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (15809, 1), (45464518153, 1), (1159014505973210268731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP15809
  · exact FacP14.primeP45464518153
  · exact FacP23.primeP1159014505973210268731

private theorem hprime_3718 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (1231, 1), (131969, 1), (356179331, 1), (3988144826794903711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP1231
  · exact FacP3.primeP131969
  · exact FacP10.primeP356179331
  · exact FacP21.primeP3988144826794903711

private theorem hprime_3719 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (47, 1), (149333559600349, 1), (1825804699722391459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP18.primeP149333559600349
  · exact FacP21.primeP1825804699722391459

private theorem hprime_3720 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (557, 1), (3926147, 1), (380853795482135340615137257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP557
  · exact FacP7.primeP3926147
  · exact FacP27.primeP380853795482135340615137257

private theorem hprime_3721 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (199, 1), (3023, 1), (11249951, 1), (123061974787578974188967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP199
  · exact FacP0.primeP3023
  · exact FacP8.primeP11249951
  · exact FacP25.primeP123061974787578974188967

private theorem hprime_3722 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (901741, 1), (909075257, 1), (1040113693, 1), (110453468707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP5.primeP901741
  · exact FacP11.primeP909075257
  · exact FacP11.primeP1040113693
  · exact FacP14.primeP110453468707

private theorem hprime_3723 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 2), (294523, 1), (409449734867, 1), (1776244022626589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP4.primeP294523
  · exact FacP15.primeP409449734867
  · exact FacP19.primeP1776244022626589

private theorem hprime_3724 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (71, 1), (457, 1), (80935475921, 1), (48424224125067649981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP71
  · exact FacP0.primeP457
  · exact FacP14.primeP80935475921
  · exact FacP22.primeP48424224125067649981

private theorem hprime_3725 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1926151081, 1), (9464453207609, 1), (459752649689521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP1926151081
  · exact FacP16.primeP9464453207609
  · exact FacP18.primeP459752649689521

private theorem hprime_3726 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (64019, 1), (687073918904099, 1), (12142507896531997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP64019
  · exact FacP18.primeP687073918904099
  · exact FacP19.primeP12142507896531997

private theorem hprime_3727 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (37, 1), (4733, 1), (12932314693, 1), (74622367684155318187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP37
  · exact FacP0.primeP4733
  · exact FacP13.primeP12932314693
  · exact FacP22.primeP74622367684155318187

private theorem hprime_3728 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (853, 1), (3413, 1), (7789, 1), (25837236917, 1), (191603994909917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP853
  · exact FacP0.primeP3413
  · exact FacP0.primeP7789
  · exact FacP13.primeP25837236917
  · exact FacP18.primeP191603994909917

private theorem hprime_3729 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (1429, 1), (56163933126233, 1), (267530909911839851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP1429
  · exact FacP17.primeP56163933126233
  · exact FacP21.primeP267530909911839851

private theorem hprime_3730 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (48366211, 1), (62054481194639, 1), (277327534679353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP48366211
  · exact FacP17.primeP62054481194639
  · exact FacP18.primeP277327534679353

private theorem hprime_3731 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (211, 1), (22690643, 1), (11032203711849413325062671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP211
  · exact FacP8.primeP22690643
  · exact FacP26.primeP11032203711849413325062671

private theorem hprime_3732 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (179, 1), (14947, 1), (2560303, 1), (454309423, 1), (72595360769881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP179
  · exact FacP1.primeP14947
  · exact FacP6.primeP2560303
  · exact FacP11.primeP454309423
  · exact FacP17.primeP72595360769881

private theorem hprime_3733 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (6607, 1), (946697, 1), (6861133, 1), (91929128012997329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP6607
  · exact FacP5.primeP946697
  · exact FacP7.primeP6861133
  · exact FacP20.primeP91929128012997329

private theorem hprime_3734 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (63149, 1), (152266718434801, 1), (871425104315829611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP63149
  · exact FacP18.primeP152266718434801
  · exact FacP21.primeP871425104315829611

private theorem hprime_3735 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (221671, 1), (174909709258556086411975284259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP221671
  · exact FacP28.primeP174909709258556086411975284259

private theorem hprime_3736 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (3974491, 1), (467812253717, 1), (16983070668289139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP7.primeP3974491
  · exact FacP15.primeP467812253717
  · exact FacP20.primeP16983070668289139

private theorem hprime_3737 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (9619, 1), (86498097139019399804288280377231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP9619
  · exact FacP29.primeP86498097139019399804288280377231

private theorem hprime_3738 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (36189846541, 1), (231487696563801068457888083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP36189846541
  · exact FacP26.primeP231487696563801068457888083

private theorem hprime_3739 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (253863313733, 1), (252070265026580925385511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP15.primeP253863313733
  · exact FacP25.primeP252070265026580925385511

private theorem hprime_3740 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (3165259, 1), (3078553393, 1), (29504524474061086661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP7.primeP3165259
  · exact FacP12.primeP3078553393
  · exact FacP22.primeP29504524474061086661

private theorem hprime_3741 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (16589135417, 1), (10028981841800547741653117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP16589135417
  · exact FacP26.primeP10028981841800547741653117

private theorem hprime_3742 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (103, 1), (312373741342713557770106724618487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP103
  · exact FacP29.primeP312373741342713557770106724618487

private theorem hprime_3743 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (91938883, 1), (1653182837763592639931863531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP91938883
  · exact FacP27.primeP1653182837763592639931863531

private theorem hprime_3744 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (379, 1), (22100916354831514524153640370041019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP379
  · exact FacP30.primeP22100916354831514524153640370041019

private theorem hprime_3745 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (29, 1), (43, 1), (150043891, 1), (160270088067830609693339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP43
  · exact FacP10.primeP150043891
  · exact FacP25.primeP160270088067830609693339

private theorem hprime_3746 : ∀ q e, (q, e) ∈ [(5, 6), (7, 1), (23, 1), (59, 1), (3363071, 1), (1341346442699331212616347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP7.primeP3363071
  · exact FacP25.primeP1341346442699331212616347

private theorem hprime_3747 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (58579, 1), (36399762533998676167949509508339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP58579
  · exact FacP29.primeP36399762533998676167949509508339

private theorem hprime_3748 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (18192623639, 1), (45713108148984401399689007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP18192623639
  · exact FacP26.primeP45713108148984401399689007

private theorem hprime_3749 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3888394483, 1), (213870779550537512188837913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP3888394483
  · exact FacP26.primeP213870779550537512188837913

private theorem hprime_3750 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (317, 1), (2113, 1), (12503326226687958268800051999319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP317
  · exact FacP0.primeP2113
  · exact FacP29.primeP12503326226687958268800051999319

private theorem hprime_3751 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2237, 1), (1670538496277616774939329310995531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2237
  · exact FacP30.primeP1670538496277616774939329310995531

private theorem hprime_3752 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (112575756509, 1), (568186088703228946019401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP14.primeP112575756509
  · exact FacP25.primeP568186088703228946019401

private theorem hprime_3753 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (47, 1), (191, 1), (263, 1), (64453, 1), (6601828679238053462687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP191
  · exact FacP0.primeP263
  · exact FacP2.primeP64453
  · exact FacP24.primeP6601828679238053462687

private theorem hprime_3754 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (19, 1), (643, 1), (1049, 1), (8330702831703956585422803323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP643
  · exact FacP0.primeP1049
  · exact FacP27.primeP8330702831703956585422803323

private theorem hprime_3755 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (3109, 1), (2958419, 1), (394930663037, 1), (96953645981131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP3109
  · exact FacP7.primeP2958419
  · exact FacP15.primeP394930663037
  · exact FacP17.primeP96953645981131

private theorem hprime_3756 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (167, 1), (307, 1), (421, 1), (1237, 1), (2297, 1), (8102581, 1), (1673078119988467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP0.primeP307
  · exact FacP0.primeP421
  · exact FacP0.primeP1237
  · exact FacP0.primeP2297
  · exact FacP7.primeP8102581
  · exact FacP19.primeP1673078119988467

private theorem hprime_3757 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (29, 1), (9239, 1), (9473, 1), (180371, 1), (363175936396716000221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP9239
  · exact FacP1.primeP9473
  · exact FacP4.primeP180371
  · exact FacP23.primeP363175936396716000221

private theorem hprime_3758 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (258190007, 1), (1158009653, 1), (2780159548826083453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP258190007
  · exact FacP11.primeP1158009653
  · exact FacP21.primeP2780159548826083453

private theorem hprime_3759 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (476122601, 1), (235495393121, 1), (436027536300151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP11.primeP476122601
  · exact FacP14.primeP235495393121
  · exact FacP18.primeP436027536300151

private theorem hprime_3760 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1553, 1), (2689, 1), (61246056167243, 1), (75288923478397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1553
  · exact FacP0.primeP2689
  · exact FacP17.primeP61246056167243
  · exact FacP17.primeP75288923478397

private theorem hprime_3761 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (6007, 1), (138349559059987064761787797152757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP6007
  · exact FacP29.primeP138349559059987064761787797152757

private theorem hprime_3762 : ∀ q e, (q, e) ∈ [(7, 1), (120047, 1), (10469806908191, 1), (334660582169939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP3.primeP120047
  · exact FacP16.primeP10469806908191
  · exact FacP18.primeP334660582169939

private theorem hprime_3763 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (48017, 1), (14625843334783, 1), (11918117339706593581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP48017
  · exact FacP17.primeP14625843334783
  · exact FacP22.primeP11918117339706593581

private theorem hprime_3764 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (86179, 1), (6488411, 1), (7493587, 1), (15252239295216227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP3.primeP86179
  · exact FacP7.primeP6488411
  · exact FacP7.primeP7493587
  · exact FacP19.primeP15252239295216227

private theorem hprime_3765 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (271, 1), (6779, 1), (406650384284692030273690656979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP271
  · exact FacP0.primeP6779
  · exact FacP28.primeP406650384284692030273690656979

private theorem hprime_3766 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7792513, 1), (126867571903, 1), (8465487476638485457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP7792513
  · exact FacP14.primeP126867571903
  · exact FacP22.primeP8465487476638485457

private theorem hprime_3767 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (293, 1), (1201, 1), (102638610313719042948872152223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP293
  · exact FacP0.primeP1201
  · exact FacP28.primeP102638610313719042948872152223

private theorem hprime_3768 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (331, 1), (42577, 1), (830045467273590024134599069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP331
  · exact FacP2.primeP42577
  · exact FacP27.primeP830045467273590024134599069

private theorem hprime_3769 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (918301, 1), (5349937, 1), (33808889249839074998477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP918301
  · exact FacP7.primeP5349937
  · exact FacP24.primeP33808889249839074998477

private theorem hprime_3770 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (1433, 1), (292183, 1), (293340589, 1), (912457093705169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP1433
  · exact FacP4.primeP292183
  · exact FacP10.primeP293340589
  · exact FacP18.primeP912457093705169

private theorem hprime_3771 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (47, 1), (929877780404892221184537632134393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP30.primeP929877780404892221184537632134393

private theorem hprime_3772 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (151, 1), (211, 1), (49003, 1), (2910217, 1), (3709577, 1), (126441812536073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP151
  · exact FacP0.primeP211
  · exact FacP2.primeP49003
  · exact FacP7.primeP2910217
  · exact FacP7.primeP3709577
  · exact FacP18.primeP126441812536073

private theorem hprime_3773 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (743, 1), (3617, 1), (1910379300770226700830590893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP743
  · exact FacP0.primeP3617
  · exact FacP27.primeP1910379300770226700830590893

private theorem hprime_3774 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (1231, 1), (3559, 1), (2330536079, 1), (1411254904569233807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1231
  · exact FacP0.primeP3559
  · exact FacP12.primeP2330536079
  · exact FacP21.primeP1411254904569233807

private theorem hprime_3775 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (104036783, 1), (577570937297, 1), (62144534751856877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP104036783
  · exact FacP15.primeP577570937297
  · exact FacP20.primeP62144534751856877

private theorem hprime_3776 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1249, 1), (641964733, 1), (48691736879, 1), (21258544858273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1249
  · exact FacP11.primeP641964733
  · exact FacP14.primeP48691736879
  · exact FacP17.primeP21258544858273

private theorem hprime_3777 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (45263, 1), (662160369573679219939085208107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP2.primeP45263
  · exact FacP28.primeP662160369573679219939085208107

private theorem hprime_3778 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (9029, 1), (13807, 1), (31517, 1), (5067809, 1), (2112477581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP9029
  · exact FacP1.primeP13807
  · exact FacP2.primeP31517
  · exact FacP7.primeP5067809
  · exact FacP12.primeP2112477581

private theorem hprime_3779 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (152878801, 1), (136590494725377028262347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP10.primeP152878801
  · exact FacP25.primeP136590494725377028262347

private theorem hprime_3780 : ∀ q e, (q, e) ∈ [(5, 1), (17, 1), (23, 1), (523, 1), (6907211, 1), (595729741, 1), (879008283050479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP523
  · exact FacP7.primeP6907211
  · exact FacP11.primeP595729741
  · exact FacP18.primeP879008283050479

private theorem hprime_3781 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (26177, 1), (471313993561297624795563866957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP1.primeP26177
  · exact FacP28.primeP471313993561297624795563866957

private theorem hprime_3782 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (65845885377216497021239527762579377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP30.primeP65845885377216497021239527762579377

private theorem hprime_3783 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (71, 1), (5347, 1), (1086998855279, 1), (27293196337478147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP71
  · exact FacP0.primeP5347
  · exact FacP15.primeP1086998855279
  · exact FacP20.primeP27293196337478147

private theorem hprime_3784 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (431173, 1), (3292767659300092575523093867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP5.primeP431173
  · exact FacP27.primeP3292767659300092575523093867

private theorem hprime_3785 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1571, 1), (6323, 1), (110147857, 1), (1947225859978564065841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1571
  · exact FacP0.primeP6323
  · exact FacP10.primeP110147857
  · exact FacP23.primeP1947225859978564065841

private theorem hprime_3786 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (863333410703, 1), (421097338925860241959219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP863333410703
  · exact FacP25.primeP421097338925860241959219

private theorem hprime_3787 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (46093, 1), (494167, 1), (1513489, 1), (14266920256625387059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP2.primeP46093
  · exact FacP5.primeP494167
  · exact FacP6.primeP1513489
  · exact FacP22.primeP14266920256625387059

private theorem hprime_3788 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (811, 1), (1013460937493731, 1), (1009131813675823099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP811
  · exact FacP18.primeP1013460937493731
  · exact FacP21.primeP1009131813675823099

private theorem hprime_3789 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (421, 1), (3677, 1), (5861, 1), (20798720549, 1), (6511010953967699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP421
  · exact FacP0.primeP3677
  · exact FacP0.primeP5861
  · exact FacP13.primeP20798720549
  · exact FacP19.primeP6511010953967699

private theorem hprime_3790 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (389, 1), (62273, 1), (256392096369089660008787741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP389
  · exact FacP2.primeP62273
  · exact FacP26.primeP256392096369089660008787741

private theorem hprime_3791 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (829312910083725955790872687983286883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP829312910083725955790872687983286883

private theorem hprime_3792 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (283, 1), (170244612977741, 1), (32405991295890463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP18.primeP170244612977741
  · exact FacP20.primeP32405991295890463

private theorem hprime_3793 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (226396543, 1), (3662494278432715008196697491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP226396543
  · exact FacP27.primeP3662494278432715008196697491

private theorem hprime_3794 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (817177007, 1), (143219999957452202844079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP11.primeP817177007
  · exact FacP25.primeP143219999957452202844079

private theorem hprime_3795 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (173, 1), (25171, 1), (1827103, 1), (1074363069733399659223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP0.primeP173
  · exact FacP1.primeP25171
  · exact FacP6.primeP1827103
  · exact FacP23.primeP1074363069733399659223

private theorem hprime_3796 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (11717, 1), (23039, 1), (30963969050715705133296549071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP11717
  · exact FacP1.primeP23039
  · exact FacP28.primeP30963969050715705133296549071

private theorem hprime_3797 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (37019, 1), (9745041011, 1), (31240031441, 1), (56973997573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP37019
  · exact FacP13.primeP9745041011
  · exact FacP13.primeP31240031441
  · exact FacP14.primeP56973997573

private theorem hprime_3798 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (4831, 1), (12149, 1), (116044990177, 1), (16649075204790253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP4831
  · exact FacP1.primeP12149
  · exact FacP14.primeP116044990177
  · exact FacP20.primeP16649075204790253

private theorem hprime_3799 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (17921, 1), (1850308462708354404446270639539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP17921
  · exact FacP28.primeP1850308462708354404446270639539

private theorem hprime_3800 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2897, 1), (8693, 1), (32914343171723777174055304013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2897
  · exact FacP0.primeP8693
  · exact FacP28.primeP32914343171723777174055304013

private theorem hprime_3801 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (71, 1), (131, 1), (9267046160793919669522452453041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP71
  · exact FacP0.primeP131
  · exact FacP29.primeP9267046160793919669522452453041

private theorem hprime_3802 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (3119, 1), (41256003302070453294924048707399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP3119
  · exact FacP29.primeP41256003302070453294924048707399

private theorem hprime_3803 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (83, 1), (293, 1), (846401, 1), (21738551171, 1), (1198942163956583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP0.primeP293
  · exact FacP5.primeP846401
  · exact FacP13.primeP21738551171
  · exact FacP19.primeP1198942163956583

private theorem hprime_3804 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (1399, 1), (47237, 1), (3108577, 1), (253612787, 1), (429915206561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP1399
  · exact FacP2.primeP47237
  · exact FacP7.primeP3108577
  · exact FacP10.primeP253612787
  · exact FacP15.primeP429915206561

private theorem hprime_3805 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (6581, 1), (24337, 1), (1274929, 1), (242120222491994642633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP6581
  · exact FacP1.primeP24337
  · exact FacP6.primeP1274929
  · exact FacP23.primeP242120222491994642633

private theorem hprime_3806 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (47, 1), (2239, 1), (569747, 1), (1584031, 1), (130947367, 1), (12000534163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP2239
  · exact FacP5.primeP569747
  · exact FacP6.primeP1584031
  · exact FacP10.primeP130947367
  · exact FacP13.primeP12000534163

private theorem hprime_3807 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (120709, 1), (467241949, 1), (6303477043, 1), (2330456194879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP120709
  · exact FacP11.primeP467241949
  · exact FacP12.primeP6303477043
  · exact FacP16.primeP2330456194879

private theorem hprime_3808 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (227, 1), (757, 1), (4993, 1), (26789369461, 1), (5826606103217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP227
  · exact FacP0.primeP757
  · exact FacP0.primeP4993
  · exact FacP13.primeP26789369461
  · exact FacP16.primeP5826606103217

private theorem hprime_3809 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (61, 1), (14988911731, 1), (537463025607719144155217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP61
  · exact FacP13.primeP14988911731
  · exact FacP25.primeP537463025607719144155217

private theorem hprime_3810 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (41, 1), (47, 1), (2383, 1), (3007235505091809877893113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP47
  · exact FacP0.primeP2383
  · exact FacP25.primeP3007235505091809877893113

private theorem hprime_3811 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (9450681631, 1), (261664592957539222902797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP13.primeP9450681631
  · exact FacP25.primeP261664592957539222902797

private theorem hprime_3812 : ∀ q e, (q, e) ∈ [(5, 2), (23, 1), (41, 1), (239, 1), (57075111637, 1), (212135693088153691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP239
  · exact FacP14.primeP57075111637
  · exact FacP20.primeP212135693088153691

private theorem hprime_3813 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (277, 1), (2809702811, 1), (10732281133362460247489951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP277
  · exact FacP12.primeP2809702811
  · exact FacP26.primeP10732281133362460247489951

private theorem hprime_3814 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (19, 1), (23, 1), (311, 1), (373, 1), (54917, 1), (485533621, 1), (17079124755313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP311
  · exact FacP0.primeP373
  · exact FacP2.primeP54917
  · exact FacP11.primeP485533621
  · exact FacP17.primeP17079124755313

private theorem hprime_3815 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (27437, 1), (6016920492711277, 1), (40523867847310483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP27437
  · exact FacP19.primeP6016920492711277
  · exact FacP20.primeP40523867847310483

private theorem hprime_3816 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (863, 1), (102647, 1), (1072074419369, 1), (22420644775072829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP863
  · exact FacP3.primeP102647
  · exact FacP15.primeP1072074419369
  · exact FacP20.primeP22420644775072829

private theorem hprime_3817 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (547, 1), (19841, 1), (965658088719994458581514851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP547
  · exact FacP1.primeP19841
  · exact FacP27.primeP965658088719994458581514851

private theorem hprime_3818 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53, 1), (634937, 1), (2833276555873, 1), (838306011843673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP5.primeP634937
  · exact FacP16.primeP2833276555873
  · exact FacP18.primeP838306011843673

private theorem hprime_3819 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (223, 1), (9547322822639268229719537356904197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP223
  · exact FacP30.primeP9547322822639268229719537356904197

private theorem hprime_3820 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (37, 1), (16887967, 1), (1027915620090109373896553117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP37
  · exact FacP8.primeP16887967
  · exact FacP27.primeP1027915620090109373896553117

private theorem hprime_3821 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53, 1), (71, 1), (576509, 1), (2739087313, 1), (3724977545329861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP0.primeP71
  · exact FacP5.primeP576509
  · exact FacP12.primeP2739087313
  · exact FacP19.primeP3724977545329861

private theorem hprime_3822 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (8058227, 1), (5422097916073, 1), (576369934873619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP8058227
  · exact FacP16.primeP5422097916073
  · exact FacP18.primeP576369934873619

private theorem hprime_3823 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (53, 1), (1407495779, 1), (2219258773480741679282287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP11.primeP1407495779
  · exact FacP25.primeP2219258773480741679282287

private theorem hprime_3824 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (299682853, 1), (109170694613, 1), (56619368973367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP10.primeP299682853
  · exact FacP14.primeP109170694613
  · exact FacP17.primeP56619368973367

private theorem hprime_3825 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (1993, 1), (60821, 1), (696827, 1), (38954077, 1), (1920269495681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP0.primeP1993
  · exact FacP2.primeP60821
  · exact FacP5.primeP696827
  · exact FacP9.primeP38954077
  · exact FacP16.primeP1920269495681

private theorem hprime_3826 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (8933, 1), (19885714854664463533545243088141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP8933
  · exact FacP29.primeP19885714854664463533545243088141

private theorem hprime_3827 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (10806959, 1), (1079350729867767893106723343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP8.primeP10806959
  · exact FacP27.primeP1079350729867767893106723343

private theorem hprime_3828 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (2166752633, 1), (6474355284940494824416169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP12.primeP2166752633
  · exact FacP26.primeP6474355284940494824416169

private theorem hprime_3829 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (65543, 1), (25414245059171, 1), (5012000580772834769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP65543
  · exact FacP17.primeP25414245059171
  · exact FacP22.primeP5012000580772834769

private theorem hprime_3830 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2459, 1), (754681253, 1), (10322375594660784971711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2459
  · exact FacP11.primeP754681253
  · exact FacP24.primeP10322375594660784971711

private theorem hprime_3831 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (9521, 1), (605006340691, 1), (143634087763509445019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP9521
  · exact FacP15.primeP605006340691
  · exact FacP23.primeP143634087763509445019

private theorem hprime_3832 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (47, 1), (59239, 1), (95153, 1), (6306809, 1), (11401829649037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP47
  · exact FacP2.primeP59239
  · exact FacP3.primeP95153
  · exact FacP7.primeP6306809
  · exact FacP16.primeP11401829649037

private theorem hprime_3833 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (1153, 1), (64240302683, 1), (2397448791293818231301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP1153
  · exact FacP14.primeP64240302683
  · exact FacP23.primeP2397448791293818231301

private theorem hprime_3834 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (647, 1), (174659, 1), (155731950800487639454226873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP647
  · exact FacP4.primeP174659
  · exact FacP26.primeP155731950800487639454226873

private theorem hprime_3835 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (14731, 1), (56146701537386912628583764471599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP14731
  · exact FacP29.primeP56146701537386912628583764471599

private theorem hprime_3836 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2213, 1), (146021, 1), (2113594496113, 1), (3116285243966429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2213
  · exact FacP3.primeP146021
  · exact FacP16.primeP2113594496113
  · exact FacP19.primeP3116285243966429

private theorem hprime_3837 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (337, 2), (3561377, 1), (44319043, 1), (15017200445438119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP337
  · exact FacP7.primeP3561377
  · exact FacP9.primeP44319043
  · exact FacP19.primeP15017200445438119

private theorem hprime_3838 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1367, 1), (1451, 1), (681311, 1), (611972750232257815931161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1367
  · exact FacP0.primeP1451
  · exact FacP5.primeP681311
  · exact FacP25.primeP611972750232257815931161

private theorem hprime_3839 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (341458877, 1), (10338519137, 1), (33809819657280259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP341458877
  · exact FacP13.primeP10338519137
  · exact FacP20.primeP33809819657280259

private theorem hprime_3840 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (683, 1), (738781, 1), (12341932679400888214900939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP683
  · exact FacP5.primeP738781
  · exact FacP26.primeP12341932679400888214900939

private theorem hprime_3841 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (13267325912817190068926077193668213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP30.primeP13267325912817190068926077193668213

private theorem hprime_3842 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (4484911, 1), (993886268686760966564930083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP7.primeP4484911
  · exact FacP27.primeP993886268686760966564930083

private theorem hprime_3843 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (17, 1), (23, 2), (56768242293013, 1), (1490212258570006019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP17.primeP56768242293013
  · exact FacP21.primeP1490212258570006019

private theorem hprime_3844 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (74959, 1), (2561023, 1), (25597913851, 1), (10726222641709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP74959
  · exact FacP6.primeP2561023
  · exact FacP13.primeP25597913851
  · exact FacP16.primeP10726222641709

private theorem hprime_3845 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13721, 1), (608089831159304148636720871795669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP13721
  · exact FacP30.primeP608089831159304148636720871795669

private theorem hprime_3846 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (826851037798583460663916995852672023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP826851037798583460663916995852672023

private theorem hprime_3847 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (599, 1), (11437, 1), (24137351448031849039941886717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP599
  · exact FacP1.primeP11437
  · exact FacP28.primeP24137351448031849039941886717

private theorem hprime_3848 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (38611, 1), (90594974053121, 1), (1177938948331037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP2.primeP38611
  · exact FacP17.primeP90594974053121
  · exact FacP19.primeP1177938948331037

private theorem hprime_3849 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (687764647, 1), (12130260478511023038882225823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP687764647
  · exact FacP27.primeP12130260478511023038882225823

private theorem hprime_3850 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (113, 1), (9380131, 1), (43991033, 1), (7778733011565545611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP113
  · exact FacP8.primeP9380131
  · exact FacP9.primeP43991033
  · exact FacP22.primeP7778733011565545611

private theorem hprime_3851 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (853, 1), (3178667, 1), (4721723, 1), (1205637226282607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP853
  · exact FacP7.primeP3178667
  · exact FacP7.primeP4721723
  · exact FacP19.primeP1205637226282607

private theorem hprime_3852 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (1947593, 1), (660026560624213343462631689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP6.primeP1947593
  · exact FacP27.primeP660026560624213343462631689

private theorem hprime_3853 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6329, 1), (1277039, 1), (17935921, 1), (1936618959295698163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP6329
  · exact FacP6.primeP1277039
  · exact FacP8.primeP17935921
  · exact FacP21.primeP1936618959295698163

private theorem hprime_3854 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (47, 1), (461, 1), (7629326299534476791493087337729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP461
  · exact FacP29.primeP7629326299534476791493087337729

private theorem hprime_3855 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (733, 1), (179629656971, 1), (450966394016787373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP733
  · exact FacP14.primeP179629656971
  · exact FacP21.primeP450966394016787373

private theorem hprime_3856 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (143157071020819, 1), (743811384491533495103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP143157071020819
  · exact FacP23.primeP743811384491533495103

private theorem hprime_3857 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (6454382359, 1), (68009734615712248994832937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP12.primeP6454382359
  · exact FacP26.primeP68009734615712248994832937

private theorem hprime_3858 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (829, 1), (24571, 1), (20853072781, 1), (15138182778898603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP829
  · exact FacP1.primeP24571
  · exact FacP13.primeP20853072781
  · exact FacP19.primeP15138182778898603

private theorem hprime_3859 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (1013, 1), (73944251, 1), (428964483038979752579063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP1013
  · exact FacP9.primeP73944251
  · exact FacP25.primeP428964483038979752579063

private theorem hprime_3860 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (26403778201, 1), (324621459391, 1), (69619756730737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP26403778201
  · exact FacP15.primeP324621459391
  · exact FacP17.primeP69619756730737

private theorem hprime_3861 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (587, 1), (131676660289341936231342821272963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP587
  · exact FacP29.primeP131676660289341936231342821272963

private theorem hprime_3862 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (2271551127281725290716352506753441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP30.primeP2271551127281725290716352506753441

private theorem hprime_3863 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (165222637945145762637451837526025001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP165222637945145762637451837526025001

private theorem hprime_3864 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (89, 1), (9319, 1), (13751, 1), (199889, 1), (20124623, 1), (305174729669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP89
  · exact FacP0.primeP9319
  · exact FacP1.primeP13751
  · exact FacP4.primeP199889
  · exact FacP8.primeP20124623
  · exact FacP15.primeP305174729669

private theorem hprime_3865 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (197, 1), (409, 1), (1483, 1), (3083, 1), (521692572617103758310623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP0.primeP409
  · exact FacP0.primeP1483
  · exact FacP0.primeP3083
  · exact FacP25.primeP521692572617103758310623

private theorem hprime_3866 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (8515785844715139753509930664424499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP30.primeP8515785844715139753509930664424499

private theorem hprime_3867 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (31, 1), (29015309485480202961498198039551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP29.primeP29015309485480202961498198039551

private theorem hprime_3868 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (53, 1), (3116892782405451269215282576669279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP30.primeP3116892782405451269215282576669279

private theorem hprime_3869 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (769, 1), (3016693, 1), (5121337462781, 1), (69513543655807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP769
  · exact FacP7.primeP3016693
  · exact FacP16.primeP5121337462781
  · exact FacP17.primeP69513543655807

private theorem hprime_3870 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (157, 1), (6899, 1), (43319, 1), (165079, 1), (317621, 1), (21416213864413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP157
  · exact FacP0.primeP6899
  · exact FacP2.primeP43319
  · exact FacP4.primeP165079
  · exact FacP4.primeP317621
  · exact FacP17.primeP21416213864413

private theorem hprime_3871 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2081, 1), (396795161701930379050336410530249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2081
  · exact FacP29.primeP396795161701930379050336410530249

private theorem hprime_3872 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (37, 1), (43, 1), (5462988629763598910935787029171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP43
  · exact FacP29.primeP5462988629763598910935787029171

private theorem hprime_3873 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (92761243, 1), (316984256747, 1), (18233869213937353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP92761243
  · exact FacP15.primeP316984256747
  · exact FacP20.primeP18233869213937353

private theorem hprime_3874 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (383, 1), (1039, 1), (982949833, 1), (734808938479559829841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP383
  · exact FacP0.primeP1039
  · exact FacP11.primeP982949833
  · exact FacP23.primeP734808938479559829841

private theorem hprime_3875 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (307, 1), (13147, 1), (15013, 1), (19121, 1), (865674812839337251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP307
  · exact FacP1.primeP13147
  · exact FacP1.primeP15013
  · exact FacP1.primeP19121
  · exact FacP21.primeP865674812839337251

private theorem hprime_3876 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (1065677, 1), (1099423947043, 1), (28185221431528859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1065677
  · exact FacP15.primeP1099423947043
  · exact FacP20.primeP28185221431528859

private theorem hprime_3877 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (7083389, 1), (1153804702430208069104762861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP7.primeP7083389
  · exact FacP27.primeP1153804702430208069104762861

private theorem hprime_3878 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (29, 1), (859, 1), (30196649008027, 1), (707402059011144919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP859
  · exact FacP17.primeP30196649008027
  · exact FacP21.primeP707402059011144919

private theorem hprime_3879 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (118927, 1), (5390228557539326794006548617183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP3.primeP118927
  · exact FacP29.primeP5390228557539326794006548617183

private theorem hprime_3880 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (311, 1), (853, 1), (272359, 1), (6356099, 1), (17793432934407653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP0.primeP311
  · exact FacP0.primeP853
  · exact FacP4.primeP272359
  · exact FacP7.primeP6356099
  · exact FacP20.primeP17793432934407653

private theorem hprime_3881 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (1088059018853, 1), (6916192949697936639737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP15.primeP1088059018853
  · exact FacP24.primeP6916192949697936639737

private theorem hprime_3882 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1079831, 1), (4032113, 1), (855382248395901885468319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1079831
  · exact FacP7.primeP4032113
  · exact FacP25.primeP855382248395901885468319

private theorem hprime_3883 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (67, 1), (2463155851346090741680901060496509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP30.primeP2463155851346090741680901060496509

private theorem hprime_3884 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (71, 1), (20959, 1), (119413620128975474225363627617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP71
  · exact FacP1.primeP20959
  · exact FacP28.primeP119413620128975474225363627617

private theorem hprime_3885 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (283, 1), (171497670931452998545991997994283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP29.primeP171497670931452998545991997994283

private theorem hprime_3886 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2411, 1), (1125994591, 1), (19401660294558503421121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2411
  · exact FacP11.primeP1125994591
  · exact FacP24.primeP19401660294558503421121

private theorem hprime_3887 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1753849, 1), (4750158716147795391531606252521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1753849
  · exact FacP29.primeP4750158716147795391531606252521

private theorem hprime_3888 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (937, 1), (5507, 1), (323233, 1), (17055628750849971626639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP937
  · exact FacP0.primeP5507
  · exact FacP4.primeP323233
  · exact FacP24.primeP17055628750849971626639

private theorem hprime_3889 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (6397, 1), (94849, 1), (20289247468091602773867323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP6397
  · exact FacP3.primeP94849
  · exact FacP26.primeP20289247468091602773867323

private theorem hprime_3890 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (619, 1), (6029, 1), (44199276684717024197881483411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP619
  · exact FacP0.primeP6029
  · exact FacP28.primeP44199276684717024197881483411

private theorem hprime_3891 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (2273507, 1), (47154979730492828760129073309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2273507
  · exact FacP28.primeP47154979730492828760129073309

private theorem hprime_3892 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (983, 1), (42177340279, 1), (423145671645558923393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP983
  · exact FacP13.primeP42177340279
  · exact FacP23.primeP423145671645558923393

private theorem hprime_3893 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (35456819, 1), (2035386197945955700145888711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP9.primeP35456819
  · exact FacP27.primeP2035386197945955700145888711

private theorem hprime_3894 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (63997, 1), (12883447681233757550021638148287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP63997
  · exact FacP29.primeP12883447681233757550021638148287

private theorem hprime_3895 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 2), (173, 1), (5179, 1), (161085731, 1), (19104175832653807799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP0.primeP5179
  · exact FacP10.primeP161085731
  · exact FacP22.primeP19104175832653807799

private theorem hprime_3896 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (47, 1), (1837399, 1), (3537751013, 1), (205500693362051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP6.primeP1837399
  · exact FacP12.primeP3537751013
  · exact FacP18.primeP205500693362051

private theorem hprime_3897 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (164867647936270501497050583140398019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP164867647936270501497050583140398019

private theorem hprime_3898 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (227, 1), (1498583, 1), (6249840528828426452686275571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP227
  · exact FacP6.primeP1498583
  · exact FacP27.primeP6249840528828426452686275571

private theorem hprime_3899 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (114013, 1), (2092613, 1), (3454769025673389972552197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP114013
  · exact FacP6.primeP2092613
  · exact FacP25.primeP3454769025673389972552197

private theorem hprime_3900 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (29, 1), (2687, 1), (412148027883963993993738024089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP2687
  · exact FacP28.primeP412148027883963993993738024089

private theorem hprime_3901 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (212633, 1), (17603943431, 1), (20913952043192337593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP4.primeP212633
  · exact FacP13.primeP17603943431
  · exact FacP22.primeP20913952043192337593

private theorem hprime_3902 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (30376141, 1), (83065573, 1), (28394718592263403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP9.primeP30376141
  · exact FacP9.primeP83065573
  · exact FacP20.primeP28394718592263403

private theorem hprime_3903 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1609, 1), (18149, 1), (27017, 1), (4717455374204102452203007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1609
  · exact FacP1.primeP18149
  · exact FacP1.primeP27017
  · exact FacP26.primeP4717455374204102452203007

private theorem hprime_3904 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (28457939, 1), (1224045541, 1), (23650002388375755211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP28457939
  · exact FacP11.primeP1224045541
  · exact FacP22.primeP23650002388375755211

private theorem hprime_3905 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (59, 1), (491, 1), (4774001, 1), (4158629639, 1), (286424159705539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP491
  · exact FacP7.primeP4774001
  · exact FacP12.primeP4158629639
  · exact FacP18.primeP286424159705539

private theorem hprime_3906 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (1621, 1), (4421, 1), (1418009, 1), (3331087, 1), (185727985405049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP0.primeP1621
  · exact FacP0.primeP4421
  · exact FacP6.primeP1418009
  · exact FacP7.primeP3331087
  · exact FacP18.primeP185727985405049

private theorem hprime_3907 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (43441, 1), (357635606675008079329803310423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP2.primeP43441
  · exact FacP28.primeP357635606675008079329803310423

private theorem hprime_3908 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (41, 1), (21713, 1), (121677967, 1), (106341882932338105207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP41
  · exact FacP1.primeP21713
  · exact FacP10.primeP121677967
  · exact FacP23.primeP106341882932338105207

private theorem hprime_3909 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2684053, 1), (3856243, 1), (8927249314446954259663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP2684053
  · exact FacP7.primeP3856243
  · exact FacP24.primeP8927249314446954259663

private theorem hprime_3910 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (313, 1), (1950256881623, 1), (28695281111651430253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP313
  · exact FacP16.primeP1950256881623
  · exact FacP22.primeP28695281111651430253

private theorem hprime_3911 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (3697, 1), (2891002634053, 1), (15405016499795193127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3697
  · exact FacP16.primeP2891002634053
  · exact FacP22.primeP15405016499795193127

private theorem hprime_3912 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 2), (409, 1), (216899, 1), (94111981, 1), (406900984277541241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP409
  · exact FacP4.primeP216899
  · exact FacP9.primeP94111981
  · exact FacP21.primeP406900984277541241

private theorem hprime_3913 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (37, 1), (523, 1), (30899677, 1), (448796430923134641316339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP37
  · exact FacP0.primeP523
  · exact FacP9.primeP30899677
  · exact FacP25.primeP448796430923134641316339

private theorem hprime_3914 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (489325357925731430345101914917063077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP489325357925731430345101914917063077

private theorem hprime_3915 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (823028732613197779474980715411356463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP823028732613197779474980715411356463

private theorem hprime_3916 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131, 1), (2113, 1), (30049154397615444426920444439947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP0.primeP2113
  · exact FacP29.primeP30049154397615444426920444439947

private theorem hprime_3917 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (29, 1), (61, 1), (12289, 1), (119871908218237178724359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP61
  · exact FacP1.primeP12289
  · exact FacP25.primeP119871908218237178724359

private theorem hprime_3918 : ∀ q e, (q, e) ∈ [(13, 1), (83, 1), (970661595762312335712594589937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP13
  · exact FacP0.primeP83
  · exact FacP28.primeP970661595762312335712594589937

private theorem hprime_3919 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (2084983, 1), (306856536274738539620287415333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP6.primeP2084983
  · exact FacP28.primeP306856536274738539620287415333

private theorem hprime_3920 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (174763, 1), (2255783, 1), (3463729, 1), (158008343, 1), (3814052789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP174763
  · exact FacP6.primeP2255783
  · exact FacP7.primeP3463729
  · exact FacP10.primeP158008343
  · exact FacP12.primeP3814052789

private theorem hprime_3921 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (98840503, 1), (71481980725826329795483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP9.primeP98840503
  · exact FacP24.primeP71481980725826329795483

private theorem hprime_3922 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (1567, 1), (2437, 1), (849161, 1), (229424368469114093773031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1567
  · exact FacP0.primeP2437
  · exact FacP5.primeP849161
  · exact FacP25.primeP229424368469114093773031

private theorem hprime_3923 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (653, 1), (5521, 1), (127079, 1), (114869873874453757475599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP653
  · exact FacP0.primeP5521
  · exact FacP3.primeP127079
  · exact FacP25.primeP114869873874453757475599

private theorem hprime_3924 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (653, 1), (1260130348270633035093253485777383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP653
  · exact FacP30.primeP1260130348270633035093253485777383

private theorem hprime_3925 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 2), (59, 1), (19057897, 1), (161649949, 1), (126744140019124637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP59
  · exact FacP8.primeP19057897
  · exact FacP10.primeP161649949
  · exact FacP20.primeP126744140019124637

private theorem hprime_3926 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (564973, 1), (1456033695642589084513503608161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP564973
  · exact FacP28.primeP1456033695642589084513503608161

private theorem hprime_3927 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (138356531, 1), (50440654391, 1), (40995367868662957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP10.primeP138356531
  · exact FacP14.primeP50440654391
  · exact FacP20.primeP40995367868662957

private theorem hprime_3928 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (29, 1), (7211, 1), (32679683, 1), (6335192206256481063193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP7211
  · exact FacP9.primeP32679683
  · exact FacP24.primeP6335192206256481063193

private theorem hprime_3929 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (35311, 1), (62477, 1), (543954487, 1), (843537540479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP2.primeP35311
  · exact FacP2.primeP62477
  · exact FacP11.primeP543954487
  · exact FacP15.primeP843537540479

private theorem hprime_3930 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (39047, 1), (149899661, 1), (32254331272478760452563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP2.primeP39047
  · exact FacP10.primeP149899661
  · exact FacP24.primeP32254331272478760452563

private theorem hprime_3931 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (616153873, 1), (266955682921427837280615151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP616153873
  · exact FacP27.primeP266955682921427837280615151

private theorem hprime_3932 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (15083, 1), (54521455277215451810715556717411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP15083
  · exact FacP29.primeP54521455277215451810715556717411

private theorem hprime_3933 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13750523, 1), (4163020231319, 1), (3235639864839587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP13750523
  · exact FacP16.primeP4163020231319
  · exact FacP19.primeP3235639864839587

private theorem hprime_3934 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2405677, 1), (7771271, 1), (444643610947056601584299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2405677
  · exact FacP7.primeP7771271
  · exact FacP25.primeP444643610947056601584299

private theorem hprime_3935 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (118269521, 1), (1710779405359, 1), (4063650379291637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP118269521
  · exact FacP15.primeP1710779405359
  · exact FacP19.primeP4063650379291637

private theorem hprime_3936 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (151, 1), (8819, 1), (441497424703, 1), (1264927522095627541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP151
  · exact FacP0.primeP8819
  · exact FacP15.primeP441497424703
  · exact FacP21.primeP1264927522095627541

private theorem hprime_3937 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (151, 1), (49759397, 1), (4452631689201991796988413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP151
  · exact FacP9.primeP49759397
  · exact FacP26.primeP4452631689201991796988413

private theorem hprime_3938 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (9403, 1), (5563081, 1), (621789583, 1), (50901757864541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP0.primeP9403
  · exact FacP7.primeP5563081
  · exact FacP11.primeP621789583
  · exact FacP17.primeP50901757864541

private theorem hprime_3939 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (164404006272988119077185471283924581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP164404006272988119077185471283924581

private theorem hprime_3940 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (2017, 1), (11423, 1), (7706447296251129268234765661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2017
  · exact FacP1.primeP11423
  · exact FacP27.primeP7706447296251129268234765661

private theorem hprime_3941 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (16214267, 1), (7751231802817, 1), (503069288953729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP8.primeP16214267
  · exact FacP16.primeP7751231802817
  · exact FacP18.primeP503069288953729

private theorem hprime_3942 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (103, 1), (2003, 1), (24749, 1), (1884539, 1), (863633791893837078071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP0.primeP2003
  · exact FacP1.primeP24749
  · exact FacP6.primeP1884539
  · exact FacP23.primeP863633791893837078071

private theorem hprime_3943 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (22032224131, 1), (1083155088245934331564129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP13.primeP22032224131
  · exact FacP25.primeP1083155088245934331564129

private theorem hprime_3944 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (83, 1), (919, 1), (373621, 1), (2044168714043, 1), (63814603370179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP0.primeP919
  · exact FacP4.primeP373621
  · exact FacP16.primeP2044168714043
  · exact FacP17.primeP63814603370179

private theorem hprime_3945 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1353802502519, 1), (440572787296823668743401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP1353802502519
  · exact FacP25.primeP440572787296823668743401

private theorem hprime_3946 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (37, 1), (14699, 1), (139242611, 1), (27735012069867483707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP37
  · exact FacP1.primeP14699
  · exact FacP10.primeP139242611
  · exact FacP22.primeP27735012069867483707

private theorem hprime_3947 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (881, 1), (389087190707377, 1), (1126615236421790663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP881
  · exact FacP18.primeP389087190707377
  · exact FacP21.primeP1126615236421790663

private theorem hprime_3948 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (347, 1), (57755887948432356689042512472651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP347
  · exact FacP29.primeP57755887948432356689042512472651

private theorem hprime_3949 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (227, 1), (145381447763, 1), (469753556081532740873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP14.primeP145381447763
  · exact FacP23.primeP469753556081532740873

private theorem hprime_3950 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13008601, 1), (13099507, 1), (100321201, 1), (8101923171109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP13008601
  · exact FacP8.primeP13099507
  · exact FacP9.primeP100321201
  · exact FacP16.primeP8101923171109

private theorem hprime_3951 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (73, 1), (83, 1), (883, 1), (7375633, 1), (366913297741096713413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP73
  · exact FacP0.primeP83
  · exact FacP0.primeP883
  · exact FacP7.primeP7375633
  · exact FacP23.primeP366913297741096713413

private theorem hprime_3952 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (6277, 1), (5113029187545200670600727097863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP6277
  · exact FacP29.primeP5113029187545200670600727097863

private theorem hprime_3953 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (23, 1), (79, 1), (9151, 1), (520168919, 1), (17476091762153644483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP9151
  · exact FacP11.primeP520168919
  · exact FacP22.primeP17476091762153644483

private theorem hprime_3954 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (1051, 1), (38651, 1), (4565206232509677794886059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP1051
  · exact FacP2.primeP38651
  · exact FacP26.primeP4565206232509677794886059

private theorem hprime_3955 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (215695611467041102345703273481720431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP30.primeP215695611467041102345703273481720431

private theorem hprime_3956 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (89, 1), (97, 1), (2521, 1), (72352894700869, 1), (104301324634541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP97
  · exact FacP0.primeP2521
  · exact FacP17.primeP72352894700869
  · exact FacP17.primeP104301324634541

private theorem hprime_3957 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2523592944612346669, 1), (3291012574529917609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP21.primeP2523592944612346669
  · exact FacP21.primeP3291012574529917609

private theorem hprime_3958 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (797, 1), (2813663, 1), (26486273339, 1), (2764757409944227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP797
  · exact FacP6.primeP2813663
  · exact FacP13.primeP26486273339
  · exact FacP19.primeP2764757409944227

private theorem hprime_3959 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (571, 1), (12251, 1), (10740298747249, 1), (1014090054087967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP0.primeP571
  · exact FacP1.primeP12251
  · exact FacP16.primeP10740298747249
  · exact FacP18.primeP1014090054087967

private theorem hprime_3960 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (6733, 1), (14153, 1), (521727962643650255468359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP6733
  · exact FacP1.primeP14153
  · exact FacP25.primeP521727962643650255468359

private theorem hprime_3961 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (653, 1), (446231, 1), (9192091, 1), (306502081024384499663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP653
  · exact FacP5.primeP446231
  · exact FacP8.primeP9192091
  · exact FacP23.primeP306502081024384499663

private theorem hprime_3962 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3593, 1), (193261, 1), (519941069690585988903638461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3593
  · exact FacP4.primeP193261
  · exact FacP27.primeP519941069690585988903638461

private theorem hprime_3963 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (2140163, 1), (137340443, 1), (214826962675114209521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP6.primeP2140163
  · exact FacP10.primeP137340443
  · exact FacP23.primeP214826962675114209521

private theorem hprime_3964 : ∀ q e, (q, e) ∈ [(7, 1), (17, 2), (23, 1), (233293, 1), (252567249802319175383368201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP4.primeP233293
  · exact FacP26.primeP252567249802319175383368201

private theorem hprime_3965 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (227, 1), (144633315614831907918658301496313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP227
  · exact FacP29.primeP144633315614831907918658301496313

private theorem hprime_3966 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (57163479168451644172130344278721591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP57163479168451644172130344278721591

private theorem hprime_3967 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (431, 1), (4093, 1), (4706509416554456337491674688099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP431
  · exact FacP0.primeP4093
  · exact FacP29.primeP4706509416554456337491674688099

private theorem hprime_3968 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (663983, 1), (304825337, 1), (86275025680840638529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP5.primeP663983
  · exact FacP10.primeP304825337
  · exact FacP22.primeP86275025680840638529

private theorem hprime_3969 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1229939, 1), (40774343, 1), (26478329771, 1), (449118698771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1229939
  · exact FacP9.primeP40774343
  · exact FacP13.primeP26478329771
  · exact FacP15.primeP449118698771

private theorem hprime_3970 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (79, 1), (1064549, 1), (6326641, 1), (691304213, 1), (824493858961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP6.primeP1064549
  · exact FacP7.primeP6326641
  · exact FacP11.primeP691304213
  · exact FacP15.primeP824493858961

private theorem hprime_3971 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (6235263157, 1), (1004565891735291322319227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP12.primeP6235263157
  · exact FacP25.primeP1004565891735291322319227

private theorem hprime_3972 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (167, 1), (593, 1), (6447868216515578492380020325427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP167
  · exact FacP0.primeP593
  · exact FacP29.primeP6447868216515578492380020325427

private theorem hprime_3973 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1769303616372728627, 1), (4691207709539271119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP21.primeP1769303616372728627
  · exact FacP22.primeP4691207709539271119

private theorem hprime_3974 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (41, 1), (3836153858302373, 1), (6367726579916839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP19.primeP3836153858302373
  · exact FacP19.primeP6367726579916839

private theorem hprime_3975 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2971, 1), (11938896907351, 1), (10884924815648442833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2971
  · exact FacP16.primeP11938896907351
  · exact FacP22.primeP10884924815648442833

private theorem hprime_3976 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (2719, 1), (3273567898021235569231346050691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP2719
  · exact FacP29.primeP3273567898021235569231346050691

private theorem hprime_3977 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (493946114167193, 1), (127726142812532558477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP18.primeP493946114167193
  · exact FacP23.primeP127726142812532558477

private theorem hprime_3978 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (547, 1), (15170937205789572170166394108876391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP547
  · exact FacP30.primeP15170937205789572170166394108876391

private theorem hprime_3979 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (820058926109978967323047978760371337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP820058926109978967323047978760371337

private theorem hprime_3980 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (613, 1), (9199, 1), (36721, 1), (18206668783, 1), (2200506726674453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP613
  · exact FacP0.primeP9199
  · exact FacP2.primeP36721
  · exact FacP13.primeP18206668783
  · exact FacP19.primeP2200506726674453

private theorem hprime_3981 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (86501, 1), (256097853989021095542168375871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP3.primeP86501
  · exact FacP28.primeP256097853989021095542168375871

private theorem hprime_3982 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (112771, 1), (1383451, 1), (289392179242129284198583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP3.primeP112771
  · exact FacP6.primeP1383451
  · exact FacP25.primeP289392179242129284198583

private theorem hprime_3983 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (293342896719232499, 1), (432078435576133259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP21.primeP293342896719232499
  · exact FacP21.primeP432078435576133259

private theorem hprime_3984 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (42373, 1), (142319, 1), (924294116401, 1), (95164788895453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP42373
  · exact FacP3.primeP142319
  · exact FacP15.primeP924294116401
  · exact FacP17.primeP95164788895453

private theorem hprime_3985 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8641, 1), (168461021, 1), (5697655798475857394797523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP8641
  · exact FacP10.primeP168461021
  · exact FacP26.primeP5697655798475857394797523

private theorem hprime_3986 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (1153870709, 1), (8074432879, 1), (264850892211203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP11.primeP1153870709
  · exact FacP12.primeP8074432879
  · exact FacP18.primeP264850892211203

private theorem hprime_3987 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (42928483256442373382179984683863461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP42928483256442373382179984683863461

private theorem hprime_3988 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (90056402279, 1), (373413012179310648257969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP90056402279
  · exact FacP25.primeP373413012179310648257969

private theorem hprime_3989 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (1373, 1), (196467702089, 1), (57291257189496027913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1373
  · exact FacP14.primeP196467702089
  · exact FacP22.primeP57291257189496027913

private theorem hprime_3990 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (5700349, 1), (28735954328107487913232157477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP5700349
  · exact FacP28.primeP28735954328107487913232157477

private theorem hprime_3991 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (47, 1), (89, 1), (307, 1), (955051, 1), (30585675452098583275847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP47
  · exact FacP0.primeP89
  · exact FacP0.primeP307
  · exact FacP5.primeP955051
  · exact FacP24.primeP30585675452098583275847

private theorem hprime_3992 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (59, 1), (4591, 1), (930469, 1), (69125298819730723576421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP59
  · exact FacP0.primeP4591
  · exact FacP5.primeP930469
  · exact FacP24.primeP69125298819730723576421

private theorem hprime_3993 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (27271, 1), (62375514346583, 1), (4873333302080593891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP27271
  · exact FacP17.primeP62375514346583
  · exact FacP22.primeP4873333302080593891

private theorem hprime_3994 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (251, 1), (4937, 1), (15363997316764151039666812703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP251
  · exact FacP0.primeP4937
  · exact FacP27.primeP15363997316764151039666812703

private theorem hprime_3995 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (121600292632939363, 1), (1346406021881800637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP20.primeP121600292632939363
  · exact FacP21.primeP1346406021881800637

private theorem hprime_3996 : ∀ q e, (q, e) ∈ [(5, 1), (29, 1), (103, 1), (2036038819, 1), (2089534463607963177907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP29
  · exact FacP0.primeP103
  · exact FacP12.primeP2036038819
  · exact FacP23.primeP2089534463607963177907

private theorem hprime_3997 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4679, 1), (174938072507310664444032853142207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP4679
  · exact FacP29.primeP174938072507310664444032853142207

private theorem hprime_3998 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (266789321, 1), (82647928717, 1), (375864855384384749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP266789321
  · exact FacP14.primeP82647928717
  · exact FacP21.primeP375864855384384749

private theorem hprime_3999 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (25667, 1), (2315953661761, 1), (13768121377392329131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP25667
  · exact FacP16.primeP2315953661761
  · exact FacP22.primeP13768121377392329131

def facTablePart_09 : List BandCFacEntry := [
  { C := 125067215, D := 65691648, P := 207925083623, Q := 197929690560, lo := 591221, hi := 1182440, k := 43984662165815, N0 := 676240944209900919431328664832476317385, pe := [(5, 1), (7, 1), (23, 1), (875579, 1), (34018487, 1), (28202996339775623867209, 1)], hprime := hprime_3600, heq := rfl },
  { C := 125067215, D := 65691648, P := 17619564803, Q := 16772555520, lo := 591241, hi := 1182479, k := 3727137360275, N0 := 4855992946863377189323419330989078125, pe := [(5, 6), (7, 1), (19, 1), (41, 1), (1511, 1), (37718816653818709270557247, 1)], hprime := hprime_3601, heq := rfl },
  { C := 125067215, D := 65691648, P := 137348706409, Q := 130746067200, lo := 591252, hi := 1182502, k := 29053347210265, N0 := 295078005705213776311871194243603061735, pe := [(5, 1), (7, 1), (61, 1), (138209838737805047452867069903326961, 1)], hprime := hprime_3602, heq := rfl },
  { C := 125067215, D := 65691648, P := 10887224419, Q := 10363852800, lo := 591256, hi := 1182509, k := 2302958505715, N0 := 1854052565568042568582463804384342285, pe := [(5, 1), (7, 1), (17, 1), (181, 1), (211, 1), (81591336494125065260545295633, 1)], hprime := hprime_3603, heq := rfl },
  { C := 125067215, D := 65691648, P := 137345282663, Q := 130742808000, lo := 591361, hi := 1182719, k := 29047285974455, N0 := 295063294742552502183594554489804585545, pe := [(5, 1), (7, 1), (149, 1), (5429474430257, 1), (10420848511631447537159, 1)], hprime := hprime_3604, heq := rfl },
  { C := 125067215, D := 65691648, P := 207904625771, Q := 197910216000, lo := 591504, hi := 1183004, k := 43959355738235, N0 := 676107878847762078663971351994267301765, pe := [(5, 1), (7, 1), (23, 1), (1195554517, 1), (702507122714538536825263069, 1)], hprime := hprime_3605, heq := rfl },
  { C := 125067215, D := 65691648, P := 207901216129, Q := 197906970240, lo := 591551, hi := 1183098, k := 43955138000305, N0 := 676085702560342451498877185055013014095, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (67, 1), (148156633, 1), (90338821109, 1), (21780462351247, 1)], hprime := hprime_3606, heq := rfl },
  { C := 125067215, D := 65691648, P := 939289951, Q := 894136320, lo := 591675, hi := 1183348, k := 198545854255, N0 := 13800252869053173221443455367950545, pe := [(5, 1), (7, 1), (197, 1), (86122415507, 1), (23240023968268310053, 1)], hprime := hprime_3607, heq := rfl },
  { C := 125067215, D := 65691648, P := 207880758277, Q := 197887495680, lo := 591833, hi := 1183663, k := 43929831572725, N0 := 675952652473445766285104494622170577675, pe := [(5, 2), (7, 1), (23, 1), (35509, 1), (71956229, 1), (65726961348249242854667, 1)], hprime := hprime_3608, heq := rfl },
  { C := 125067215, D := 65691648, P := 137328163933, Q := 130726512000, lo := 591905, hi := 1183807, k := 29016979795405, N0 := 294989745429939498090560175064745644595, pe := [(5, 1), (7, 1), (2607089419892994749, 1), (3232830595124483333, 1)], hprime := hprime_3609, heq := rfl },
  { C := 125067215, D := 65691648, P := 91636115651, Q := 87230976000, lo := 591908, hi := 1183814, k := 19362288414035, N0 := 131347265348051756289902561643392225965, pe := [(5, 1), (7, 1), (19, 1), (23687, 1), (112621, 1), (67845467, 1), (1091312461570415069, 1)], hprime := hprime_3610, heq := rfl },
  { C := 125067215, D := 65691648, P := 172662566059, Q := 164362040640, lo := 59192573, hi := 118385142, k := 364816493755, N0 := 466319253884164177947590137096814072645, pe := [(5, 1), (7, 1), (23, 1), (359, 1), (314149541, 1), (5136373409171645764223531, 1)], hprime := hprime_3611, heq := rfl },
  { C := 125067215, D := 65691648, P := 207870529351, Q := 197877758400, lo := 591975, hi := 1183946, k := 43917178358935, N0 := 675886132339896687963298920893188617065, pe := [(5, 1), (7, 1), (23, 1), (475865250547457, 1), (1764386244466601306869, 1)], hprime := hprime_3612, heq := rfl },
  { C := 125067215, D := 65691648, P := 8052274471, Q := 7665184800, lo := 592061, hi := 1184119, k := 1700969532535, N0 := 1014202861313671090797363843056579465, pe := [(5, 1), (7, 1), (13, 1), (33829, 1), (205341602659, 1), (320883456737800993, 1)], hprime := hprime_3613, heq := rfl },
  { C := 125067215, D := 65691648, P := 13272879101, Q := 12634824048, lo := 592095, hi := 1184188, k := 2803612528493, N0 := 2755611374329898447637628667644334227, pe := [(7, 1), (17, 1), (23, 1), (1006799917548373565084994032752771, 1)], hprime := hprime_3614, heq := rfl },
  { C := 125067215, D := 65691648, P := 320648147, Q := 305233920, lo := 592180, hi := 1184357, k := 67720399715, N0 := 1608218895734913825454957806793885, pe := [(5, 1), (23, 1), (137, 1), (45949, 1), (2221522360132590292133123, 1)], hprime := hprime_3615, heq := rfl },
  { C := 125067215, D := 65691648, P := 207853481141, Q := 197861529600, lo := 592210, hi := 1184418, k := 43896089669285, N0 := 675775272724573060071520403918869434715, pe := [(5, 1), (7, 1), (23, 1), (839472388477730509405615408594868863, 1)], hprime := hprime_3616, heq := rfl },
  { C := 125067215, D := 65691648, P := 91629225847, Q := 87224417280, lo := 592404, hi := 1184805, k := 19344635448775, N0 := 131327514807731429529814275733762093625, pe := [(5, 3), (7, 1), (13, 1), (6217867418827, 1), (1856790318831102952357, 1)], hprime := hprime_3617, heq := rfl },
  { C := 125067215, D := 65691648, P := 207833023289, Q := 197842055040, lo := 592494, hi := 1184984, k := 43870783241705, N0 := 675642253188160685964916958296760156695, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (12254858517271, 1), (678096098698962476969, 1)], hprime := hprime_3618, heq := rfl },
  { C := 125067215, D := 65691648, P := 7078429133, Q := 6738144000, lo := 5925430, hi := 11850856, k := 149403449405, N0 := 783719780621690188765531550533830595, pe := [(5, 1), (7, 1), (37, 1), (103, 1), (1327, 1), (19031, 1), (26107, 1), (8911777066532951833, 1)], hprime := hprime_3619, heq := rfl },
  { C := 125067215, D := 65691648, P := 137307621457, Q := 130706956800, lo := 592559, hi := 1185115, k := 28980612380545, N0 := 294901498356329299585286322311328483455, pe := [(5, 1), (7, 1), (8425757095895122845293894923180813813, 1)], hprime := hprime_3620, heq := rfl },
  { C := 125067215, D := 65691648, P := 137304197711, Q := 130703697600, lo := 592668, hi := 1185334, k := 28974551144735, N0 := 294886791794222718695688738032676759265, pe := [(5, 1), (7, 1), (17, 1), (163, 1), (22441, 1), (88169, 1), (1536712520067662537954681, 1)], hprime := hprime_3621, heq := rfl },
  { C := 125067215, D := 65691648, P := 207798926869, Q := 197809597440, lo := 592967, hi := 1185930, k := 43828605862405, N0 := 675420583056506073032167639222514367995, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (587, 1), (109950436403409445947783703319089, 1)], hprime := hprime_3622, heq := rfl },
  { C := 125067215, D := 65691648, P := 207788697943, Q := 197799860160, lo := 593109, hi := 1186214, k := 43815952648615, N0 := 675354089109086404230792846759875114585, pe := [(5, 1), (7, 1), (23, 1), (62989, 1), (425092169, 1), (67955347727, 1), (461067166271, 1)], hprime := hprime_3623, heq := rfl },
  { C := 125067215, D := 65691648, P := 6834927013, Q := 6506357760, lo := 593128, hi := 1186252, k := 1441219798165, N0 := 730727501993568719775356418780765035, pe := [(5, 1), (7, 1), (23, 1), (137, 1), (136472759, 1), (48550424765743501744289, 1)], hprime := hprime_3624, heq := rfl },
  { C := 125067215, D := 65691648, P := 44665194221, Q := 42518044800, lo := 593222, hi := 1186442, k := 9416645096285, N0 := 31205140610111135809335681784571415715, pe := [(5, 1), (7, 1), (599, 1), (1063, 1), (6737, 1), (61049175059, 1), (3404486884359019, 1)], hprime := hprime_3625, heq := rfl },
  { C := 125067215, D := 65691648, P := 175356183239, Q := 166926191040, lo := 5932466, hi := 11864929, k := 3696829458455, N0 := 480982416177304125936938537400091219945, pe := [(5, 1), (7, 1), (23, 1), (13679088127, 1), (43679350490692489858645387, 1)], hprime := hprime_3626, heq := rfl },
  { C := 125067215, D := 65691648, P := 18722264887, Q := 17822246400, lo := 593361, hi := 1186718, k := 3946246754695, N0 := 5482825967224847911925415478365597305, pe := [(5, 1), (7, 3), (31, 1), (103128486169939770750031326593917, 1)], hprime := hprime_3627, heq := rfl },
  { C := 125067215, D := 65691648, P := 15392920321, Q := 14652950400, lo := 593375, hi := 1186748, k := 3244412142385, N0 := 3706207518149514760061209779254033615, pe := [(5, 1), (23, 1), (79, 1), (3313, 1), (31153, 1), (3952605677078302424500571, 1)], hprime := hprime_3628, heq := rfl },
  { C := 125067215, D := 65691648, P := 91615446239, Q := 87211299840, lo := 593398, hi := 1186793, k := 19309329518255, N0 := 131288018182225485520641229567126008145, pe := [(5, 1), (7, 1), (151, 1), (24841630687270668972685190078926397, 1)], hprime := hprime_3629, heq := rfl },
  { C := 125067215, D := 65691648, P := 207761420807, Q := 197773894080, lo := 593488, hi := 1186973, k := 43782210745175, N0 := 675176787918601926578501099855602093225, pe := [(5, 2), (7, 1), (19, 3), (23, 1), (47, 1), (377703262351, 1), (1377660547824246643, 1)], hprime := hprime_3630, heq := rfl },
  { C := 125067215, D := 65691648, P := 137276807743, Q := 130677624000, lo := 593543, hi := 1187084, k := 28926061258255, N0 := 294769152499034151294945230228903221745, pe := [(5, 1), (7, 1), (167, 1), (619, 1), (81471716847597438760589662188359, 1)], hprime := hprime_3631, heq := rfl },
  { C := 125067215, D := 65691648, P := 207737553313, Q := 197751173760, lo := 593820, hi := 1187637, k := 43752686579665, N0 := 675021668470980703074726599321071423535, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (1721, 1), (151248553, 1), (175118001599, 1), (448678320661, 1)], hprime := hprime_3632, heq := rfl },
  { C := 125067215, D := 65691648, P := 207720505103, Q := 197734944960, lo := 594058, hi := 1188112, k := 43731597890015, N0 := 674910879776424225967448114943097073185, pe := [(5, 1), (7, 1), (23, 1), (967, 1), (867009936316358110783107279275851, 1)], hprime := hprime_3633, heq := rfl },
  { C := 125067215, D := 65691648, P := 137252841521, Q := 130654809600, lo := 594311, hi := 1188620, k := 28883632607585, N0 := 294666237368170937738515528604368416415, pe := [(5, 1), (7, 1), (89, 1), (2333, 1), (2887, 1), (33503, 1), (530389, 1), (19817321, 1), (39882984893, 1)], hprime := hprime_3634, heq := rfl },
  { C := 125067215, D := 65691648, P := 44661678799, Q := 42514698240, lo := 594315, hi := 1188626, k := 9398601124255, N0 := 31200228638669250826441259863974082145, pe := [(5, 1), (7, 1), (16273, 1), (25260343, 1), (2168617032464955562449373, 1)], hprime := hprime_3635, heq := rfl },
  { C := 125067215, D := 65691648, P := 24496678729, Q := 23319072000, lo := 594481, hi := 1188959, k := 5153635542265, N0 := 9386465791152767591045183535956777735, pe := [(5, 1), (7, 1), (43, 1), (283, 1), (5569, 1), (6924991, 1), (571455918560001886171, 1)], hprime := hprime_3636, heq := rfl },
  { C := 125067215, D := 65691648, P := 137245994029, Q := 130648291200, lo := 594531, hi := 1189060, k := 28871510135965, N0 := 294636836345483182365687762603718536035, pe := [(5, 1), (7, 1), (17, 1), (2281, 1), (217092485859057233754683566181513, 1)], hprime := hprime_3637, heq := rfl },
  { C := 125067215, D := 65691648, P := 10883271281, Q := 10360089600, lo := 594568, hi := 1189133, k := 2289299169185, N0 := 1852706384071717973691082400862494815, pe := [(5, 1), (7, 1), (20443, 1), (22153, 1), (2571947591, 1), (45446376584936881, 1)], hprime := hprime_3638, heq := rfl },
  { C := 125067215, D := 65691648, P := 137235722791, Q := 130638513600, lo := 594861, hi := 1189720, k := 28853326428535, N0 := 294592737561798232580620523274710435465, pe := [(5, 1), (7, 1), (1069, 1), (211083992734151, 1), (37301043913537710521, 1)], hprime := hprime_3639, heq := rfl },
  { C := 125067215, D := 65691648, P := 22488480689, Q := 21407379840, lo := 5949403, hi := 11898804, k := 472748641505, N0 := 7910560612392181504059650116736004895, pe := [(5, 1), (7, 1), (97, 1), (6301, 1), (16451, 1), (8461021, 1), (411194033, 1), (6460946207, 1)], hprime := hprime_3640, heq := rfl },
  { C := 125067215, D := 65691648, P := 207628444769, Q := 197647309440, lo := 595345, hi := 1190686, k := 43617718965905, N0 := 674312777942595706710728986900091824495, pe := [(5, 1), (7, 1), (17, 1), (23, 2), (67, 1), (160231, 1), (813377, 1), (245344043309079960881, 1)], hprime := hprime_3641, heq := rfl },
  { C := 125067215, D := 65691648, P := 207625035127, Q := 197644063680, lo := 595392, hi := 1190782, k := 43613501227975, N0 := 674290631114571665256119448885473082425, pe := [(5, 2), (7, 1), (23, 1), (167525622637160662175433403449806977, 1)], hprime := hprime_3642, heq := rfl },
  { C := 125067215, D := 65691648, P := 91587887023, Q := 87185064960, lo := 595397, hi := 1190791, k := 19238717657215, N0 := 131209042751752435546309239844350553985, pe := [(5, 1), (7, 1), (2043169, 1), (302802443, 1), (1395880933, 1), (4340938992461, 1)], hprime := hprime_3643, heq := rfl },
  { C := 125067215, D := 65691648, P := 52496105251, Q := 49972507200, lo := 595611, hi := 1191219, k := 11023230285235, N0 := 43106409952731820528121551367494322765, pe := [(5, 1), (7, 1), (367, 1), (967, 1), (19973, 1), (163382911, 1), (1063484930893927637, 1)], hprime := hprime_3644, heq := rfl },
  { C := 125067215, D := 65691648, P := 137211756569, Q := 130615699200, lo := 595633, hi := 1191264, k := 28810897777865, N0 := 294489853234817871694944209976202894135, pe := [(5, 1), (7, 1), (43, 1), (1607, 1), (2371, 1), (2253432151783, 1), (22789873703254477, 1)], hprime := hprime_3645, heq := rfl },
  { C := 125067215, D := 65691648, P := 91584442121, Q := 87181785600, lo := 595648, hi := 1191292, k := 19229891174585, N0 := 131199172493618820366144063248737689415, pe := [(5, 1), (7, 2), (13, 1), (1181, 1), (7019, 1), (30118099637, 1), (164994304709242213, 1)], hprime := hprime_3646, heq := rfl },
  { C := 125067215, D := 65691648, P := 137204909077, Q := 130609180800, lo := 595854, hi := 1191706, k := 28798775306245, N0 := 294460461013239502799474554925846517755, pe := [(5, 1), (7, 1), (28307, 1), (18697665967, 1), (15895628402655933233597, 1)], hprime := hprime_3647, heq := rfl },
  { C := 125067215, D := 65691648, P := 6677119249, Q := 6356125440, lo := 595926357, hi := 1191852712, k := 1401328705, N0 := 697373152560653367815062761833589695, pe := [(5, 1), (7, 2), (23, 1), (123757436124339550632664199083157, 1)], hprime := hprime_3648, heq := rfl },
  { C := 125067215, D := 65691648, P := 137201485331, Q := 130605921600, lo := 595965, hi := 1191927, k := 28792714070435, N0 := 294445765452519655006574609335061673565, pe := [(5, 1), (7, 1), (103, 1), (16726077176671, 1), (4883216141684314650743, 1)], hprime := hprime_3649, heq := rfl },
  { C := 125067215, D := 65691648, P := 207584119423, Q := 197605114560, lo := 595967, hi := 1191931, k := 43562888372815, N0 := 674024897546590028114605005748586110385, pe := [(5, 1), (7, 1), (23, 1), (619, 1), (3049, 1), (429466969, 1), (1033004511291331568663, 1)], hprime := hprime_3650, heq := rfl },
  { C := 125067215, D := 65691648, P := 69149590129, Q := 65825424000, lo := 596033, hi := 1192062, k := 14509891983265, N0 := 74794025365904277859417676194553456735, pe := [(5, 1), (7, 1), (19, 1), (389, 1), (3191, 1), (6869, 1), (39659, 1), (332608681617315892171, 1)], hprime := hprime_3651, heq := rfl },
  { C := 125067215, D := 65691648, P := 25081793747, Q := 23876059200, lo := 596140, hi := 1192278, k := 5262045418595, N0 := 9840221426470031128382022722096917405, pe := [(5, 1), (7, 1), (67, 1), (1215915202303849, 1), (3451109472018604301, 1)], hprime := hprime_3652, heq := rfl },
  { C := 125067215, D := 65691648, P := 15109285519, Q := 14382950400, lo := 596254, hi := 1192505, k := 3169255358815, N0 := 3570882358368261359532994243133505185, pe := [(5, 1), (7, 1), (13, 1), (733793, 1), (10695241158357820435520297399, 1)], hprime := hprime_3653, heq := rfl },
  { C := 125067215, D := 65691648, P := 137191214093, Q := 130596144000, lo := 596297, hi := 1192591, k := 28774530363005, N0 := 294401680970637458247214300300280516995, pe := [(5, 1), (7, 1), (152567, 1), (55133001233301239689019868610471, 1)], hprime := hprime_3654, heq := rfl },
  { C := 125067215, D := 65691648, P := 10461312319, Q := 9958415040, lo := 596365, hi := 1192727, k := 2193908650255, N0 := 1711827592578011609158837164835516145, pe := [(5, 1), (7, 1), (17, 1), (47, 1), (109, 1), (241, 1), (14471417927, 1), (161023985746574831, 1)], hprime := hprime_3655, heq := rfl },
  { C := 125067215, D := 65691648, P := 27920156753, Q := 26577936000, lo := 5968077, hi := 11936150, k := 585095903105, N0 := 12193341446127469593143848041981216895, pe := [(5, 1), (7, 1), (17, 1), (241, 1), (56230313, 1), (1512231311506103721050477, 1)], hprime := hprime_3656, heq := rfl },
  { C := 125067215, D := 65691648, P := 207522745867, Q := 197546690880, lo := 596831, hi := 1193658, k := 43486969090075, N0 := 673626395392602858103948770792040804325, pe := [(5, 2), (7, 1), (23, 1), (3493239133, 1), (47909859232816794217409521, 1)], hprime := hprime_3657, heq := rfl },
  { C := 125067215, D := 65691648, P := 91567217611, Q := 87165388800, lo := 596906, hi := 1193808, k := 19185758761435, N0 := 131149826771869131354072587336453590565, pe := [(5, 1), (7, 1), (397, 1), (30859, 1), (99742613, 1), (3066525498921808425941, 1)], hprime := hprime_3658, heq := rfl },
  { C := 125067215, D := 65691648, P := 207512516941, Q := 197536953600, lo := 596975, hi := 1193947, k := 43474315876285, N0 := 673559989823369946434027865103308187715, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (30014487761, 1), (1639836481861083612124199, 1)], hprime := hprime_3659, heq := rfl },
  { C := 125067215, D := 65691648, P := 13377257903, Q := 12734184960, lo := 597169, hi := 1194335, k := 2801653478015, N0 := 2799122372330639867336309967510605185, pe := [(5, 1), (7, 1), (202031, 1), (395854719937695539982380351461, 1)], hprime := hprime_3660, heq := rfl },
  { C := 125067215, D := 65691648, P := 207495468731, Q := 197520724800, lo := 597216, hi := 1194428, k := 43453227186635, N0 := 673449321148573262962057128196071245365, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (125283274139, 1), (113178499749945834437593, 1)], hprime := hprime_3661, heq := rfl },
  { C := 125067215, D := 65691648, P := 207471601237, Q := 197498004480, lo := 597553, hi := 1195103, k := 43423703021125, N0 := 673294400279100061654882718931306105275, pe := [(5, 2), (7, 1), (23, 2), (71, 1), (101, 1), (647, 1), (366031, 1), (4282618712402939610271, 1)], hprime := hprime_3662, heq := rfl },
  { C := 125067215, D := 65691648, P := 65219080357, Q := 62083768320, lo := 5976222, hi := 11952441, k := 1364870786965, N0 := 66532887494158247374366964640076566635, pe := [(5, 1), (7, 1), (144536037581139791, 1), (13152011598651195671, 1)], hprime := hprime_3663, heq := rfl },
  { C := 125067215, D := 65691648, P := 207454553027, Q := 197481775680, lo := 597794, hi := 1195585, k := 43402614331475, N0 := 673183753426077886116604299746021418925, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (230863, 1), (8600213, 1), (4955132565659333229119, 1)], hprime := hprime_3664, heq := rfl },
  { C := 125067215, D := 65691648, P := 137139857903, Q := 130547256000, lo := 597963, hi := 1195923, k := 28683611825855, N0 := 294181308067466773385552129221775694145, pe := [(5, 1), (7, 1), (47, 1), (61, 1), (127, 1), (39857, 1), (28650015077, 1), (20215577620577947, 1)], hprime := hprime_3665, heq := rfl },
  { C := 125067215, D := 65691648, P := 18427720477, Q := 17541861120, lo := 598150, hi := 1196297, k := 3853062989965, N0 := 5311667927504799478978942815733323635, pe := [(5, 1), (7, 1), (199, 1), (211, 1), (81150177191, 1), (44538733948092238139, 1)], hprime := hprime_3666, heq := rfl },
  { C := 125067215, D := 65691648, P := 137133010411, Q := 130540737600, lo := 598186, hi := 1196369, k := 28671489354235, N0 := 294151931247829830825459168334432949765, pe := [(5, 1), (7, 1), (13, 1), (197, 1), (277, 1), (443, 1), (1173589, 1), (22787388453105108000541, 1)], hprime := hprime_3667, heq := rfl },
  { C := 125067215, D := 65691648, P := 207410227681, Q := 197439580800, lo := 598422, hi := 1196842, k := 43347783738385, N0 := 672896114160680520187780429422088133615, pe := [(5, 1), (7, 1), (23, 1), (1283, 1), (2473, 1), (9730758482321, 1), (27074140214390537, 1)], hprime := hprime_3668, heq := rfl },
  { C := 125067215, D := 65691648, P := 91546548199, Q := 87145712640, lo := 598423, hi := 1196842, k := 19132799865655, N0 := 131090624157389955694846511786429164745, pe := [(5, 1), (7, 1), (43, 1), (281, 1), (309976529379860620458132468962129, 1)], hprime := hprime_3669, heq := rfl },
  { C := 125067215, D := 65691648, P := 91543103297, Q := 87142433280, lo := 598676, hi := 1197350, k := 19123973383025, N0 := 131080758354391050025684860843440479375, pe := [(5, 4), (7, 1), (1217, 1), (209039, 1), (117772254979305532407830887, 1)], hprime := hprime_3670, heq := rfl },
  { C := 125067215, D := 65691648, P := 1996071839, Q := 1900113600, lo := 5986825, hi := 11973646, k := 41698767215, N0 := 62321710676529516140806858979888785, pe := [(5, 1), (7, 1), (1709, 1), (110119, 1), (308773, 1), (229615273, 1), (133452560389, 1)], hprime := hprime_3671, heq := rfl },
  { C := 125067215, D := 65691648, P := 28586165263, Q := 27211968000, lo := 598910, hi := 1197817, k := 5969513375455, N0 := 12782019729408527624169515061900384545, pe := [(5, 1), (7, 1), (17, 1), (31, 1), (545588179, 1), (1270152513273632257496039, 1)], hprime := hprime_3672, heq := rfl },
  { C := 125067215, D := 65691648, P := 207369311977, Q := 197400631680, lo := 599004, hi := 1198004, k := 43297170883225, N0 := 672630655547057683010789189581799587175, pe := [(5, 2), (7, 1), (23, 1), (370627896778087007, 1), (450892142226287681, 1)], hprime := hprime_3673, heq := rfl },
  { C := 125067215, D := 65691648, P := 207362492693, Q := 197394140160, lo := 599101, hi := 1198199, k := 43288735407365, N0 := 672586417536534595332485523743540355835, pe := [(5, 1), (7, 1), (23, 1), (617, 1), (406787551, 1), (3328889617969976876310041, 1)], hprime := hprime_3674, heq := rfl },
  { C := 125067215, D := 65691648, P := 207359083051, Q := 197390894400, lo := 599149, hi := 1198296, k := 43284517669435, N0 := 672564299076817414191675998767459546565, pe := [(5, 1), (7, 1), (23, 1), (661, 1), (2111, 1), (2296324739, 1), (260744365660090538657, 1)], hprime := hprime_3675, heq := rfl },
  { C := 125067215, D := 65691648, P := 69125327723, Q := 65802327360, lo := 599174, hi := 1198345, k := 14428749877115, N0 := 74741548196296609365706536298214142085, pe := [(5, 1), (7, 1), (37, 1), (19037, 1), (27997, 1), (5900714777, 1), (18351758746090571, 1)], hprime := hprime_3676, heq := rfl },
  { C := 125067215, D := 65691648, P := 175325496461, Q := 166896979200, lo := 5992965, hi := 11985926, k := 3658869817085, N0 := 480814089282510096465336171643409350915, pe := [(5, 1), (7, 1), (23, 1), (285469, 1), (2092292273275346434763532195187, 1)], hprime := hprime_3677, heq := rfl },
  { C := 125067215, D := 65691648, P := 207342034841, Q := 197374665600, lo := 599392, hi := 1198781, k := 43263428979785, N0 := 672453712233675135471051453317543564215, pe := [(5, 1), (7, 1), (23, 1), (423527207, 1), (28878217733273, 1), (68299073800933, 1)], hprime := hprime_3678, heq := rfl },
  { C := 125067215, D := 65691648, P := 34668338963, Q := 33001758720, lo := 599570, hi := 1199138, k := 7231651943075, N0 := 18799822583045852726197488224839167325, pe := [(5, 2), (7, 1), (1386767, 1), (189093867587, 1), (409670563204320031, 1)], hprime := hprime_3679, heq := rfl },
  { C := 125067215, D := 65691648, P := 29428417357, Q := 28013731200, lo := 599669, hi := 1199335, k := 6137616384445, N0 := 13546325147929952592692755946760191555, pe := [(5, 1), (7, 1), (13, 1), (65168687, 1), (4263635993, 1), (107149712011498531, 1)], hprime := hprime_3680, heq := rfl },
  { C := 125067215, D := 65691648, P := 207321576989, Q := 197355191040, lo := 599684, hi := 1199364, k := 43238122552205, N0 := 672321020023880380369832773524718126195, pe := [(5, 1), (7, 1), (23, 1), (11933, 1), (13187, 1), (162787, 1), (32603591478544879100587, 1)], hprime := hprime_3681, heq := rfl },
  { C := 125067215, D := 65691648, P := 207318167347, Q := 197351945280, lo := 599732, hi := 1199462, k := 43233904814275, N0 := 672298905928518100815761712093027768125, pe := [(5, 4), (7, 1), (23, 1), (41, 1), (54959, 1), (2965062365011246147205642731, 1)], hprime := hprime_3682, heq := rfl },
  { C := 125067215, D := 65691648, P := 137081654221, Q := 130491849600, lo := 599864, hi := 1199726, k := 28580570817085, N0 := 293931651856446377285726926102796606915, pe := [(5, 1), (7, 1), (8647, 1), (283181, 1), (3429641620754653554915782867, 1)], hprime := hprime_3683, heq := rfl },
  { C := 125067215, D := 65691648, P := 69118395607, Q := 65795728320, lo := 600078, hi := 1200153, k := 14405566418215, N0 := 74726558101804187191400145825044935385, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (47, 1), (1272629, 1), (69274441, 1), (1317824186335074487, 1)], hprime := hprime_3684, heq := rfl },
  { C := 125067215, D := 65691648, P := 207290890211, Q := 197325979200, lo := 600122, hi := 1200241, k := 43200162910835, N0 := 672122006258684569143408611272676257165, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (10553629, 1), (57235030093, 1), (17496911892777631, 1)], hprime := hprime_3685, heq := rfl },
  { C := 125067215, D := 65691648, P := 137071382983, Q := 130482072000, lo := 600201, hi := 1200399, k := 28562387109655, N0 := 293887605879417746364808352475549530345, pe := [(5, 1), (7, 1), (17, 1), (31, 1), (23623, 1), (128102717, 1), (5265131475456783813031, 1)], hprime := hprime_3686, heq := rfl },
  { C := 125067215, D := 65691648, P := 6832978769, Q := 6504503040, lo := 600363, hi := 1200724, k := 1423444261505, N0 := 730310969883082419161629265911104895, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (1770583, 1), (2235297277, 1), (7904280919169501, 1)], hprime := hprime_3687, heq := rfl },
  { C := 125067215, D := 65691648, P := 207270432359, Q := 197306504640, lo := 600414, hi := 1200826, k := 43174856483255, N0 := 671989346781551575942728408062779203145, pe := [(5, 1), (7, 1), (23, 1), (9629, 1), (100469, 1), (986199827, 1), (874960242418682807, 1)], hprime := hprime_3688, heq := rfl },
  { C := 125067215, D := 65691648, P := 207267022717, Q := 197303258880, lo := 600463, hi := 1200923, k := 43170638745325, N0 := 671967238141632923372080426061576909075, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (349, 1), (2796797, 1), (13156867178244697336328447, 1)], hprime := hprime_3689, heq := rfl },
  { C := 125067215, D := 65691648, P := 18718523801, Q := 17818684800, lo := 600476, hi := 1200949, k := 3898706816585, N0 := 5480634918350808861000960020477055415, pe := [(5, 1), (7, 1), (47, 1), (293, 1), (11370965732026533732379555422839, 1)], hprime := hprime_3690, heq := rfl },
  { C := 125067215, D := 65691648, P := 207256793791, Q := 197293521600, lo := 600609, hi := 1201216, k := 43157985531535, N0 := 671900914404054416453505711830165252465, pe := [(5, 1), (7, 1), (23, 1), (6521, 1), (156057997, 1), (820179902250456539433049, 1)], hprime := hprime_3691, heq := rfl },
  { C := 125067215, D := 65691648, P := 15385266277, Q := 14645664000, lo := 600724, hi := 1201445, k := 3203130735445, N0 := 3702522576045600263691767306263184555, pe := [(5, 1), (23, 1), (6554239839497039, 1), (4912217019178184263, 1)], hprime := hprime_3692, heq := rfl },
  { C := 125067215, D := 65691648, P := 207236335939, Q := 197274047040, lo := 600903, hi := 1201802, k := 43132679103955, N0 := 671768276748695931186517826342220454445, pe := [(5, 1), (7, 1), (23, 2), (29, 1), (1892595239, 1), (661058712671463837069373, 1)], hprime := hprime_3693, heq := rfl },
  { C := 125067215, D := 65691648, P := 91512099179, Q := 87112919040, lo := 600970, hi := 1201937, k := 19044535039355, N0 := 130991982834156059669493223553882983045, pe := [(5, 1), (7, 2), (534661154425126774161196830832175441, 1)], hprime := hprime_3694, heq := rfl },
  { C := 125067215, D := 65691648, P := 207226107013, Q := 197264309760, lo := 601049, hi := 1202095, k := 43120025890165, N0 := 671701962830915952838104655085687313035, pe := [(5, 1), (7, 1), (23, 1), (5247294903121, 1), (159017625575261497866047, 1)], hprime := hprime_3695, heq := rfl },
  { C := 125067215, D := 65691648, P := 207215878087, Q := 197254572480, lo := 601196, hi := 1202389, k := 43107372676375, N0 := 671635652186402150679745331487447010025, pe := [(5, 2), (7, 1), (23, 1), (67, 1), (6113039, 1), (99835150643, 1), (4080866710630999, 1)], hprime := hprime_3696, heq := rfl },
  { C := 125067215, D := 65691648, P := 137037145523, Q := 130449480000, lo := 601327, hi := 1202652, k := 28501774751555, N0 := 293740809792326898337924657541770848445, pe := [(5, 1), (7, 1), (31, 1), (90173, 1), (591127, 1), (1579312187, 1), (3215949703663721, 1)], hprime := hprime_3697, heq := rfl },
  { C := 125067215, D := 65691648, P := 69107997433, Q := 65785829760, lo := 601440, hi := 1202877, k := 14370791229865, N0 := 74704075778847504140330744220111861335, pe := [(5, 1), (7, 1), (941, 1), (8484001, 1), (267353527316063028100206641, 1)], hprime := hprime_3698, heq := rfl },
  { C := 125067215, D := 65691648, P := 207188600951, Q := 197228606400, lo := 601588, hi := 1203172, k := 43073630772935, N0 := 671458839803666650742161501554904523065, pe := [(5, 1), (7, 1), (23, 1), (191487539, 1), (4355951120164298762241843047, 1)], hprime := hprime_3699, heq := rfl },
  { C := 125067215, D := 65691648, P := 207174962383, Q := 197215623360, lo := 601784, hi := 1203565, k := 43056759821215, N0 := 671370442341008703946846513677414181985, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (8597943809195219362833406078983341, 1)], hprime := hprime_3700, heq := rfl },
  { C := 125067215, D := 65691648, P := 6510104927, Q := 6197150400, lo := 601873, hi := 1203743, k := 1352782050095, N0 := 662923869230036825675613090623261905, pe := [(5, 1), (7, 1), (547, 1), (160701547, 1), (215470702840896851749787, 1)], hprime := hprime_3701, heq := rfl },
  { C := 125067215, D := 65691648, P := 137016603047, Q := 130429924800, lo := 602005, hi := 1204008, k := 28465407336695, N0 := 293652749742291162476510662482090647305, pe := [(5, 1), (7, 1), (11928128273, 1), (703386010951683348404176051, 1)], hprime := hprime_3702, heq := rfl },
  { C := 125067215, D := 65691648, P := 207147685247, Q := 197189657280, lo := 602176, hi := 1204350, k := 43023017917775, N0 := 671193664873112416703170392099995304625, pe := [(5, 3), (7, 1), (23, 1), (1997, 1), (47111, 1), (246277, 1), (1439420611834718274163, 1)], hprime := hprime_3703, heq := rfl },
  { C := 125067215, D := 65691648, P := 207137456321, Q := 197179920000, lo := 602324, hi := 1204645, k := 43010364703985, N0 := 671127379323639298668557233882000096015, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (71, 1), (701, 1), (2341, 1), (7149521, 1), (34510905292165761577, 1)], hprime := hprime_3704, heq := rfl },
  { C := 125067215, D := 65691648, P := 9588394603, Q := 9127460160, lo := 602426, hi := 1204850, k := 1990611246715, N0 := 1438068179435876723506603261354500485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (109, 1), (3907, 1), (377581, 1), (33607169, 1), (30782402147699, 1)], hprime := hprime_3705, heq := rfl },
  { C := 125067215, D := 65691648, P := 13262252683, Q := 12624708096, lo := 602498, hi := 1204993, k := 2753001276571, N0 := 2751200712765272447300375086684846949, pe := [(7, 1), (13, 1), (17, 1), (23, 1), (29201, 1), (2647929398202514389929390329, 1)], hprime := hprime_3706, heq := rfl },
  { C := 125067215, D := 65691648, P := 91491429767, Q := 87093242880, lo := 602510, hi := 1205016, k := 18991576143575, N0 := 130932815860754560098295353224851990825, pe := [(5, 2), (7, 1), (83, 1), (6761, 1), (8707, 1), (153127392230979864766748359, 1)], hprime := hprime_3707, heq := rfl },
  { C := 125067215, D := 65691648, P := 207123817753, Q := 197166936960, lo := 602521, hi := 1205038, k := 42993493752265, N0 := 671039003682755859806934563726462010935, pe := [(5, 1), (7, 1), (23, 1), (17827, 1), (30593, 1), (358847, 1), (4259339252188049400551, 1)], hprime := hprime_3708, heq := rfl },
  { C := 125067215, D := 65691648, P := 207113588827, Q := 197157199680, lo := 602668, hi := 1205333, k := 42980840538475, N0 := 670972725770903819549113716711150091925, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (1193, 1), (7649, 1), (961480048571580025808298679, 1)], hprime := hprime_3709, heq := rfl },
  { C := 125067215, D := 65691648, P := 52464656857, Q := 49942569600, lo := 602774, hi := 1205544, k := 10885721758345, N0 := 43054777784925752940520935792644449655, pe := [(5, 1), (7, 3), (1367, 1), (465410419503031, 1), (39459593882911421, 1)], hprime := hprime_3710, heq := rfl },
  { C := 125067215, D := 65691648, P := 91484539963, Q := 87086684160, lo := 603025, hi := 1206046, k := 18973923178315, N0 := 130913096506377199915231746883591112885, pe := [(5, 1), (7, 1), (83, 1), (38993, 1), (1155713826268011473838671223469, 1)], hprime := hprime_3711, heq := rfl },
  { C := 125067215, D := 65691648, P := 136985789333, Q := 130400592000, lo := 603026, hi := 1206048, k := 28410856214405, N0 := 293520684420357708151959356940270825595, pe := [(5, 1), (7, 1), (1549, 1), (5414012439737299790684485049161133, 1)], hprime := hprime_3712, heq := rfl },
  { C := 125067215, D := 65691648, P := 207082902049, Q := 197127987840, lo := 603112, hi := 1206220, k := 42942880897105, N0 := 670773911674944755915974261614971365295, pe := [(5, 1), (7, 1), (23, 1), (13043, 1), (1060949, 1), (60215497780107303226623917, 1)], hprime := hprime_3713, heq := rfl },
  { C := 125067215, D := 65691648, P := 322119001, Q := 306633600, lo := 6032099, hi := 12064194, k := 6678693385, N0 := 1623004474704871496945281406810615, pe := [(5, 1), (7, 2), (13, 1), (113, 1), (241261, 1), (9306116117, 1), (2008520396359, 1)], hprime := hprime_3714, heq := rfl },
  { C := 125067215, D := 65691648, P := 69094133201, Q := 65772631680, lo := 603266, hi := 1206528, k := 14324424312065, N0 := 74674104609964900464966552409199803135, pe := [(5, 1), (7, 1), (739, 1), (2798167, 1), (1031772410348450528077217297, 1)], hprime := hprime_3715, heq := rfl },
  { C := 125067215, D := 65691648, P := 175305038609, Q := 166877504640, lo := 6033999, hi := 12067995, k := 3633563389505, N0 := 480701887718978291101203832763752296895, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (41, 1), (944561, 1), (6309509, 1), (128622490755687001109, 1)], hprime := hprime_3716, heq := rfl },
  { C := 125067215, D := 65691648, P := 207055624913, Q := 197102021760, lo := 603506, hi := 1207010, k := 42909138993665, N0 := 670597212765436697233590483836580609535, pe := [(5, 1), (7, 1), (23, 1), (15809, 1), (45464518153, 1), (1159014505973210268731, 1)], hprime := hprime_3717, heq := rfl },
  { C := 125067215, D := 65691648, P := 122369817659, Q := 116487067200, lo := 6036212, hi := 12072421, k := 2535440541515, N0 := 234226298843326493104711282918309730485, pe := [(5, 1), (7, 1), (29, 1), (1231, 1), (131969, 1), (356179331, 1), (3988144826794903711, 1)], hprime := hprime_3718, heq := rfl },
  { C := 125067215, D := 65691648, P := 207045395987, Q := 197092284480, lo := 603654, hi := 1207306, k := 42896485779875, N0 := 670530956675359164909461954543220946525, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (47, 1), (149333559600349, 1), (1825804699722391459, 1)], hprime := hprime_3719, heq := rfl },
  { C := 125067215, D := 65691648, P := 207035167061, Q := 197082547200, lo := 603803, hi := 1207603, k := 42883832566085, N0 := 670464703858547808775387272908154121915, pe := [(5, 1), (7, 1), (23, 1), (557, 1), (3926147, 1), (380853795482135340615137257, 1)], hprime := hprime_3720, heq := rfl },
  { C := 125067215, D := 65691648, P := 207031757419, Q := 197079301440, lo := 603852, hi := 1207701, k := 42879614828155, N0 := 670442620313669840328485456287196922245, pe := [(5, 1), (7, 1), (23, 1), (199, 1), (3023, 1), (11249951, 1), (123061974787578974188967, 1)], hprime := hprime_3721, heq := rfl },
  { C := 125067215, D := 65691648, P := 136948128127, Q := 130364740800, lo := 604278, hi := 1208553, k := 28344182620495, N0 := 293359311587523729776510214244669603505, pe := [(5, 1), (7, 1), (89, 1), (901741, 1), (909075257, 1), (1040113693, 1), (110453468707, 1)], hprime := hprime_3722, heq := rfl },
  { C := 125067215, D := 65691648, P := 207001070641, Q := 197050089600, lo := 604298, hi := 1208592, k := 42841655186785, N0 := 670243884776099005256638344990046317215, pe := [(5, 1), (7, 1), (13, 2), (23, 2), (294523, 1), (409449734867, 1), (1776244022626589, 1)], hprime := hprime_3723, heq := rfl },
  { C := 125067215, D := 65691648, P := 44630040001, Q := 42484579200, lo := 604336, hi := 1208668, k := 9236205375985, N0 := 31156038293808335869151985138053312015, pe := [(5, 1), (7, 2), (71, 1), (457, 1), (80935475921, 1), (48424224125067649981, 1)], hprime := hprime_3724, heq := rfl },
  { C := 125067215, D := 65691648, P := 136944704381, Q := 130361481600, lo := 604392, hi := 1208781, k := 28338121384685, N0 := 293344643530270714725354365373551959315, pe := [(5, 1), (7, 1), (1926151081, 1), (9464453207609, 1), (459752649689521, 1)], hprime := hprime_3725, heq := rfl },
  { C := 125067215, D := 65691648, P := 91463870551, Q := 87067008000, lo := 604576, hi := 1209149, k := 18920964282535, N0 := 130853947353514538388047979165056837465, pe := [(5, 1), (7, 2), (64019, 1), (687073918904099, 1), (12142507896531997, 1)], hprime := hprime_3726, heq := rfl },
  { C := 125067215, D := 65691648, P := 84763536161, Q := 80688652800, lo := 6045857, hi := 12091711, k := 1753455567185, N0 := 112384175192472920722800626436432944815, pe := [(5, 1), (7, 1), (19, 1), (37, 1), (4733, 1), (12932314693, 1), (74622367684155318187, 1)], hprime := hprime_3727, heq := rfl },
  { C := 125067215, D := 65691648, P := 69083735027, Q := 65762733120, lo := 604643, hi := 1209282, k := 14289649123715, N0 := 74651630179597678002989666297764789885, pe := [(5, 1), (7, 1), (19, 1), (853, 1), (3413, 1), (7789, 1), (25837236917, 1), (191603994909917, 1)], hprime := hprime_3728, heq := rfl },
  { C := 125067215, D := 65691648, P := 28578965171, Q := 27205113600, lo := 604655, hi := 1209307, k := 5911303456835, N0 := 12775581438439552505671518266632927165, pe := [(5, 1), (7, 1), (17, 1), (1429, 1), (56163933126233, 1), (267530909911839851, 1)], hprime := hprime_3729, heq := rfl },
  { C := 125067215, D := 65691648, P := 206970383863, Q := 197020877760, lo := 604744, hi := 1209485, k := 42803695545415, N0 := 670045178697923755895275862617531257785, pe := [(5, 1), (7, 1), (23, 1), (48366211, 1), (62054481194639, 1), (277327534679353, 1)], hprime := hprime_3730, heq := rfl },
  { C := 125067215, D := 65691648, P := 10871411867, Q := 10348800000, lo := 604745, hi := 1209487, k := 2248321159595, N0 := 1848670772934556567023679549822840405, pe := [(5, 1), (7, 1), (211, 1), (22690643, 1), (11032203711849413325062671, 1)], hprime := hprime_3731, heq := rfl },
  { C := 125067215, D := 65691648, P := 121079065417, Q := 115258348800, lo := 60486284, hi := 120972565, k := 250354641145, N0 := 229311104137659357651406443792557102855, pe := [(5, 1), (7, 1), (29, 1), (179, 1), (14947, 1), (2560303, 1), (454309423, 1), (72595360769881, 1)], hprime := hprime_3732, heq := rfl },
  { C := 125067215, D := 65691648, P := 20369072609, Q := 19389888000, lo := 604941, hi := 1209879, k := 4211170434065, N0 := 6489783197099629024636214956696445935, pe := [(5, 1), (7, 1), (47, 1), (6607, 1), (946697, 1), (6861133, 1), (91929128012997329, 1)], hprime := hprime_3733, heq := rfl },
  { C := 125067215, D := 65691648, P := 136927585651, Q := 130345185600, lo := 604963, hi := 1209924, k := 28307815205635, N0 := 293271308744699006017923940361897178365, pe := [(5, 1), (7, 1), (63149, 1), (152266718434801, 1), (871425104315829611, 1)], hprime := hprime_3734, heq := rfl },
  { C := 125067215, D := 65691648, P := 9314329201, Q := 8866569600, lo := 604996, hi := 1209990, k := 1925499156385, N0 := 1357034355636868518086014063294187615, pe := [(5, 1), (7, 1), (221671, 1), (174909709258556086411975284259, 1)], hprime := hprime_3735, heq := rfl },
  { C := 125067215, D := 65691648, P := 34657665761, Q := 32991598080, lo := 605305, hi := 1210608, k := 7160928546065, N0 := 18788248416573331408649395570219537135, pe := [(5, 1), (7, 1), (17, 1), (3974491, 1), (467812253717, 1), (16983070668289139, 1)], hprime := hprime_3736, heq := rfl },
  { C := 125067215, D := 65691648, P := 206929468159, Q := 196981928640, lo := 605340, hi := 1210677, k := 42753082690255, N0 := 669780283086083223407546420003610916145, pe := [(5, 1), (7, 1), (23, 1), (9619, 1), (86498097139019399804288280377231, 1)], hprime := hprime_3737, heq := rfl },
  { C := 125067215, D := 65691648, P := 136913890667, Q := 130332148800, lo := 605421, hi := 1210840, k := 28283570262395, N0 := 293212647517073678909998183565293481605, pe := [(5, 1), (7, 1), (36189846541, 1), (231487696563801068457888083, 1)], hprime := hprime_3738, heq := rfl },
  { C := 125067215, D := 65691648, P := 206912419949, Q := 196965699840, lo := 605589, hi := 1211175, k := 42731994000605, N0 := 669669925371573277990691210634193621795, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (253863313733, 1), (252070265026580925385511, 1)], hprime := hprime_3739, heq := rfl },
  { C := 125067215, D := 65691648, P := 91450090943, Q := 87053890560, lo := 605615, hi := 1211227, k := 18885658352015, N0 := 130814522010163946554931343440407619185, pe := [(5, 1), (7, 1), (13, 1), (3165259, 1), (3078553393, 1), (29504524474061086661, 1)], hprime := hprime_3740, heq := rfl },
  { C := 125067215, D := 65691648, P := 206909010307, Q := 196962454080, lo := 605639, hi := 1211275, k := 42727776262675, N0 := 669647854919760014304004784646407775725, pe := [(5, 2), (7, 1), (23, 1), (16589135417, 1), (10028981841800547741653117, 1)], hprime := hprime_3741, heq := rfl },
  { C := 125067215, D := 65691648, P := 15380163581, Q := 14640806400, lo := 605729, hi := 1211455, k := 3175609797485, N0 := 3700066966204442091786914153105978515, pe := [(5, 1), (23, 1), (103, 1), (312373741342713557770106724618487, 1)], hprime := hprime_3742, heq := rfl },
  { C := 125067215, D := 65691648, P := 18441683437, Q := 17555126400, lo := 6057629, hi := 12115254, k := 380751396445, N0 := 5319712422456422388382485520200155555, pe := [(5, 1), (7, 1), (91938883, 1), (1653182837763592639931863531, 1)], hprime := hprime_3743, heq := rfl },
  { C := 125067215, D := 65691648, P := 136903619429, Q := 130322371200, lo := 605766, hi := 1211528, k := 28265386554965, N0 := 293168655446840040162898039508594117035, pe := [(5, 1), (7, 1), (379, 1), (22100916354831514524153640370041019, 1)], hprime := hprime_3744, heq := rfl },
  { C := 125067215, D := 65691648, P := 14848207523, Q := 14134401600, lo := 6057779, hi := 12115555, k := 306552015155, N0 := 3448538567107193695368551563551536845, pe := [(5, 1), (23, 1), (29, 1), (43, 1), (150043891, 1), (160270088067830609693339, 1)], hprime := hprime_3745, heq := rfl },
  { C := 125067215, D := 65691648, P := 206891962097, Q := 196946225280, lo := 605888, hi := 1211773, k := 42706687573025, N0 := 669537508116137322853995734137966609375, pe := [(5, 6), (7, 1), (23, 1), (59, 1), (3363071, 1), (1341346442699331212616347, 1)], hprime := hprime_3746, heq := rfl },
  { C := 125067215, D := 65691648, P := 69073336853, Q := 65752834560, lo := 606026, hi := 1212050, k := 14254873935365, N0 := 74629159131768795793481001112114659835, pe := [(5, 1), (7, 1), (58579, 1), (36399762533998676167949509508339, 1)], hprime := hprime_3747, heq := rfl },
  { C := 125067215, D := 65691648, P := 206881733171, Q := 196936488000, lo := 606038, hi := 1212072, k := 42694034359235, N0 := 669471304398318609570728767377292360765, pe := [(5, 1), (7, 1), (23, 1), (18192623639, 1), (45713108148984401399689007, 1)], hprime := hprime_3748, heq := rfl },
  { C := 125067215, D := 65691648, P := 206878323529, Q := 196933242240, lo := 606087, hi := 1212172, k := 42689816621305, N0 := 669449237219771522074096189047799353095, pe := [(5, 1), (7, 1), (23, 1), (3888394483, 1), (213870779550537512188837913, 1)], hprime := hprime_3749, heq := rfl },
  { C := 125067215, D := 65691648, P := 136893348191, Q := 130312593600, lo := 606110, hi := 1212217, k := 28247202847535, N0 := 293124666677022421344807187058254816465, pe := [(5, 1), (7, 1), (317, 1), (2113, 1), (12503326226687958268800051999319, 1)], hprime := hprime_3750, heq := rfl },
  { C := 125067215, D := 65691648, P := 91443201139, Q := 87047331840, lo := 606136, hi := 1212269, k := 18868005386755, N0 := 130794811566056005393874788404395099645, pe := [(5, 1), (7, 1), (2237, 1), (1670538496277616774939329310995531, 1)], hprime := hprime_3751, heq := rfl },
  { C := 125067215, D := 65691648, P := 206868094603, Q := 196923504960, lo := 606237, hi := 1212471, k := 42677163407515, N0 := 669383037866307710377567685831515555685, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (112575756509, 1), (568186088703228946019401, 1)], hprime := hprime_3752, heq := rfl },
  { C := 125067215, D := 65691648, P := 13258388531, Q := 12621029568, lo := 606376, hi := 1212749, k := 2734597184963, N0 := 2749597711709771876883986079106884157, pe := [(7, 1), (17, 1), (23, 1), (47, 1), (191, 1), (263, 1), (64453, 1), (6601828679238053462687, 1)], hprime := hprime_3753, heq := rfl },
  { C := 125067215, D := 65691648, P := 91439756237, Q := 87044052480, lo := 606397, hi := 1212790, k := 18859178904125, N0 := 130784956900893873502221951592966862275, pe := [(5, 2), (7, 2), (19, 1), (643, 1), (1049, 1), (8330702831703956585422803323, 1)], hprime := hprime_3754, heq := rfl },
  { C := 125067215, D := 65691648, P := 122362970167, Q := 116480548800, lo := 6064871, hi := 12129740, k := 2523318069895, N0 := 234200086022513989154859208661481674105, pe := [(5, 1), (7, 1), (19, 1), (3109, 1), (2958419, 1), (394930663037, 1), (96953645981131, 1)], hprime := hprime_3755, heq := rfl },
  { C := 125067215, D := 65691648, P := 206851046393, Q := 196907276160, lo := 606487, hi := 1212971, k := 42656074717865, N0 := 669272712884459526861250953045026645335, pe := [(5, 1), (7, 1), (23, 1), (167, 1), (307, 1), (421, 1), (1237, 1), (2297, 1), (8102581, 1), (1673078119988467, 1)], hprime := hprime_3756, heq := rfl },
  { C := 125067215, D := 65691648, P := 206840817467, Q := 196897538880, lo := 606637, hi := 1213271, k := 42643421504075, N0 := 669206522259705518338199376917523750325, pe := [(5, 2), (7, 1), (23, 1), (29, 1), (9239, 1), (9473, 1), (180371, 1), (363175936396716000221, 1)], hprime := hprime_3757, heq := rfl },
  { C := 125067215, D := 65691648, P := 206830588541, Q := 196887801600, lo := 606787, hi := 1213571, k := 42630768290285, N0 := 669140334908217686005201648448313693715, pe := [(5, 1), (7, 1), (23, 1), (258190007, 1), (1158009653, 1), (2780159548826083453, 1)], hprime := hprime_3758, heq := rfl },
  { C := 125067215, D := 65691648, P := 206816949973, Q := 196874818560, lo := 606987, hi := 1213971, k := 42613897338565, N0 := 669052090197981294745732884624489144635, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (476122601, 1), (235495393121, 1), (436027536300151, 1)], hprime := hprime_3759, heq := rfl },
  { C := 125067215, D := 65691648, P := 31480394213, Q := 29967020160, lo := 6070279, hi := 12140555, k := 648597220565, N0 := 15501272612365454703174289597555790635, pe := [(5, 1), (7, 1), (23, 1), (1553, 1), (2689, 1), (61246056167243, 1), (75288923478397, 1)], hprime := hprime_3760, heq := rfl },
  { C := 125067215, D := 65691648, P := 206810130689, Q := 196868327040, lo := 607087, hi := 1214171, k := 42605461862705, N0 := 669007970025040549909367734484772095695, pe := [(5, 1), (7, 1), (23, 1), (6007, 1), (138349559059987064761787797152757, 1)], hprime := hprime_3761, heq := rfl },
  { C := 125067215, D := 65691648, P := 433863163, Q := 413005824, lo := 6071746, hi := 12143489, k := 8936814859, N0 := 2944371367706829854567935673304821, pe := [(7, 1), (120047, 1), (10469806908191, 1), (334660582169939, 1)], hprime := hprime_3762, heq := rfl },
  { C := 125067215, D := 65691648, P := 136852263239, Q := 130273483200, lo := 607492, hi := 1214982, k := 28174468017815, N0 := 292948744601912145362536693320498254185, pe := [(5, 1), (7, 1), (48017, 1), (14625843334783, 1), (11918117339706593581, 1)], hprime := hprime_3763, heq := rfl },
  { C := 125067215, D := 65691648, P := 206779443911, Q := 196839115200, lo := 607538, hi := 1215074, k := 42567502221335, N0 := 668809447249771167191020720976655986665, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (86179, 1), (6488411, 1), (7493587, 1), (15252239295216227, 1)], hprime := hprime_3764, heq := rfl },
  { C := 125067215, D := 65691648, P := 91422531727, Q := 87027655680, lo := 607705, hi := 1215406, k := 18815046490975, N0 := 130735689144001600932712174601605899425, pe := [(5, 2), (7, 1), (271, 1), (6779, 1), (406650384284692030273690656979, 1)], hprime := hprime_3765, heq := rfl },
  { C := 125067215, D := 65691648, P := 136845415747, Q := 130266964800, lo := 607723, hi := 1215444, k := 28162345546195, N0 := 292919429390040908143950509085210037805, pe := [(5, 1), (7, 1), (7792513, 1), (126867571903, 1), (8465487476638485457, 1)], hprime := hprime_3766, heq := rfl },
  { C := 125067215, D := 65691648, P := 206765805343, Q := 196826132160, lo := 607739, hi := 1215475, k := 42550631269615, N0 := 668721224361309283865244274874783693585, pe := [(5, 1), (7, 1), (23, 2), (293, 1), (1201, 1), (102638610313719042948872152223, 1)], hprime := hprime_3767, heq := rfl },
  { C := 125067215, D := 65691648, P := 206745347491, Q := 196806657600, lo := 608041, hi := 1216078, k := 42525324842035, N0 := 668588900939503712843425764582951381965, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (331, 1), (42577, 1), (830045467273590024134599069, 1)], hprime := hprime_3768, heq := rfl },
  { C := 125067215, D := 65691648, P := 206738528207, Q := 196800166080, lo := 608141, hi := 1216280, k := 42516889366175, N0 := 668544796041805123560645236848600912225, pe := [(5, 2), (7, 1), (23, 1), (918301, 1), (5349937, 1), (33808889249839074998477, 1)], hprime := hprime_3769, heq := rfl },
  { C := 125067215, D := 65691648, P := 15377612233, Q := 14638377600, lo := 608264, hi := 1216525, k := 3161849328505, N0 := 3698839466752298453536920125178383495, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (1433, 1), (292183, 1), (293340589, 1), (912457093705169, 1)], hprime := hprime_3770, heq := rfl },
  { C := 125067215, D := 65691648, P := 206724889639, Q := 196787183040, lo := 608343, hi := 1216682, k := 42500018414455, N0 := 668456590610762846581822644924290423945, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (47, 1), (929877780404892221184537632134393, 1)], hprime := hprime_3771, heq := rfl },
  { C := 125067215, D := 65691648, P := 69056006563, Q := 65736336960, lo := 608348, hi := 1216693, k := 14196915288115, N0 := 74591714902139192672007050082219739085, pe := [(5, 1), (7, 1), (151, 1), (211, 1), (49003, 1), (2910217, 1), (3709577, 1), (126441812536073, 1)], hprime := hprime_3772, heq := rfl },
  { C := 125067215, D := 65691648, P := 14773910029, Q := 14063696640, lo := 608505, hi := 1217006, k := 3036519726205, N0 := 3414118348841073690038504049920312195, pe := [(5, 1), (7, 1), (19, 1), (743, 1), (3617, 1), (1910379300770226700830590893, 1)], hprime := hprime_3773, heq := rfl },
  { C := 125067215, D := 65691648, P := 12696933833, Q := 12086565120, lo := 608594, hi := 1217184, k := 2609251650425, N0 := 2521653351924045809407286489669923975, pe := [(5, 2), (7, 1), (1231, 1), (3559, 1), (2330536079, 1), (1411254904569233807, 1)], hprime := hprime_3774, heq := rfl },
  { C := 125067215, D := 65691648, P := 91408752119, Q := 87014538240, lo := 608755, hi := 1217508, k := 18779740560455, N0 := 130696281621189847143609641487453397945, pe := [(5, 1), (7, 1), (104036783, 1), (577570937297, 1), (62144534751856877, 1)], hprime := hprime_3775, heq := rfl },
  { C := 125067215, D := 65691648, P := 206673745009, Q := 196738496640, lo := 609099, hi := 1218195, k := 42436752345505, N0 := 668125872071068764253757179797762700895, pe := [(5, 1), (7, 1), (23, 1), (1249, 1), (641964733, 1), (48691736879, 1), (21258544858273, 1)], hprime := hprime_3776, heq := rfl },
  { C := 125067215, D := 65691648, P := 52436702729, Q := 49915958400, lo := 609294, hi := 1218585, k := 10763491956665, N0 := 43008908499499290033567537766475147335, pe := [(5, 1), (7, 1), (41, 1), (45263, 1), (662160369573679219939085208107, 1)], hprime := hprime_3777, heq := rfl },
  { C := 125067215, D := 65691648, P := 453486127, Q := 431686080, lo := 609312, hi := 1218621, k := 93082693375, N0 := 3216737946830229439440713683489025, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (9029, 1), (13807, 1), (31517, 1), (5067809, 1), (2112477581, 1)], hprime := hprime_3778, heq := rfl },
  { C := 125067215, D := 65691648, P := 391822127, Q := 372986400, lo := 609536, hi := 1219070, k := 80395908095, N0 := 2401405972085433400674433122683905, pe := [(5, 1), (23, 1), (152878801, 1), (136590494725377028262347, 1)], hprime := hprime_3779, heq := rfl },
  { C := 125067215, D := 65691648, P := 15376336559, Q := 14637163200, lo := 609540, hi := 1219077, k := 3154969094015, N0 := 3698225793393335496337531248377337985, pe := [(5, 1), (17, 1), (23, 1), (523, 1), (6907211, 1), (595729741, 1), (879008283050479, 1)], hprime := hprime_3780, heq := rfl },
  { C := 125067215, D := 65691648, P := 22902457771, Q := 21801487680, lo := 609563, hi := 1219123, k := 4699027715515, N0 := 8204494962286968469641861104646703685, pe := [(5, 1), (7, 1), (19, 1), (26177, 1), (471313993561297624795563866957, 1)], hprime := hprime_3781, heq := rfl },
  { C := 125067215, D := 65691648, P := 136790635811, Q := 130214817600, lo := 609579, hi := 1219156, k := 28065365773235, N0 := 292684960501727329259409700904665330765, pe := [(5, 1), (7, 1), (127, 1), (65845885377216497021239527762579377, 1)], hprime := hprime_3782, heq := rfl },
  { C := 125067215, D := 65691648, P := 175274351831, Q := 166848292800, lo := 6096634, hi := 12193265, k := 3595603748135, N0 := 480533609923176904480409181881463003865, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (71, 1), (5347, 1), (1086998855279, 1), (27293196337478147, 1)], hprime := hprime_3783, heq := rfl },
  { C := 125067215, D := 65691648, P := 7348876859, Q := 6995600640, lo := 609709, hi := 1219415, k := 1507449831755, N0 := 844752743428222295559281276390014645, pe := [(5, 1), (7, 1), (17, 1), (431173, 1), (3292767659300092575523093867, 1)], hprime := hprime_3784, heq := rfl },
  { C := 125067215, D := 65691648, P := 69045608389, Q := 65726438400, lo := 609750, hi := 1219497, k := 14162140099765, N0 := 74569252874412551135746974031995964235, pe := [(5, 1), (7, 1), (1571, 1), (6323, 1), (110147857, 1), (1947225859978564065841, 1)], hprime := hprime_3785, heq := rfl },
  { C := 125067215, D := 65691648, P := 136783788319, Q := 130208299200, lo := 609812, hi := 1219621, k := 28053243301615, N0 := 292655658491520171756860683094817370385, pe := [(5, 1), (7, 1), (23, 1), (863333410703, 1), (421097338925860241959219, 1)], hprime := hprime_3786, heq := rfl },
  { C := 125067215, D := 65691648, P := 136780364573, Q := 130205040000, lo := 609929, hi := 1219854, k := 28047182065805, N0 := 292641008036485929660421056124286734195, pe := [(5, 1), (7, 1), (17, 1), (46093, 1), (494167, 1), (1513489, 1), (14266920256625387059, 1)], hprime := hprime_3787, heq := rfl },
  { C := 125067215, D := 65691648, P := 206605552169, Q := 196673581440, lo := 610111, hi := 1220218, k := 42352397586905, N0 := 667685041311827950762875079673780563495, pe := [(5, 1), (7, 1), (23, 1), (811, 1), (1013460937493731, 1), (1009131813675823099, 1)], hprime := hprime_3788, heq := rfl },
  { C := 125067215, D := 65691648, P := 52433208463, Q := 49912632000, lo := 610119, hi := 1220235, k := 10748213231455, N0 := 43003176557744587865332365530581008545, pe := [(5, 1), (7, 1), (421, 1), (3677, 1), (5861, 1), (20798720549, 1), (6511010953967699, 1)], hprime := hprime_3789, heq := rfl },
  { C := 125067215, D := 65691648, P := 69042142331, Q := 65723138880, lo := 610219, hi := 1220434, k := 14150548370315, N0 := 74561766283512190679764331109873568885, pe := [(5, 1), (7, 4), (389, 1), (62273, 1), (256392096369089660008787741, 1)], hprime := hprime_3790, heq := rfl },
  { C := 125067215, D := 65691648, P := 206591913601, Q := 196660598400, lo := 610313, hi := 1220624, k := 42335526635185, N0 := 667596892617399394411652513826545940815, pe := [(5, 1), (7, 1), (23, 1), (829312910083725955790872687983286883, 1)], hprime := hprime_3791, heq := rfl },
  { C := 125067215, D := 65691648, P := 32319776143, Q := 30766095360, lo := 610430, hi := 1220856, k := 6621818654815, N0 := 16338958049120484214637650921014292385, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (283, 1), (170244612977741, 1), (32405991295890463, 1)], hprime := hprime_3792, heq := rfl },
  { C := 125067215, D := 65691648, P := 206574865391, Q := 196644369600, lo := 610567, hi := 1221131, k := 42314437945535, N0 := 667486714932529139447758925663234758465, pe := [(5, 1), (7, 1), (23, 1), (226396543, 1), (3662494278432715008196697491, 1)], hprime := hprime_3793, heq := rfl },
  { C := 125067215, D := 65691648, P := 8042638859, Q := 7656012000, lo := 610571, hi := 1221139, k := 1647429644315, N0 := 1011777005897679590135815399487475685, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (817177007, 1), (143219999957452202844079, 1)], hprime := hprime_3794, heq := rfl },
  { C := 125067215, D := 65691648, P := 206571455749, Q := 196641123840, lo := 610618, hi := 1221233, k := 42310220207605, N0 := 667464680486643813851664823916670134795, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (173, 1), (25171, 1), (1827103, 1), (1074363069733399659223, 1)], hprime := hprime_3795, heq := rfl },
  { C := 125067215, D := 65691648, P := 136759822097, Q := 130185484800, lo := 610629, hi := 1221255, k := 28010814650945, N0 := 292553113007251190249471641382609733055, pe := [(5, 1), (7, 1), (11717, 1), (23039, 1), (30963969050715705133296549071, 1)], hprime := hprime_3796, heq := rfl },
  { C := 125067215, D := 65691648, P := 84756646357, Q := 80682094080, lo := 6106847, hi := 12213690, k := 1735802601925, N0 := 112365905984443506371384620024342396475, pe := [(5, 2), (7, 1), (37019, 1), (9745041011, 1), (31240031441, 1), (56973997573, 1)], hprime := hprime_3797, heq := rfl },
  { C := 125067215, D := 65691648, P := 122352698929, Q := 116470771200, lo := 6108381, hi := 12216759, k := 2505134362465, N0 := 234160769541641916504255506948206309535, pe := [(5, 1), (7, 1), (59, 1), (4831, 1), (12149, 1), (116044990177, 1), (16649075204790253, 1)], hprime := hprime_3798, heq := rfl },
  { C := 125067215, D := 65691648, P := 206550997897, Q := 196621649280, lo := 610923, hi := 1221843, k := 42284913780025, N0 := 667332481448952938051892524639965682375, pe := [(5, 3), (7, 1), (23, 1), (17921, 1), (1850308462708354404446270639539, 1)], hprime := hprime_3799, heq := rfl },
  { C := 125067215, D := 65691648, P := 206540768971, Q := 196611912000, lo := 611075, hi := 1222148, k := 42272260566235, N0 := 667266386840006764437087146489052713765, pe := [(5, 1), (7, 1), (23, 1), (2897, 1), (8693, 1), (32914343171723777174055304013, 1)], hprime := hprime_3800, heq := rfl },
  { C := 125067215, D := 65691648, P := 13887551201, Q := 13219946880, lo := 611113, hi := 1222223, k := 2842160341265, N0 := 3016747871954048639617991559300701935, pe := [(5, 1), (7, 1), (71, 1), (131, 1), (9267046160793919669522452453041, 1)], hprime := hprime_3801, heq := rfl },
  { C := 125067215, D := 65691648, P := 91377748001, Q := 86985024000, lo := 611134, hi := 1222265, k := 18700302216785, N0 := 130607636413645109984271129537153143215, pe := [(5, 1), (7, 1), (29, 1), (3119, 1), (41256003302070453294924048707399, 1)], hprime := hprime_3802, heq := rfl },
  { C := 125067215, D := 65691648, P := 34646992559, Q := 32981437440, lo := 611155, hi := 1222307, k := 7090205149055, N0 := 18776677814032904988738278541390985345, pe := [(5, 1), (7, 1), (83, 1), (293, 1), (846401, 1), (21738551171, 1), (1198942163956583, 1)], hprime := hprime_3803, heq := rfl },
  { C := 125067215, D := 65691648, P := 206520311119, Q := 196592437440, lo := 611381, hi := 1222759, k := 42246954138655, N0 := 667134207441912945777637933162105291745, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (1399, 1), (47237, 1), (3108577, 1), (253612787, 1), (429915206561, 1)], hprime := hprime_3804, heq := rfl },
  { C := 125067215, D := 65691648, P := 136732432129, Q := 130159411200, lo := 611565, hi := 1223128, k := 27962324764465, N0 := 292435940170860106148708013944391907535, pe := [(5, 1), (7, 1), (13, 2), (6581, 1), (24337, 1), (1274929, 1), (242120222491994642633, 1)], hprime := hprime_3805, heq := rfl },
  { C := 125067215, D := 65691648, P := 91370858197, Q := 86978465280, lo := 611665, hi := 1223327, k := 18682649251525, N0 := 130587941562508652111726914285325250875, pe := [(5, 3), (7, 1), (47, 1), (2239, 1), (569747, 1), (1584031, 1), (130947367, 1), (12000534163, 1)], hprime := hprime_3806, heq := rfl },
  { C := 125067215, D := 65691648, P := 206493033983, Q := 196566471360, lo := 611789, hi := 1223575, k := 42213212235215, N0 := 666957988611444061636485145266664167985, pe := [(5, 1), (7, 1), (23, 1), (120709, 1), (467241949, 1), (6303477043, 1), (2330456194879, 1)], hprime := hprime_3807, heq := rfl },
  { C := 125067215, D := 65691648, P := 992283599, Q := 944582400, lo := 611829, hi := 1223655, k := 202838483615, N0 := 15401367868383303951405215182380385, pe := [(5, 1), (23, 1), (227, 1), (757, 1), (4993, 1), (26789369461, 1), (5826606103217, 1)], hprime := hprime_3808, heq := rfl },
  { C := 125067215, D := 65691648, P := 136722160891, Q := 130149633600, lo := 611917, hi := 1223831, k := 27944141057035, N0 := 292392006407976152814105354933387006965, pe := [(5, 1), (7, 1), (17, 1), (61, 1), (14988911731, 1), (537463025607719144155217, 1)], hprime := hprime_3809, heq := rfl },
  { C := 125067215, D := 65691648, P := 8041950601, Q := 7655356800, lo := 611939, hi := 1223876, k := 1643605366585, N0 := 1011603841658412391244272294466185415, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (41, 1), (47, 1), (2383, 1), (3007235505091809877893113, 1)], hprime := hprime_3810, heq := rfl },
  { C := 125067215, D := 65691648, P := 15373785211, Q := 14634734400, lo := 612109, hi := 1224214, k := 3141208625035, N0 := 3696998599409627305789969769100750965, pe := [(5, 1), (13, 1), (23, 1), (9450681631, 1), (261664592957539222902797, 1)], hprime := hprime_3811, heq := rfl },
  { C := 125067215, D := 65691648, P := 2088388177, Q := 1987994880, lo := 612217, hi := 1224430, k := 426629207425, N0 := 68219749328584917363489801014798975, pe := [(5, 2), (23, 1), (41, 1), (239, 1), (57075111637, 1), (212135693088153691, 1)], hprime := hprime_3812, heq := rfl },
  { C := 125067215, D := 65691648, P := 136711889653, Q := 130139856000, lo := 612270, hi := 1224536, k := 27925957349605, N0 := 292348075945508219408511987528742170395, pe := [(5, 1), (7, 1), (277, 1), (2809702811, 1), (10732281133362460247489951, 1)], hprime := hprime_3813, heq := rfl },
  { C := 125067215, D := 65691648, P := 13252592303, Q := 12615511776, lo := 612292, hi := 1224581, k := 2706991047551, N0 := 2747194086003611723692923953238154369, pe := [(7, 1), (17, 1), (19, 1), (23, 1), (311, 1), (373, 1), (54917, 1), (485533621, 1), (17079124755313, 1)], hprime := hprime_3814, heq := rfl },
  { C := 125067215, D := 65691648, P := 122349275183, Q := 116467512000, lo := 6123025, hi := 12246047, k := 2499073126655, N0 := 234147664781443674493834115622972313345, pe := [(5, 1), (7, 1), (27437, 1), (6016920492711277, 1), (40523867847310483, 1)], hprime := hprime_3815, heq := rfl },
  { C := 125067215, D := 65691648, P := 69024812041, Q := 65706641280, lo := 612575, hi := 1225146, k := 14092589723065, N0 := 74524338966574288820631484708903064135, pe := [(5, 1), (7, 1), (863, 1), (102647, 1), (1072074419369, 1), (22420644775072829, 1)], hprime := hprime_3816, heq := rfl },
  { C := 125067215, D := 65691648, P := 206421431501, Q := 196498310400, lo := 612863, hi := 1225722, k := 42124639738685, N0 := 666495524926968868529447589480038917315, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (547, 1), (19841, 1), (965658088719994458581514851, 1)], hprime := hprime_3817, heq := rfl },
  { C := 125067215, D := 65691648, P := 13373319361, Q := 12730435200, lo := 613043, hi := 1226083, k := 2728304569585, N0 := 2797474254378580201826431205204038415, pe := [(5, 1), (7, 1), (53, 1), (634937, 1), (2833276555873, 1), (838306011843673, 1)], hprime := hprime_3818, heq := rfl },
  { C := 125067215, D := 65691648, P := 69021345983, Q := 65703341760, lo := 613048, hi := 1226093, k := 14080997993615, N0 := 74516854630699488532960989070637257585, pe := [(5, 1), (7, 1), (223, 1), (9547322822639268229719537356904197, 1)], hprime := hprime_3819, heq := rfl },
  { C := 125067215, D := 65691648, P := 136687923431, Q := 130117041600, lo := 613094, hi := 1226185, k := 27883528698935, N0 := 292245584368034230074941375387082245065, pe := [(5, 1), (7, 1), (13, 1), (37, 1), (16887967, 1), (1027915620090109373896553117, 1)], hprime := hprime_3820, heq := rfl },
  { C := 125067215, D := 65691648, P := 7037608631, Q := 6699295680, lo := 613116, hi := 1226230, k := 1435577828615, N0 := 774707730534211327801639835010382585, pe := [(5, 1), (7, 1), (53, 1), (71, 1), (576509, 1), (2739087313, 1), (3724977545329861, 1)], hprime := hprime_3821, heq := rfl },
  { C := 125067215, D := 65691648, P := 172652337133, Q := 164352303360, lo := 61315727, hi := 122631451, k := 352163279965, N0 := 466264003606059721981182050870074723235, pe := [(5, 1), (7, 1), (23, 2), (8058227, 1), (5422097916073, 1), (576369934873619, 1)], hprime := hprime_3822, heq := rfl },
  { C := 125067215, D := 65691648, P := 206397564007, Q := 196475590080, lo := 613222, hi := 1226440, k := 42095115573175, N0 := 666341406007708833785465856497019185225, pe := [(5, 2), (7, 1), (23, 1), (53, 1), (1407495779, 1), (2219258773480741679282287, 1)], hprime := hprime_3823, heq := rfl },
  { C := 125067215, D := 65691648, P := 3690384211, Q := 3512979520, lo := 613296, hi := 1226589, k := 752568355555, N0 := 213025127200339576289554897274025245, pe := [(5, 1), (23, 1), (299682853, 1), (109170694613, 1), (56619368973367, 1)], hprime := hprime_3824, heq := rfl },
  { C := 125067215, D := 65691648, P := 206390744723, Q := 196469098560, lo := 613324, hi := 1226645, k := 42086680097315, N0 := 666297375304043571477239209017306385885, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (1993, 1), (60821, 1), (696827, 1), (38954077, 1), (1920269495681, 1)], hprime := hprime_3825, heq := rfl },
  { C := 125067215, D := 65691648, P := 136681075939, Q := 130110523200, lo := 613330, hi := 1226657, k := 27871406227315, N0 := 292216304360600538765787634952968044685, pe := [(5, 1), (7, 1), (47, 1), (8933, 1), (19885714854664463533545243088141, 1)], hprime := hprime_3826, heq := rfl },
  { C := 125067215, D := 65691648, P := 18420224201, Q := 17534724480, lo := 613335, hi := 1226667, k := 3756139615865, N0 := 5307347083356974584255937515425491335, pe := [(5, 1), (7, 1), (13, 1), (10806959, 1), (1079350729867767893106723343, 1)], hprime := hprime_3827, heq := rfl },
  { C := 125067215, D := 65691648, P := 206387335081, Q := 196465852800, lo := 613376, hi := 1226748, k := 42082462359385, N0 := 666275360497755303021468193220498792615, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (2166752633, 1), (6474355284940494824416169, 1)], hprime := hprime_3828, heq := rfl },
  { C := 125067215, D := 65691648, P := 136677652193, Q := 130107264000, lo := 613448, hi := 1226893, k := 27865344991505, N0 := 292201664906953029766045646670304288495, pe := [(5, 1), (7, 1), (65543, 1), (25414245059171, 1), (5012000580772834769, 1)], hprime := hprime_3829, heq := rfl },
  { C := 125067215, D := 65691648, P := 31398241939, Q := 29888812800, lo := 61372955, hi := 122745907, k := 63984058915, N0 := 15420470626285542011817796241436229085, pe := [(5, 1), (7, 1), (23, 1), (2459, 1), (754681253, 1), (10322375594660784971711, 1)], hprime := hprime_3830, heq := rfl },
  { C := 125067215, D := 65691648, P := 206349829019, Q := 196430149440, lo := 613941, hi := 1227879, k := 42036067242155, N0 := 666033221632536308735048568949762748245, pe := [(5, 1), (7, 1), (23, 1), (9521, 1), (605006340691, 1), (143634087763509445019, 1)], hprime := hprime_3831, heq := rfl },
  { C := 125067215, D := 65691648, P := 6492986197, Q := 6180854400, lo := 614047, hi := 1228090, k := 1322475871045, N0 := 659442031417716386923620594654880955, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (47, 1), (59239, 1), (95153, 1), (6306809, 1), (11401829649037, 1)], hprime := hprime_3832, heq := rfl },
  { C := 125067215, D := 65691648, P := 136657109717, Q := 130087708800, lo := 614157, hi := 1228311, k := 27828977576645, N0 := 292113835886038688935282064055828567355, pe := [(5, 1), (7, 1), (47, 1), (1153, 1), (64240302683, 1), (2397448791293818231301, 1)], hprime := hprime_3833, heq := rfl },
  { C := 125067215, D := 65691648, P := 206319142241, Q := 196400937600, lo := 614404, hi := 1228806, k := 41998107600785, N0 := 665835140748200711673970989311179823215, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (647, 1), (174659, 1), (155731950800487639454226873, 1)], hprime := hprime_3834, heq := rfl },
  { C := 125067215, D := 65691648, P := 206315732599, Q := 196397691840, lo := 614456, hi := 1228909, k := 41993889862855, N0 := 665813133579533520994992284717055519545, pe := [(5, 1), (7, 1), (23, 1), (14731, 1), (56146701537386912628583764471599, 1)], hprime := hprime_3835, heq := rfl },
  { C := 125067215, D := 65691648, P := 69010947809, Q := 65693443200, lo := 614473, hi := 1228943, k := 14046222805265, N0 := 74494403878100647838261649439696426735, pe := [(5, 1), (7, 1), (2213, 1), (146021, 1), (2113594496113, 1), (3116285243966429, 1)], hprime := hprime_3836, heq := rfl },
  { C := 125067215, D := 65691648, P := 136646838479, Q := 130077931200, lo := 614513, hi := 1229022, k := 27810793869215, N0 := 292069926326205548413414210158130802785, pe := [(5, 1), (7, 1), (31, 1), (337, 2), (3561377, 1), (44319043, 1), (15017200445438119, 1)], hprime := hprime_3837, heq := rfl },
  { C := 125067215, D := 65691648, P := 206305503673, Q := 196387954560, lo := 614611, hi := 1229218, k := 41981236649065, N0 := 665747114255709399751425402706877834135, pe := [(5, 1), (7, 1), (23, 1), (1367, 1), (1451, 1), (681311, 1), (611972750232257815931161, 1)], hprime := hprime_3838, heq := rfl },
  { C := 125067215, D := 65691648, P := 175250484337, Q := 166825572480, lo := 6146272, hi := 12292541, k := 3566079582625, N0 := 480402747560098700069015061069060103775, pe := [(5, 2), (7, 1), (23, 1), (341458877, 1), (10338519137, 1), (33809819657280259, 1)], hprime := hprime_3839, heq := rfl },
  { C := 125067215, D := 65691648, P := 24478466939, Q := 23301734400, lo := 614695, hi := 1229386, k := 4980458277515, N0 := 9372513928335260949243242190486746485, pe := [(5, 1), (7, 1), (43, 1), (683, 1), (738781, 1), (12341932679400888214900939, 1)], hprime := hprime_3840, heq := rfl },
  { C := 125067215, D := 65691648, P := 44598401203, Q := 42454460160, lo := 614716, hi := 1229428, k := 9073809627715, N0 := 31111879265556310711631651019151959485, pe := [(5, 1), (7, 1), (67, 1), (13267325912817190068926077193668213, 1)], hprime := hprime_3841, heq := rfl },
  { C := 125067215, D := 65691648, P := 13021466873, Q := 12395496960, lo := 614751, hi := 1229499, k := 2649141911465, N0 := 2652207418213414838924023850369179735, pe := [(5, 1), (7, 1), (17, 1), (4484911, 1), (993886268686760966564930083, 1)], hprime := hprime_3842, heq := rfl },
  { C := 125067215, D := 65691648, P := 206295274747, Q := 196378217280, lo := 614766, hi := 1229528, k := 41968583435275, N0 := 665681098205151454697912368354992987125, pe := [(5, 3), (7, 1), (17, 1), (23, 2), (56768242293013, 1), (1490212258570006019, 1)], hprime := hprime_3843, heq := rfl },
  { C := 125067215, D := 65691648, P := 10860117187, Q := 10338048000, lo := 614788, hi := 1229573, k := 2209294483795, N0 := 1844831424485025550411064444770156205, pe := [(5, 1), (7, 1), (74959, 1), (2561023, 1), (25597913851, 1), (10726222641709, 1)], hprime := hprime_3844, heq := rfl },
  { C := 125067215, D := 65691648, P := 136636567241, Q := 130068153600, lo := 614868, hi := 1229734, k := 27792610161785, N0 := 292026020066788427820555647866793102215, pe := [(5, 1), (7, 1), (13721, 1), (608089831159304148636720871795669, 1)], hprime := hprime_3845, heq := rfl },
  { C := 125067215, D := 65691648, P := 206285045821, Q := 196368480000, lo := 614920, hi := 1229838, k := 41955930221485, N0 := 665615085427859685834453181661400978515, pe := [(5, 1), (7, 1), (23, 1), (826851037798583460663916995852672023, 1)], hprime := hprime_3846, heq := rfl },
  { C := 125067215, D := 65691648, P := 206278226537, Q := 196361988480, lo := 615024, hi := 1230045, k := 41947494745625, N0 := 665571078728146382253288083675835660775, pe := [(5, 2), (7, 1), (23, 1), (599, 1), (11437, 1), (24137351448031849039941886717, 1)], hprime := hprime_3847, heq := rfl },
  { C := 125067215, D := 65691648, P := 10947900319, Q := 10421611200, lo := 615081, hi := 1230159, k := 2226091573615, N0 := 1874775775325728012094667709123018385, pe := [(5, 1), (7, 1), (13, 1), (38611, 1), (90594974053121, 1), (1177938948331037, 1)], hprime := hprime_3848, heq := rfl },
  { C := 125067215, D := 65691648, P := 136629719749, Q := 130061635200, lo := 615106, hi := 1230209, k := 27780487690165, N0 := 291996751060741469608099546120545781835, pe := [(5, 1), (7, 1), (687764647, 1), (12130260478511023038882225823, 1)], hprime := hprime_3849, heq := rfl },
  { C := 125067215, D := 65691648, P := 136626296003, Q := 130058376000, lo := 615225, hi := 1230446, k := 27774426454355, N0 := 291982117107787327156706377181815465645, pe := [(5, 1), (7, 1), (23, 1), (113, 1), (9380131, 1), (43991033, 1), (7778733011565545611, 1)], hprime := hprime_3850, heq := rfl },
  { C := 125067215, D := 65691648, P := 13249694189, Q := 12612752880, lo := 615295, hi := 1230588, k := 2693187978845, N0 := 2745992667295222463192477513777985955, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (853, 1), (3178667, 1), (4721723, 1), (1205637226282607, 1)], hprime := hprime_3851, heq := rfl },
  { C := 125067215, D := 65691648, P := 10859552453, Q := 10337510400, lo := 615300, hi := 1230596, k := 2207343150005, N0 := 1844639561825113727366388738072017995, pe := [(5, 1), (7, 1), (41, 1), (1947593, 1), (660026560624213343462631689, 1)], hprime := hprime_3852, heq := rfl },
  { C := 125067215, D := 65691648, P := 25063617217, Q := 23858755200, lo := 615423, hi := 1230844, k := 5093476898545, N0 := 9825963853901718428862376469837277455, pe := [(5, 1), (7, 1), (6329, 1), (1277039, 1), (17935921, 1), (1936618959295698163, 1)], hprime := hprime_3853, heq := rfl },
  { C := 125067215, D := 65691648, P := 206244130117, Q := 196329530880, lo := 615541, hi := 1231079, k := 41905317366325, N0 := 665351067051354372281154911469961328075, pe := [(5, 2), (7, 1), (23, 1), (47, 1), (461, 1), (7629326299534476791493087337729, 1)], hprime := hprime_3854, heq := rfl },
  { C := 125067215, D := 65691648, P := 10633300021, Q := 10122134400, lo := 615645, hi := 1231287, k := 2160141070885, N0 := 1768576292693882955400908158721265115, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (733, 1), (179629656971, 1), (450966394016787373, 1)], hprime := hprime_3855, heq := rfl },
  { C := 125067215, D := 65691648, P := 91319184667, Q := 86929274880, lo := 615682, hi := 1231362, k := 18550252012075, N0 := 130440277514791506622057759955747962325, pe := [(5, 2), (7, 2), (143157071020819, 1), (743811384491533495103, 1)], hprime := hprime_3856, heq := rfl },
  { C := 125067215, D := 65691648, P := 136609177273, Q := 130042080000, lo := 615820, hi := 1231636, k := 27744120275305, N0 := 291908952843709981448089351832097324695, pe := [(5, 1), (7, 1), (19, 1), (6454382359, 1), (68009734615712248994832937, 1)], hprime := hprime_3857, heq := rfl },
  { C := 125067215, D := 65691648, P := 15639585341, Q := 14887756800, lo := 615855, hi := 1231708, k := 3176076717485, N0 := 3825939796172135267849737184799314515, pe := [(5, 1), (7, 1), (17, 1), (829, 1), (24571, 1), (20853072781, 1), (15138182778898603, 1)], hprime := hprime_3858, heq := rfl },
  { C := 125067215, D := 65691648, P := 15369958189, Q := 14631091200, lo := 616004, hi := 1232005, k := 3120567921565, N0 := 3695158190269609329596668235999630435, pe := [(5, 1), (23, 1), (1013, 1), (73944251, 1), (428964483038979752579063, 1)], hprime := hprime_3859, heq := rfl },
  { C := 125067215, D := 65691648, P := 175243665053, Q := 166819080960, lo := 6160606, hi := 12321208, k := 3557644106765, N0 := 480365361586771103570099159923809256435, pe := [(5, 1), (7, 1), (23, 1), (26403778201, 1), (324621459391, 1), (69619756730737, 1)], hprime := hprime_3860, heq := rfl },
  { C := 125067215, D := 65691648, P := 29406859393, Q := 27993208320, lo := 616207, hi := 1232411, k := 5968517122225, N0 := 13526484928222650399364691315265124175, pe := [(5, 2), (7, 1), (587, 1), (131676660289341936231342821272963, 1)], hprime := hprime_3861, heq := rfl },
  { C := 125067215, D := 65691648, P := 17608256921, Q := 16761790080, lo := 616272, hi := 1232541, k := 3573456558665, N0 := 4849761656746483495679412601918596535, pe := [(5, 1), (7, 1), (61, 1), (2271551127281725290716352506753441, 1)], hprime := hprime_3862, heq := rfl },
  { C := 125067215, D := 65691648, P := 206192985487, Q := 196280844480, lo := 616319, hi := 1232635, k := 41842051297375, N0 := 665021117729211694615743646042250629025, pe := [(5, 2), (7, 1), (23, 1), (165222637945145762637451837526025001, 1)], hprime := hprime_3863, heq := rfl },
  { C := 125067215, D := 65691648, P := 206186166203, Q := 196274352960, lo := 616423, hi := 1232842, k := 41833615821515, N0 := 664977130669095448174901634006442341685, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (89, 1), (9319, 1), (13751, 1), (199889, 1), (20124623, 1), (305174729669, 1)], hprime := hprime_3864, heq := rfl },
  { C := 125067215, D := 65691648, P := 20737176431, Q := 19740295680, lo := 616445, hi := 1232887, k := 4207264151615, N0 := 6726465328225094320622243250270619585, pe := [(5, 1), (7, 1), (197, 1), (409, 1), (1483, 1), (3083, 1), (521692572617103758310623, 1)], hprime := hprime_3865, heq := rfl },
  { C := 125067215, D := 65691648, P := 206182756561, Q := 196271107200, lo := 616475, hi := 1232946, k := 41829398083585, N0 := 664955137684581687652822935931587004415, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (8515785844715139753509930664424499, 1)], hprime := hprime_3866, heq := rfl },
  { C := 125067215, D := 65691648, P := 6803753323, Q := 6476682240, lo := 616534, hi := 1233065, k := 1380181257595, N0 := 724077048210158464904187532076995205, pe := [(5, 1), (7, 1), (23, 1), (31, 1), (29015309485480202961498198039551, 1)], hprime := hprime_3867, heq := rfl },
  { C := 125067215, D := 65691648, P := 206175937277, Q := 196264615680, lo := 616579, hi := 1233154, k := 41820962607725, N0 := 664911152806642892005350155667973942675, pe := [(5, 2), (7, 1), (23, 1), (53, 1), (3116892782405451269215282576669279, 1)], hprime := hprime_3868, heq := rfl },
  { C := 125067215, D := 65691648, P := 206162298709, Q := 196251632640, lo := 616787, hi := 1233570, k := 41804091656005, N0 := 664823187415120202297143058685138270395, pe := [(5, 1), (7, 1), (23, 1), (769, 1), (3016693, 1), (5121337462781, 1), (69513543655807, 1)], hprime := hprime_3869, heq := rfl },
  { C := 125067215, D := 65691648, P := 10857858251, Q := 10335897600, lo := 616839, hi := 1233676, k := 2201489148635, N0 := 1844064033709700959824335931437315365, pe := [(5, 1), (7, 1), (157, 1), (6899, 1), (43319, 1), (165079, 1), (317621, 1), (21416213864413, 1)], hprime := hprime_3870, heq := rfl },
  { C := 125067215, D := 65691648, P := 206145250499, Q := 196235403840, lo := 617047, hi := 1234091, k := 41783002966355, N0 := 664713238858882280637018806602325776045, pe := [(5, 1), (7, 1), (23, 1), (2081, 1), (396795161701930379050336410530249, 1)], hprime := hprime_3871, heq := rfl },
  { C := 125067215, D := 65691648, P := 206141840857, Q := 196232158080, lo := 617099, hi := 1234195, k := 41778785228425, N0 := 664691250238723421701678572071860889975, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (37, 1), (43, 1), (5462988629763598910935787029171, 1)], hprime := hprime_3872, heq := rfl },
  { C := 125067215, D := 65691648, P := 34636319357, Q := 32971276800, lo := 617122, hi := 1234242, k := 7019481752045, N0 := 18765110775424573466464137138353511955, pe := [(5, 1), (7, 1), (92761243, 1), (316984256747, 1), (18233869213937353, 1)], hprime := hprime_3873, heq := rfl },
  { C := 125067215, D := 65691648, P := 136568092321, Q := 130002969600, lo := 617253, hi := 1234502, k := 27671385445585, N0 := 291733396014639244276180462531521178415, pe := [(5, 1), (7, 1), (29, 1), (383, 1), (1039, 1), (982949833, 1), (734808938479559829841, 1)], hprime := hprime_3874, heq := rfl },
  { C := 125067215, D := 65691648, P := 13247762113, Q := 12610913616, lo := 617315, hi := 1234627, k := 2683985933041, N0 := 2745191867469144739931100118387576079, pe := [(7, 1), (17, 1), (23, 1), (307, 1), (13147, 1), (15013, 1), (19121, 1), (865674812839337251, 1)], hprime := hprime_3875, heq := rfl },
  { C := 125067215, D := 65691648, P := 206124792647, Q := 196215929280, lo := 617360, hi := 1234716, k := 41757696538775, N0 := 664581312593372754008400478850024523625, pe := [(5, 3), (7, 1), (23, 1), (1065677, 1), (1099423947043, 1), (28185221431528859, 1)], hprime := hprime_3876, heq := rfl },
  { C := 125067215, D := 65691648, P := 206111154079, Q := 196202946240, lo := 617568, hi := 1235134, k := 41740825587055, N0 := 664493369023624572233885699589141107345, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (7083389, 1), (1153804702430208069104762861, 1)], hprime := hprime_3877, heq := rfl },
  { C := 125067215, D := 65691648, P := 91295070353, Q := 86906319360, lo := 617577, hi := 1235151, k := 18488466633665, N0 := 130371396212971224755818110872950377535, pe := [(5, 1), (7, 2), (29, 1), (859, 1), (30196649008027, 1), (707402059011144919, 1)], hprime := hprime_3878, heq := rfl },
  { C := 125067215, D := 65691648, P := 136554397337, Q := 129989932800, lo := 617732, hi := 1235461, k := 27647140502345, N0 := 291674888806428180522021647365053801655, pe := [(5, 1), (7, 1), (13, 1), (118927, 1), (5390228557539326794006548617183, 1)], hprime := hprime_3879, heq := rfl },
  { C := 125067215, D := 65691648, P := 206094105869, Q := 196186717440, lo := 617829, hi := 1235656, k := 41719736897405, N0 := 664383447744604785490876844658768932995, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (311, 1), (853, 1), (272359, 1), (6356099, 1), (17793432934407653, 1)], hprime := hprime_3880, heq := rfl },
  { C := 125067215, D := 65691648, P := 10856728783, Q := 10334822400, lo := 617871, hi := 1235738, k := 2197586481055, N0 := 1843680398186361366122945988230606945, pe := [(5, 1), (7, 2), (1088059018853, 1), (6916192949697936639737, 1)], hprime := hprime_3881, heq := rfl },
  { C := 125067215, D := 65691648, P := 91288180549, Q := 86899760640, lo := 618120, hi := 1236238, k := 18470813668405, N0 := 130351719182373604927287998231619201995, pe := [(5, 1), (7, 1), (1079831, 1), (4032113, 1), (855382248395901885468319, 1)], hprime := hprime_3882, heq := rfl },
  { C := 125067215, D := 65691648, P := 206073648017, Q := 196167242880, lo := 618143, hi := 1236283, k := 41694430469825, N0 := 664251554211757020762796993489396064575, pe := [(5, 2), (7, 1), (23, 1), (67, 1), (2463155851346090741680901060496509, 1)], hprime := hprime_3883, heq := rfl },
  { C := 125067215, D := 65691648, P := 44587854937, Q := 42444420480, lo := 618258, hi := 1236514, k := 9019677711625, N0 := 31097166548718722281295748669966934775, pe := [(5, 2), (7, 1), (71, 1), (20959, 1), (119413620128975474225363627617, 1)], hprime := hprime_3884, heq := rfl },
  { C := 125067215, D := 65691648, P := 206063419091, Q := 196157505600, lo := 618300, hi := 1236597, k := 41681777256035, N0 := 664185612355232402683837839392148887965, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (283, 1), (171497670931452998545991997994283, 1)], hprime := hprime_3885, heq := rfl },
  { C := 125067215, D := 65691648, P := 10856164049, Q := 10334284800, lo := 618388, hi := 1236772, k := 2195635147265, N0 := 1843488595390772244670244594992180735, pe := [(5, 1), (7, 1), (2411, 1), (1125994591, 1), (19401660294558503421121, 1)], hprime := hprime_3886, heq := rfl },
  { C := 125067215, D := 65691648, P := 136533854861, Q := 129970377600, lo := 618452, hi := 1236902, k := 27610773087485, N0 := 291587138995498317987481063303219616515, pe := [(5, 1), (7, 1), (1753849, 1), (4750158716147795391531606252521, 1)], hprime := hprime_3887, heq := rfl },
  { C := 125067215, D := 65691648, P := 206049780523, Q := 196144522560, lo := 618509, hi := 1237016, k := 41664906304315, N0 := 664097694971613630429753841397608178885, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (937, 1), (5507, 1), (323233, 1), (17055628750849971626639, 1)], hprime := hprime_3888, heq := rfl },
  { C := 125067215, D := 65691648, P := 206029322671, Q := 196125048000, lo := 618824, hi := 1237645, k := 41639599876735, N0 := 663965829807072726015474003266773243265, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (6397, 1), (94849, 1), (20289247468091602773867323, 1)], hprime := hprime_3889, heq := rfl },
  { C := 125067215, D := 65691648, P := 206022503387, Q := 196118556480, lo := 618929, hi := 1237854, k := 41631164400875, N0 := 663921877661795692268539699586088565525, pe := [(5, 2), (7, 1), (23, 1), (619, 1), (6029, 1), (44199276684717024197881483411, 1)], hprime := hprime_3890, heq := rfl },
  { C := 125067215, D := 65691648, P := 34632761623, Q := 32967889920, lo := 619138, hi := 1238273, k := 6995907286375, N0 := 18761255887873372936292084587516816025, pe := [(5, 2), (7, 1), (2273507, 1), (47154979730492828760129073309, 1)], hprime := hprime_3891, heq := rfl },
  { C := 125067215, D := 65691648, P := 205998635893, Q := 196095836160, lo := 619296, hi := 1238589, k := 41601640235365, N0 := 663768056609757690819458103507717127835, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (983, 1), (42177340279, 1), (423145671645558923393, 1)], hprime := hprime_3892, heq := rfl },
  { C := 125067215, D := 65691648, P := 52394771537, Q := 49876041600, lo := 619357, hi := 1238710, k := 10580147254145, N0 := 42940150409322414210044174523941833855, pe := [(5, 1), (7, 1), (17, 1), (35456819, 1), (2035386197945955700145888711, 1)], hprime := hprime_3893, heq := rfl },
  { C := 125067215, D := 65691648, P := 205991816609, Q := 196089344640, lo := 619401, hi := 1238800, k := 41593204759505, N0 := 663724111011013009452631495143618126895, pe := [(5, 1), (7, 1), (23, 1), (63997, 1), (12883447681233757550021638148287, 1)], hprime := hprime_3894, heq := rfl },
  { C := 125067215, D := 65691648, P := 205981587683, Q := 196079607360, lo := 619559, hi := 1239115, k := 41580551545715, N0 := 663658195340617800894103122312713657485, pe := [(5, 1), (7, 1), (13, 1), (23, 2), (173, 1), (5179, 1), (161085731, 1), (19104175832653807799, 1)], hprime := hprime_3895, heq := rfl },
  { C := 125067215, D := 65691648, P := 32305488791, Q := 30752494080, lo := 619674, hi := 1239346, k := 6520146800615, N0 := 16324515170956178249115800831109058585, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (47, 1), (1837399, 1), (3537751013, 1), (205500693362051, 1)], hprime := hprime_3896, heq := rfl },
  { C := 125067215, D := 65691648, P := 205971358757, Q := 196069870080, lo := 619717, hi := 1239431, k := 41567898331925, N0 := 663592282943488768525628597140102026475, pe := [(5, 2), (7, 1), (23, 1), (164867647936270501497050583140398019, 1)], hprime := hprime_3897, heq := rfl },
  { C := 125067215, D := 65691648, P := 68972821171, Q := 65657148480, lo := 619760, hi := 1239517, k := 13918713781315, N0 := 74412113391399587451036627602406269885, pe := [(5, 1), (7, 1), (227, 1), (1498583, 1), (6249840528828426452686275571, 1)], hprime := hprime_3898, heq := rfl },
  { C := 125067215, D := 65691648, P := 205961129831, Q := 196060132800, lo := 619875, hi := 1239747, k := 41555245118135, N0 := 663526373819625912347207919625783233865, pe := [(5, 1), (7, 1), (23, 1), (114013, 1), (2092613, 1), (3454769025673389972552197, 1)], hprime := hprime_3899, heq := rfl },
  { C := 125067215, D := 65691648, P := 15366131167, Q := 14627448000, lo := 619951, hi := 1239900, k := 3099927218095, N0 := 3693318239332244524957015525875021905, pe := [(5, 1), (23, 1), (29, 1), (2687, 1), (412148027883963993993738024089, 1)], hprime := hprime_3900, heq := rfl },
  { C := 125067215, D := 65691648, P := 84746311651, Q := 80672256000, lo := 6200693, hi := 12401383, k := 1709323154035, N0 := 112338504956858578288637813939096685965, pe := [(5, 1), (7, 1), (41, 1), (212633, 1), (17603943431, 1), (20913952043192337593, 1)], hprime := hprime_3901, heq := rfl },
  { C := 125067215, D := 65691648, P := 8037821053, Q := 7651425600, lo := 620285, hi := 1240566, k := 1620659700205, N0 := 1010565167436059341131002658992651795, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (30376141, 1), (83065573, 1), (28394718592263403, 1)], hprime := hprime_3902, heq := rfl },
  { C := 125067215, D := 65691648, P := 91257176431, Q := 86870246400, lo := 620579, hi := 1241156, k := 18391375324735, N0 := 130263190922114992431792034662703651265, pe := [(5, 1), (7, 1), (1609, 1), (18149, 1), (27017, 1), (4717455374204102452203007, 1)], hprime := hprime_3903, heq := rfl },
  { C := 125067215, D := 65691648, P := 205906575559, Q := 196008200640, lo := 620719, hi := 1241434, k := 41487761311255, N0 := 663174913774186099494318177778362055145, pe := [(5, 1), (7, 1), (23, 1), (28457939, 1), (1224045541, 1), (23650002388375755211, 1)], hprime := hprime_3904, heq := rfl },
  { C := 125067215, D := 65691648, P := 205886117707, Q := 195988726080, lo := 621036, hi := 1242068, k := 41462454883675, N0 := 663043140261098128401546074079726594725, pe := [(5, 2), (7, 1), (23, 1), (59, 1), (491, 1), (4774001, 1), (4158629639, 1), (286424159705539, 1)], hprime := hprime_3905, heq := rfl },
  { C := 125067215, D := 65691648, P := 205879298423, Q := 195982234560, lo := 621142, hi := 1242280, k := 41454019407815, N0 := 662999218666305405761781015209775075385, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (1621, 1), (4421, 1), (1418009, 1), (3331087, 1), (185727985405049, 1)], hprime := hprime_3906, heq := rfl },
  { C := 125067215, D := 65691648, P := 205855430929, Q := 195959514240, lo := 621512, hi := 1243021, k := 41424495242305, N0 := 662845504540962493187791775968969692095, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (43441, 1), (357635606675008079329803310423, 1)], hprime := hprime_3907, heq := rfl },
  { C := 125067215, D := 65691648, P := 91243396823, Q := 86857128960, lo := 621679, hi := 1243355, k := 18356069394215, N0 := 130223854681458590818745911990538016985, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (41, 1), (21713, 1), (121677967, 1), (106341882932338105207, 1)], hprime := hprime_3908, heq := rfl },
  { C := 125067215, D := 65691648, P := 68958956939, Q := 65643950400, lo := 621706, hi := 1243410, k := 13872346863515, N0 := 74382200853181548151788265171765520485, pe := [(5, 1), (7, 1), (23, 1), (2684053, 1), (3856243, 1), (8927249314446954259663, 1)], hprime := hprime_3909, heq := rfl },
  { C := 125067215, D := 65691648, P := 205838382719, Q := 195943285440, lo := 621777, hi := 1243551, k := 41403406552655, N0 := 662735719648033381030359906800799117745, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (313, 1), (1950256881623, 1), (28695281111651430253, 1)], hprime := hprime_3910, heq := rfl },
  { C := 125067215, D := 65691648, P := 205834973077, Q := 195940039680, lo := 621830, hi := 1243658, k := 41399188814725, N0 := 662713763760536283995558148853262615675, pe := [(5, 2), (7, 1), (23, 1), (3697, 1), (2891002634053, 1), (15405016499795193127, 1)], hprime := hprime_3911, heq := rfl },
  { C := 125067215, D := 65691648, P := 52384288739, Q := 49866062400, lo := 621927, hi := 1243851, k := 10534311078515, N0 := 42922969481396223729833346300193625485, pe := [(5, 1), (7, 1), (19, 2), (409, 1), (216899, 1), (94111981, 1), (406900984277541241, 1)], hprime := hprime_3912, heq := rfl },
  { C := 125067215, D := 65691648, P := 136434566227, Q := 129875860800, lo := 621962, hi := 1243921, k := 27434997248995, N0 := 291163201016129550623003294807435775005, pe := [(5, 1), (7, 1), (31, 1), (37, 1), (523, 1), (30899677, 1), (448796430923134641316339, 1)], hprime := hprime_3913, heq := rfl },
  { C := 125067215, D := 65691648, P := 136431142481, Q := 129872601600, lo := 622084, hi := 1244165, k := 27428936013185, N0 := 291148587965810201055335639375652530815, pe := [(5, 1), (7, 1), (17, 1), (489325357925731430345101914917063077, 1)], hprime := hprime_3914, heq := rfl },
  { C := 125067215, D := 65691648, P := 205807695941, Q := 195914073600, lo := 622255, hi := 1244507, k := 41365446911285, N0 := 662538129753624212477359475906141952715, pe := [(5, 1), (7, 1), (23, 1), (823028732613197779474980715411356463, 1)], hprime := hprime_3915, heq := rfl },
  { C := 125067215, D := 65691648, P := 136424294989, Q := 129866083200, lo := 622328, hi := 1244653, k := 27416813541565, N0 := 291119362965310175229670092380872730435, pe := [(5, 1), (7, 1), (131, 1), (2113, 1), (30049154397615444426920444439947, 1)], hprime := hprime_3916, heq := rfl },
  { C := 125067215, D := 65691648, P := 314844323, Q := 299708640, lo := 6223887, hi := 12447772, k := 6326706995, N0 := 1550524959622252480952103158553805, pe := [(5, 1), (7, 1), (17, 1), (29, 1), (61, 1), (12289, 1), (119871908218237178724359, 1)], hprime := hprime_3917, heq := rfl },
  { C := 125067215, D := 65691648, P := 258762377, Q := 246322752, lo := 6224337, hi := 12448671, k := 5199380537, N0 := 1047343861827535010233889562542023, pe := [(13, 1), (83, 1), (970661595762312335712594589937, 1)], hprime := hprime_3918, heq := rfl },
  { C := 125067215, D := 65691648, P := 136420871243, Q := 129862824000, lo := 622450, hi := 1244897, k := 27410752305755, N0 := 291104751015129498971672200817876174245, pe := [(5, 1), (7, 1), (13, 1), (2084983, 1), (306856536274738539620287415333, 1)], hprime := hprime_3919, heq := rfl },
  { C := 125067215, D := 65691648, P := 205794057373, Q := 195901090560, lo := 622468, hi := 1244932, k := 41348575959565, N0 := 662450321478877979891737066521362523635, pe := [(5, 1), (7, 1), (23, 1), (174763, 1), (2255783, 1), (3463729, 1), (158008343, 1), (3814052789, 1)], hprime := hprime_3920, heq := rfl },
  { C := 125067215, D := 65691648, P := 9100812271, Q := 8663316480, lo := 622499, hi := 1244995, k := 1828461722815, N0 := 1295531472208574851083769853974168385, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (98840503, 1), (71481980725826329795483, 1)], hprime := hprime_3921, heq := rfl },
  { C := 125067215, D := 65691648, P := 91233062117, Q := 86847290880, lo := 622507, hi := 1245010, k := 18329589946325, N0 := 130194356399209160431089404932459948075, pe := [(5, 2), (7, 1), (1567, 1), (2437, 1), (849161, 1), (229424368469114093773031, 1)], hprime := hprime_3922, heq := rfl },
  { C := 125067215, D := 65691648, P := 10851646177, Q := 10329984000, lo := 622557, hi := 1245110, k := 2180024476945, N0 := 1841954532211995482600479329843043055, pe := [(5, 1), (7, 1), (653, 1), (5521, 1), (127079, 1), (114869873874453757475599, 1)], hprime := hprime_3923, heq := rfl },
  { C := 125067215, D := 65691648, P := 205787238089, Q := 195894599040, lo := 622574, hi := 1245145, k := 41340140483705, N0 := 662406419523682314392295093601168034695, pe := [(5, 1), (7, 1), (23, 1), (653, 1), (1260130348270633035093253485777383, 1)], hprime := hprime_3924, heq := rfl },
  { C := 125067215, D := 65691648, P := 136414023751, Q := 129856305600, lo := 622694, hi := 1245385, k := 27398629834135, N0 := 291075528214906819765346181560669749865, pe := [(5, 1), (7, 1), (19, 2), (59, 1), (19057897, 1), (161649949, 1), (126744140019124637, 1)], hprime := hprime_3925, heq := rfl },
  { C := 125067215, D := 65691648, P := 205756551311, Q := 195865387200, lo := 623053, hi := 1246104, k := 41302180842335, N0 := 662208878728265788690102377580903445665, pe := [(5, 1), (7, 1), (23, 1), (564973, 1), (1456033695642589084513503608161, 1)], hprime := hprime_3926, heq := rfl },
  { C := 125067215, D := 65691648, P := 91226172313, Q := 86840732160, lo := 623060, hi := 1246116, k := 18311936981065, N0 := 130174692734015669135569869249001310135, pe := [(5, 1), (7, 1), (13, 1), (138356531, 1), (50440654391, 1), (40995367868662957, 1)], hprime := hprime_3927, heq := rfl },
  { C := 125067215, D := 65691648, P := 205753141669, Q := 195862141440, lo := 623107, hi := 1246210, k := 41297963104405, N0 := 662186931569478494828777546722147845995, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (29, 1), (7211, 1), (32679683, 1), (6335192206256481063193, 1)], hprime := hprime_3928, heq := rfl },
  { C := 125067215, D := 65691648, P := 207451021, Q := 197478400, lo := 623156, hi := 1246310, k := 41635429885, N0 := 673160785148526376193576186266115, pe := [(5, 1), (7, 1), (19, 1), (35311, 1), (62477, 1), (543954487, 1), (843537540479, 1)], hprime := hprime_3929, heq := rfl },
  { C := 125067215, D := 65691648, P := 84742866749, Q := 80668976640, lo := 6232624, hi := 12465246, k := 1700496671405, N0 := 112329372023519387179556132852785478995, pe := [(5, 1), (7, 1), (17, 1), (39047, 1), (149899661, 1), (32254331272478760452563, 1)], hprime := hprime_3930, heq := rfl },
  { C := 125067215, D := 65691648, P := 205732683817, Q := 195842666880, lo := 623427, hi := 1246850, k := 41272656676825, N0 := 662055256254375809437620872772297537575, pe := [(5, 2), (7, 1), (23, 1), (616153873, 1), (266955682921427837280615151, 1)], hprime := hprime_3931, heq := rfl },
  { C := 125067215, D := 65691648, P := 205722454891, Q := 195832929600, lo := 623587, hi := 1247171, k := 41260003463035, N0 := 661989423506723731027123307284811640965, pe := [(5, 1), (7, 1), (23, 1), (15083, 1), (54521455277215451810715556717411, 1)], hprime := hprime_3932, heq := rfl },
  { C := 125067215, D := 65691648, P := 20357955131, Q := 19379304000, lo := 623685, hi := 1247368, k := 4082376853835, N0 := 6482700536672556300988907993030506165, pe := [(5, 1), (7, 1), (13750523, 1), (4163020231319, 1), (3235639864839587, 1)], hprime := hprime_3933, heq := rfl },
  { C := 125067215, D := 65691648, P := 136383210037, Q := 129826972800, lo := 623795, hi := 1247588, k := 27344078711845, N0 := 290944043766192872946430198738221192155, pe := [(5, 1), (7, 1), (2405677, 1), (7771271, 1), (444643610947056601584299, 1)], hprime := hprime_3934, heq := rfl },
  { C := 125067215, D := 65691648, P := 205705406681, Q := 195816700800, lo := 623854, hi := 1247705, k := 41238914773385, N0 := 661879709534561769654191470712985898615, pe := [(5, 1), (7, 1), (23, 1), (118269521, 1), (1710779405359, 1), (4063650379291637, 1)], hprime := hprime_3935, heq := rfl },
  { C := 125067215, D := 65691648, P := 91215837607, Q := 86830894080, lo := 623891, hi := 1247780, k := 18285457533175, N0 := 130145200020684625636667769256703465225, pe := [(5, 2), (7, 1), (151, 1), (8819, 1), (441497424703, 1), (1264927522095627541, 1)], hprime := hprime_3936, heq := rfl },
  { C := 125067215, D := 65691648, P := 22891467229, Q := 21791024640, lo := 624174, hi := 1248346, k := 4586825616205, N0 := 8196622111618364439017238884843222195, pe := [(5, 1), (7, 2), (151, 1), (49759397, 1), (4452631689201991796988413, 1)], hprime := hprime_3937, heq := rfl },
  { C := 125067215, D := 65691648, P := 18157854541, Q := 17284942080, lo := 6241942, hi := 12483881, k := 363821522365, N0 := 5157225165186055177266908212476256835, pe := [(5, 1), (7, 1), (89, 1), (9403, 1), (5563081, 1), (621789583, 1), (50901757864541, 1)], hprime := hprime_3938, heq := rfl },
  { C := 125067215, D := 65691648, P := 205681539187, Q := 195793980480, lo := 624229, hi := 1248454, k := 41209390607875, N0 := 661726125248777179285671521917796438525, pe := [(5, 2), (7, 1), (23, 1), (164404006272988119077185471283924581, 1)], hprime := hprime_3939, heq := rfl },
  { C := 125067215, D := 65691648, P := 44570277827, Q := 42427687680, lo := 624259, hi := 1248515, k := 8929457851475, N0 := 31072653086485430403518365892194218925, pe := [(5, 2), (7, 1), (2017, 1), (11423, 1), (7706447296251129268234765661, 1)], hprime := hprime_3940, heq := rfl },
  { C := 125067215, D := 65691648, P := 205671310261, Q := 195784243200, lo := 624389, hi := 1248775, k := 41196737394085, N0 := 661660308867455981825443194721774733915, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (16214267, 1), (7751231802817, 1), (503069288953729, 1)], hprime := hprime_3941, heq := rfl },
  { C := 125067215, D := 65691648, P := 136362667561, Q := 129807417600, lo := 624532, hi := 1249061, k := 27307711296985, N0 := 290856403969130341378866001555055807015, pe := [(5, 1), (7, 1), (103, 1), (2003, 1), (24749, 1), (1884539, 1), (863633791893837078071, 1)], hprime := hprime_3942, heq := rfl },
  { C := 125067215, D := 65691648, P := 68938160591, Q := 65624153280, lo := 624651, hi := 1249298, k := 13802796486815, N0 := 74337343320982290044476457945087340385, pe := [(5, 1), (7, 1), (89, 1), (22032224131, 1), (1083155088245934331564129, 1)], hprime := hprime_3943, heq := rfl },
  { C := 125067215, D := 65691648, P := 91205502901, Q := 86821056000, lo := 624725, hi := 1249448, k := 18258978085285, N0 := 130115710648704614271018313503873754715, pe := [(5, 1), (7, 1), (83, 1), (919, 1), (373621, 1), (2044168714043, 1), (63814603370179, 1)], hprime := hprime_3944, heq := rfl },
  { C := 125067215, D := 65691648, P := 175202749349, Q := 166780131840, lo := 6248055, hi := 12496108, k := 3507031251605, N0 := 480141076297289835683772997863037330795, pe := [(5, 1), (7, 1), (23, 1), (1353802502519, 1), (440572787296823668743401, 1)], hprime := hprime_3945, heq := rfl },
  { C := 125067215, D := 65691648, P := 8938397659, Q := 8508709440, lo := 624820, hi := 1249637, k := 1789159864555, N0 := 1249703531968488081828124098559149845, pe := [(5, 1), (7, 1), (17, 1), (37, 1), (14699, 1), (139242611, 1), (27735012069867483707, 1)], hprime := hprime_3946, heq := rfl },
  { C := 125067215, D := 65691648, P := 29396080411, Q := 27982946880, lo := 624833, hi := 1249662, k := 5883967491115, N0 := 13516570270809604075968238241119024085, pe := [(5, 1), (7, 1), (881, 1), (389087190707377, 1), (1126615236421790663, 1)], hprime := hprime_3947, heq := rfl },
  { C := 125067215, D := 65691648, P := 205640623483, Q := 195755031360, lo := 624872, hi := 1249741, k := 41158777752715, N0 := 661462879363089446585081299083466650485, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (347, 1), (57755887948432356689042512472651, 1)], hprime := hprime_3948, heq := rfl },
  { C := 125067215, D := 65691648, P := 205633804199, Q := 195748539840, lo := 624979, hi := 1249955, k := 41150342276855, N0 := 661419010140555542986177802746200545545, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (227, 1), (145381447763, 1), (469753556081532740873, 1)], hprime := hprime_3949, heq := rfl },
  { C := 125067215, D := 65691648, P := 17604487627, Q := 16758201600, lo := 625101, hi := 1250199, k := 3522229624795, N0 := 4847685449066246574552471333964423205, pe := [(5, 1), (7, 1), (13008601, 1), (13099507, 1), (100321201, 1), (8101923171109, 1)], hprime := hprime_3950, heq := rfl },
  { C := 125067215, D := 65691648, P := 34622088421, Q := 32957729280, lo := 625268, hi := 1250534, k := 6925183889365, N0 := 18749693601174501277533910685534113835, pe := [(5, 1), (7, 1), (37, 1), (73, 1), (83, 1), (883, 1), (7375633, 1), (366913297741096713413, 1)], hprime := hprime_3951, heq := rfl },
  { C := 125067215, D := 65691648, P := 15361028471, Q := 14622590400, lo := 625297, hi := 1250590, k := 3072406280135, N0 := 3690865684175440830076487859227895865, pe := [(5, 1), (23, 1), (6277, 1), (5113029187545200670600727097863, 1)], hprime := hprime_3952, heq := rfl },
  { C := 125067215, D := 65691648, P := 205613346347, Q := 195729065280, lo := 625302, hi := 1250600, k := 41125035849275, N0 := 661287411201663635362944240823183133125, pe := [(5, 4), (7, 1), (23, 1), (79, 1), (9151, 1), (520168919, 1), (17476091762153644483, 1)], hprime := hprime_3953, heq := rfl },
  { C := 125067215, D := 65691648, P := 12737694049, Q := 12125347920, lo := 6256015, hi := 12512028, k := 254645840785, N0 := 2537865804135661948871209698991330415, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (1051, 1), (38651, 1), (4565206232509677794886059, 1)], hprime := hprime_3954, heq := rfl },
  { C := 125067215, D := 65691648, P := 122318461469, Q := 116438179200, lo := 6258088, hi := 12516172, k := 2444522004365, N0 := 234029738441739596045088051727666667635, pe := [(5, 1), (7, 1), (31, 1), (215695611467041102345703273481720431, 1)], hprime := hprime_3955, heq := rfl },
  { C := 125067215, D := 65691648, P := 205579249927, Q := 195696607680, lo := 625840, hi := 1251677, k := 41082858469975, N0 := 661068108732543133235811394580757120425, pe := [(5, 2), (7, 1), (23, 1), (89, 1), (97, 1), (2521, 1), (72352894700869, 1), (104301324634541, 1)], hprime := hprime_3956, heq := rfl },
  { C := 125067215, D := 65691648, P := 136321582609, Q := 129768307200, lo := 626011, hi := 1252019, k := 27234976467265, N0 := 290681163979997517391849106465045804735, pe := [(5, 1), (7, 1), (2523592944612346669, 1), (3291012574529917609, 1)], hprime := hprime_3957, heq := rfl },
  { C := 125067215, D := 65691648, P := 205562201717, Q := 195680378880, lo := 626109, hi := 1252215, k := 41061769780325, N0 := 660958471136591949630802670035764274075, pe := [(5, 2), (7, 1), (23, 1), (797, 1), (2813663, 1), (26486273339, 1), (2764757409944227, 1)], hprime := hprime_3958, heq := rfl },
  { C := 125067215, D := 65691648, P := 136318158863, Q := 129765048000, lo := 626135, hi := 1252267, k := 27228915231455, N0 := 290666563031203574230548853589916128545, pe := [(5, 1), (7, 1), (109, 1), (571, 1), (12251, 1), (10740298747249, 1), (1014090054087967, 1)], hprime := hprime_3959, heq := rfl },
  { C := 125067215, D := 65691648, P := 1202575883, Q := 1144765440, lo := 626312, hi := 1252620, k := 240141114395, N0 := 22621043332935845091830413429138405, pe := [(5, 1), (7, 1), (13, 1), (6733, 1), (14153, 1), (521727962643650255468359, 1)], hprime := hprime_3960, heq := rfl },
  { C := 125067215, D := 65691648, P := 205548563149, Q := 195667395840, lo := 626325, hi := 1252647, k := 41044898828605, N0 := 660870767606363355126903385716355673795, pe := [(5, 1), (7, 1), (23, 1), (653, 1), (446231, 1), (9192091, 1), (306502081024384499663, 1)], hprime := hprime_3961, heq := rfl },
  { C := 125067215, D := 65691648, P := 136311311371, Q := 129758529600, lo := 626382, hi := 1252762, k := 27216792759835, N0 := 290637362233754361217618111708443464165, pe := [(5, 1), (7, 1), (23, 1), (3593, 1), (193261, 1), (519941069690585988903638461, 1)], hprime := hprime_3962, heq := rfl },
  { C := 125067215, D := 65691648, P := 205538334223, Q := 195657658560, lo := 626487, hi := 1252971, k := 41032245614815, N0 := 660804993777502448137375078078140868385, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (2140163, 1), (137340443, 1), (214826962675114209521, 1)], hprime := hprime_3963, heq := rfl },
  { C := 125067215, D := 65691648, P := 13239067771, Q := 12602636928, lo := 626577, hi := 1253151, k := 2642576726923, N0 := 2741589713448994644270212125202785397, pe := [(7, 1), (17, 2), (23, 1), (233293, 1), (252567249802319175383368201, 1)], hprime := hprime_3964, heq := rfl },
  { C := 125067215, D := 65691648, P := 205528105297, Q := 195647921280, lo := 626649, hi := 1253295, k := 41019592401025, N0 := 660739223221907717337900618098218901375, pe := [(5, 3), (7, 1), (23, 1), (227, 1), (144633315614831907918658301496313, 1)], hprime := hprime_3965, heq := rfl },
  { C := 125067215, D := 65691648, P := 91181388587, Q := 86798100480, lo := 626681, hi := 1253358, k := 18197192706875, N0 := 130046915108227490491596533234091619525, pe := [(5, 2), (7, 1), (13, 1), (57163479168451644172130344278721591, 1)], hprime := hprime_3966, heq := rfl },
  { C := 125067215, D := 65691648, P := 136301040133, Q := 129748752000, lo := 626754, hi := 1253505, k := 27198609052405, N0 := 290593563787927224972396408558201187595, pe := [(5, 1), (7, 1), (431, 1), (4093, 1), (4706509416554456337491674688099, 1)], hprime := hprime_3967, heq := rfl },
  { C := 125067215, D := 65691648, P := 205517876371, Q := 195638184000, lo := 626811, hi := 1253619, k := 41006939187235, N0 := 660673455939579162728480005776589772765, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (663983, 1), (304825337, 1), (86275025680840638529, 1)], hprime := hprime_3968, heq := rfl },
  { C := 125067215, D := 65691648, P := 175192520423, Q := 166770394560, lo := 6270314, hi := 12540624, k := 3494378037815, N0 := 480085013158084959187326076493576445385, pe := [(5, 1), (7, 1), (23, 1), (1229939, 1), (40774343, 1), (26478329771, 1), (449118698771, 1)], hprime := hprime_3969, heq := rfl },
  { C := 125067215, D := 65691648, P := 68920830301, Q := 65607655680, lo := 627127, hi := 1254251, k := 13744837839565, N0 := 74299972379683392393147293640531555635, pe := [(5, 1), (7, 2), (79, 1), (1064549, 1), (6326641, 1), (691304213, 1), (824493858961, 1)], hprime := hprime_3970, heq := rfl },
  { C := 125067215, D := 65691648, P := 205497418519, Q := 195618709440, lo := 627136, hi := 1254269, k := 40981632759655, N0 := 660541931194720582079800324108210030745, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (6235263157, 1), (1004565891735291322319227, 1)], hprime := hprime_3971, heq := rfl },
  { C := 125067215, D := 65691648, P := 136287345149, Q := 129735715200, lo := 627250, hi := 1254497, k := 27174364109165, N0 := 290535170994138185423893035745549362835, pe := [(5, 1), (7, 1), (13, 1), (167, 1), (593, 1), (6447868216515578492380020325427, 1)], hprime := hprime_3972, heq := rfl },
  { C := 125067215, D := 65691648, P := 136280497657, Q := 129729196800, lo := 627498, hi := 1254994, k := 27162241637545, N0 := 290505976797521012268980877076796826455, pe := [(5, 1), (7, 1), (1769303616372728627, 1), (4691207709539271119, 1)], hprime := hprime_3973, heq := rfl },
  { C := 125067215, D := 65691648, P := 13238101733, Q := 12601717296, lo := 627624, hi := 1255245, k := 2637975704021, N0 := 2741189620092937528491255912431955499, pe := [(7, 1), (17, 1), (23, 1), (41, 1), (3836153858302373, 1), (6367726579916839, 1)], hprime := hprime_3974, heq := rfl },
  { C := 125067215, D := 65691648, P := 29392487417, Q := 27979526400, lo := 627763, hi := 1255523, k := 5855784280745, N0 := 13513266192774233786431284141085351255, pe := [(5, 1), (7, 1), (2971, 1), (11938896907351, 1), (10884924815648442833, 1)], hprime := hprime_3975, heq := rfl },
  { C := 125067215, D := 65691648, P := 175189110781, Q := 166767148800, lo := 6277769, hi := 12555535, k := 3490160299885, N0 := 480066326172409150619633513294487892115, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (2719, 1), (3273567898021235569231346050691, 1)], hprime := hprime_3976, heq := rfl },
  { C := 125067215, D := 65691648, P := 205449683531, Q := 195573268800, lo := 627895, hi := 1255787, k := 40922584428635, N0 := 660235091040857745744829808233212563365, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (493946114167193, 1), (127726142812532558477, 1)], hprime := hprime_3977, heq := rfl },
  { C := 125067215, D := 65691648, P := 136266802673, Q := 129716160000, lo := 627996, hi := 1255989, k := 27137996694305, N0 := 290447592804841359197835615214438505695, pe := [(5, 1), (7, 1), (547, 1), (15170937205789572170166394108876391, 1)], hprime := hprime_3978, heq := rfl },
  { C := 125067215, D := 65691648, P := 205436044963, Q := 195560285760, lo := 628112, hi := 1256221, k := 40905713476915, N0 := 660147435518533068695053622902098926285, pe := [(5, 1), (7, 1), (23, 1), (820058926109978967323047978760371337, 1)], hprime := hprime_3979, heq := rfl },
  { C := 125067215, D := 65691648, P := 136246260197, Q := 129696604800, lo := 628744, hi := 1257485, k := 27101629279445, N0 := 290360027817208612687815361108767904555, pe := [(5, 1), (7, 1), (613, 1), (9199, 1), (36721, 1), (18206668783, 1), (2200506726674453, 1)], hprime := hprime_3980, heq := rfl },
  { C := 125067215, D := 65691648, P := 205384900333, Q := 195511599360, lo := 628928, hi := 1257854, k := 40842447407965, N0 := 659818779136529986100912182500059395235, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (86501, 1), (256097853989021095542168375871, 1)], hprime := hprime_3981, heq := rfl },
  { C := 125067215, D := 65691648, P := 68906966069, Q := 65594457600, lo := 629123, hi := 1258243, k := 13698470921765, N0 := 74270082391720954777020404048456694235, pe := [(5, 1), (7, 1), (47, 1), (112771, 1), (1383451, 1), (289392179242129284198583, 1)], hprime := hprime_3982, heq := rfl },
  { C := 125067215, D := 65691648, P := 44556216139, Q := 42414301440, lo := 629147, hi := 1258292, k := 8857281963355, N0 := 31053049275945216856800668693758139045, pe := [(5, 1), (7, 2), (293342896719232499, 1), (432078435576133259, 1)], hprime := hprime_3983, heq := rfl },
  { C := 125067215, D := 65691648, P := 91150384469, Q := 86768586240, lo := 629214, hi := 1258426, k := 18117754363205, N0 := 129958490429850874126932541088688235195, pe := [(5, 1), (7, 2), (42373, 1), (142319, 1), (924294116401, 1), (95164788895453, 1)], hprime := hprime_3984, heq := rfl },
  { C := 125067215, D := 65691648, P := 136229141467, Q := 129680308800, lo := 629369, hi := 1258734, k := 27071323100395, N0 := 290287067078785829268104651484587043605, pe := [(5, 1), (7, 1), (8641, 1), (168461021, 1), (5697655798475857394797523, 1)], hprime := hprime_3985, heq := rfl },
  { C := 125067215, D := 65691648, P := 15357201449, Q := 14618947200, lo := 629369, hi := 1258735, k := 3051765576665, N0 := 3689026802377600092395349069381815335, pe := [(5, 1), (13, 1), (23, 1), (1153870709, 1), (8074432879, 1), (264850892211203, 1)], hprime := hprime_3986, heq := rfl },
  { C := 125067215, D := 65691648, P := 9800832577, Q := 9329685120, lo := 629689, hi := 1259375, k := 1946621092465, N0 := 1502496913975483068376299463935221135, pe := [(5, 1), (7, 1), (42928483256442373382179984683863461, 1)], hprime := hprime_3987, heq := rfl },
  { C := 125067215, D := 65691648, P := 8674455403, Q := 8257455360, lo := 629699, hi := 1259395, k := 1722874753915, N0 := 1176988135436159417714977439102897285, pe := [(5, 1), (7, 1), (90056402279, 1), (373413012179310648257969, 1)], hprime := hprime_3988, heq := rfl },
  { C := 125067215, D := 65691648, P := 205313297851, Q := 195443438400, lo := 630076, hi := 1260148, k := 40753874911435, N0 := 659358797678905070451375767585503264565, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (1373, 1), (196467702089, 1), (57291257189496027913, 1)], hprime := hprime_3989, heq := rfl },
  { C := 125067215, D := 65691648, P := 205306478567, Q := 195436946880, lo := 630185, hi := 1260367, k := 40745439435575, N0 := 659314998286049592240287687958484378825, pe := [(5, 2), (7, 1), (23, 1), (5700349, 1), (28735954328107487913232157477, 1)], hprime := hprime_3990, heq := rfl },
  { C := 125067215, D := 65691648, P := 136198327753, Q := 129650976000, lo := 630497, hi := 1260990, k := 27016771978105, N0 := 290155760852536958615690415405581941895, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (47, 1), (89, 1), (307, 1), (955051, 1), (30585675452098583275847, 1)], hprime := hprime_3991, heq := rfl },
  { C := 125067215, D := 65691648, P := 205282611073, Q := 195414226560, lo := 630569, hi := 1261135, k := 40715915270065, N0 := 659161711867487035166667876067943213135, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (59, 1), (4591, 1), (930469, 1), (69125298819730723576421, 1)], hprime := hprime_3992, heq := rfl },
  { C := 125067215, D := 65691648, P := 136194904007, Q := 129647716800, lo := 630622, hi := 1261242, k := 27010710742295, N0 := 290141173105407095170427328955892521705, pe := [(5, 1), (7, 1), (27271, 1), (62375514346583, 1), (4873333302080593891, 1)], hprime := hprime_3993, heq := rfl },
  { C := 125067215, D := 65691648, P := 205262153221, Q := 195394752000, lo := 630898, hi := 1261793, k := 40690608842485, N0 := 659030337692872559260465186681034037515, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (251, 1), (4937, 1), (15363997316764151039666812703, 1)], hprime := hprime_3994, heq := rfl },
  { C := 125067215, D := 65691648, P := 205255333937, Q := 195388260480, lo := 631008, hi := 1262013, k := 40682173366625, N0 := 658986549210904335016223265914991279775, pe := [(5, 2), (7, 1), (23, 1), (121600292632939363, 1), (1346406021881800637, 1)], hprime := hprime_3995, heq := rfl },
  { C := 125067215, D := 65691648, P := 2015471153, Q := 1918583040, lo := 631080, hi := 1262157, k := 399426350945, N0 := 63539064959861967287315645991325855, pe := [(5, 1), (29, 1), (103, 1), (2036038819, 1), (2089534463607963177907, 1)], hprime := hprime_3996, heq := rfl },
  { C := 125067215, D := 65691648, P := 205245105011, Q := 195378523200, lo := 631173, hi := 1262343, k := 40669520152835, N0 := 658920869215673812141571924481171175165, pe := [(5, 1), (7, 1), (23, 1), (4679, 1), (174938072507310664444032853142207, 1)], hprime := hprime_3997, heq := rfl },
  { C := 125067215, D := 65691648, P := 136177785277, Q := 129631420800, lo := 631251, hi := 1262500, k := 26980404563245, N0 := 290068239870451144492460716051378860755, pe := [(5, 1), (7, 1), (266789321, 1), (82647928717, 1), (375864855384384749, 1)], hprime := hprime_3998, heq := rfl },
  { C := 125067215, D := 65691648, P := 205231466443, Q := 195365540160, lo := 631393, hi := 1262783, k := 40652649201115, N0 := 658833300980447166826565010037866562085, pe := [(5, 1), (7, 1), (23, 1), (25667, 1), (2315953661761, 1), (13768121377392329131, 1)], hprime := hprime_3999, heq := rfl }]
