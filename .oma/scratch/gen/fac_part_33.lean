-- fac_part_33.lean (t387): gap-table entries 13200..13599 (400 entries).
-- hprime_13200.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_13200 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (34301, 1), (95089, 1), (29162269, 1), (16656528990711479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP34301
  · exact FacP3.primeP95089
  · exact FacP9.primeP29162269
  · exact FacP20.primeP16656528990711479

private theorem hprime_13201 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (146650498777433673971928135394477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP146650498777433673971928135394477

private theorem hprime_13202 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (151, 1), (6547769, 1), (86941336520512194408409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP7.primeP6547769
  · exact FacP24.primeP86941336520512194408409

private theorem hprime_13203 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (63299, 1), (69073, 1), (23291941, 1), (228742558575761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP2.primeP63299
  · exact FacP3.primeP69073
  · exact FacP8.primeP23291941
  · exact FacP18.primeP228742558575761

private theorem hprime_13204 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 2), (53, 1), (383, 1), (2627031163831, 1), (668961575685961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP16.primeP2627031163831
  · exact FacP18.primeP668961575685961

private theorem hprime_13205 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (227, 1), (44701, 1), (2200683239, 1), (6565294097639939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP2.primeP44701
  · exact FacP12.primeP2200683239
  · exact FacP19.primeP6565294097639939

private theorem hprime_13206 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (9697234472086840830200589370037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP29.primeP9697234472086840830200589370037

private theorem hprime_13207 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (983, 1), (3187, 1), (11598373, 1), (4528076893, 1), (15144636061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP983
  · exact FacP0.primeP3187
  · exact FacP8.primeP11598373
  · exact FacP12.primeP4528076893
  · exact FacP13.primeP15144636061

private theorem hprime_13208 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (2777, 1), (2955841858810062449386393769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP0.primeP2777
  · exact FacP27.primeP2955841858810062449386393769

private theorem hprime_13209 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8353, 1), (3900605942483, 1), (76462309943799761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8353
  · exact FacP16.primeP3900605942483
  · exact FacP20.primeP76462309943799761

private theorem hprime_13210 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (337, 1), (162391, 1), (1468378864377511884631667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP4.primeP162391
  · exact FacP25.primeP1468378864377511884631667

private theorem hprime_13211 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (12577, 1), (4270014901, 1), (295394392701437101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP1.primeP12577
  · exact FacP12.primeP4270014901
  · exact FacP21.primeP295394392701437101

private theorem hprime_13212 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2437, 1), (406133256379, 1), (2516163252317060743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2437
  · exact FacP15.primeP406133256379
  · exact FacP21.primeP2516163252317060743

private theorem hprime_13213 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (19006104473956309975523678398789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP29.primeP19006104473956309975523678398789

private theorem hprime_13214 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1069, 1), (42428182877, 1), (2581168213387165981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1069
  · exact FacP13.primeP42428182877
  · exact FacP21.primeP2581168213387165981

private theorem hprime_13215 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2489452207279262678928497393960959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2489452207279262678928497393960959

private theorem hprime_13216 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (7644223, 1), (717058680413437104159997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP7.primeP7644223
  · exact FacP25.primeP717058680413437104159997

private theorem hprime_13217 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2551, 1), (34351, 1), (835817, 1), (102807533, 1), (330594086149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2551
  · exact FacP2.primeP34351
  · exact FacP5.primeP835817
  · exact FacP9.primeP102807533
  · exact FacP15.primeP330594086149

private theorem hprime_13218 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (21626599, 1), (115096607802876199126476191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP21626599
  · exact FacP26.primeP115096607802876199126476191

private theorem hprime_13219 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (86373929, 1), (129246619, 1), (1098342255280213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP9.primeP86373929
  · exact FacP10.primeP129246619
  · exact FacP18.primeP1098342255280213

private theorem hprime_13220 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14511945868822373, 1), (171515103168589183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP14511945868822373
  · exact FacP20.primeP171515103168589183

private theorem hprime_13221 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1050817, 1), (2368443553797475209521481577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1050817
  · exact FacP27.primeP2368443553797475209521481577

private theorem hprime_13222 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (32609, 1), (961883777, 1), (2735766340422585247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP32609
  · exact FacP11.primeP961883777
  · exact FacP21.primeP2735766340422585247

private theorem hprime_13223 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (130966657489106092490796354973511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP130966657489106092490796354973511

private theorem hprime_13224 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (9185971, 1), (1403514190208943373952203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP8.primeP9185971
  · exact FacP25.primeP1403514190208943373952203

private theorem hprime_13225 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10837, 1), (7471549, 1), (8363231, 1), (3674111383453813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10837
  · exact FacP7.primeP7471549
  · exact FacP7.primeP8363231
  · exact FacP19.primeP3674111383453813

private theorem hprime_13226 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (464454120457, 1), (14594840429215876831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP15.primeP464454120457
  · exact FacP22.primeP14594840429215876831

private theorem hprime_13227 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (2683, 1), (261281, 1), (22668731903, 1), (12041451349937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2683
  · exact FacP4.primeP261281
  · exact FacP13.primeP22668731903
  · exact FacP16.primeP12041451349937

private theorem hprime_13228 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (234961, 1), (1550851, 1), (50239073, 1), (135872805225413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP234961
  · exact FacP6.primeP1550851
  · exact FacP9.primeP50239073
  · exact FacP18.primeP135872805225413

private theorem hprime_13229 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (4851563, 1), (16536499526982253317135253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP7.primeP4851563
  · exact FacP26.primeP16536499526982253317135253

private theorem hprime_13230 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (3691, 1), (7487, 1), (1176631, 1), (701702667858655763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP3691
  · exact FacP0.primeP7487
  · exact FacP6.primeP1176631
  · exact FacP21.primeP701702667858655763

private theorem hprime_13231 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3851, 1), (10771, 1), (219679, 1), (272898177312197895121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3851
  · exact FacP1.primeP10771
  · exact FacP4.primeP219679
  · exact FacP23.primeP272898177312197895121

private theorem hprime_13232 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (263, 1), (349, 1), (7253, 1), (38299, 1), (55129221259287949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP263
  · exact FacP0.primeP349
  · exact FacP0.primeP7253
  · exact FacP2.primeP38299
  · exact FacP20.primeP55129221259287949

private theorem hprime_13233 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (23, 1), (53, 1), (229, 1), (46489, 1), (35136772579200187187737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP2.primeP46489
  · exact FacP24.primeP35136772579200187187737

private theorem hprime_13234 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (13455731, 1), (26396888212803868234879427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP13455731
  · exact FacP26.primeP26396888212803868234879427

private theorem hprime_13235 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1277, 1), (4158307, 1), (5046238103, 1), (5456576239481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1277
  · exact FacP7.primeP4158307
  · exact FacP12.primeP5046238103
  · exact FacP16.primeP5456576239481

private theorem hprime_13236 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (89, 1), (57373370381, 1), (3023239755175255961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP14.primeP57373370381
  · exact FacP21.primeP3023239755175255961

private theorem hprime_13237 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (31, 1), (11473591, 1), (42304557347355095501113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP8.primeP11473591
  · exact FacP24.primeP42304557347355095501113

private theorem hprime_13238 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (6397, 1), (20357, 1), (25677518258848766823047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP0.primeP6397
  · exact FacP1.primeP20357
  · exact FacP24.primeP25677518258848766823047

private theorem hprime_13239 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (53, 1), (263, 1), (4703, 1), (33105470843, 1), (77880029879023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP0.primeP4703
  · exact FacP13.primeP33105470843
  · exact FacP17.primeP77880029879023

private theorem hprime_13240 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15901, 1), (34439, 1), (4535530251634858028844581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15901
  · exact FacP2.primeP34439
  · exact FacP26.primeP4535530251634858028844581

private theorem hprime_13241 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (29, 1), (109, 1), (1231, 1), (22742623093444299197293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP109
  · exact FacP0.primeP1231
  · exact FacP24.primeP22742623093444299197293

private theorem hprime_13242 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (23, 1), (53, 1), (118413417691421, 1), (2525887370702603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP18.primeP118413417691421
  · exact FacP19.primeP2525887370702603

private theorem hprime_13243 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (204329536273123, 1), (1736192943786896519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP204329536273123
  · exact FacP21.primeP1736192943786896519

private theorem hprime_13244 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (65099, 1), (38139008919483912858218715311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP65099
  · exact FacP28.primeP38139008919483912858218715311

private theorem hprime_13245 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (419, 1), (2689109, 1), (27850819, 1), (2728209616413859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP6.primeP2689109
  · exact FacP8.primeP27850819
  · exact FacP19.primeP2728209616413859

private theorem hprime_13246 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2482637843218702677993485988794909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2482637843218702677993485988794909

private theorem hprime_13247 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (991, 1), (396623, 1), (575627199180337469873209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP991
  · exact FacP5.primeP396623
  · exact FacP25.primeP575627199180337469873209

private theorem hprime_13248 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (81621832511, 1), (132794623807704184831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP14.primeP81621832511
  · exact FacP23.primeP132794623807704184831

private theorem hprime_13249 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (9811023001153397, 1), (14881144569275291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP19.primeP9811023001153397
  · exact FacP19.primeP14881144569275291

private theorem hprime_13250 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (21419, 1), (15509690927233, 1), (56170415003699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP21419
  · exact FacP17.primeP15509690927233
  · exact FacP17.primeP56170415003699

private theorem hprime_13251 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (1381, 1), (64063, 1), (5179919, 1), (9132199828507439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP0.primeP1381
  · exact FacP2.primeP64063
  · exact FacP7.primeP5179919
  · exact FacP19.primeP9132199828507439

private theorem hprime_13252 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (130643, 1), (167051, 1), (63990379, 1), (61272862361303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP3.primeP130643
  · exact FacP4.primeP167051
  · exact FacP9.primeP63990379
  · exact FacP17.primeP61272862361303

private theorem hprime_13253 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (27377382142333, 1), (90629801621542755023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP27377382142333
  · exact FacP23.primeP90629801621542755023

private theorem hprime_13254 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1873, 1), (47353, 1), (54558859, 1), (7652836062614887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP1873
  · exact FacP2.primeP47353
  · exact FacP9.primeP54558859
  · exact FacP19.primeP7652836062614887

private theorem hprime_13255 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (1373, 1), (16578420188445061515723076477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP1373
  · exact FacP27.primeP16578420188445061515723076477

private theorem hprime_13256 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (2741, 1), (91393, 1), (761779561265405705150281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2741
  · exact FacP3.primeP91393
  · exact FacP25.primeP761779561265405705150281

private theorem hprime_13257 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (136819531, 1), (7246372799, 1), (2502003510606731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP136819531
  · exact FacP12.primeP7246372799
  · exact FacP19.primeP2502003510606731

private theorem hprime_13258 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (1301, 1), (60784281970967, 1), (72775978849517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP0.primeP1301
  · exact FacP17.primeP60784281970967
  · exact FacP17.primeP72775978849517

private theorem hprime_13259 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (43, 1), (53, 1), (311, 1), (479, 1), (6353, 1), (599131453, 1), (3281588442563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP479
  · exact FacP0.primeP6353
  · exact FacP11.primeP599131453
  · exact FacP16.primeP3281588442563

private theorem hprime_13260 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (117522323547533, 1), (398191631004840061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP117522323547533
  · exact FacP21.primeP398191631004840061

private theorem hprime_13261 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (367, 1), (3463, 1), (133033, 1), (173783, 1), (21020239, 1), (573616847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP0.primeP3463
  · exact FacP3.primeP133033
  · exact FacP4.primeP173783
  · exact FacP8.primeP21020239
  · exact FacP11.primeP573616847

private theorem hprime_13262 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (130489430525952848267579726614681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP130489430525952848267579726614681

private theorem hprime_13263 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2096837, 1), (7938569, 1), (57147469, 1), (2606258256137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2096837
  · exact FacP7.primeP7938569
  · exact FacP9.primeP57147469
  · exact FacP16.primeP2606258256137

private theorem hprime_13264 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (439759, 1), (2458385783471, 1), (15186735851531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP5.primeP439759
  · exact FacP16.primeP2458385783471
  · exact FacP17.primeP15186735851531

private theorem hprime_13265 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1543, 1), (3367079, 1), (330704707, 1), (48509878521509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1543
  · exact FacP7.primeP3367079
  · exact FacP10.primeP330704707
  · exact FacP17.primeP48509878521509

private theorem hprime_13266 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (1580521, 1), (5126057, 1), (18095767, 1), (18437421923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP6.primeP1580521
  · exact FacP7.primeP5126057
  · exact FacP8.primeP18095767
  · exact FacP13.primeP18437421923

private theorem hprime_13267 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (21380663, 1), (2290453757171, 1), (50608886376133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP21380663
  · exact FacP16.primeP2290453757171
  · exact FacP17.primeP50608886376133

private theorem hprime_13268 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2478259016903103831308117215557739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2478259016903103831308117215557739

private theorem hprime_13269 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2477955677111365248375714854855909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2477955677111365248375714854855909

private theorem hprime_13270 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (79931258451917596813328585847439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP79931258451917596813328585847439

private theorem hprime_13271 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (601, 1), (588976867132593270265361699177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP601
  · exact FacP28.primeP588976867132593270265361699177

private theorem hprime_13272 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (487, 1), (153763, 1), (110649740531387747189611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP3.primeP153763
  · exact FacP25.primeP110649740531387747189611

private theorem hprime_13273 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2477305725788694068996315160345359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2477305725788694068996315160345359

private theorem hprime_13274 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 2), (53, 1), (9995228311, 1), (299479089918651905881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP13.primeP9995228311
  · exact FacP23.primeP299479089918651905881

private theorem hprime_13275 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1439, 1), (3709, 1), (3779, 1), (122792303018707513394321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1439
  · exact FacP0.primeP3709
  · exact FacP0.primeP3779
  · exact FacP25.primeP122792303018707513394321

private theorem hprime_13276 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (19, 1), (53, 1), (878074259753, 1), (3028801274505357913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP15.primeP878074259753
  · exact FacP21.primeP3028801274505357913

private theorem hprime_13277 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (2049041, 1), (2223525763, 1), (1418803101840181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP6.primeP2049041
  · exact FacP12.primeP2223525763
  · exact FacP19.primeP1418803101840181

private theorem hprime_13278 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2713, 1), (604867350421, 1), (215495078594170549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2713
  · exact FacP15.primeP604867350421
  · exact FacP20.primeP215495078594170549

private theorem hprime_13279 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (53, 1), (75109, 1), (4981729, 1), (9491456847304116977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP3.primeP75109
  · exact FacP7.primeP4981729
  · exact FacP22.primeP9491456847304116977

private theorem hprime_13280 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (18443, 1), (17682923, 1), (261716629134666175219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP18443
  · exact FacP8.primeP17682923
  · exact FacP23.primeP261716629134666175219

private theorem hprime_13281 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (56093, 1), (3984465441233, 1), (11073839141603281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP56093
  · exact FacP16.primeP3984465441233
  · exact FacP19.primeP11073839141603281

private theorem hprime_13282 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (4931, 1), (372049, 1), (49817352469, 1), (239636139563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP4931
  · exact FacP4.primeP372049
  · exact FacP14.primeP49817352469
  · exact FacP14.primeP239636139563

private theorem hprime_13283 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (38328721, 1), (64565336604876534052910279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP38328721
  · exact FacP26.primeP64565336604876534052910279

private theorem hprime_13284 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6949, 1), (6235391527, 1), (57110361279186188243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6949
  · exact FacP12.primeP6235391527
  · exact FacP22.primeP57110361279186188243

private theorem hprime_13285 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1289, 1), (5655541, 1), (8623734937, 1), (5622963131399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1289
  · exact FacP7.primeP5655541
  · exact FacP13.primeP8623734937
  · exact FacP16.primeP5622963131399

private theorem hprime_13286 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (571, 1), (13751, 1), (55190419931, 1), (38317484292161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP571
  · exact FacP1.primeP13751
  · exact FacP14.primeP55190419931
  · exact FacP17.primeP38317484292161

private theorem hprime_13287 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (16427, 1), (150585473537730883451666892757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16427
  · exact FacP28.primeP150585473537730883451666892757

private theorem hprime_13288 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (61, 1), (191, 1), (241, 1), (118873, 1), (139810949914559716321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP191
  · exact FacP0.primeP241
  · exact FacP3.primeP118873
  · exact FacP23.primeP139810949914559716321

private theorem hprime_13289 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (983, 1), (3132187, 1), (110108570491, 1), (1042203571957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP983
  · exact FacP7.primeP3132187
  · exact FacP14.primeP110108570491
  · exact FacP15.primeP1042203571957

private theorem hprime_13290 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1614973, 1), (10141810818576497544372283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP6.primeP1614973
  · exact FacP26.primeP10141810818576497544372283

private theorem hprime_13291 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (521, 1), (88919, 1), (264697, 1), (2974441, 1), (517579355303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP521
  · exact FacP3.primeP88919
  · exact FacP4.primeP264697
  · exact FacP7.primeP2974441
  · exact FacP15.primeP517579355303

private theorem hprime_13292 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (26893, 1), (74428995026621411855782553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP1.primeP26893
  · exact FacP26.primeP74428995026621411855782553

private theorem hprime_13293 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (9844699, 1), (450992866494136607771023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP8.primeP9844699
  · exact FacP25.primeP450992866494136607771023

private theorem hprime_13294 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (27168888810010301772423863652929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP27168888810010301772423863652929

private theorem hprime_13295 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (157, 1), (461441, 1), (1176688262840770272487393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP5.primeP461441
  · exact FacP25.primeP1176688262840770272487393

private theorem hprime_13296 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (307, 1), (30713, 1), (4297881000521252123386639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP307
  · exact FacP2.primeP30713
  · exact FacP25.primeP4297881000521252123386639

private theorem hprime_13297 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (67569538624787, 1), (1925418208418641253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP17.primeP67569538624787
  · exact FacP21.primeP1925418208418641253

private theorem hprime_13298 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (1069, 1), (1217, 1), (12113, 1), (3201037309756404117739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1069
  · exact FacP0.primeP1217
  · exact FacP1.primeP12113
  · exact FacP24.primeP3201037309756404117739

private theorem hprime_13299 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2471589830135183792431593259862759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2471589830135183792431593259862759

private theorem hprime_13300 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (4519, 1), (4649, 1), (70891, 1), (91411, 1), (1396306499135453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4519
  · exact FacP0.primeP4649
  · exact FacP3.primeP70891
  · exact FacP3.primeP91411
  · exact FacP19.primeP1396306499135453

private theorem hprime_13301 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17825562675198293, 1), (138627534430213973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP17825562675198293
  · exact FacP20.primeP138627534430213973

private theorem hprime_13302 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (7655107, 1), (16989487373167150991615783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP7.primeP7655107
  · exact FacP26.primeP16989487373167150991615783

private theorem hprime_13303 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (167, 1), (7963, 1), (6150899, 1), (6279107, 1), (82802093173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP167
  · exact FacP0.primeP7963
  · exact FacP7.primeP6150899
  · exact FacP7.primeP6279107
  · exact FacP14.primeP82802093173

private theorem hprime_13304 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10093, 1), (244752965782493410357504469063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10093
  · exact FacP28.primeP244752965782493410357504469063

private theorem hprime_13305 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (51307, 1), (2322933690307, 1), (20722565448108611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP51307
  · exact FacP16.primeP2322933690307
  · exact FacP20.primeP20722565448108611

private theorem hprime_13306 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (29, 1), (53, 1), (347, 1), (83227, 1), (60179190168618031495841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP3.primeP83227
  · exact FacP24.primeP60179190168618031495841

private theorem hprime_13307 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (44711, 1), (67453, 1), (361723, 1), (163669873, 1), (13830184177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP44711
  · exact FacP3.primeP67453
  · exact FacP4.primeP361723
  · exact FacP10.primeP163669873
  · exact FacP13.primeP13830184177

private theorem hprime_13308 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1113033632561, 1), (2218528350531489663269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP1113033632561
  · exact FacP23.primeP2218528350531489663269

private theorem hprime_13309 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (197, 1), (16091, 1), (45607333, 1), (397189768989128503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP1.primeP16091
  · exact FacP9.primeP45607333
  · exact FacP21.primeP397189768989128503

private theorem hprime_13310 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131, 1), (3987801487, 1), (68798666179, 1), (333324106043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP12.primeP3987801487
  · exact FacP14.primeP68798666179
  · exact FacP15.primeP333324106043

private theorem hprime_13311 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 2), (391427676862607712902263541777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP28.primeP391427676862607712902263541777

private theorem hprime_13312 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (599, 1), (661, 1), (6234919657516630199240857781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP599
  · exact FacP0.primeP661
  · exact FacP27.primeP6234919657516630199240857781

private theorem hprime_13313 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (54151, 1), (4221923162459, 1), (10797407945348021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP54151
  · exact FacP16.primeP4221923162459
  · exact FacP19.primeP10797407945348021

private theorem hprime_13314 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (329111, 1), (38138260031, 1), (275826445968583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP4.primeP329111
  · exact FacP13.primeP38138260031
  · exact FacP18.primeP275826445968583

private theorem hprime_13315 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (109, 1), (8803, 1), (38390893392479342760190121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP109
  · exact FacP0.primeP8803
  · exact FacP26.primeP38390893392479342760190121

private theorem hprime_13316 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (23, 1), (39439, 1), (87668137, 1), (2112747606423748457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP39439
  · exact FacP9.primeP87668137
  · exact FacP21.primeP2112747606423748457

private theorem hprime_13317 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5039, 1), (60887, 1), (177797, 1), (14587399, 1), (3100970772271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5039
  · exact FacP2.primeP60887
  · exact FacP4.primeP177797
  · exact FacP8.primeP14587399
  · exact FacP16.primeP3100970772271

private theorem hprime_13318 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2467436961681212737861682731155239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2467436961681212737861682731155239

private theorem hprime_13319 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4297, 1), (574132606304152890260421832997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4297
  · exact FacP28.primeP574132606304152890260421832997

private theorem hprime_13320 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (5633341192617487339457452144769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP29.primeP5633341192617487339457452144769

private theorem hprime_13321 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (73177706429, 1), (33710152273903479462071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP73177706429
  · exact FacP24.primeP33710152273903479462071

private theorem hprime_13322 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (1013, 1), (8179, 1), (28087, 1), (150407, 1), (307733868847837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP1013
  · exact FacP0.primeP8179
  · exact FacP1.primeP28087
  · exact FacP3.primeP150407
  · exact FacP18.primeP307733868847837

private theorem hprime_13323 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (907, 1), (2719293594452712165045055016837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP907
  · exact FacP29.primeP2719293594452712165045055016837

private theorem hprime_13324 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (353, 1), (2237, 1), (1155611, 1), (4651785415091740489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP353
  · exact FacP0.primeP2237
  · exact FacP6.primeP1155611
  · exact FacP22.primeP4651785415091740489

private theorem hprime_13325 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (23000636213, 1), (107226146865477560313493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP23000636213
  · exact FacP25.primeP107226146865477560313493

private theorem hprime_13326 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (57839, 1), (42634273823225915555966930951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP57839
  · exact FacP28.primeP42634273823225915555966930951

private theorem hprime_13327 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17883821, 1), (137834977639107682402759859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP17883821
  · exact FacP26.primeP137834977639107682402759859

private theorem hprime_13328 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (85711, 1), (765461, 1), (1688369, 1), (2606221, 1), (19448519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP3.primeP85711
  · exact FacP5.primeP765461
  · exact FacP6.primeP1688369
  · exact FacP6.primeP2606221
  · exact FacP8.primeP19448519

private theorem hprime_13329 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2464756756605494641171865311040059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2464756756605494641171865311040059

private theorem hprime_13330 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (383, 1), (282667774931, 1), (734317690997231543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP15.primeP282667774931
  · exact FacP21.primeP734317690997231543

private theorem hprime_13331 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (6143034287933, 1), (597825116207422283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP16.primeP6143034287933
  · exact FacP21.primeP597825116207422283

private theorem hprime_13332 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (5321734106947241, 1), (14937152523915029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP19.primeP5321734106947241
  · exact FacP19.primeP14937152523915029

private theorem hprime_13333 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (150833, 1), (6293506230481, 1), (2595797430028133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP150833
  · exact FacP16.primeP6293506230481
  · exact FacP19.primeP2595797430028133

private theorem hprime_13334 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (83, 1), (1562255193909144753893222117017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP28.primeP1562255193909144753893222117017

private theorem hprime_13335 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3373, 1), (14825127469, 1), (49261536976879372297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3373
  · exact FacP13.primeP14825127469
  · exact FacP22.primeP49261536976879372297

private theorem hprime_13336 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (691, 1), (72767, 1), (636257, 1), (386084339, 1), (199411295219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP3.primeP72767
  · exact FacP5.primeP636257
  · exact FacP10.primeP386084339
  · exact FacP14.primeP199411295219

private theorem hprime_13337 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (7789, 1), (146767, 1), (128997617183, 1), (726036327977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP7789
  · exact FacP3.primeP146767
  · exact FacP14.primeP128997617183
  · exact FacP15.primeP726036327977

private theorem hprime_13338 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (89, 1), (229, 1), (1325251, 1), (1360634477187120402317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP89
  · exact FacP0.primeP229
  · exact FacP6.primeP1325251
  · exact FacP23.primeP1360634477187120402317

private theorem hprime_13339 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (46450227232644495398756179586953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP46450227232644495398756179586953

private theorem hprime_13340 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (379, 1), (6217, 1), (91621, 1), (52550110632955095439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP0.primeP6217
  · exact FacP3.primeP91621
  · exact FacP22.primeP52550110632955095439

private theorem hprime_13341 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (601, 1), (452227, 1), (76112880629, 1), (5173516037101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP601
  · exact FacP5.primeP452227
  · exact FacP14.primeP76112880629
  · exact FacP16.primeP5173516037101

private theorem hprime_13342 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2777, 1), (599260549314611, 1), (1478809124092337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2777
  · exact FacP18.primeP599260549314611
  · exact FacP19.primeP1478809124092337

private theorem hprime_13343 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (20929, 1), (5188410151, 1), (14574849344424231721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP20929
  · exact FacP12.primeP5188410151
  · exact FacP22.primeP14574849344424231721

private theorem hprime_13344 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (353, 1), (4473282679, 1), (7676996821695846019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP12.primeP4473282679
  · exact FacP22.primeP7676996821695846019

private theorem hprime_13345 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (23133982463, 1), (216546297291988707973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP13.primeP23133982463
  · exact FacP23.primeP216546297291988707973

private theorem hprime_13346 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3697, 1), (86467, 1), (2820876943, 1), (2727234248659337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3697
  · exact FacP3.primeP86467
  · exact FacP12.primeP2820876943
  · exact FacP19.primeP2727234248659337

private theorem hprime_13347 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (479, 1), (301999861060139564784175538623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP28.primeP301999861060139564784175538623

private theorem hprime_13348 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (44203, 1), (418226504654815902100522811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP2.primeP44203
  · exact FacP27.primeP418226504654815902100522811

private theorem hprime_13349 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (354494238853019, 1), (6934607517977851661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP354494238853019
  · exact FacP22.primeP6934607517977851661

private theorem hprime_13350 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (4801, 1), (64717, 1), (287449, 1), (671153629547719853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP4801
  · exact FacP2.primeP64717
  · exact FacP4.primeP287449
  · exact FacP21.primeP671153629547719853

private theorem hprime_13351 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1412153, 1), (4522743151, 1), (384771151333249063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1412153
  · exact FacP12.primeP4522743151
  · exact FacP21.primeP384771151333249063

private theorem hprime_13352 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2472226944056011, 1), (993624801089327569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2472226944056011
  · exact FacP21.primeP993624801089327569

private theorem hprime_13353 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4973, 1), (14332326118181, 1), (22201646737162553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4973
  · exact FacP17.primeP14332326118181
  · exact FacP20.primeP22201646737162553

private theorem hprime_13354 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (61, 1), (317923, 1), (549565271797, 1), (5359420617653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP4.primeP317923
  · exact FacP15.primeP549565271797
  · exact FacP16.primeP5359420617653

private theorem hprime_13355 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13163, 1), (66383515207837, 1), (2810632686440669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP13163
  · exact FacP17.primeP66383515207837
  · exact FacP19.primeP2810632686440669

private theorem hprime_13356 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1019, 1), (54286177559269, 1), (44392540544320769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1019
  · exact FacP17.primeP54286177559269
  · exact FacP20.primeP44392540544320769

private theorem hprime_13357 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (23268731, 1), (155963522119, 1), (3061645640231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP8.primeP23268731
  · exact FacP14.primeP155963522119
  · exact FacP16.primeP3061645640231

private theorem hprime_13358 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2455387508394189919630912100939009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2455387508394189919630912100939009

private theorem hprime_13359 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (35507, 1), (213785671651, 1), (323402623691128427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP35507
  · exact FacP14.primeP213785671651
  · exact FacP21.primeP323402623691128427

private theorem hprime_13360 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (520111, 1), (4719647390223159854157766469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP520111
  · exact FacP27.primeP4719647390223159854157766469

private theorem hprime_13361 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (350646411597365128449427314231487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP350646411597365128449427314231487

private theorem hprime_13362 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3137, 1), (3313, 1), (1887577, 1), (125117822225429688247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3137
  · exact FacP0.primeP3313
  · exact FacP6.primeP1887577
  · exact FacP23.primeP125117822225429688247

private theorem hprime_13363 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (733, 1), (2081, 1), (164823751, 1), (9760678671979087043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP733
  · exact FacP0.primeP2081
  · exact FacP10.primeP164823751
  · exact FacP22.primeP9760678671979087043

private theorem hprime_13364 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (22513433529955440544750795688051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP29.primeP22513433529955440544750795688051

private theorem hprime_13365 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (151, 1), (743, 1), (15232351, 1), (3061269990845655317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP151
  · exact FacP0.primeP743
  · exact FacP8.primeP15232351
  · exact FacP21.primeP3061269990845655317

private theorem hprime_13366 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (106677224621504811823681444684843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP106677224621504811823681444684843

private theorem hprime_13367 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (210097, 1), (3883213, 1), (9669526190739899629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP4.primeP210097
  · exact FacP7.primeP3883213
  · exact FacP22.primeP9669526190739899629

private theorem hprime_13368 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (1483, 1), (172010093, 1), (80818671308041972169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1483
  · exact FacP10.primeP172010093
  · exact FacP22.primeP80818671308041972169

private theorem hprime_13369 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2453231224529735055646036827482509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2453231224529735055646036827482509

private theorem hprime_13370 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2243546927241317, 1), (1093345766177323517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2243546927241317
  · exact FacP21.primeP1093345766177323517

private theorem hprime_13371 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (38542868899, 1), (1001255498916694502021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP13.primeP38542868899
  · exact FacP23.primeP1001255498916694502021

private theorem hprime_13372 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 2), (53, 2), (3413, 1), (48187, 1), (432659, 1), (1020985709265281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3413
  · exact FacP2.primeP48187
  · exact FacP5.primeP432659
  · exact FacP18.primeP1020985709265281

private theorem hprime_13373 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (84574853306214823215039461633671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP84574853306214823215039461633671

private theorem hprime_13374 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13774779797, 1), (178045780033515054162937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP13774779797
  · exact FacP25.primeP178045780033515054162937

private theorem hprime_13375 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2452024119312981884417640356993909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2452024119312981884417640356993909

private theorem hprime_13376 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1138391, 1), (17589565243223, 1), (122451161621713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1138391
  · exact FacP17.primeP17589565243223
  · exact FacP18.primeP122451161621713

private theorem hprime_13377 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83227, 1), (995374049, 1), (29597244433080081493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP83227
  · exact FacP11.primeP995374049
  · exact FacP22.primeP29597244433080081493

private theorem hprime_13378 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1367, 1), (1451118610729, 1), (1235903596396005973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1367
  · exact FacP15.primeP1451118610729
  · exact FacP21.primeP1235903596396005973

private theorem hprime_13379 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (547112789192533, 1), (22742814490270489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP18.primeP547112789192533
  · exact FacP20.primeP22742814490270489

private theorem hprime_13380 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (137509993, 1), (2000138983, 1), (14123691939781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP10.primeP137509993
  · exact FacP12.primeP2000138983
  · exact FacP17.primeP14123691939781

private theorem hprime_13381 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (31963, 1), (51112339, 1), (1500265750112731361477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP31963
  · exact FacP9.primeP51112339
  · exact FacP23.primeP1500265750112731361477

private theorem hprime_13382 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (12791716843, 1), (2027615596278174301783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP13.primeP12791716843
  · exact FacP23.primeP2027615596278174301783

private theorem hprime_13383 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (34180289567, 1), (71697605996696500797227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP34180289567
  · exact FacP24.primeP71697605996696500797227

private theorem hprime_13384 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (23, 1), (43, 1), (53, 1), (780037, 1), (9261197384286650232061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP5.primeP780037
  · exact FacP24.primeP9261197384286650232061

private theorem hprime_13385 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2471559733599391, 1), (991485506987515849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2471559733599391
  · exact FacP21.primeP991485506987515849

private theorem hprime_13386 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4902101, 1), (2584039142579, 1), (193439690943041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4902101
  · exact FacP16.primeP2584039142579
  · exact FacP18.primeP193439690943041

private theorem hprime_13387 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2450214018455427294540802531747409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2450214018455427294540802531747409

private theorem hprime_13388 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (20323, 1), (70969, 1), (2883687570647165393773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP20323
  · exact FacP3.primeP70969
  · exact FacP24.primeP2883687570647165393773

private theorem hprime_13389 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2449481548597600060021488633476839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2449481548597600060021488633476839

private theorem hprime_13390 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (983, 1), (30403, 1), (172997849, 1), (2836620304756577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP983
  · exact FacP2.primeP30403
  · exact FacP10.primeP172997849
  · exact FacP19.primeP2836620304756577

private theorem hprime_13391 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (32705191, 1), (1086261851, 1), (192022498503881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP9.primeP32705191
  · exact FacP11.primeP1086261851
  · exact FacP18.primeP192022498503881

private theorem hprime_13392 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (19, 1), (29, 1), (53, 1), (1777, 1), (8654420531067205220768803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1777
  · exact FacP26.primeP8654420531067205220768803

private theorem hprime_13393 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (41, 1), (53, 1), (135609277444691, 1), (4839910088941679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP18.primeP135609277444691
  · exact FacP19.primeP4839910088941679

private theorem hprime_13394 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (19739, 1), (649464221193323011726569841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP1.primeP19739
  · exact FacP27.primeP649464221193323011726569841

private theorem hprime_13395 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (9521, 1), (14445049838077, 1), (35677028002433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP1.primeP9521
  · exact FacP17.primeP14445049838077
  · exact FacP17.primeP35677028002433

private theorem hprime_13396 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (95838481, 1), (418784410236383355789899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP9.primeP95838481
  · exact FacP25.primeP418784410236383355789899

private theorem hprime_13397 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 2), (12381904499, 1), (7587275530197597103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP13.primeP12381904499
  · exact FacP22.primeP7587275530197597103

private theorem hprime_13398 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (1453, 1), (232937, 1), (168129213987159942386393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP1453
  · exact FacP4.primeP232937
  · exact FacP25.primeP168129213987159942386393

private theorem hprime_13399 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13500493, 1), (181216323497907299472220873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP13500493
  · exact FacP26.primeP181216323497907299472220873

private theorem hprime_13400 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3725217217, 1), (656661927068508851633327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3725217217
  · exact FacP25.primeP656661927068508851633327

private theorem hprime_13401 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (11067841850542160018107298861729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP11067841850542160018107298861729

private theorem hprime_13402 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 2), (7537, 1), (86711, 1), (2434925670350974985321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP7537
  · exact FacP3.primeP86711
  · exact FacP23.primeP2434925670350974985321

private theorem hprime_13403 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (307, 1), (134047, 1), (64131233, 1), (132373295198954591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP3.primeP134047
  · exact FacP9.primeP64131233
  · exact FacP20.primeP132373295198954591

private theorem hprime_13404 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (379, 1), (1846492871, 1), (268797757766960931667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP12.primeP1846492871
  · exact FacP23.primeP268797757766960931667

private theorem hprime_13405 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (281, 1), (195931, 1), (218778406646648604662783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP4.primeP195931
  · exact FacP25.primeP218778406646648604662783

private theorem hprime_13406 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1117601, 1), (2642513, 1), (827866254161288777843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1117601
  · exact FacP6.primeP2642513
  · exact FacP23.primeP827866254161288777843

private theorem hprime_13407 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (571, 1), (3194956321, 1), (1756213673872081483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP571
  · exact FacP12.primeP3194956321
  · exact FacP21.primeP1756213673872081483

private theorem hprime_13408 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (4762818777326453, 1), (30191333863175189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP19.primeP4762818777326453
  · exact FacP20.primeP30191333863175189

private theorem hprime_13409 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (7597763, 1), (105847349, 1), (62027973380414243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP7597763
  · exact FacP9.primeP105847349
  · exact FacP20.primeP62027973380414243

private theorem hprime_13410 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (59443124615041, 1), (57184804969049621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP719
  · exact FacP17.primeP59443124615041
  · exact FacP20.primeP57184804969049621

private theorem hprime_13411 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2443883928797571557798272663981139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2443883928797571557798272663981139

private theorem hprime_13412 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (3547, 1), (3724823, 1), (14228117784757921813453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3547
  · exact FacP7.primeP3724823
  · exact FacP24.primeP14228117784757921813453

private theorem hprime_13413 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2443625731701412141085844511652759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2443625731701412141085844511652759

private theorem hprime_13414 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (3947142956582141043805473650581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP619
  · exact FacP29.primeP3947142956582141043805473650581

private theorem hprime_13415 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (671701, 1), (1728247, 1), (24293753441, 1), (86622006767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP671701
  · exact FacP6.primeP1728247
  · exact FacP13.primeP24293753441
  · exact FacP14.primeP86622006767

private theorem hprime_13416 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1091, 1), (63963378263, 1), (1129221608711603993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1091
  · exact FacP14.primeP63963378263
  · exact FacP21.primeP1129221608711603993

private theorem hprime_13417 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1123, 1), (310706527612768108013358281669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1123
  · exact FacP28.primeP310706527612768108013358281669

private theorem hprime_13418 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1051, 1), (46727, 1), (2255526839, 1), (1160488013383477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1051
  · exact FacP2.primeP46727
  · exact FacP12.primeP2255526839
  · exact FacP19.primeP1160488013383477

private theorem hprime_13419 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1581687662247046374305692936838759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1581687662247046374305692936838759

private theorem hprime_13420 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (12540596587, 1), (2346313204734339850909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP13.primeP12540596587
  · exact FacP23.primeP2346313204734339850909

private theorem hprime_13421 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (857, 1), (20897, 1), (86908319, 1), (92278416080063527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP857
  · exact FacP1.primeP20897
  · exact FacP9.primeP86908319
  · exact FacP20.primeP92278416080063527

private theorem hprime_13422 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (90247, 1), (27048483727337658517645685897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP90247
  · exact FacP28.primeP27048483727337658517645685897

private theorem hprime_13423 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (113, 1), (151141, 1), (6213351321366754441039621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP3.primeP151141
  · exact FacP26.primeP6213351321366754441039621

private theorem hprime_13424 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (132697, 1), (620561, 1), (136321208003, 1), (217384685489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP132697
  · exact FacP5.primeP620561
  · exact FacP14.primeP136321208003
  · exact FacP14.primeP217384685489

private theorem hprime_13425 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (27277, 1), (80039, 1), (192803030201, 1), (5794849317353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP27277
  · exact FacP3.primeP80039
  · exact FacP14.primeP192803030201
  · exact FacP16.primeP5794849317353

private theorem hprime_13426 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (1525561013, 1), (1379489117112266989327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP11.primeP1525561013
  · exact FacP23.primeP1379489117112266989327

private theorem hprime_13427 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4249566681116857, 1), (573845240612825837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP4249566681116857
  · exact FacP21.primeP573845240612825837

private theorem hprime_13428 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2438464654182896094089745421872359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2438464654182896094089745421872359

private theorem hprime_13429 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (84082023532716344957315122727471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP84082023532716344957315122727471

private theorem hprime_13430 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (106836371, 1), (39332892853, 1), (580254450525703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP106836371
  · exact FacP13.primeP39332892853
  · exact FacP18.primeP580254450525703

private theorem hprime_13431 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (1927335923, 1), (525466629685570366999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP12.primeP1927335923
  · exact FacP23.primeP525466629685570366999

private theorem hprime_13432 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (181, 1), (948089, 1), (3736429, 1), (18662219487802878761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP181
  · exact FacP5.primeP948089
  · exact FacP7.primeP3736429
  · exact FacP22.primeP18662219487802878761

private theorem hprime_13433 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15731, 1), (114720684587, 1), (1350434050191830647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15731
  · exact FacP14.primeP114720684587
  · exact FacP21.primeP1350434050191830647

private theorem hprime_13434 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (257, 1), (26263616694153917532413416267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP28.primeP26263616694153917532413416267

private theorem hprime_13435 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2436573626126114497546584479969839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2436573626126114497546584479969839

private theorem hprime_13436 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (5815108965968369936138357549911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP29.primeP5815108965968369936138357549911

private theorem hprime_13437 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (41, 1), (53, 1), (907, 1), (15573739, 1), (3320371661, 1), (6241511711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP907
  · exact FacP8.primeP15573739
  · exact FacP12.primeP3320371661
  · exact FacP12.primeP6241511711

private theorem hprime_13438 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1186651127, 1), (293279596901207771229451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1186651127
  · exact FacP25.primeP293279596901207771229451

private theorem hprime_13439 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (187379163471461562245325712214653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP187379163471461562245325712214653

private theorem hprime_13440 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (89, 1), (636477720188030874904089779417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP28.primeP636477720188030874904089779417

private theorem hprime_13441 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1380319, 1), (1764571340827876432602462211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1380319
  · exact FacP27.primeP1764571340827876432602462211

private theorem hprime_13442 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (3413, 1), (102023, 1), (13905470320644541751137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP0.primeP3413
  · exact FacP3.primeP102023
  · exact FacP24.primeP13905470320644541751137

private theorem hprime_13443 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (27061, 1), (52553, 1), (1754549, 1), (15998897951458057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP1.primeP27061
  · exact FacP2.primeP52553
  · exact FacP6.primeP1754549
  · exact FacP20.primeP15998897951458057

private theorem hprime_13444 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17729, 1), (162529, 1), (3666429617, 1), (230474210118937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP17729
  · exact FacP4.primeP162529
  · exact FacP12.primeP3666429617
  · exact FacP18.primeP230474210118937

private theorem hprime_13445 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (43, 1), (53, 1), (300883792061, 1), (6487045942146058127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP15.primeP300883792061
  · exact FacP22.primeP6487045942146058127

private theorem hprime_13446 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1156033, 1), (22883960311, 1), (91999997225620553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1156033
  · exact FacP13.primeP22883960311
  · exact FacP20.primeP91999997225620553

private theorem hprime_13447 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (38741328080260607, 1), (62810236360528127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP38741328080260607
  · exact FacP20.primeP62810236360528127

private theorem hprime_13448 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (6340483, 1), (2929464921423009142711883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP7.primeP6340483
  · exact FacP25.primeP2929464921423009142711883

private theorem hprime_13449 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (2288089, 1), (3784249081122738579010901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP6.primeP2288089
  · exact FacP25.primeP3784249081122738579010901

private theorem hprime_13450 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (919, 1), (64569722683866800415538104691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP919
  · exact FacP28.primeP64569722683866800415538104691

private theorem hprime_13451 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (8513, 1), (9319, 1), (868669, 1), (68108587, 1), (22535610113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP8513
  · exact FacP0.primeP9319
  · exact FacP5.primeP868669
  · exact FacP9.primeP68108587
  · exact FacP13.primeP22535610113

private theorem hprime_13452 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (842617, 1), (2887035229066353204467252777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP842617
  · exact FacP27.primeP2887035229066353204467252777

private theorem hprime_13453 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (72043, 1), (7771556153, 1), (10174935178949683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP3.primeP72043
  · exact FacP12.primeP7771556153
  · exact FacP19.primeP10174935178949683

private theorem hprime_13454 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (459687451, 1), (5291250587059707689033539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP459687451
  · exact FacP26.primeP5291250587059707689033539

private theorem hprime_13455 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (239963, 1), (369234451, 1), (27449123718571989653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP239963
  · exact FacP10.primeP369234451
  · exact FacP22.primeP27449123718571989653

private theorem hprime_13456 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2161, 1), (5881, 1), (318869027, 1), (600103328674872727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2161
  · exact FacP0.primeP5881
  · exact FacP10.primeP318869027
  · exact FacP21.primeP600103328674872727

private theorem hprime_13457 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (7542187, 1), (11424241, 1), (462567195262850297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP7.primeP7542187
  · exact FacP8.primeP11424241
  · exact FacP21.primeP462567195262850297

private theorem hprime_13458 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (2423814517, 1), (4051668011352096352457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP12.primeP2423814517
  · exact FacP24.primeP4051668011352096352457

private theorem hprime_13459 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (5726014577, 1), (13694499540286050641107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP12.primeP5726014577
  · exact FacP24.primeP13694499540286050641107

private theorem hprime_13460 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (163997, 1), (1788077390747, 1), (8289393527043271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP163997
  · exact FacP15.primeP1788077390747
  · exact FacP19.primeP8289393527043271

private theorem hprime_13461 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (677, 1), (991, 1), (3391, 1), (4801, 1), (550631, 1), (57737342147171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP0.primeP991
  · exact FacP0.primeP3391
  · exact FacP0.primeP4801
  · exact FacP5.primeP550631
  · exact FacP17.primeP57737342147171

private theorem hprime_13462 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2430389935679558527940478074986639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2430389935679558527940478074986639

private theorem hprime_13463 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (25919091099109268407590201783599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP25919091099109268407590201783599

private theorem hprime_13464 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (4219, 1), (8669, 1), (344241662985380870012293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP0.primeP4219
  · exact FacP0.primeP8669
  · exact FacP25.primeP344241662985380870012293

private theorem hprime_13465 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (1397989, 1), (46915688297, 1), (144129294951839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP6.primeP1397989
  · exact FacP14.primeP46915688297
  · exact FacP18.primeP144129294951839

private theorem hprime_13466 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (1567, 1), (318357187, 1), (44676767032367499319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP1567
  · exact FacP10.primeP318357187
  · exact FacP22.primeP44676767032367499319

private theorem hprime_13467 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1223, 1), (2617237067, 1), (4506219623, 1), (24056656759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1223
  · exact FacP12.primeP2617237067
  · exact FacP12.primeP4506219623
  · exact FacP13.primeP24056656759

private theorem hprime_13468 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (97103, 1), (2059282747, 1), (12145858060962385349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP97103
  · exact FacP12.primeP2059282747
  · exact FacP22.primeP12145858060962385349

private theorem hprime_13469 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (16005389, 1), (857174576179, 1), (13617277609213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP16005389
  · exact FacP15.primeP857174576179
  · exact FacP17.primeP13617277609213

private theorem hprime_13470 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2428287554814972242022695944411109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2428287554814972242022695944411109

private theorem hprime_13471 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (521, 1), (518083, 1), (1837113463, 1), (55019171488859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP521
  · exact FacP5.primeP518083
  · exact FacP12.primeP1837113463
  · exact FacP17.primeP55019171488859

private theorem hprime_13472 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (1439, 1), (1914959, 1), (3180592297245987498857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP1439
  · exact FacP6.primeP1914959
  · exact FacP24.primeP3180592297245987498857

private theorem hprime_13473 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (701, 1), (2925127, 1), (4501357591810224577109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP0.primeP701
  · exact FacP7.primeP2925127
  · exact FacP24.primeP4501357591810224577109

private theorem hprime_13474 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1567, 1), (34591, 1), (1544082528390766733517653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1567
  · exact FacP2.primeP34591
  · exact FacP25.primeP1544082528390766733517653

private theorem hprime_13475 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (229, 1), (1514116961193691431239396400413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP28.primeP1514116961193691431239396400413

private theorem hprime_13476 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (429329, 1), (594827, 1), (4539973, 1), (1363540036600471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP429329
  · exact FacP5.primeP594827
  · exact FacP7.primeP4539973
  · exact FacP19.primeP1363540036600471

private theorem hprime_13477 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (1574369, 1), (1712927, 1), (687252034875979333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP821
  · exact FacP6.primeP1574369
  · exact FacP6.primeP1712927
  · exact FacP21.primeP687252034875979333

private theorem hprime_13478 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (31, 1), (53, 1), (179144620823708136983383513297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP28.primeP179144620823708136983383513297

private theorem hprime_13479 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10993, 1), (89561, 1), (7417273, 1), (332299054207322921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10993
  · exact FacP3.primeP89561
  · exact FacP7.primeP7417273
  · exact FacP21.primeP332299054207322921

private theorem hprime_13480 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (5173196080462875031182337275761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP5173196080462875031182337275761

private theorem hprime_13481 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (941, 1), (1069, 1), (154667870377, 1), (15590937870050173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP941
  · exact FacP0.primeP1069
  · exact FacP14.primeP154667870377
  · exact FacP20.primeP15590937870050173

private theorem hprime_13482 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19387, 1), (66694234501, 1), (1875934819309078457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP19387
  · exact FacP14.primeP66694234501
  · exact FacP21.primeP1875934819309078457

private theorem hprime_13483 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (38053, 1), (1400701, 1), (45497778034511524175303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP38053
  · exact FacP6.primeP1400701
  · exact FacP24.primeP45497778034511524175303

private theorem hprime_13484 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (431, 1), (21893, 1), (853717268558852285613673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP1.primeP21893
  · exact FacP25.primeP853717268558852285613673

private theorem hprime_13485 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (30378514548209129, 1), (79798873568146141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP30378514548209129
  · exact FacP20.primeP79798873568146141

private theorem hprime_13486 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (191, 1), (2789, 1), (40268418796701851004422297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP191
  · exact FacP0.primeP2789
  · exact FacP26.primeP40268418796701851004422297

private theorem hprime_13487 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (442721, 1), (3936314359, 1), (106981306881300487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP442721
  · exact FacP12.primeP3936314359
  · exact FacP20.primeP106981306881300487

private theorem hprime_13488 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2423314115883634876627057530704989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2423314115883634876627057530704989

private theorem hprime_13489 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (18333814888163, 1), (1235280007179816179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP17.primeP18333814888163
  · exact FacP21.primeP1235280007179816179

private theorem hprime_13490 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (76961, 1), (11038345441, 1), (2852258932141216289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP76961
  · exact FacP13.primeP11038345441
  · exact FacP21.primeP2852258932141216289

private theorem hprime_13491 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (883, 1), (77797, 1), (219074163110155506371069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP883
  · exact FacP3.primeP77797
  · exact FacP25.primeP219074163110155506371069

private theorem hprime_13492 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (20358222894237125982460855745131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP20358222894237125982460855745131

private theorem hprime_13493 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337693591, 1), (16373686001, 1), (285868449308749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP337693591
  · exact FacP13.primeP16373686001
  · exact FacP18.primeP285868449308749

private theorem hprime_13494 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (398616929, 1), (868011558121855980185063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP398616929
  · exact FacP25.primeP868011558121855980185063

private theorem hprime_13495 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (84391, 1), (296983, 1), (1463857, 1), (3990919, 1), (16540524191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP84391
  · exact FacP4.primeP296983
  · exact FacP6.primeP1463857
  · exact FacP7.primeP3990919
  · exact FacP13.primeP16540524191

private theorem hprime_13496 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1327787847884479, 1), (58835955567999061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP19.primeP1327787847884479
  · exact FacP20.primeP58835955567999061

private theorem hprime_13497 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (75437, 1), (32101530503716678448217162707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP75437
  · exact FacP28.primeP32101530503716678448217162707

private theorem hprime_13498 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6977, 1), (98641, 1), (3518091497448769379305987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6977
  · exact FacP3.primeP98641
  · exact FacP25.primeP3518091497448769379305987

private theorem hprime_13499 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (107343869, 1), (4217867051, 1), (15590272354567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP107343869
  · exact FacP12.primeP4217867051
  · exact FacP17.primeP15590272354567

private theorem hprime_13500 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (186220933769709696656384257277743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP186220933769709696656384257277743

private theorem hprime_13501 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (39929, 1), (138521078893, 1), (285760814487426937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP39929
  · exact FacP14.primeP138521078893
  · exact FacP21.primeP285760814487426937

private theorem hprime_13502 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (127387273445854629355656279689161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP127387273445854629355656279689161

private theorem hprime_13503 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (10861, 1), (231090427, 1), (1979523132063013231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP1.primeP10861
  · exact FacP10.primeP231090427
  · exact FacP21.primeP1979523132063013231

private theorem hprime_13504 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (1789, 1), (8097681623928475193041653043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP1789
  · exact FacP27.primeP8097681623928475193041653043

private theorem hprime_13505 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2419159206067722933744387387835859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2419159206067722933744387387835859

private theorem hprime_13506 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (29, 2), (53, 1), (2042627, 1), (28738245260304648725023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP6.primeP2042627
  · exact FacP24.primeP28738245260304648725023

private theorem hprime_13507 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (7109, 1), (221891, 1), (3283448340724936788493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP0.primeP7109
  · exact FacP4.primeP221891
  · exact FacP24.primeP3283448340724936788493

private theorem hprime_13508 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1250461, 1), (149194753451, 1), (997252546500313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1250461
  · exact FacP14.primeP149194753451
  · exact FacP18.primeP997252546500313

private theorem hprime_13509 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (9195882176835383519672031342043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP29.primeP9195882176835383519672031342043

private theorem hprime_13510 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (3966045952194617, 1), (9995397461191097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP19.primeP3966045952194617
  · exact FacP19.primeP9995397461191097

private theorem hprime_13511 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1699, 1), (12853, 1), (2434727, 1), (57184637, 1), (41856256927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1699
  · exact FacP1.primeP12853
  · exact FacP6.primeP2434727
  · exact FacP9.primeP57184637
  · exact FacP13.primeP41856256927

private theorem hprime_13512 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (587, 1), (4581636791584881181806832243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP27.primeP4581636791584881181806832243

private theorem hprime_13513 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (39113, 1), (540079, 1), (114454360497130400022607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP39113
  · exact FacP5.primeP540079
  · exact FacP25.primeP114454360497130400022607

private theorem hprime_13514 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (17, 1), (53, 1), (94331, 1), (186487999, 1), (88833480211968673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP3.primeP94331
  · exact FacP10.primeP186487999
  · exact FacP20.primeP88833480211968673

private theorem hprime_13515 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (241, 1), (439, 1), (1079887, 1), (254910787378755429041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP241
  · exact FacP0.primeP439
  · exact FacP6.primeP1079887
  · exact FacP23.primeP254910787378755429041

private theorem hprime_13516 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (345233390932890825242113044441427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP345233390932890825242113044441427

private theorem hprime_13517 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (263, 1), (159541589, 1), (4703866801, 1), (394907376967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP10.primeP159541589
  · exact FacP12.primeP4703866801
  · exact FacP15.primeP394907376967

private theorem hprime_13518 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (4651, 1), (17912290855414351600712579441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP4651
  · exact FacP27.primeP17912290855414351600712579441

private theorem hprime_13519 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (3701, 1), (10699651490529446609447883499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP3701
  · exact FacP27.primeP10699651490529446609447883499

private theorem hprime_13520 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (53, 1), (109, 1), (353, 1), (126173, 1), (222863, 1), (3202887669934919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP353
  · exact FacP3.primeP126173
  · exact FacP4.primeP222863
  · exact FacP19.primeP3202887669934919

private theorem hprime_13521 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1879, 1), (7086098765197, 1), (181390834579869203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1879
  · exact FacP16.primeP7086098765197
  · exact FacP20.primeP181390834579869203

private theorem hprime_13522 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (21517, 1), (3620426615405643313489555607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP21517
  · exact FacP27.primeP3620426615405643313489555607

private theorem hprime_13523 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (285809655675671, 1), (8447312390895927359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP285809655675671
  · exact FacP22.primeP8447312390895927359

private theorem hprime_13524 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (397, 1), (64171, 1), (1703213951, 1), (492391780521119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP397
  · exact FacP2.primeP64171
  · exact FacP11.primeP1703213951
  · exact FacP18.primeP492391780521119

private theorem hprime_13525 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (27589717, 1), (131182591590233923774651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP8.primeP27589717
  · exact FacP25.primeP131182591590233923774651

private theorem hprime_13526 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (227, 1), (1783, 1), (5621146562137, 1), (20019978769859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP1783
  · exact FacP16.primeP5621146562137
  · exact FacP17.primeP20019978769859

private theorem hprime_13527 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (74164763, 1), (15613149389, 1), (48475628526439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP9.primeP74164763
  · exact FacP13.primeP15613149389
  · exact FacP17.primeP48475628526439

private theorem hprime_13528 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (26523506894792533010050004969579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP26523506894792533010050004969579

private theorem hprime_13529 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1493, 1), (22501, 1), (71837158643188868465620913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1493
  · exact FacP1.primeP22501
  · exact FacP26.primeP71837158643188868465620913

private theorem hprime_13530 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11088997, 1), (19566683999, 1), (7282707500837213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP11088997
  · exact FacP13.primeP19566683999
  · exact FacP19.primeP7282707500837213

private theorem hprime_13531 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (641, 1), (1091, 1), (25943596259470530886912243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP641
  · exact FacP0.primeP1091
  · exact FacP26.primeP25943596259470530886912243

private theorem hprime_13532 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (593, 1), (58863129330253, 1), (208609979420113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP593
  · exact FacP17.primeP58863129330253
  · exact FacP18.primeP208609979420113

private theorem hprime_13533 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (219816913, 1), (89242805833, 1), (9460074714817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP219816913
  · exact FacP14.primeP89242805833
  · exact FacP16.primeP9460074714817

private theorem hprime_13534 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2412356291858617190035015472400989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2412356291858617190035015472400989

private theorem hprime_13535 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (467, 1), (7573, 1), (35898799110527585983880971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP0.primeP7573
  · exact FacP26.primeP35898799110527585983880971

private theorem hprime_13536 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (16505141, 1), (11241119952977423401138483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP16505141
  · exact FacP26.primeP11241119952977423401138483

private theorem hprime_13537 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (571, 1), (1802407, 1), (22914482645149286363191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP571
  · exact FacP6.primeP1802407
  · exact FacP24.primeP22914482645149286363191

private theorem hprime_13538 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (73867, 1), (176933, 1), (581639, 1), (45313795290931903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP73867
  · exact FacP4.primeP176933
  · exact FacP5.primeP581639
  · exact FacP20.primeP45313795290931903

private theorem hprime_13539 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (397, 1), (3708288439, 1), (12501876192122768593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP397
  · exact FacP12.primeP3708288439
  · exact FacP22.primeP12501876192122768593

private theorem hprime_13540 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (1131721, 1), (97190101, 1), (388876811, 1), (4335659813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1131721
  · exact FacP9.primeP97190101
  · exact FacP10.primeP388876811
  · exact FacP12.primeP4335659813

private theorem hprime_13541 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1301, 1), (27329, 1), (19548257, 1), (3468485071429974653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1301
  · exact FacP1.primeP27329
  · exact FacP8.primeP19548257
  · exact FacP21.primeP3468485071429974653

private theorem hprime_13542 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (8867, 1), (84631, 1), (29471926678109678600023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP8867
  · exact FacP3.primeP84631
  · exact FacP24.primeP29471926678109678600023

private theorem hprime_13543 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (295433, 1), (2155561433021, 1), (56494802496619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP4.primeP295433
  · exact FacP16.primeP2155561433021
  · exact FacP17.primeP56494802496619

private theorem hprime_13544 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (13610142141521, 1), (4319036597728506019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP17.primeP13610142141521
  · exact FacP22.primeP4319036597728506019

private theorem hprime_13545 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2531, 1), (10273057, 1), (13241458320602752523581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2531
  · exact FacP8.primeP10273057
  · exact FacP24.primeP13241458320602752523581

private theorem hprime_13546 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (443591, 1), (9859279283552187152103029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP5.primeP443591
  · exact FacP26.primeP9859279283552187152103029

private theorem hprime_13547 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4423, 1), (303917, 1), (270590491, 1), (6622790087693669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4423
  · exact FacP4.primeP303917
  · exact FacP10.primeP270590491
  · exact FacP19.primeP6622790087693669

private theorem hprime_13548 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12343, 1), (408508757263, 1), (477744450577904651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12343
  · exact FacP15.primeP408508757263
  · exact FacP21.primeP477744450577904651

private theorem hprime_13549 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (401452669, 1), (209511857689, 1), (1684653027347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP10.primeP401452669
  · exact FacP14.primeP209511857689
  · exact FacP15.primeP1684653027347

private theorem hprime_13550 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (43679701904089, 1), (1778717851414623071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP17.primeP43679701904089
  · exact FacP21.primeP1778717851414623071

private theorem hprime_13551 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5727330955505767, 1), (420506809780684877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP5727330955505767
  · exact FacP21.primeP420506809780684877

private theorem hprime_13552 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (686088079, 1), (113231781025174877139511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP11.primeP686088079
  · exact FacP25.primeP113231781025174877139511

private theorem hprime_13553 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (43, 1), (53, 1), (22871, 1), (37511, 1), (7506547, 1), (19899991799957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP1.primeP22871
  · exact FacP2.primeP37511
  · exact FacP7.primeP7506547
  · exact FacP17.primeP19899991799957

private theorem hprime_13554 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (853033, 1), (97335000329725525060773127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP5.primeP853033
  · exact FacP26.primeP97335000329725525060773127

private theorem hprime_13555 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3263240429, 1), (102676203559, 1), (7185295729099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3263240429
  · exact FacP14.primeP102676203559
  · exact FacP16.primeP7185295729099

private theorem hprime_13556 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (147997, 1), (223061, 1), (72924180186953839050677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP147997
  · exact FacP4.primeP223061
  · exact FacP24.primeP72924180186953839050677

private theorem hprime_13557 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (277, 1), (8933, 1), (20327, 1), (2416145162665004322679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP8933
  · exact FacP1.primeP20327
  · exact FacP23.primeP2416145162665004322679

private theorem hprime_13558 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (98453, 1), (24446629199919668476337456263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP98453
  · exact FacP28.primeP24446629199919668476337456263

private theorem hprime_13559 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2251, 1), (4104271, 1), (37215423313179951414997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2251
  · exact FacP7.primeP4104271
  · exact FacP24.primeP37215423313179951414997

private theorem hprime_13560 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (17750772077792180816004117062851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP29.primeP17750772077792180816004117062851

private theorem hprime_13561 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7213, 1), (1905773, 1), (175015241958449327821291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7213
  · exact FacP6.primeP1905773
  · exact FacP25.primeP175015241958449327821291

private theorem hprime_13562 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (4817, 1), (8971, 1), (1483733, 1), (120639849683294849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP4817
  · exact FacP0.primeP8971
  · exact FacP6.primeP1483733
  · exact FacP20.primeP120639849683294849

private theorem hprime_13563 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (151279, 1), (154213, 1), (368882431, 1), (39932921570621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP151279
  · exact FacP3.primeP154213
  · exact FacP10.primeP368882431
  · exact FacP17.primeP39932921570621

private theorem hprime_13564 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (131, 1), (193, 1), (593, 1), (1663, 1), (3001, 1), (268171, 1), (2614747, 1), (2696593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP193
  · exact FacP0.primeP593
  · exact FacP0.primeP1663
  · exact FacP0.primeP3001
  · exact FacP4.primeP268171
  · exact FacP6.primeP2614747
  · exact FacP6.primeP2696593

private theorem hprime_13565 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (230006963, 1), (10456610965429987099445603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP230006963
  · exact FacP26.primeP10456610965429987099445603

private theorem hprime_13566 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5261827, 1), (457075202307006560848718117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5261827
  · exact FacP27.primeP457075202307006560848718117

private theorem hprime_13567 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 2), (89, 1), (107, 1), (1621, 1), (419931156976374508045463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP107
  · exact FacP0.primeP1621
  · exact FacP25.primeP419931156976374508045463

private theorem hprime_13568 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (24164081, 1), (1535674201, 1), (3410971778065651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP8.primeP24164081
  · exact FacP11.primeP1535674201
  · exact FacP19.primeP3410971778065651

private theorem hprime_13569 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (140717, 1), (1769553299, 1), (742705200852599221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP140717
  · exact FacP11.primeP1769553299
  · exact FacP21.primeP742705200852599221

private theorem hprime_13570 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (337, 1), (10781, 1), (2388748765008129349405231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP337
  · exact FacP1.primeP10781
  · exact FacP25.primeP2388748765008129349405231

private theorem hprime_13571 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (39406766708206352554303983420049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP39406766708206352554303983420049

private theorem hprime_13572 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (16699, 1), (20563849757177014898068368863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP16699
  · exact FacP27.primeP20563849757177014898068368863

private theorem hprime_13573 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (238365462491899, 1), (438358290828314167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP18.primeP238365462491899
  · exact FacP21.primeP438358290828314167

private theorem hprime_13574 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (102736181, 1), (156988401906966474667061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP9.primeP102736181
  · exact FacP25.primeP156988401906966474667061

private theorem hprime_13575 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (24091, 1), (25147, 1), (16585601, 1), (798016248382811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP1.primeP24091
  · exact FacP1.primeP25147
  · exact FacP8.primeP16585601
  · exact FacP18.primeP798016248382811

private theorem hprime_13576 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4051, 1), (4328106290699, 1), (137042538768864461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4051
  · exact FacP16.primeP4328106290699
  · exact FacP20.primeP137042538768864461

private theorem hprime_13577 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (20294849693809, 1), (6230488901706448829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP17.primeP20294849693809
  · exact FacP22.primeP6230488901706448829

private theorem hprime_13578 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (73819, 1), (181789, 1), (6853001, 1), (26123393195346149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP73819
  · exact FacP4.primeP181789
  · exact FacP7.primeP6853001
  · exact FacP20.primeP26123393195346149

private theorem hprime_13579 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1035169969, 1), (80025567998132127652189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP11.primeP1035169969
  · exact FacP24.primeP80025567998132127652189

private theorem hprime_13580 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (17, 1), (23, 1), (53, 1), (6761, 1), (236891, 1), (78287183028975284401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP6761
  · exact FacP4.primeP236891
  · exact FacP22.primeP78287183028975284401

private theorem hprime_13581 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (557, 1), (100043, 1), (1481061359, 1), (476963732541991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP557
  · exact FacP3.primeP100043
  · exact FacP11.primeP1481061359
  · exact FacP18.primeP476963732541991

private theorem hprime_13582 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (139177, 1), (594907228892959722436456523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP3.primeP139177
  · exact FacP27.primeP594907228892959722436456523

private theorem hprime_13583 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (417737, 1), (6451087, 1), (127283795566483527133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP417737
  · exact FacP7.primeP6451087
  · exact FacP23.primeP127283795566483527133

private theorem hprime_13584 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (852967410103, 1), (2814875110322910561103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP852967410103
  · exact FacP24.primeP2814875110322910561103

private theorem hprime_13585 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (43, 1), (53, 1), (241, 1), (13627816818750631349088428659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP27.primeP13627816818750631349088428659

private theorem hprime_13586 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2339, 1), (4523, 1), (9468691447, 1), (23965736790794501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2339
  · exact FacP0.primeP4523
  · exact FacP13.primeP9468691447
  · exact FacP20.primeP23965736790794501

private theorem hprime_13587 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (571, 1), (600571654561918918069918223797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP28.primeP600571654561918918069918223797

private theorem hprime_13588 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (4003, 1), (11213729, 1), (1091222311422107144953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4003
  · exact FacP8.primeP11213729
  · exact FacP23.primeP1091222311422107144953

private theorem hprime_13589 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (42819223, 1), (191058821, 1), (293359734152088083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP42819223
  · exact FacP10.primeP191058821
  · exact FacP21.primeP293359734152088083

private theorem hprime_13590 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2115886237589827, 1), (25740223236911723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP19.primeP2115886237589827
  · exact FacP20.primeP25740223236911723

private theorem hprime_13591 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (8191, 1), (10663, 1), (331005170285014774535551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP8191
  · exact FacP1.primeP10663
  · exact FacP25.primeP331005170285014774535551

private theorem hprime_13592 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2089, 1), (15579790036303, 1), (3205256125574579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2089
  · exact FacP17.primeP15579790036303
  · exact FacP19.primeP3205256125574579

private theorem hprime_13593 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (342755835288836420254359083468687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP342755835288836420254359083468687

private theorem hprime_13594 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12113, 1), (80907305897399, 1), (2447962994323057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12113
  · exact FacP17.primeP80907305897399
  · exact FacP19.primeP2447962994323057

private theorem hprime_13595 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (8537187696263008447690573379969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP29.primeP8537187696263008447690573379969

private theorem hprime_13596 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (28201, 1), (178850849987, 1), (25027611346581953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP28201
  · exact FacP14.primeP178850849987
  · exact FacP20.primeP25027611346581953

private theorem hprime_13597 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (273577973, 1), (72458721679, 1), (120976965389377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP273577973
  · exact FacP14.primeP72458721679
  · exact FacP18.primeP120976965389377

private theorem hprime_13598 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (17446547, 1), (198991682251, 1), (98654346811171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP17446547
  · exact FacP14.primeP198991682251
  · exact FacP17.primeP98654346811171

private theorem hprime_13599 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (113, 1), (1011725910361, 1), (487626311797410791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP15.primeP1011725910361
  · exact FacP21.primeP487626311797410791

def facTablePart_33 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 1828619263727, Q := 1693664743680, lo := 8113401, hi := 16226798, k := 761837245715, N0 := 38205874491432904809642243150347381485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (34301, 1), (95089, 1), (29162269, 1), (16656528990711479, 1)], hprime := hprime_13200, heq := rfl },
  { C := 3380195, D := 1824768, P := 2293864939309, Q := 2124577029120, lo := 811567, hi := 1623131, k := 9554018903065, N0 := 60120105226302821813161798745642818535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (146650498777433673971928135394477, 1)], hprime := hprime_13201, heq := rfl },
  { C := 3380195, D := 1824768, P := 2293764959579, Q := 2124484427520, lo := 811692, hi := 1623381, k := 9552129492815, N0 := 60114864574256139341975332391594948785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (151, 1), (6547769, 1), (86941336520512194408409, 1)], hprime := hprime_13202, heq := rfl },
  { C := 3380195, D := 1824768, P := 2293624987957, Q := 2124354785280, lo := 811867, hi := 1623732, k := 9549484318465, N0 := 60107528045141443172353685986583060735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (63299, 1), (69073, 1), (23291941, 1), (228742558575761, 1)], hprime := hprime_13203, heq := rfl },
  { C := 3380195, D := 1824768, P := 2293565000119, Q := 2124299224320, lo := 811942, hi := 1623882, k := 9548350672315, N0 := 60104383955431808846101339845383369285, pe := [(5, 1), (7, 2), (13, 1), (23, 2), (53, 1), (383, 1), (2627031163831, 1), (668961575685961, 1)], hprime := hprime_13204, heq := rfl },
  { C := 3380195, D := 1824768, P := 2293525008227, Q := 2124262183680, lo := 811993, hi := 1623982, k := 9547594908215, N0 := 60102287941309988258366371762042518985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (227, 1), (44701, 1), (2200683239, 1), (6565294097639939, 1)], hprime := hprime_13205, heq := rfl },
  { C := 3380195, D := 1824768, P := 2293465020389, Q := 2124206622720, lo := 812068, hi := 1624132, k := 9546461262065, N0 := 60099143988654160821413813653219659535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (9697234472086840830200589370037, 1)], hprime := hprime_13206, heq := rfl },
  { C := 3380195, D := 1824768, P := 2293265060929, Q := 2124021419520, lo := 812318, hi := 1624634, k := 9542682441565, N0 := 60088664740367899218537701430776400035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (983, 1), (3187, 1), (11598373, 1), (4528076893, 1), (15144636061, 1)], hprime := hprime_13207, heq := rfl },
  { C := 3380195, D := 1824768, P := 1828559275889, Q := 1693609182720, lo := 8125225, hi := 16250447, k := 760703599565, N0 := 38203367838979112616704035593793322035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (2777, 1), (2955841858810062449386393769, 1)], hprime := hprime_13208, heq := rfl },
  { C := 3380195, D := 1824768, P := 2293045105523, Q := 2123817696000, lo := 812595, hi := 1625186, k := 9538525739015, N0 := 60077138622567324502982345835390420985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8353, 1), (3900605942483, 1), (76462309943799761, 1)], hprime := hprime_13209, heq := rfl },
  { C := 3380195, D := 1824768, P := 2292965121739, Q := 2123743614720, lo := 812695, hi := 1625387, k := 9537014210815, N0 := 60072947581111092930470883501821910785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (337, 1), (162391, 1), (1468378864377511884631667, 1)], hprime := hprime_13210, heq := rfl },
  { C := 3380195, D := 1824768, P := 2292745166333, Q := 2123539891200, lo := 812971, hi := 1625940, k := 9532857508265, N0 := 60061422970902393997213196262581083735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (12577, 1), (4270014901, 1), (295394392701437101, 1)], hprime := hprime_13211, heq := rfl },
  { C := 3380195, D := 1824768, P := 2292625190657, Q := 2123428769280, lo := 813122, hi := 1626241, k := 9530590215965, N0 := 60055137285862410729964646169440043235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2437, 1), (406133256379, 1), (2516163252317060743, 1)], hprime := hprime_13212, heq := rfl },
  { C := 3380195, D := 1824768, P := 2292365243359, Q := 2123188005120, lo := 813449, hi := 1626896, k := 9525677749315, N0 := 60041519430018790372827709100870372285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (19006104473956309975523678398789, 1)], hprime := hprime_13213, heq := rfl },
  { C := 3380195, D := 1824768, P := 1792246637953, Q := 1659976281600, lo := 81350339, hi := 162700676, k := 74469796765, N0 := 36701098566567326876342611443691099235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1069, 1), (42428182877, 1), (2581168213387165981, 1)], hprime := hprime_13214, heq := rfl },
  { C := 3380195, D := 1824768, P := 2292205275791, Q := 2123039842560, lo := 813651, hi := 1627298, k := 9522654692915, N0 := 60033139978539419502360714655368526285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2489452207279262678928497393960959, 1)], hprime := hprime_13215, heq := rfl },
  { C := 3380195, D := 1824768, P := 1828499288051, Q := 1693553621760, lo := 8137085, hi := 16274167, k := 759569953415, N0 := 38200861268757604557345700856665361785, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (7644223, 1), (717058680413437104159997, 1)], hprime := hprime_13216, heq := rfl },
  { C := 3380195, D := 1824768, P := 2292145287953, Q := 2122984281600, lo := 813726, hi := 1627450, k := 9521521046765, N0 := 60029997834993843004165358573919849235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2551, 1), (34351, 1), (835817, 1), (102807533, 1), (330594086149, 1)], hprime := hprime_13217, heq := rfl },
  { C := 3380195, D := 1824768, P := 2292065304169, Q := 2122910200320, lo := 813827, hi := 1627651, k := 9520009518565, N0 := 60025808438183294103251352628873323035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (21626599, 1), (115096607802876199126476191, 1)], hprime := hprime_13218, heq := rfl },
  { C := 3380195, D := 1824768, P := 2292025312277, Q := 2122873159680, lo := 813878, hi := 1627752, k := 9519253754465, N0 := 60023713794599542408514264869300792735, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (86373929, 1), (129246619, 1), (1098342255280213, 1)], hprime := hprime_13219, heq := rfl },
  { C := 3380195, D := 1824768, P := 2292005316331, Q := 2122854639360, lo := 813903, hi := 1627802, k := 9518875872415, N0 := 60022666486513047250075699792752210785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14511945868822373, 1), (171515103168589183, 1)], hprime := hprime_13220, heq := rfl },
  { C := 3380195, D := 1824768, P := 2291905336601, Q := 2122762037760, lo := 814029, hi := 1628055, k := 9516986462165, N0 := 60017430083134378347182662442386133035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1050817, 1), (2368443553797475209521481577, 1)], hprime := hprime_13221, heq := rfl },
  { C := 3380195, D := 1824768, P := 2291765364979, Q := 2122632395520, lo := 814205, hi := 1628408, k := 9514341287815, N0 := 60010099502154901173171816642528753785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (32609, 1), (961883777, 1), (2735766340422585247, 1)], hprime := hprime_13222, heq := rfl },
  { C := 3380195, D := 1824768, P := 2291705377141, Q := 2122576834560, lo := 814281, hi := 1628559, k := 9513207641665, N0 := 60006957961646074987895527903538137535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (130966657489106092490796354973511, 1)], hprime := hprime_13223, heq := rfl },
  { C := 3380195, D := 1824768, P := 2291665385249, Q := 2122539793920, lo := 814332, hi := 1628660, k := 9512451877565, N0 := 60004863646991459827477931421670004035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (9185971, 1), (1403514190208943373952203, 1)], hprime := hprime_13224, heq := rfl },
  { C := 3380195, D := 1824768, P := 2291525413627, Q := 2122410151680, lo := 814508, hi := 1629014, k := 9509806703215, N0 := 59997533833513301233545898603122883985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10837, 1), (7471549, 1), (8363231, 1), (3674111383453813, 1)], hprime := hprime_13225, heq := rfl },
  { C := 3380195, D := 1824768, P := 2291425433897, Q := 2122317550080, lo := 814635, hi := 1629266, k := 9507917292965, N0 := 59992298526565087445051165511771462235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (464454120457, 1), (14594840429215876831, 1)], hprime := hprime_13226, heq := rfl },
  { C := 3380195, D := 1824768, P := 2291345450113, Q := 2122243468800, lo := 814736, hi := 1629469, k := 9506405764765, N0 := 59988110445471084681415124677542523235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (2683, 1), (261281, 1), (22668731903, 1), (12041451349937, 1)], hprime := hprime_13227, heq := rfl },
  { C := 3380195, D := 1824768, P := 2291245470383, Q := 2122150867200, lo := 814862, hi := 1629721, k := 9504516354515, N0 := 59982875549684291560819755683321597485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (234961, 1), (1550851, 1), (50239073, 1), (135872805225413, 1)], hprime := hprime_13228, heq := rfl },
  { C := 3380195, D := 1824768, P := 2291105498761, Q := 2122021224960, lo := 815039, hi := 1630075, k := 9501871180165, N0 := 59975547079333440482025645582067431035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (4851563, 1), (16536499526982253317135253, 1)], hprime := hprime_13229, heq := rfl },
  { C := 3380195, D := 1824768, P := 2291065506869, Q := 2121984184320, lo := 815090, hi := 1630177, k := 9501115416065, N0 := 59973453312894052878807201229706625535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (3691, 1), (7487, 1), (1176631, 1), (701702667858655763, 1)], hprime := hprime_13230, heq := rfl },
  { C := 3380195, D := 1824768, P := 2290925535247, Q := 2121854542080, lo := 815267, hi := 1630531, k := 9498470241715, N0 := 59966125418169190735072200864435153485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3851, 1), (10771, 1), (219679, 1), (272898177312197895121, 1)], hprime := hprime_13231, heq := rfl },
  { C := 3380195, D := 1824768, P := 2290865547409, Q := 2121798981120, lo := 815343, hi := 1630683, k := 9497336595565, N0 := 59962985028912342419914131597409926035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (263, 1), (349, 1), (7253, 1), (38299, 1), (55129221259287949, 1)], hprime := hprime_13232, heq := rfl },
  { C := 3380195, D := 1824768, P := 2290805559571, Q := 2121743420160, lo := 815419, hi := 1630835, k := 9496202949415, N0 := 59959844721887778238335935149810797785, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (23, 1), (53, 1), (229, 1), (46489, 1), (35136772579200187187737, 1)], hprime := hprime_13233, heq := rfl },
  { C := 3380195, D := 1824768, P := 2290765567679, Q := 2121706379520, lo := 815470, hi := 1630936, k := 9495447185315, N0 := 59957751229556004413717066862203656285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (13455731, 1), (26396888212803868234879427, 1)], hprime := hprime_13234, heq := rfl },
  { C := 3380195, D := 1824768, P := 2290465628489, Q := 2121428574720, lo := 815850, hi := 1631697, k := 9489778954565, N0 := 59942051202025059288123752980353167035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1277, 1), (4158307, 1), (5046238103, 1), (5456576239481, 1)], hprime := hprime_13235, heq := rfl },
  { C := 3380195, D := 1824768, P := 2290345652813, Q := 2121317452800, lo := 816002, hi := 1632001, k := 9487511662265, N0 := 59935771766638670172945537163595665735, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (89, 1), (57373370381, 1), (3023239755175255961, 1)], hprime := hprime_13236, heq := rfl },
  { C := 3380195, D := 1824768, P := 134246968231, Q := 124339501440, lo := 816231, hi := 1632459, k := 555947746795, N0 := 205917385417672559524304539268586005, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (31, 1), (11473591, 1), (42304557347355095501113, 1)], hprime := hprime_13237, heq := rfl },
  { C := 3380195, D := 1824768, P := 2289905742001, Q := 2120910005760, lo := 816561, hi := 1633119, k := 9479198257165, N0 := 59912749984393411544247726766955778035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (6397, 1), (20357, 1), (25677518258848766823047, 1)], hprime := hprime_13238, heq := rfl },
  { C := 3380195, D := 1824768, P := 2289805762271, Q := 2120817404160, lo := 816688, hi := 1633373, k := 9477308846915, N0 := 59907518377897983766847270549778820285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (53, 1), (263, 1), (4703, 1), (33105470843, 1), (77880029879023, 1)], hprime := hprime_13239, heq := rfl },
  { C := 3380195, D := 1824768, P := 2289565810919, Q := 2120595160320, lo := 816993, hi := 1633984, k := 9472774262315, N0 := 59894963454274843948324734248716579285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15901, 1), (34439, 1), (4535530251634858028844581, 1)], hprime := hprime_13240, heq := rfl },
  { C := 3380195, D := 1824768, P := 23819803087, Q := 22061894400, lo := 817042, hi := 1634082, k := 98545336435, N0 := 6482766443750879637850045960519565, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (29, 1), (109, 1), (1231, 1), (22742623093444299197293, 1)], hprime := hprime_13241, heq := rfl },
  { C := 3380195, D := 1824768, P := 2289425839297, Q := 2120465518080, lo := 817172, hi := 1634340, k := 9470129087965, N0 := 59887640356433222930082315016634227235, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (23, 1), (53, 1), (118413417691421, 1), (2525887370702603, 1)], hprime := hprime_13242, heq := rfl },
  { C := 3380195, D := 1824768, P := 2289365851459, Q := 2120409957120, lo := 817248, hi := 1634493, k := 9468995441815, N0 := 59884502022983477954421066235261479785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (204329536273123, 1), (1736192943786896519, 1)], hprime := hprime_13243, heq := rfl },
  { C := 3380195, D := 1824768, P := 2289145896053, Q := 2120206233600, lo := 817528, hi := 1635054, k := 9464838739265, N0 := 59872995503877288408735399269762476735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (65099, 1), (38139008919483912858218715311, 1)], hprime := hprime_13244, heq := rfl },
  { C := 3380195, D := 1824768, P := 2289125900107, Q := 2120187713280, lo := 817554, hi := 1635105, k := 9464460857215, N0 := 59871949511507339387574799304031481985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (419, 1), (2689109, 1), (27850819, 1), (2728209616413859, 1)], hprime := hprime_13245, heq := rfl },
  { C := 3380195, D := 1824768, P := 2289065912269, Q := 2120132152320, lo := 817630, hi := 1635258, k := 9463327211065, N0 := 59868811589219015079812914619789230535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2482637843218702677993485988794909, 1)], hprime := hprime_13246, heq := rfl },
  { C := 3380195, D := 1824768, P := 1828299328591, Q := 1693368418560, lo := 8176875, hi := 16353746, k := 755791132915, N0 := 38192506628585740879783666539871766285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (991, 1), (396623, 1), (575627199180337469873209, 1)], hprime := hprime_13247, heq := rfl },
  { C := 3380195, D := 1824768, P := 2288825960917, Q := 2119909908480, lo := 817937, hi := 1635870, k := 9458792626465, N0 := 59856260722388559184564104077081216735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (81621832511, 1), (132794623807704184831, 1)], hprime := hprime_13248, heq := rfl },
  { C := 3380195, D := 1824768, P := 2288765973079, Q := 2119854347520, lo := 818013, hi := 1636023, k := 9457658980315, N0 := 59853123211261655544701583489969461285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (9811023001153397, 1), (14881144569275291, 1)], hprime := hprime_13249, heq := rfl },
  { C := 3380195, D := 1824768, P := 2288665993349, Q := 2119761745920, lo := 818141, hi := 1636279, k := 9455769570065, N0 := 59847894208788558663997099887952311535, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (21419, 1), (15509690927233, 1), (56170415003699, 1)], hprime := hprime_13250, heq := rfl },
  { C := 3380195, D := 1824768, P := 2288645997403, Q := 2119743225600, lo := 818166, hi := 1636330, k := 9455391688015, N0 := 59846848435704700665716160774024247985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (593, 1), (1381, 1), (64063, 1), (5179919, 1), (9132199828507439, 1)], hprime := hprime_13251, heq := rfl },
  { C := 3380195, D := 1824768, P := 2288546017673, Q := 2119650624000, lo := 818294, hi := 1636585, k := 9453502277765, N0 := 59841619707339217563611253236760762235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (130643, 1), (167051, 1), (63990379, 1), (61272862361303, 1)], hprime := hprime_13252, heq := rfl },
  { C := 3380195, D := 1824768, P := 2288406046051, Q := 2119520981760, lo := 818473, hi := 1636943, k := 9450857103415, N0 := 59834299871378200510703789175247011785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (27377382142333, 1), (90629801621542755023, 1)], hprime := hprime_13253, heq := rfl },
  { C := 3380195, D := 1824768, P := 2288366054159, Q := 2119483941120, lo := 818524, hi := 1637046, k := 9450101339315, N0 := 59832208571907336914881529405669182285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1873, 1), (47353, 1), (54558859, 1), (7652836062614887, 1)], hprime := hprime_13254, heq := rfl },
  { C := 3380195, D := 1824768, P := 2288346058213, Q := 2119465420800, lo := 818550, hi := 1637097, k := 9449723457265, N0 := 59831162935877285805900378324117950735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (1373, 1), (16578420188445061515723076477, 1)], hprime := hprime_13255, heq := rfl },
  { C := 3380195, D := 1824768, P := 2288226082537, Q := 2119354298880, lo := 818703, hi := 1637404, k := 9447456164965, N0 := 59824889311572308797033175080138126235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (2741, 1), (91393, 1), (761779561265405705150281, 1)], hprime := hprime_13256, heq := rfl },
  { C := 3380195, D := 1824768, P := 2288126102807, Q := 2119261697280, lo := 818831, hi := 1637660, k := 9445566754715, N0 := 59819661542583473920026783769512464485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (136819531, 1), (7246372799, 1), (2502003510606731, 1)], hprime := hprime_13257, heq := rfl },
  { C := 3380195, D := 1824768, P := 2288066114969, Q := 2119206136320, lo := 818908, hi := 1637813, k := 9444433108565, N0 := 59816524990833218505262779409038533035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (1301, 1), (60784281970967, 1), (72775978849517, 1)], hprime := hprime_13258, heq := rfl },
  { C := 3380195, D := 1824768, P := 2288006127131, Q := 2119150575360, lo := 818985, hi := 1637967, k := 9443299462415, N0 := 59813388521315247224078647867990700785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (43, 1), (53, 1), (311, 1), (479, 1), (6353, 1), (599131453, 1), (3281588442563, 1)], hprime := hprime_13259, heq := rfl },
  { C := 3380195, D := 1824768, P := 2287946139293, Q := 2119095014400, lo := 819062, hi := 1638121, k := 9442165816265, N0 := 59810252134029560076474389146368967735, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (117522323547533, 1), (398191631004840061, 1)], hprime := hprime_13260, heq := rfl },
  { C := 3380195, D := 1824768, P := 2287826163617, Q := 2118983892480, lo := 819216, hi := 1638428, k := 9439898523965, N0 := 59803979606155038182005490161403799235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (367, 1), (3463, 1), (133033, 1), (173783, 1), (21020239, 1), (573616847, 1)], hprime := hprime_13261, heq := rfl },
  { C := 3380195, D := 1824768, P := 2287526224427, Q := 2118706087680, lo := 819600, hi := 1639198, k := 9434230293215, N0 := 59788299725533705783481017038947613985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (130489430525952848267579726614681, 1)], hprime := hprime_13262, heq := rfl },
  { C := 3380195, D := 1824768, P := 2287506228481, Q := 2118687567360, lo := 819626, hi := 1639249, k := 9433852411165, N0 := 59787254473254313964539272448051512035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2096837, 1), (7938569, 1), (57147469, 1), (2606258256137, 1)], hprime := hprime_13263, heq := rfl },
  { C := 3380195, D := 1824768, P := 2287466236589, Q := 2118650526720, lo := 819677, hi := 1639352, k := 9433096647065, N0 := 59785163996106291704515740872734674535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (439759, 1), (2458385783471, 1), (15186735851531, 1)], hprime := hprime_13264, heq := rfl },
  { C := 3380195, D := 1824768, P := 1828199348861, Q := 1693275816960, lo := 8196919, hi := 16393835, k := 753901722665, N0 := 38188329651134326264252119462417048535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1543, 1), (3367079, 1), (330704707, 1), (48509878521509, 1)], hprime := hprime_13265, heq := rfl },
  { C := 3380195, D := 1824768, P := 2287266277129, Q := 2118465323520, lo := 819934, hi := 1639865, k := 9429317826565, N0 := 59774712158581407961597235125657815035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (1580521, 1), (5126057, 1), (18095767, 1), (18437421923, 1)], hprime := hprime_13266, heq := rfl },
  { C := 3380195, D := 1824768, P := 2287106309561, Q := 2118317160960, lo := 820140, hi := 1640277, k := 9426294770165, N0 := 59766351346419774035901413083405121035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (21380663, 1), (2290453757171, 1), (50608886376133, 1)], hprime := hprime_13267, heq := rfl },
  { C := 3380195, D := 1824768, P := 2287046321723, Q := 2118261600000, lo := 820217, hi := 1640431, k := 9425161124015, N0 := 59763216192618348891995246653174875985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2478259016903103831308117215557739, 1)], hprime := hprime_13268, heq := rfl },
  { C := 3380195, D := 1824768, P := 2286906350101, Q := 2118131957760, lo := 820397, hi := 1640791, k := 9422515949665, N0 := 59755901153540572964580363724850245535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2477955677111365248375714854855909, 1)], hprime := hprime_13269, heq := rfl },
  { C := 3380195, D := 1824768, P := 2286866358209, Q := 2118094917120, lo := 820448, hi := 1640894, k := 9421760185565, N0 := 59753811224607778261755984279040736035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (79931258451917596813328585847439, 1)], hprime := hprime_13270, heq := rfl },
  { C := 3380195, D := 1824768, P := 2286846362263, Q := 2118076396800, lo := 820474, hi := 1640945, k := 9421382303515, N0 := 59752766273846761599273773359373664485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (601, 1), (588976867132593270265361699177, 1)], hprime := hprime_13271, heq := rfl },
  { C := 3380195, D := 1824768, P := 2286666398749, Q := 2117909713920, lo := 820706, hi := 1641409, k := 9417981365065, N0 := 59743362128159032304833239179500516535, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (53, 1), (487, 1), (153763, 1), (110649740531387747189611, 1)], hprime := hprime_13272, heq := rfl },
  { C := 3380195, D := 1824768, P := 2286606410911, Q := 2117854152960, lo := 820783, hi := 1641563, k := 9416847718915, N0 := 59740227577394357473846140091728332285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2477305725788694068996315160345359, 1)], hprime := hprime_13273, heq := rfl },
  { C := 3380195, D := 1824768, P := 1828139361023, Q := 1693220256000, lo := 8208994, hi := 16417985, k := 752768076515, N0 := 38185823574306523006373021641845683485, pe := [(5, 1), (7, 1), (13, 1), (23, 2), (53, 1), (9995228311, 1), (299479089918651905881, 1)], hprime := hprime_13274, heq := rfl },
  { C := 3380195, D := 1824768, P := 2286306471721, Q := 2117576348160, lo := 821170, hi := 1642336, k := 9411179488165, N0 := 59724556057055245322608736944258899035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1439, 1), (3709, 1), (3779, 1), (122792303018707513394321, 1)], hprime := hprime_13275, heq := rfl },
  { C := 3380195, D := 1824768, P := 2286006532531, Q := 2117298543360, lo := 821557, hi := 1643111, k := 9405511257415, N0 := 59708886592523236510868154282441945785, pe := [(5, 1), (7, 3), (13, 1), (19, 1), (53, 1), (878074259753, 1), (3028801274505357913, 1)], hprime := hprime_13276, heq := rfl },
  { C := 3380195, D := 1824768, P := 2285906552801, Q := 2117205941760, lo := 821686, hi := 1643369, k := 9403621847165, N0 := 59703663894525256537953920169759068035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (383, 1), (2049041, 1), (2223525763, 1), (1418803101840181, 1)], hprime := hprime_13277, heq := rfl },
  { C := 3380195, D := 1824768, P := 2285726589287, Q := 2117039258880, lo := 821919, hi := 1643834, k := 9400220908715, N0 := 59694263613754881521767408502912582485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2713, 1), (604867350421, 1), (215495078594170549, 1)], hprime := hprime_13278, heq := rfl },
  { C := 3380195, D := 1824768, P := 2285706593341, Q := 2117020738560, lo := 821944, hi := 1643886, k := 9399843026665, N0 := 59693219183798331038624392106277472535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (53, 1), (75109, 1), (4981729, 1), (9491456847304116977, 1)], hprime := hprime_13279, heq := rfl },
  { C := 3380195, D := 1824768, P := 2285646605503, Q := 2116965177600, lo := 822022, hi := 1644041, k := 9398709380515, N0 := 59690085948750202344915258129322875485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (18443, 1), (17682923, 1), (261716629134666175219, 1)], hprime := hprime_13280, heq := rfl },
  { C := 3380195, D := 1824768, P := 2285546625773, Q := 2116872576000, lo := 822151, hi := 1644300, k := 9396819970265, N0 := 59684864073075063707799752210900989735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (56093, 1), (3984465441233, 1), (11073839141603281, 1)], hprime := hprime_13281, heq := rfl },
  { C := 3380195, D := 1824768, P := 2285466641989, Q := 2116798494720, lo := 822255, hi := 1644507, k := 9395308442065, N0 := 59680686736999521065267093115015679535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (4931, 1), (372049, 1), (49817352469, 1), (239636139563, 1)], hprime := hprime_13282, heq := rfl },
  { C := 3380195, D := 1824768, P := 2285406654151, Q := 2116742933760, lo := 822332, hi := 1644662, k := 9394174795915, N0 := 59677553830880528905877450415765479285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (38328721, 1), (64565336604876534052910279, 1)], hprime := hprime_13283, heq := rfl },
  { C := 3380195, D := 1824768, P := 2285346666313, Q := 2116687372800, lo := 822410, hi := 1644817, k := 9393041149765, N0 := 59674421006993820880067680535941378235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6949, 1), (6235391527, 1), (57110361279186188243, 1)], hprime := hprime_13284, heq := rfl },
  { C := 3380195, D := 1824768, P := 2285306674421, Q := 2116650332160, lo := 822462, hi := 1644921, k := 9392285385665, N0 := 59672332503420617825961096626850921535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1289, 1), (5655541, 1), (8623734937, 1), (5622963131399, 1)], hprime := hprime_13285, heq := rfl },
  { C := 3380195, D := 1824768, P := 2285126710907, Q := 2116483649280, lo := 822695, hi := 1645387, k := 9388884447215, N0 := 59662934689618766817170769542787411985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (571, 1), (13751, 1), (55190419931, 1), (38317484292161, 1)], hprime := hprime_13286, heq := rfl },
  { C := 3380195, D := 1824768, P := 2284926751447, Q := 2116298446080, lo := 822954, hi := 1645905, k := 9385105626715, N0 := 59652493542290820439635730321103448485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (16427, 1), (150585473537730883451666892757, 1)], hprime := hprime_13287, heq := rfl },
  { C := 3380195, D := 1824768, P := 2284766783879, Q := 2116150283520, lo := 823162, hi := 1646320, k := 9382082570315, N0 := 59644141282286736406246681499165071285, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (61, 1), (191, 1), (241, 1), (118873, 1), (139810949914559716321, 1)], hprime := hprime_13288, heq := rfl },
  { C := 3380195, D := 1824768, P := 2284746787933, Q := 2116131763200, lo := 823188, hi := 1646372, k := 9381704688265, N0 := 59643097290902367968862986806135823735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (983, 1), (3132187, 1), (110108570491, 1), (1042203571957, 1)], hprime := hprime_13289, heq := rfl },
  { C := 3380195, D := 1824768, P := 2284706796041, Q := 2116094722560, lo := 823240, hi := 1646476, k := 9380948924165, N0 := 59641009335544392471955555026552695035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1614973, 1), (10141810818576497544372283, 1)], hprime := hprime_13290, heq := rfl },
  { C := 3380195, D := 1824768, P := 2284646808203, Q := 2116039161600, lo := 823317, hi := 1646632, k := 9379815278015, N0 := 59637877471034332671244301373366417985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (521, 1), (88919, 1), (264697, 1), (2974441, 1), (517579355303, 1)], hprime := hprime_13291, heq := rfl },
  { C := 3380195, D := 1824768, P := 1828019385347, Q := 1693109134080, lo := 8233253, hi := 16466504, k := 750500784215, N0 := 38180811667347768891354444458981250985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (26893, 1), (74428995026621411855782553, 1)], hprime := hprime_13292, heq := rfl },
  { C := 3380195, D := 1824768, P := 2284626812257, Q := 2116020641280, lo := 823343, hi := 1646684, k := 9379437395965, N0 := 59636833534471486989580521893287903235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (9844699, 1), (450992866494136607771023, 1)], hprime := hprime_13293, heq := rfl },
  { C := 3380195, D := 1824768, P := 2284326873067, Q := 2115742836480, lo := 823733, hi := 1647463, k := 9373769165215, N0 := 59621175582459256879022133951124837985, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (27168888810010301772423863652929, 1)], hprime := hprime_13294, heq := rfl },
  { C := 3380195, D := 1824768, P := 2284226893337, Q := 2115650234880, lo := 823863, hi := 1647723, k := 9371879754965, N0 := 59615956721967869806501964744993256235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (157, 1), (461441, 1), (1176688262840770272487393, 1)], hprime := hprime_13295, heq := rfl },
  { C := 3380195, D := 1824768, P := 2284146909553, Q := 2115576153600, lo := 823967, hi := 1647931, k := 9370368226765, N0 := 59611781798039328415645575018940189235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (307, 1), (30713, 1), (4297881000521252123386639, 1)], hprime := hprime_13296, heq := rfl },
  { C := 3380195, D := 1824768, P := 2284106917661, Q := 2115539112960, lo := 824019, hi := 1648035, k := 9369612462665, N0 := 59609694390896580475937295368864388535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (67569538624787, 1), (1925418208418641253, 1)], hprime := hprime_13297, heq := rfl },
  { C := 3380195, D := 1824768, P := 2284046929823, Q := 2115483552000, lo := 824097, hi := 1648192, k := 9368478816515, N0 := 59606563348709362011024769909939103485, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (1069, 1), (1217, 1), (12113, 1), (3201037309756404117739, 1)], hprime := hprime_13298, heq := rfl },
  { C := 3380195, D := 1824768, P := 2283966946039, Q := 2115409470720, lo := 824201, hi := 1648400, k := 9366967288315, N0 := 59602388753709957154487871461590433285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2471589830135183792431593259862759, 1)], hprime := hprime_13299, heq := rfl },
  { C := 3380195, D := 1824768, P := 2283806978471, Q := 2115261308160, lo := 824410, hi := 1648817, k := 9363944231915, N0 := 59594040002283329487173396268498955285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (4519, 1), (4649, 1), (70891, 1), (91411, 1), (1396306499135453, 1)], hprime := hprime_13300, heq := rfl },
  { C := 3380195, D := 1824768, P := 2283746990633, Q := 2115205747200, lo := 824488, hi := 1648973, k := 9362810585765, N0 := 59590909371257531690160234906704166235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17825562675198293, 1), (138627534430213973, 1)], hprime := hprime_13301, heq := rfl },
  { C := 3380195, D := 1824768, P := 2283726994687, Q := 2115187226880, lo := 824514, hi := 1649025, k := 9362432703715, N0 := 59589865845856106676395819523756147485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (7655107, 1), (16989487373167150991615783, 1)], hprime := hprime_13302, heq := rfl },
  { C := 3380195, D := 1824768, P := 2283627014957, Q := 2115094625280, lo := 824644, hi := 1649286, k := 9360543293465, N0 := 59584648355902788496873530641392885735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (167, 1), (7963, 1), (6150899, 1), (6279107, 1), (82802093173, 1)], hprime := hprime_13303, heq := rfl },
  { C := 3380195, D := 1824768, P := 2283367067659, Q := 2114853861120, lo := 824983, hi := 1649964, k := 9355630826815, N0 := 59571083951043854966653926199787694785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10093, 1), (244752965782493410357504469063, 1)], hprime := hprime_13304, heq := rfl },
  { C := 3380195, D := 1824768, P := 2283127116307, Q := 2114631617280, lo := 825297, hi := 1650590, k := 9351096242215, N0 := 59558564332481369831756787038997376985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (51307, 1), (2322933690307, 1), (20722565448108611, 1)], hprime := hprime_13305, heq := rfl },
  { C := 3380195, D := 1824768, P := 2283067128469, Q := 2114576056320, lo := 825375, hi := 1650747, k := 9349962596065, N0 := 59555434633421458881982184297365045535, pe := [(5, 1), (7, 3), (13, 1), (29, 1), (53, 1), (347, 1), (83227, 1), (60179190168618031495841, 1)], hprime := hprime_13306, heq := rfl },
  { C := 3380195, D := 1824768, P := 2282947152793, Q := 2114464934400, lo := 825532, hi := 1651061, k := 9347695303765, N0 := 59549175481998489383172597272378680235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (44711, 1), (67453, 1), (361723, 1), (163669873, 1), (13830184177, 1)], hprime := hprime_13307, heq := rfl },
  { C := 3380195, D := 1824768, P := 2282907160901, Q := 2114427893760, lo := 825584, hi := 1651165, k := 9346939539665, N0 := 59547089171286196557862621881317535535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1113033632561, 1), (2218528350531489663269, 1)], hprime := hprime_13308, heq := rfl },
  { C := 3380195, D := 1824768, P := 2282847173063, Q := 2114372332800, lo := 825663, hi := 1651322, k := 9345805893515, N0 := 59543959773744660764547552810914234485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (197, 1), (16091, 1), (45607333, 1), (397189768989128503, 1)], hprime := hprime_13309, heq := rfl },
  { C := 3380195, D := 1824768, P := 191565716509, Q := 177428106240, lo := 825911, hi := 1651820, k := 784019565385, N0 := 419294931408784873945677842875077815, pe := [(5, 1), (7, 1), (131, 1), (3987801487, 1), (68798666179, 1), (333324106043, 1)], hprime := hprime_13310, heq := rfl },
  { C := 3380195, D := 1824768, P := 2282647213603, Q := 2114187129600, lo := 825924, hi := 1651846, k := 9342027073015, N0 := 59533529042506037973796404049869502985, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 2), (391427676862607712902263541777, 1)], hprime := hprime_13311, heq := rfl },
  { C := 3380195, D := 1824768, P := 2282607221711, Q := 2114150088960, lo := 825977, hi := 1651950, k := 9341271308915, N0 := 59531443005901358927086004723562022285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (599, 1), (661, 1), (6234919657516630199240857781, 1)], hprime := hprime_13312, heq := rfl },
  { C := 3380195, D := 1824768, P := 2282547233873, Q := 2114094528000, lo := 826055, hi := 1652107, k := 9340137662765, N0 := 59528314019521243801670299750289217235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (54151, 1), (4221923162459, 1), (10797407945348021, 1)], hprime := hprime_13313, heq := rfl },
  { C := 3380195, D := 1824768, P := 2282527237927, Q := 2114076007680, lo := 826081, hi := 1652160, k := 9339759780715, N0 := 59527271042335046345105036496848526485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (329111, 1), (38138260031, 1), (275826445968583, 1)], hprime := hprime_13314, heq := rfl },
  { C := 3380195, D := 1824768, P := 2282347274413, Q := 2113909324800, lo := 826317, hi := 1652631, k := 9336358842265, N0 := 59517884658820689903917031313012805735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (109, 1), (8803, 1), (38390893392479342760190121, 1)], hprime := hprime_13315, heq := rfl },
  { C := 3380195, D := 1824768, P := 134213928923, Q := 124308898560, lo := 826449, hi := 1652894, k := 548939188175, N0 := 205816038771515839077623240815589425, pe := [(5, 2), (7, 2), (23, 1), (39439, 1), (87668137, 1), (2112747606423748457, 1)], hprime := hprime_13316, heq := rfl },
  { C := 3380195, D := 1824768, P := 2282107323061, Q := 2113687080960, lo := 826632, hi := 1653260, k := 9331824257665, N0 := 59505370632053525852451243873197233535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5039, 1), (60887, 1), (177797, 1), (14587399, 1), (3100970772271, 1)], hprime := hprime_13317, heq := rfl },
  { C := 3380195, D := 1824768, P := 2282047335223, Q := 2113631520000, lo := 826710, hi := 1653418, k := 9330690611515, N0 := 59502242330942445173534479061808588485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2467436961681212737861682731155239, 1)], hprime := hprime_13318, heq := rfl },
  { C := 3380195, D := 1824768, P := 2281867371709, Q := 2113464837120, lo := 826947, hi := 1653890, k := 9327289673065, N0 := 59492857921002907938263421544199248535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4297, 1), (574132606304152890260421832997, 1)], hprime := hprime_13319, heq := rfl },
  { C := 3380195, D := 1824768, P := 1827839421833, Q := 1692942451200, lo := 8269918, hi := 16539834, k := 747099845765, N0 := 38173294423651768720675624830380346235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (5633341192617487339457452144769, 1)], hprime := hprime_13320, heq := rfl },
  { C := 3380195, D := 1824768, P := 2281767391979, Q := 2113372235520, lo := 827078, hi := 1654153, k := 9325400262815, N0 := 59487644679717603327034561665517778785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (73177706429, 1), (33710152273903479462071, 1)], hprime := hprime_13321, heq := rfl },
  { C := 3380195, D := 1824768, P := 2281647416303, Q := 2113261113600, lo := 827236, hi := 1654468, k := 9323132970515, N0 := 59481389091693612950019463482329045485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (1013, 1), (8179, 1), (28087, 1), (150407, 1), (307733868847837, 1)], hprime := hprime_13322, heq := rfl },
  { C := 3380195, D := 1824768, P := 2281567432519, Q := 2113187032320, lo := 827341, hi := 1654678, k := 9321621442315, N0 := 59477218882416028551075782070038999285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (907, 1), (2719293594452712165045055016837, 1)], hprime := hprime_13323, heq := rfl },
  { C := 3380195, D := 1824768, P := 2281527440627, Q := 2113149991680, lo := 827393, hi := 1654784, k := 9320865678215, N0 := 59475133832598759107323856576844708985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (353, 1), (2237, 1), (1155611, 1), (4651785415091740489, 1)], hprime := hprime_13324, heq := rfl },
  { C := 3380195, D := 1824768, P := 2281507444681, Q := 2113131471360, lo := 827420, hi := 1654836, k := 9320487796165, N0 := 59474091321395505074377872633485247035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (23000636213, 1), (107226146865477560313493, 1)], hprime := hprime_13325, heq := rfl },
  { C := 3380195, D := 1824768, P := 2281347477113, Q := 2112983308800, lo := 827630, hi := 1655257, k := 9317464739765, N0 := 59465751560698609345129492364313948235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (57839, 1), (42634273823225915555966930951, 1)], hprime := hprime_13326, heq := rfl },
  { C := 3380195, D := 1824768, P := 2280927562247, Q := 2112594382080, lo := 828183, hi := 1656363, k := 9309529216715, N0 := 59443862471061537908638191214988978485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17883821, 1), (137834977639107682402759859, 1)], hprime := hprime_13327, heq := rfl },
  { C := 3380195, D := 1824768, P := 2280847578463, Q := 2112520300800, lo := 828288, hi := 1656574, k := 9308017688515, N0 := 59439693577500499646972474913516519485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (85711, 1), (765461, 1), (1688369, 1), (2606221, 1), (19448519, 1)], hprime := hprime_13328, heq := rfl },
  { C := 3380195, D := 1824768, P := 2280807586571, Q := 2112483260160, lo := 828341, hi := 1656679, k := 9307261924415, N0 := 59437609185541503271859531975731022785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2464756756605494641171865311040059, 1)], hprime := hprime_13329, heq := rfl },
  { C := 3380195, D := 1824768, P := 2280667614949, Q := 2112353617920, lo := 828526, hi := 1657049, k := 9304616750065, N0 := 59430314101498010426493786561473131535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (383, 1), (282667774931, 1), (734317690997231543, 1)], hprime := hprime_13330, heq := rfl },
  { C := 3380195, D := 1824768, P := 1827759438049, Q := 1692868369920, lo := 8286321, hi := 16572640, k := 745588317565, N0 := 38169953664013478364049115362677564035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (6143034287933, 1), (597825116207422283, 1)], hprime := hprime_13331, heq := rfl },
  { C := 3380195, D := 1824768, P := 2280567635219, Q := 2112261016320, lo := 828658, hi := 1657313, k := 9302727339815, N0 := 59425103601288843601260687330328301785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (5321734106947241, 1), (14937152523915029, 1)], hprime := hprime_13332, heq := rfl },
  { C := 3380195, D := 1824768, P := 2280507647381, Q := 2112205455360, lo := 828737, hi := 1657471, k := 9301593693665, N0 := 59421977410806389017560658217542869535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (150833, 1), (6293506230481, 1), (2595797430028133, 1)], hprime := hprime_13333, heq := rfl },
  { C := 3380195, D := 1824768, P := 2280307687921, Q := 2112020252160, lo := 829001, hi := 1657999, k := 9297814873165, N0 := 59411557369764703592192975981891034035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (83, 1), (1562255193909144753893222117017, 1)], hprime := hprime_13334, heq := rfl },
  { C := 3380195, D := 1824768, P := 2280147720353, Q := 2111872089600, lo := 829213, hi := 1658422, k := 9294791816765, N0 := 59403221994789628320537812748778359235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3373, 1), (14825127469, 1), (49261536976879372297, 1)], hprime := hprime_13335, heq := rfl },
  { C := 3380195, D := 1824768, P := 2280027744677, Q := 2111760967680, lo := 829371, hi := 1658739, k := 9292524524465, N0 := 59396970847308981156835846814598982735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (691, 1), (72767, 1), (636257, 1), (386084339, 1), (199411295219, 1)], hprime := hprime_13336, heq := rfl },
  { C := 3380195, D := 1824768, P := 2279767797379, Q := 2111520203520, lo := 829715, hi := 1659428, k := 9287612057815, N0 := 59383427822843922357383175423779583785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (7789, 1), (146767, 1), (128997617183, 1), (726036327977, 1)], hprime := hprime_13337, heq := rfl },
  { C := 3380195, D := 1824768, P := 2279667817649, Q := 2111427601920, lo := 829848, hi := 1659692, k := 9285722647565, N0 := 59378219378441858871646896678287234035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (89, 1), (229, 1), (1325251, 1), (1360634477187120402317, 1)], hprime := hprime_13338, heq := rfl },
  { C := 3380195, D := 1824768, P := 2279467858189, Q := 2111242398720, lo := 830113, hi := 1660222, k := 9281943827065, N0 := 59367803174906766346673279349186694535, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (46450227232644495398756179586953, 1)], hprime := hprime_13339, heq := rfl },
  { C := 3380195, D := 1824768, P := 2279427866297, Q := 2111205358080, lo := 830166, hi := 1660329, k := 9281188062965, N0 := 59365720043842793353118386309268052235, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (379, 1), (6217, 1), (91621, 1), (52550110632955095439, 1)], hprime := hprime_13340, heq := rfl },
  { C := 3380195, D := 1824768, P := 2279307890621, Q := 2111094236160, lo := 830325, hi := 1660647, k := 9278920770665, N0 := 59359470869936965395333368041315056535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (601, 1), (452227, 1), (76112880629, 1), (5173516037101, 1)], hprime := hprime_13341, heq := rfl },
  { C := 3380195, D := 1824768, P := 2279047943323, Q := 2110853472000, lo := 830670, hi := 1661337, k := 9274008304015, N0 := 59345932121550681542034083260652815985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2777, 1), (599260549314611, 1), (1478809124092337, 1)], hprime := hprime_13342, heq := rfl },
  { C := 3380195, D := 1824768, P := 1827659458319, Q := 1692775768320, lo := 8306919, hi := 16613835, k := 743698907315, N0 := 38165777920046325752215660576614334285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (20929, 1), (5188410151, 1), (14574849344424231721, 1)], hprime := hprime_13343, heq := rfl },
  { C := 3380195, D := 1824768, P := 2279007951431, Q := 2110816431360, lo := 830723, hi := 1661443, k := 9273252539915, N0 := 59343849374237367838518596711389303285, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (353, 1), (4473282679, 1), (7676996821695846019, 1)], hprime := hprime_13344, heq := rfl },
  { C := 3380195, D := 1824768, P := 2278468060889, Q := 2110316382720, lo := 831441, hi := 1662879, k := 9263049724565, N0 := 59315735862611992651783995941367197035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (23133982463, 1), (216546297291988707973, 1)], hprime := hprime_13345, heq := rfl },
  { C := 3380195, D := 1824768, P := 2278268101429, Q := 2110131179520, lo := 831707, hi := 1663412, k := 9259270904065, N0 := 59305325141229175698801899907339937535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3697, 1), (86467, 1), (2820876943, 1), (2727234248659337, 1)], hprime := hprime_13346, heq := rfl },
  { C := 3380195, D := 1824768, P := 2278228109537, Q := 2110094138880, lo := 831761, hi := 1663518, k := 9258515139965, N0 := 59303243106595657819645311126435951235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (479, 1), (301999861060139564784175538623, 1)], hprime := hprime_13347, heq := rfl },
  { C := 3380195, D := 1824768, P := 2278028150077, Q := 2109908935680, lo := 832027, hi := 1664052, k := 9254736319465, N0 := 59292833481643295981061519351423347735, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (44203, 1), (418226504654815902100522811, 1)], hprime := hprime_13348, heq := rfl },
  { C := 3380195, D := 1824768, P := 2277808194671, Q := 2109705212160, lo := 832321, hi := 1664639, k := 9250579616915, N0 := 59281383949510011006227716248211090285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (354494238853019, 1), (6934607517977851661, 1)], hprime := hprime_13349, heq := rfl },
  { C := 3380195, D := 1824768, P := 2277508255481, Q := 2109427407360, lo := 832721, hi := 1665440, k := 9244911386165, N0 := 59265772732845930146897047346547737035, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (4801, 1), (64717, 1), (287449, 1), (671153629547719853, 1)], hprime := hprime_13350, heq := rfl },
  { C := 3380195, D := 1824768, P := 2277428271697, Q := 2109353326080, lo := 832828, hi := 1665654, k := 9243399857965, N0 := 59261610088938486037301665321458817235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1412153, 1), (4522743151, 1), (384771151333249063, 1)], hprime := hprime_13351, heq := rfl },
  { C := 3380195, D := 1824768, P := 2276968364939, Q := 2108927358720, lo := 833444, hi := 1666885, k := 9234708570815, N0 := 59237677723484485015633830947397950785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2472226944056011, 1), (993624801089327569, 1)], hprime := hprime_13352, heq := rfl },
  { C := 3380195, D := 1824768, P := 1827519486697, Q := 1692646126080, lo := 8335932, hi := 16671861, k := 741053732965, N0 := 38159932262242971385688230366780942235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4973, 1), (14332326118181, 1), (22201646737162553, 1)], hprime := hprime_13353, heq := rfl },
  { C := 3380195, D := 1824768, P := 2276828393317, Q := 2108797716480, lo := 833631, hi := 1667260, k := 9232063396465, N0 := 59230394919462089451529093234104206735, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (61, 1), (317923, 1), (549565271797, 1), (5359420617653, 1)], hprime := hprime_13354, heq := rfl },
  { C := 3380195, D := 1824768, P := 2276728413587, Q := 2108705114880, lo := 833765, hi := 1667528, k := 9230173986215, N0 := 59225193190696563541482428075076624985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13163, 1), (66383515207837, 1), (2810632686440669, 1)], hprime := hprime_13355, heq := rfl },
  { C := 3380195, D := 1824768, P := 2276608437911, Q := 2108593992960, lo := 833926, hi := 1667850, k := 9227906693915, N0 := 59218951417696307605885963555472557285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1019, 1), (54286177559269, 1), (44392540544320769, 1)], hprime := hprime_13356, heq := rfl },
  { C := 3380195, D := 1824768, P := 2276528454127, Q := 2108519911680, lo := 834034, hi := 1668064, k := 9226395165715, N0 := 59214790418434546167888037918905621485, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (23268731, 1), (155963522119, 1), (3061645640231, 1)], hprime := hprime_13357, heq := rfl },
  { C := 3380195, D := 1824768, P := 2276468466289, Q := 2108464350720, lo := 834114, hi := 1668225, k := 9225261519565, N0 := 59211669764925889911899445314144202035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2455387508394189919630912100939009, 1)], hprime := hprime_13358, heq := rfl },
  { C := 3380195, D := 1824768, P := 2276248510883, Q := 2108260627200, lo := 834410, hi := 1668816, k := 9221104817015, N0 := 59200228072270359005013517662886734985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (35507, 1), (213785671651, 1), (323402623691128427, 1)], hprime := hprime_13359, heq := rfl },
  { C := 3380195, D := 1824768, P := 2276168527099, Q := 2108186545920, lo := 834517, hi := 1669031, k := 9219593288815, N0 := 59196067730866870635654574581728592785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (520111, 1), (4719647390223159854157766469, 1)], hprime := hprime_13360, heq := rfl },
  { C := 3380195, D := 1824768, P := 2276068547369, Q := 2108093944320, lo := 834651, hi := 1669300, k := 9217703878565, N0 := 59190867509693220507905577778846163035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (350646411597365128449427314231487, 1)], hprime := hprime_13361, heq := rfl },
  { C := 3380195, D := 1824768, P := 2276048551423, Q := 2108075424000, lo := 834678, hi := 1669354, k := 9217325996515, N0 := 59189827492869251860215736024745043485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3137, 1), (3313, 1), (1887577, 1), (125117822225429688247, 1)], hprime := hprime_13362, heq := rfl },
  { C := 3380195, D := 1824768, P := 2275828596017, Q := 2107871700480, lo := 834974, hi := 1669945, k := 9213169293965, N0 := 59178387910842347048546544072090789235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (733, 1), (2081, 1), (164823751, 1), (9760678671979087043, 1)], hprime := hprime_13363, heq := rfl },
  { C := 3380195, D := 1824768, P := 2275808600071, Q := 2107853180160, lo := 835001, hi := 1669999, k := 9212791411915, N0 := 59177348003661423912296532743891135285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (22513433529955440544750795688051, 1)], hprime := hprime_13364, heq := rfl },
  { C := 3380195, D := 1824768, P := 2275648632503, Q := 2107705017600, lo := 835216, hi := 1670430, k := 9209768355515, N0 := 59169029075143175356615933395998300485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (151, 1), (743, 1), (15232351, 1), (3061269990845655317, 1)], hprime := hprime_13365, heq := rfl },
  { C := 3380195, D := 1824768, P := 2275628636557, Q := 2107686497280, lo := 835243, hi := 1670484, k := 9209390473465, N0 := 59167989250194536353945794887224745735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (106677224621504811823681444684843, 1)], hprime := hprime_13366, heq := rfl },
  { C := 3380195, D := 1824768, P := 2275568648719, Q := 2107630936320, lo := 835324, hi := 1670645, k := 9208256827315, N0 := 59164869830170142101655294573854814285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (210097, 1), (3883213, 1), (9669526190739899629, 1)], hprime := hprime_13367, heq := rfl },
  { C := 3380195, D := 1824768, P := 2275508660881, Q := 2107575375360, lo := 835405, hi := 1670807, k := 9207123181165, N0 := 59161750492378031982944667079910982035, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (1483, 1), (172010093, 1), (80818671308041972169, 1)], hprime := hprime_13368, heq := rfl },
  { C := 3380195, D := 1824768, P := 2275468668989, Q := 2107538334720, lo := 835459, hi := 1670915, k := 9206367417065, N0 := 59159670979534560866904178094740704535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2453231224529735055646036827482509, 1)], hprime := hprime_13369, heq := rfl },
  { C := 3380195, D := 1824768, P := 2275348693313, Q := 2107427212800, lo := 835621, hi := 1671238, k := 9204100124765, N0 := 59153432660290238541662371991032803235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2243546927241317, 1), (1093345766177323517, 1)], hprime := hprime_13370, heq := rfl },
  { C := 3380195, D := 1824768, P := 1827419506967, Q := 1692553524480, lo := 8356782, hi := 16713562, k := 739164322715, N0 := 38155757066491046331053927710225040485, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (38542868899, 1), (1001255498916694502021, 1)], hprime := hprime_13371, heq := rfl },
  { C := 3380195, D := 1824768, P := 2275228717637, Q := 2107316090880, lo := 835782, hi := 1671562, k := 9201832832465, N0 := 59147194669975052750740057165029298735, pe := [(5, 1), (7, 3), (13, 2), (53, 2), (3413, 1), (48187, 1), (432659, 1), (1020985709265281, 1)], hprime := hprime_13372, heq := rfl },
  { C := 3380195, D := 1824768, P := 2275208721691, Q := 2107297570560, lo := 835809, hi := 1671616, k := 9201454950415, N0 := 59146155036901743393089621901583308785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (84574853306214823215039461633671, 1)], hprime := hprime_13373, heq := rfl },
  { C := 3380195, D := 1824768, P := 2275148733853, Q := 2107242009600, lo := 835890, hi := 1671778, k := 9200321304265, N0 := 59143036192503338075858231324196071735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13774779797, 1), (178045780033515054162937, 1)], hprime := hprime_13374, heq := rfl },
  { C := 3380195, D := 1824768, P := 2274908782501, Q := 2107019765760, lo := 836214, hi := 1672426, k := 9195786719665, N0 := 59130561637232558142731397208908115535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2452024119312981884417640356993909, 1)], hprime := hprime_13375, heq := rfl },
  { C := 3380195, D := 1824768, P := 2274868790609, Q := 2106982725120, lo := 836268, hi := 1672534, k := 9195030955565, N0 := 59128482672604314583890060353245166035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1138391, 1), (17589565243223, 1), (122451161621713, 1)], hprime := hprime_13376, heq := rfl },
  { C := 3380195, D := 1824768, P := 2274848794663, Q := 2106964204800, lo := 836295, hi := 1672588, k := 9194653073515, N0 := 59127443203995573493399370728651374485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83227, 1), (995374049, 1), (29597244433080081493, 1)], hprime := hprime_13377, heq := rfl },
  { C := 3380195, D := 1824768, P := 2274728818987, Q := 2106853082880, lo := 836458, hi := 1672912, k := 9192385781215, N0 := 59121206584218456595474936226416189985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1367, 1), (1451118610729, 1), (1235903596396005973, 1)], hprime := hprime_13378, heq := rfl },
  { C := 3380195, D := 1824768, P := 2274548855473, Q := 2106686400000, lo := 836701, hi := 1673399, k := 9188984842765, N0 := 59111852271294912250437330618759157235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (547112789192533, 1), (22742814490270489, 1)], hprime := hprime_13379, heq := rfl },
  { C := 3380195, D := 1824768, P := 2274508863581, Q := 2106649359360, lo := 836755, hi := 1673507, k := 9188229078665, N0 := 59109773635595805225915485040800604535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (137509993, 1), (2000138983, 1), (14123691939781, 1)], hprime := hprime_13380, heq := rfl },
  { C := 3380195, D := 1824768, P := 2274428879797, Q := 2106575278080, lo := 836863, hi := 1673724, k := 9186717550465, N0 := 59105616473840636688311624310784964735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (31963, 1), (51112339, 1), (1500265750112731361477, 1)], hprime := hprime_13381, heq := rfl },
  { C := 3380195, D := 1824768, P := 1827359519129, Q := 1692497963520, lo := 8369344, hi := 16738685, k := 738030676565, N0 := 38153252058682936809713176542192965035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (12791716843, 1), (2027615596278174301783, 1)], hprime := hprime_13382, heq := rfl },
  { C := 3380195, D := 1824768, P := 2274268912229, Q := 2106427115520, lo := 837080, hi := 1674157, k := 9183694494065, N0 := 59097302588902481658863224554359547535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (34180289567, 1), (71697605996696500797227, 1)], hprime := hprime_13383, heq := rfl },
  { C := 3380195, D := 1824768, P := 2274248916283, Q := 2106408595200, lo := 837107, hi := 1674211, k := 9183316612015, N0 := 59096263394401354346972110994519419985, pe := [(5, 1), (7, 4), (13, 1), (23, 1), (43, 1), (53, 1), (780037, 1), (9261197384286650232061, 1)], hprime := hprime_13384, heq := rfl },
  { C := 3380195, D := 1824768, P := 2274208924391, Q := 2106371554560, lo := 837161, hi := 1674319, k := 9182560847915, N0 := 59094185032809861101049841481314531285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2471559733599391, 1), (991485506987515849, 1)], hprime := hprime_13385, heq := rfl },
  { C := 3380195, D := 1824768, P := 2274128940607, Q := 2106297473280, lo := 837270, hi := 1674536, k := 9181049319715, N0 := 59090028419269920120645132880806219485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4902101, 1), (2584039142579, 1), (193439690943041, 1)], hprime := hprime_13386, heq := rfl },
  { C := 3380195, D := 1824768, P := 2274068952769, Q := 2106241912320, lo := 837351, hi := 1674699, k := 9179915673565, N0 := 59086911055052629207851453053088768035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2450214018455427294540802531747409, 1)], hprime := hprime_13387, heq := rfl },
  { C := 3380195, D := 1824768, P := 2273848997363, Q := 2106038188800, lo := 837649, hi := 1675295, k := 9175758971015, N0 := 59075481423132104559346872250992516985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (20323, 1), (70969, 1), (2883687570647165393773, 1)], hprime := hprime_13388, heq := rfl },
  { C := 3380195, D := 1824768, P := 2273729021687, Q := 2105927066880, lo := 837812, hi := 1675621, k := 9173491678715, N0 := 59069247544431125447418198396293972485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2449481548597600060021488633476839, 1)], hprime := hprime_13389, heq := rfl },
  { C := 3380195, D := 1824768, P := 2273609046011, Q := 2105815944960, lo := 837975, hi := 1675947, k := 9171224386415, N0 := 59063013994659282869809015819299824785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (983, 1), (30403, 1), (172997849, 1), (2836620304756577, 1)], hprime := hprime_13390, heq := rfl },
  { C := 3380195, D := 1824768, P := 2273529062227, Q := 2105741863680, lo := 838084, hi := 1676164, k := 9169712858215, N0 := 59058858477549797003802611477806168985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (32705191, 1), (1086261851, 1), (192022498503881, 1)], hprime := hprime_13391, heq := rfl },
  { C := 3380195, D := 1824768, P := 2273469074389, Q := 2105686302720, lo := 838165, hi := 1676327, k := 9168579212065, N0 := 59055741935655347426807659844349709535, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (19, 1), (29, 1), (53, 1), (1777, 1), (8654420531067205220768803, 1)], hprime := hprime_13392, heq := rfl },
  { C := 3380195, D := 1824768, P := 2273409086551, Q := 2105630741760, lo := 838247, hi := 1676490, k := 9167445565915, N0 := 59052625475993181983392581030319349285, pe := [(5, 1), (7, 2), (13, 2), (41, 1), (53, 1), (135609277444691, 1), (4839910088941679, 1)], hprime := hprime_13393, heq := rfl },
  { C := 3380195, D := 1824768, P := 2273309106821, Q := 2105538140160, lo := 838382, hi := 1676762, k := 9165556155665, N0 := 59047431559294648763433833716771191535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (19739, 1), (649464221193323011726569841, 1)], hprime := hprime_13394, heq := rfl },
  { C := 3380195, D := 1824768, P := 2273249118983, Q := 2105482579200, lo := 838464, hi := 1676925, k := 9164422509515, N0 := 59044315318918574342898415754543762485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (9521, 1), (14445049838077, 1), (35677028002433, 1)], hprime := hprime_13395, heq := rfl },
  { C := 3380195, D := 1824768, P := 2273169135199, Q := 2105408497920, lo := 838573, hi := 1677143, k := 9162910981315, N0 := 59040160459667361545530993968458900285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (95838481, 1), (418784410236383355789899, 1)], hprime := hprime_13396, heq := rfl },
  { C := 3380195, D := 1824768, P := 2272569256819, Q := 2104852888320, lo := 839390, hi := 1678777, k := 9151574519815, N0 := 59009003675112699801468123673634721785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 2), (12381904499, 1), (7587275530197597103, 1)], hprime := hprime_13397, heq := rfl },
  { C := 3380195, D := 1824768, P := 2272529264927, Q := 2104815847680, lo := 839445, hi := 1678886, k := 9150818755715, N0 := 59006926848523843715703480123050351485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (1453, 1), (232937, 1), (168129213987159942386393, 1)], hprime := hprime_13398, heq := rfl },
  { C := 3380195, D := 1824768, P := 2272349301413, Q := 2104649164800, lo := 839690, hi := 1679377, k := 9147417817265, N0 := 58997581581151554064451884652264230735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13500493, 1), (181216323497907299472220873, 1)], hprime := hprime_13399, heq := rfl },
  { C := 3380195, D := 1824768, P := 2272209329791, Q := 2104519522560, lo := 839881, hi := 1679760, k := 9144772642915, N0 := 58990313551529541166864296829192976285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3725217217, 1), (656661927068508851633327, 1)], hprime := hprime_13400, heq := rfl },
  { C := 3380195, D := 1824768, P := 2272109350061, Q := 2104426920960, lo := 840018, hi := 1680033, k := 9142883232665, N0 := 58985122375907145732901310163181458535, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (11067841850542160018107298861729, 1)], hprime := hprime_13401, heq := rfl },
  { C := 3380195, D := 1824768, P := 2272049362223, Q := 2104371360000, lo := 840100, hi := 1680197, k := 9141749586515, N0 := 58982007780176753983963348589476013485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 2), (7537, 1), (86711, 1), (2434925670350974985321, 1)], hprime := hprime_13402, heq := rfl },
  { C := 3380195, D := 1824768, P := 2271869398709, Q := 2104204677120, lo := 840346, hi := 1680689, k := 9138348648065, N0 := 58972664486379283538628700784916273535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (307, 1), (134047, 1), (64131233, 1), (132373295198954591, 1)], hprime := hprime_13403, heq := rfl },
  { C := 3380195, D := 1824768, P := 2271849402763, Q := 2104186156800, lo := 840373, hi := 1680744, k := 9137970766015, N0 := 58971626388308611341135891484090801985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (379, 1), (1846492871, 1), (268797757766960931667, 1)], hprime := hprime_13404, heq := rfl },
  { C := 3380195, D := 1824768, P := 2271729427087, Q := 2104075034880, lo := 840538, hi := 1681072, k := 9135703473715, N0 := 58965397991759907801198738924465537485, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (281, 1), (195931, 1), (218778406646648604662783, 1)], hprime := hprime_13405, heq := rfl },
  { C := 3380195, D := 1824768, P := 2271609451411, Q := 2103963912960, lo := 840702, hi := 1681401, k := 9133436181415, N0 := 58959169924140340795581077642544669785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1117601, 1), (2642513, 1), (827866254161288777843, 1)], hprime := hprime_13406, heq := rfl },
  { C := 3380195, D := 1824768, P := 2271449483843, Q := 2103815750400, lo := 840921, hi := 1681839, k := 9130413125015, N0 := 58950866345648463841476737920857018985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (571, 1), (3194956321, 1), (1756213673872081483, 1)], hprime := hprime_13407, heq := rfl },
  { C := 3380195, D := 1824768, P := 2271429487897, Q := 2103797230080, lo := 840948, hi := 1681894, k := 9130035242965, N0 := 58949828439453121289003631865359112235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (4762818777326453, 1), (30191333863175189, 1)], hprime := hprime_13408, heq := rfl },
  { C := 3380195, D := 1824768, P := 2271309512221, Q := 2103686108160, lo := 841113, hi := 1682223, k := 9127767950665, N0 := 58943601194156395619184698777699236535, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (7597763, 1), (105847349, 1), (62027973380414243, 1)], hprime := hprime_13409, heq := rfl },
  { C := 3380195, D := 1824768, P := 2271209532491, Q := 2103593506560, lo := 841250, hi := 1682497, k := 9125878540415, N0 := 58938412074341103524718532597340198785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (719, 1), (59443124615041, 1), (57184804969049621, 1)], hprime := hprime_13410, heq := rfl },
  { C := 3380195, D := 1824768, P := 2271129548707, Q := 2103519425280, lo := 841360, hi := 1682716, k := 9124367012215, N0 := 58934260942953438116305345291905166985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2443883928797571557798272663981139, 1)], hprime := hprime_13411, heq := rfl },
  { C := 3380195, D := 1824768, P := 2271069560869, Q := 2103463864320, lo := 841442, hi := 1682881, k := 9123233366065, N0 := 58931147690350353882505306435492675535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (3547, 1), (3724823, 1), (14228117784757921813453, 1)], hprime := hprime_13412, heq := rfl },
  { C := 3380195, D := 1824768, P := 2271009573031, Q := 2103408303360, lo := 841524, hi := 1683046, k := 9122099719915, N0 := 58928034519979553782285140398506283285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2443625731701412141085844511652759, 1)], hprime := hprime_13413, heq := rfl },
  { C := 3380195, D := 1824768, P := 2270849605463, Q := 2103260140800, lo := 841744, hi := 1683485, k := 9119076663515, N0 := 58919733134348587056977409194847944485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (3947142956582141043805473650581, 1)], hprime := hprime_13414, heq := rfl },
  { C := 3380195, D := 1824768, P := 2270669641949, Q := 2103093457920, lo := 841991, hi := 1683980, k := 9115675725065, N0 := 58910394774488164626435130555854156535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (671701, 1), (1728247, 1), (24293753441, 1), (86622006767, 1)], hprime := hprime_13415, heq := rfl },
  { C := 3380195, D := 1824768, P := 2270649646003, Q := 2103074937600, lo := 842019, hi := 1684035, k := 9115297843015, N0 := 58909357224632719986141473384536012985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1091, 1), (63963378263, 1), (1129221608711603993, 1)], hprime := hprime_13416, heq := rfl },
  { C := 3380195, D := 1824768, P := 2270469682489, Q := 2102908254720, lo := 842266, hi := 1684530, k := 9111896904565, N0 := 58900019687095138891397922939803217035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1123, 1), (310706527612768108013358281669, 1)], hprime := hprime_13417, heq := rfl },
  { C := 3380195, D := 1824768, P := 2270429690597, Q := 2102871214080, lo := 842321, hi := 1684640, k := 9111141140465, N0 := 58897944779259579255830311842494494735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1051, 1), (46727, 1), (2255526839, 1), (1160488013383477, 1)], hprime := hprime_13418, heq := rfl },
  { C := 3380195, D := 1824768, P := 1827099571831, Q := 1692257199360, lo := 8424227, hi := 16848450, k := 733118209915, N0 := 38142397975087523316381785171866673285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1581687662247046374305692936838759, 1)], hprime := hprime_13419, heq := rfl },
  { C := 3380195, D := 1824768, P := 2270349706813, Q := 2102797132800, lo := 842431, hi := 1684860, k := 9109629612265, N0 := 58893795073231505496134920073778515735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (12540596587, 1), (2346313204734339850909, 1)], hprime := hprime_13420, heq := rfl },
  { C := 3380195, D := 1824768, P := 2270069763569, Q := 2102537848320, lo := 842817, hi := 1685631, k := 9104339263565, N0 := 58879272253385225207319268355237978035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (857, 1), (20897, 1), (86908319, 1), (92278416080063527, 1)], hprime := hprime_13421, heq := rfl },
  { C := 3380195, D := 1824768, P := 2269809816271, Q := 2102297084160, lo := 843175, hi := 1686348, k := 9099426796915, N0 := 58865788381343219829655111738259270285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (90247, 1), (27048483727337658517645685897, 1)], hprime := hprime_13422, heq := rfl },
  { C := 3380195, D := 1824768, P := 2269649848703, Q := 2102148921600, lo := 843396, hi := 1686789, k := 9096403740515, N0 := 58857491381434073561940597570659555485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (113, 1), (151141, 1), (6213351321366754441039621, 1)], hprime := hprime_13423, heq := rfl },
  { C := 3380195, D := 1824768, P := 2269449889243, Q := 2101963718400, lo := 843672, hi := 1687342, k := 9092624920015, N0 := 58847120953870482063096183055420903985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (132697, 1), (620561, 1), (136321208003, 1), (217384685489, 1)], hprime := hprime_13424, heq := rfl },
  { C := 3380195, D := 1824768, P := 2268969986539, Q := 2101519230720, lo := 844336, hi := 1688669, k := 9083555750815, N0 := 58822235655581409854823822699497970785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (27277, 1), (80039, 1), (192803030201, 1), (5794849317353, 1)], hprime := hprime_13425, heq := rfl },
  { C := 3380195, D := 1824768, P := 2268909998701, Q := 2101463669760, lo := 844419, hi := 1688835, k := 9082422104665, N0 := 58819125363340554429899205342425050535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (1525561013, 1), (1379489117112266989327, 1)], hprime := hprime_13426, heq := rfl },
  { C := 3380195, D := 1824768, P := 2268670047349, Q := 2101241425920, lo := 844752, hi := 1689500, k := 9077887520065, N0 := 58806685016699974065999464108394361535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4249566681116857, 1), (573845240612825837, 1)], hprime := hprime_13427, heq := rfl },
  { C := 3380195, D := 1824768, P := 2268610059511, Q := 2101185864960, lo := 844835, hi := 1689667, k := 9076753873915, N0 := 58803575135620539308974210848451937285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2438464654182896094089745421872359, 1)], hprime := hprime_13428, heq := rfl },
  { C := 3380195, D := 1824768, P := 2268570067619, Q := 2101148824320, lo := 844890, hi := 1689778, k := 9075998109815, N0 := 58801501927252185100723971352615931785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (84082023532716344957315122727471, 1)], hprime := hprime_13429, heq := rfl },
  { C := 3380195, D := 1824768, P := 2268550071673, Q := 2101130304000, lo := 844918, hi := 1689833, k := 9075620227765, N0 := 58800465336773388685528830407935612235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (106836371, 1), (39332892853, 1), (580254450525703, 1)], hprime := hprime_13430, heq := rfl },
  { C := 3380195, D := 1824768, P := 2268250132483, Q := 2100852499200, lo := 845334, hi := 1690666, k := 9069951997015, N0 := 58784917576021897572000020496745474985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (1927335923, 1), (525466629685570366999, 1)], hprime := hprime_13431, heq := rfl },
  { C := 3380195, D := 1824768, P := 191454626353, Q := 177325209600, lo := 845493, hi := 1690983, k := 765417466765, N0 := 418808757168447934834374157051909235, pe := [(5, 1), (7, 1), (181, 1), (948089, 1), (3736429, 1), (18662219487802878761, 1)], hprime := hprime_13432, heq := rfl },
  { C := 3380195, D := 1824768, P := 2267970189239, Q := 2100593214720, lo := 845723, hi := 1691443, k := 9064661648315, N0 := 58770408187448692434563595951134473285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15731, 1), (114720684587, 1), (1350434050191830647, 1)], hprime := hprime_13433, heq := rfl },
  { C := 3380195, D := 1824768, P := 2267770229779, Q := 2100408011520, lo := 846001, hi := 1692000, k := 9060882827815, N0 := 58760045434898286736507311248998413785, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (257, 1), (26263616694153917532413416267, 1)], hprime := hprime_13434, heq := rfl },
  { C := 3380195, D := 1824768, P := 2267730237887, Q := 2100370970880, lo := 846057, hi := 1692111, k := 9060127063715, N0 := 58757972994031251108335884734472667485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2436573626126114497546584479969839, 1)], hprime := hprime_13435, heq := rfl },
  { C := 3380195, D := 1824768, P := 2267710241941, Q := 2100352450560, lo := 846085, hi := 1692167, k := 9059749181665, N0 := 58756936787303113983180150280447477535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (5815108965968369936138357549911, 1)], hprime := hprime_13436, heq := rfl },
  { C := 3380195, D := 1824768, P := 2267670250049, Q := 2100315409920, lo := 846141, hi := 1692278, k := 9058993417565, N0 := 58754864401257601110728638978872464035, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (41, 1), (53, 1), (907, 1), (15573739, 1), (3320371661, 1), (6241511711, 1)], hprime := hprime_13437, heq := rfl },
  { C := 3380195, D := 1824768, P := 2267530278427, Q := 2100185767680, lo := 846335, hi := 1692668, k := 9056348243215, N0 := 58747611337911300524677904291351263985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1186651127, 1), (293279596901207771229451, 1)], hprime := hprime_13438, heq := rfl },
  { C := 3380195, D := 1824768, P := 2267430298697, Q := 2100093166080, lo := 846475, hi := 1692946, k := 9054458832965, N0 := 58742430852485842456098384150732642235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (187379163471461562245325712214653, 1)], hprime := hprime_13439, heq := rfl },
  { C := 3380195, D := 1824768, P := 2267370310859, Q := 2100037605120, lo := 846558, hi := 1693114, k := 9053325186815, N0 := 58739322670873613126390502492262934785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (89, 1), (636477720188030874904089779417, 1)], hprime := hprime_13440, heq := rfl },
  { C := 3380195, D := 1824768, P := 2267310323021, Q := 2099982044160, lo := 846642, hi := 1693281, k := 9052191540665, N0 := 58736214571493667930262493653219326535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1380319, 1), (1764571340827876432602462211, 1)], hprime := hprime_13441, heq := rfl },
  { C := 3380195, D := 1824768, P := 2267230339237, Q := 2099907962880, lo := 846753, hi := 1693504, k := 9050680012465, N0 := 58732070566903960765438284031379558735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (3413, 1), (102023, 1), (13905470320644541751137, 1)], hprime := hprime_13442, heq := rfl },
  { C := 3380195, D := 1824768, P := 2267070371669, Q := 2099759800320, lo := 846977, hi := 1693950, k := 9047656956065, N0 := 58723782996296728481549186491305885535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (27061, 1), (52553, 1), (1754549, 1), (15998897951458057, 1)], hprime := hprime_13443, heq := rfl },
  { C := 3380195, D := 1824768, P := 2266950395993, Q := 2099648678400, lo := 847144, hi := 1694285, k := 9045389663765, N0 := 58717567702091963558671769826905760235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17729, 1), (162529, 1), (3666429617, 1), (230474210118937, 1)], hprime := hprime_13444, heq := rfl },
  { C := 3380195, D := 1824768, P := 2266510485181, Q := 2099241231360, lo := 847759, hi := 1695515, k := 9037076258665, N0 := 58694781104179326968410222988909584535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (43, 1), (53, 1), (300883792061, 1), (6487045942146058127, 1)], hprime := hprime_13445, heq := rfl },
  { C := 3380195, D := 1824768, P := 2266450497343, Q := 2099185670400, lo := 847843, hi := 1695682, k := 9035942612515, N0 := 58691674183462121020260391228306731485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1156033, 1), (22883960311, 1), (91999997225620553, 1)], hprime := hprime_13446, heq := rfl },
  { C := 3380195, D := 1824768, P := 2266230541937, Q := 2098981946880, lo := 848151, hi := 1696298, k := 9031785909965, N0 := 58680282844375241242116586672297341235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (38741328080260607, 1), (62810236360528127, 1)], hprime := hprime_13447, heq := rfl },
  { C := 3380195, D := 1824768, P := 2266170554099, Q := 2098926385920, lo := 848235, hi := 1696466, k := 9030652263815, N0 := 58677176307408694584006161402349617785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (6340483, 1), (2929464921423009142711883, 1)], hprime := hprime_13448, heq := rfl },
  { C := 3380195, D := 1824768, P := 2266110566261, Q := 2098870824960, lo := 848319, hi := 1696634, k := 9029518617665, N0 := 58674069852674432059475608951827993535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (2288089, 1), (3784249081122738579010901, 1)], hprime := hprime_13449, heq := rfl },
  { C := 3380195, D := 1824768, P := 2266030582477, Q := 2098796743680, lo := 848431, hi := 1696858, k := 9028007089465, N0 := 58669928040945635123448007848017537735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (919, 1), (64569722683866800415538104691, 1)], hprime := hprime_13450, heq := rfl },
  { C := 3380195, D := 1824768, P := 2265970594639, Q := 2098741182720, lo := 848515, hi := 1697027, k := 9026873443315, N0 := 58666821778086702243937158642823478285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (8513, 1), (9319, 1), (868669, 1), (68108587, 1), (22535610113, 1)], hprime := hprime_13451, heq := rfl },
  { C := 3380195, D := 1824768, P := 2265910606801, Q := 2098685621760, lo := 848599, hi := 1697195, k := 9025739797165, N0 := 58663715597460053498006182257055518035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (842617, 1), (2887035229066353204467252777, 1)], hprime := hprime_13452, heq := rfl },
  { C := 3380195, D := 1824768, P := 2265850618963, Q := 2098630060800, lo := 848683, hi := 1697363, k := 9024606151015, N0 := 58660609499065688885655078690713656985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (72043, 1), (7771556153, 1), (10174935178949683, 1)], hprime := hprime_13453, heq := rfl },
  { C := 3380195, D := 1824768, P := 2265750639233, Q := 2098537459200, lo := 848823, hi := 1697644, k := 9022716740765, N0 := 58655432851146823717469623456646331235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (459687451, 1), (5291250587059707689033539, 1)], hprime := hprime_13454, heq := rfl },
  { C := 3380195, D := 1824768, P := 2265630663557, Q := 2098426337280, lo := 848992, hi := 1697980, k := 9020449448465, N0 := 58649221175162560672106610846994570735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (239963, 1), (369234451, 1), (27449123718571989653, 1)], hprime := hprime_13455, heq := rfl },
  { C := 3380195, D := 1824768, P := 2265550679773, Q := 2098352256000, lo := 849104, hi := 1698205, k := 9018937920265, N0 := 58645080240578127827597653150395839735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2161, 1), (5881, 1), (318869027, 1), (600103328674872727, 1)], hprime := hprime_13456, heq := rfl },
  { C := 3380195, D := 1824768, P := 2265250740583, Q := 2098074451200, lo := 849526, hi := 1699048, k := 9013269689515, N0 := 58629553037897670109037048095730502485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (7542187, 1), (11424241, 1), (462567195262850297, 1)], hprime := hprime_13457, heq := rfl },
  { C := 3380195, D := 1824768, P := 1826759640749, Q := 1691942353920, lo := 8497116, hi := 16994229, k := 726694215065, N0 := 38128206503377468943198669930307666535, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (2423814517, 1), (4051668011352096352457, 1)], hprime := hprime_13458, heq := rfl },
  { C := 3380195, D := 1824768, P := 2265070777069, Q := 2097907768320, lo := 849779, hi := 1699554, k := 9009868751065, N0 := 58620237703076805080859158896044490535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (5726014577, 1), (13694499540286050641107, 1)], hprime := hprime_13459, heq := rfl },
  { C := 3380195, D := 1824768, P := 2265030785177, Q := 2097870727680, lo := 849835, hi := 1699667, k := 9009112986965, N0 := 58618167729178293460083916964301720235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (163997, 1), (1788077390747, 1), (8289393527043271, 1)], hprime := hprime_13460, heq := rfl },
  { C := 3380195, D := 1824768, P := 2265010789231, Q := 2097852207360, lo := 849863, hi := 1699723, k := 9008735104915, N0 := 58617132755934418338626274801668018285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (677, 1), (991, 1), (3391, 1), (4801, 1), (550631, 1), (57737342147171, 1)], hprime := hprime_13461, heq := rfl },
  { C := 3380195, D := 1824768, P := 2264850821663, Q := 2097704044800, lo := 850088, hi := 1700174, k := 9005712048515, N0 := 58608853298912553901284628778302799485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2430389935679558527940478074986639, 1)], hprime := hprime_13462, heq := rfl },
  { C := 3380195, D := 1824768, P := 1826739644803, Q := 1691923833600, lo := 8501444, hi := 17002884, k := 726316333015, N0 := 38127371793156220466591300676700882985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (25919091099109268407590201783599, 1)], hprime := hprime_13463, heq := rfl },
  { C := 3380195, D := 1824768, P := 2264650862203, Q := 2097518841600, lo := 850370, hi := 1700737, k := 9001933228015, N0 := 58598504799958064690406299443357267985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (4219, 1), (8669, 1), (344241662985380870012293, 1)], hprime := hprime_13464, heq := rfl },
  { C := 3380195, D := 1824768, P := 2264410910851, Q := 2097296597760, lo := 850709, hi := 1701414, k := 8997398643415, N0 := 58586087807286178263190438926338751785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (1397989, 1), (46915688297, 1), (144129294951839, 1)], hprime := hprime_13465, heq := rfl },
  { C := 3380195, D := 1824768, P := 2264370918959, Q := 2097259557120, lo := 850765, hi := 1701527, k := 8996642879315, N0 := 58584018436424416955334264337054042285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (1567, 1), (318357187, 1), (44676767032367499319, 1)], hprime := hprime_13466, heq := rfl },
  { C := 3380195, D := 1824768, P := 2264170959499, Q := 2097074353920, lo := 851047, hi := 1702092, k := 8992864058815, N0 := 58573672130330837973252543520137822785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1223, 1), (2617237067, 1), (4506219623, 1), (24056656759, 1)], hprime := hprime_13467, heq := rfl },
  { C := 3380195, D := 1824768, P := 2264070979769, Q := 2096981752320, lo := 851189, hi := 1702374, k := 8990974648565, N0 := 58568499319918565705461153192621793035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (97103, 1), (2059282747, 1), (12145858060962385349, 1)], hprime := hprime_13468, heq := rfl },
  { C := 3380195, D := 1824768, P := 2264050983823, Q := 2096963232000, lo := 851217, hi := 1702431, k := 8990596766515, N0 := 58567464785246872629762832733593953485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (16005389, 1), (857174576179, 1), (13617277609213, 1)], hprime := hprime_13469, heq := rfl },
  { C := 3380195, D := 1824768, P := 2263871020309, Q := 2096796549120, lo := 851471, hi := 1702940, k := 8987195828065, N0 := 58558154384363055616377312699473893535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2428287554814972242022695944411109, 1)], hprime := hprime_13470, heq := rfl },
  { C := 3380195, D := 1824768, P := 2263811032471, Q := 2096740988160, lo := 851556, hi := 1703109, k := 8986062181915, N0 := 58555051081866351545741884993619405285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (521, 1), (518083, 1), (1837113463, 1), (55019171488859, 1)], hprime := hprime_13471, heq := rfl },
  { C := 3380195, D := 1824768, P := 2263631068957, Q := 2096574305280, lo := 851811, hi := 1703619, k := 8982661243465, N0 := 58545741667769944135314838792612535735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (1439, 1), (1914959, 1), (3180592297245987498857, 1)], hprime := hprime_13472, heq := rfl },
  { C := 3380195, D := 1824768, P := 2263511093281, Q := 2096463183360, lo := 851981, hi := 1703958, k := 8980393951165, N0 := 58539535802867093196262838755738452035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (701, 1), (2925127, 1), (4501357591810224577109, 1)], hprime := hprime_13473, heq := rfl },
  { C := 3380195, D := 1824768, P := 2263351125713, Q := 2096315020800, lo := 852207, hi := 1704412, k := 8977370894765, N0 := 58531261827997504330912714027446513235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1567, 1), (34591, 1), (1544082528390766733517653, 1)], hprime := hprime_13474, heq := rfl },
  { C := 3380195, D := 1824768, P := 2263331129767, Q := 2096296500480, lo := 852236, hi := 1704468, k := 8976993012715, N0 := 58530227622254947789533884846123070485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (229, 1), (1514116961193691431239396400413, 1)], hprime := hprime_13475, heq := rfl },
  { C := 3380195, D := 1824768, P := 1826639665073, Q := 1691831232000, lo := 8523150, hi := 17046297, k := 724426922765, N0 := 38123198379103784972854242441043797235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (429329, 1), (594827, 1), (4539973, 1), (1363540036600471, 1)], hprime := hprime_13476, heq := rfl },
  { C := 3380195, D := 1824768, P := 1792066674439, Q := 1659809598720, lo := 85234730, hi := 170469456, k := 71068858315, N0 := 36693728436427641680056265768381663285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (1574369, 1), (1712927, 1), (687252034875979333, 1)], hprime := hprime_13477, heq := rfl },
  { C := 3380195, D := 1824768, P := 2263211154091, Q := 2096185378560, lo := 852406, hi := 1704809, k := 8974725720415, N0 := 58524022579674938186280613003509978785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (31, 1), (53, 1), (179144620823708136983383513297, 1)], hprime := hprime_13478, heq := rfl },
  { C := 3380195, D := 1824768, P := 2263111174361, Q := 2096092776960, lo := 852548, hi := 1705092, k := 8972836310165, N0 := 58518851962123576147285831194023261035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10993, 1), (89561, 1), (7417273, 1), (332299054207322921, 1)], hprime := hprime_13479, heq := rfl },
  { C := 3380195, D := 1824768, P := 2262911214901, Q := 2095907573760, lo := 852831, hi := 1705660, k := 8969057489665, N0 := 58508511412289886515795207736933985535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (5173196080462875031182337275761, 1)], hprime := hprime_13480, heq := rfl },
  { C := 3380195, D := 1824768, P := 2262671263549, Q := 2095685329920, lo := 853172, hi := 1706342, k := 8964522905065, N0 := 58496103958562959583844594273342976535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (941, 1), (1069, 1), (154667870377, 1), (15590937870050173, 1)], hprime := hprime_13481, heq := rfl },
  { C := 3380195, D := 1824768, P := 2262611275711, Q := 2095629768960, lo := 853258, hi := 1706512, k := 8963389258915, N0 := 58493002300711938184806622956010472285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19387, 1), (66694234501, 1), (1875934819309078457, 1)], hprime := hprime_13482, heq := rfl },
  { C := 3380195, D := 1824768, P := 2262371324359, Q := 2095407525120, lo := 853599, hi := 1707195, k := 8958854674315, N0 := 58480596491630693924453465880941447285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (38053, 1), (1400701, 1), (45497778034511524175303, 1)], hprime := hprime_13483, heq := rfl },
  { C := 3380195, D := 1824768, P := 2262211356791, Q := 2095259362560, lo := 853827, hi := 1707651, k := 8955831617915, N0 := 58472326683196834493816897336905201285, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (431, 1), (21893, 1), (853717268558852285613673, 1)], hprime := hprime_13484, heq := rfl },
  { C := 3380195, D := 1824768, P := 2261951409493, Q := 2095018598400, lo := 854197, hi := 1708391, k := 8950919151265, N0 := 58458889491681455611660544547475472735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (30378514548209129, 1), (79798873568146141, 1)], hprime := hprime_13485, heq := rfl },
  { C := 3380195, D := 1824768, P := 2261851429763, Q := 2094925996800, lo := 854340, hi := 1708677, k := 8949029741015, N0 := 58453721752260038247961311417902226985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (191, 1), (2789, 1), (40268418796701851004422297, 1)], hprime := hprime_13486, heq := rfl },
  { C := 3380195, D := 1824768, P := 2261711458141, Q := 2094796354560, lo := 854540, hi := 1709076, k := 8946384566665, N0 := 58446487300820713228821791527154812535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (442721, 1), (3936314359, 1), (106981306881300487, 1)], hprime := hprime_13487, heq := rfl },
  { C := 3380195, D := 1824768, P := 2261551490573, Q := 2094648192000, lo := 854768, hi := 1709533, k := 8943361510265, N0 := 58438219904533855049861492352950809735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2423314115883634876627057530704989, 1)], hprime := hprime_13488, heq := rfl },
  { C := 3380195, D := 1824768, P := 2261531494627, Q := 2094629671680, lo := 854796, hi := 1709590, k := 8942983628215, N0 := 58437186521114139844281391365888358985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (18333814888163, 1), (1235280007179816179, 1)], hprime := hprime_13489, heq := rfl },
  { C := 3380195, D := 1824768, P := 2261431514897, Q := 2094537070080, lo := 854939, hi := 1709876, k := 8941094217965, N0 := 58432019741069370705680674462952937235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (76961, 1), (11038345441, 1), (2852258932141216289, 1)], hprime := hprime_13490, heq := rfl },
  { C := 3380195, D := 1824768, P := 2261371527059, Q := 2094481509120, lo := 855025, hi := 1710047, k := 8939960571815, N0 := 58428919782685554733960074747093149785, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (883, 1), (77797, 1), (219074163110155506371069, 1)], hprime := hprime_13491, heq := rfl },
  { C := 3380195, D := 1824768, P := 2261231555437, Q := 2094351866880, lo := 855225, hi := 1710447, k := 8937315397465, N0 := 58421686866248866874978180818966253735, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (20358222894237125982460855745131, 1)], hprime := hprime_13492, heq := rfl },
  { C := 3380195, D := 1824768, P := 1826499693451, Q := 1691701589760, lo := 8553730, hi := 17107457, k := 721781748415, N0 := 38117355983181034571661767401779006785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337693591, 1), (16373686001, 1), (285868449308749, 1)], hprime := hprime_13493, heq := rfl },
  { C := 3380195, D := 1824768, P := 2260951612193, Q := 2094092582400, lo := 855626, hi := 1711249, k := 8932025048765, N0 := 58407222376502798672152315680005415235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (398616929, 1), (868011558121855980185063, 1)], hprime := hprime_13494, heq := rfl },
  { C := 3380195, D := 1824768, P := 2260871628409, Q := 2094018501120, lo := 855740, hi := 1711478, k := 8930513520565, N0 := 58403089994075915719950131203721001035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (84391, 1), (296983, 1), (1463857, 1), (3990919, 1), (16540524191, 1)], hprime := hprime_13495, heq := rfl },
  { C := 3380195, D := 1824768, P := 2260831636517, Q := 2093981460480, lo := 855798, hi := 1711592, k := 8929757756465, N0 := 58401023857683996999568954178529526735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1327787847884479, 1), (58835955567999061, 1)], hprime := hprime_13496, heq := rfl },
  { C := 3380195, D := 1824768, P := 2260771648679, Q := 2093925899520, lo := 855884, hi := 1711764, k := 8928624110315, N0 := 58397924721623022363647082656930731285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (75437, 1), (32101530503716678448217162707, 1)], hprime := hprime_13497, heq := rfl },
  { C := 3380195, D := 1824768, P := 2260571689219, Q := 2093740696320, lo := 856170, hi := 1712337, k := 8924845289815, N0 := 58387594861986270097539925725234351785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6977, 1), (98641, 1), (3518091497448769379305987, 1)], hprime := hprime_13498, heq := rfl },
  { C := 3380195, D := 1824768, P := 2260531697327, Q := 2093703655680, lo := 856228, hi := 1712452, k := 8924089525715, N0 := 58385528999701965155758324764796541485, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (107343869, 1), (4217867051, 1), (15590272354567, 1)], hprime := hprime_13499, heq := rfl },
  { C := 3380195, D := 1824768, P := 2260411721651, Q := 2093592533760, lo := 856400, hi := 1712796, k := 8921822233415, N0 := 58379331632135141353293182735286041785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (186220933769709696656384257277743, 1)], hprime := hprime_13500, heq := rfl },
  { C := 3380195, D := 1824768, P := 1826439705613, Q := 1691646028800, lo := 8566904, hi := 17133806, k := 720648102265, N0 := 38114852236267948431879066131613785735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (39929, 1), (138521078893, 1), (285760814487426937, 1)], hprime := hprime_13501, heq := rfl },
  { C := 3380195, D := 1824768, P := 2260171770299, Q := 2093370289920, lo := 856744, hi := 1713485, k := 8917287648815, N0 := 58366937883788903351321372509378232785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (127387273445854629355656279689161, 1)], hprime := hprime_13502, heq := rfl },
  { C := 3380195, D := 1824768, P := 2259811843271, Q := 2093036924160, lo := 857262, hi := 1714520, k := 8910485771915, N0 := 58348349728238070355759841753299495285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (10861, 1), (231090427, 1), (1979523132063013231, 1)], hprime := hprime_13503, heq := rfl },
  { C := 3380195, D := 1824768, P := 2259671871649, Q := 2092907281920, lo := 857463, hi := 1714923, k := 8907840597565, N0 := 58341121800559953267290232203689284035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (1789, 1), (8097681623928475193041653043, 1)], hprime := hprime_13504, heq := rfl },
  { C := 3380195, D := 1824768, P := 2259611883811, Q := 2092851720960, lo := 857550, hi := 1715096, k := 8906706951415, N0 := 58338024254323138547245901857661739785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2419159206067722933744387387835859, 1)], hprime := hprime_13505, heq := rfl },
  { C := 3380195, D := 1824768, P := 2259551895973, Q := 2092796160000, lo := 857636, hi := 1715269, k := 8905573305265, N0 := 58334926790318607960781444331060294735, pe := [(5, 1), (7, 3), (13, 1), (29, 2), (53, 1), (2042627, 1), (28738245260304648725023, 1)], hprime := hprime_13506, heq := rfl },
  { C := 3380195, D := 1824768, P := 2259431920297, Q := 2092685038080, lo := 857809, hi := 1715615, k := 8903306012965, N0 := 58328732109006399188592147736135702235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (7109, 1), (221891, 1), (3283448340724936788493, 1)], hprime := hprime_13507, heq := rfl },
  { C := 3380195, D := 1824768, P := 2259371932459, Q := 2092629477120, lo := 857895, hi := 1715787, k := 8902172366815, N0 := 58325634891698721002867308667812554785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1250461, 1), (149194753451, 1), (997252546500313, 1)], hprime := hprime_13508, heq := rfl },
  { C := 3380195, D := 1824768, P := 2259311944621, Q := 2092573916160, lo := 857982, hi := 1715960, k := 8901038720665, N0 := 58322537756623326950722342418915506535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (9195882176835383519672031342043, 1)], hprime := hprime_13509, heq := rfl },
  { C := 3380195, D := 1824768, P := 2259151977053, Q := 2092425753600, lo := 858212, hi := 1716422, k := 8898015664265, N0 := 58314279131780109686948477316828751735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (3966045952194617, 1), (9995397461191097, 1)], hprime := hprime_13510, heq := rfl },
  { C := 3380195, D := 1824768, P := 2259032001377, Q := 2092314631680, lo := 858386, hi := 1716768, k := 8895748371965, N0 := 58308085546898356029157484980918815235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1699, 1), (12853, 1), (2434727, 1), (57184637, 1), (41856256927, 1)], hprime := hprime_13511, heq := rfl },
  { C := 3380195, D := 1824768, P := 2258972013539, Q := 2092259070720, lo := 858472, hi := 1716941, k := 8894614725815, N0 := 58304988877805905400631798042102995785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (587, 1), (4581636791584881181806832243, 1)], hprime := hprime_13512, heq := rfl },
  { C := 3380195, D := 1824768, P := 2258952017593, Q := 2092240550400, lo := 858501, hi := 1716999, k := 8894236843765, N0 := 58303956673048929443029874133481300235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (39113, 1), (540079, 1), (114454360497130400022607, 1)], hprime := hprime_13513, heq := rfl },
  { C := 3380195, D := 1824768, P := 2258852037863, Q := 2092147948800, lo := 858645, hi := 1717288, k := 8892347433515, N0 := 58298795786317856544320042622749654485, pe := [(5, 1), (7, 2), (13, 2), (17, 1), (53, 1), (94331, 1), (186487999, 1), (88833480211968673, 1)], hprime := hprime_13514, heq := rfl },
  { C := 3380195, D := 1824768, P := 2258732062187, Q := 2092036826880, lo := 858819, hi := 1717635, k := 8890080141215, N0 := 58292603023758944222327778481100709985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (241, 1), (439, 1), (1079887, 1), (254910787378755429041, 1)], hprime := hprime_13515, heq := rfl },
  { C := 3380195, D := 1824768, P := 2258432122997, Q := 2091759022080, lo := 859253, hi := 1718502, k := 8884411910465, N0 := 58277122556426635754994892466935084735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (345233390932890825242113044441427, 1)], hprime := hprime_13516, heq := rfl },
  { C := 3380195, D := 1824768, P := 2258252159483, Q := 2091592339200, lo := 859513, hi := 1719023, k := 8881010972015, N0 := 58267835262814660277553634691548899985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (263, 1), (159541589, 1), (4703866801, 1), (394907376967, 1)], hprime := hprime_13517, heq := rfl },
  { C := 3380195, D := 1824768, P := 2258132183807, Q := 2091481217280, lo := 859687, hi := 1719371, k := 8878743679715, N0 := 58261644144901430627158826938421939485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (4651, 1), (17912290855414351600712579441, 1)], hprime := hprime_13518, heq := rfl },
  { C := 3380195, D := 1824768, P := 2257932224347, Q := 2091296014080, lo := 859977, hi := 1719951, k := 8874964859215, N0 := 58251326345999684619433016855886775985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (3701, 1), (10699651490529446609447883499, 1)], hprime := hprime_13519, heq := rfl },
  { C := 3380195, D := 1824768, P := 2257832244617, Q := 2091203412480, lo := 860122, hi := 1720241, k := 8873075448965, N0 := 58246167789183328838819581895561274235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (53, 1), (109, 1), (353, 1), (126173, 1), (222863, 1), (3202887669934919, 1)], hprime := hprime_13520, heq := rfl },
  { C := 3380195, D := 1824768, P := 2257752260833, Q := 2091129331200, lo := 860238, hi := 1720473, k := 8871563920765, N0 := 58242041108194812481488579566153071235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1879, 1), (7086098765197, 1), (181390834579869203, 1)], hprime := hprime_13521, heq := rfl },
  { C := 3380195, D := 1824768, P := 2257632285157, Q := 2091018209280, lo := 860412, hi := 1720821, k := 8869296628465, N0 := 58235851360819651724091652136794430735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (21517, 1), (3620426615405643313489555607, 1)], hprime := hprime_13522, heq := rfl },
  { C := 3380195, D := 1824768, P := 2257352341913, Q := 2090758924800, lo := 860819, hi := 1721635, k := 8864006279765, N0 := 58221409896113140923630176437141368235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (285809655675671, 1), (8447312390895927359, 1)], hprime := hprime_13523, heq := rfl },
  { C := 3380195, D := 1824768, P := 2257332345967, Q := 2090740404480, lo := 860848, hi := 1721693, k := 8863628397715, N0 := 58220378431446722168247107903354565485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (397, 1), (64171, 1), (1703213951, 1), (492391780521119, 1)], hprime := hprime_13524, heq := rfl },
  { C := 3380195, D := 1824768, P := 2257232366237, Q := 2090647802880, lo := 860993, hi := 1721984, k := 8861738987465, N0 := 58215221245168435280631553266797383735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (27589717, 1), (131182591590233923774651, 1)], hprime := hprime_13525, heq := rfl },
  { C := 3380195, D := 1824768, P := 2257212370291, Q := 2090629282560, lo := 861022, hi := 1722042, k := 8861361105415, N0 := 58214189835323539280968399945961313785, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (227, 1), (1783, 1), (5621146562137, 1), (20019978769859, 1)], hprime := hprime_13526, heq := rfl },
  { C := 3380195, D := 1824768, P := 2257052402723, Q := 2090481120000, lo := 861255, hi := 1722508, k := 8858338049015, N0 := 58205938885493507817982664656977150985, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (74164763, 1), (15613149389, 1), (48475628526439, 1)], hprime := hprime_13527, heq := rfl },
  { C := 3380195, D := 1824768, P := 2257032406777, Q := 2090462599680, lo := 861284, hi := 1722566, k := 8857960166965, N0 := 58204907557880895951899384155567180235, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (26523506894792533010050004969579, 1)], hprime := hprime_13528, heq := rfl },
  { C := 3380195, D := 1824768, P := 2256872439209, Q := 2090314437120, lo := 861517, hi := 1723032, k := 8854937110565, N0 := 58196657265909137557552631421991811035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1493, 1), (22501, 1), (71837158643188868465620913, 1)], hprime := hprime_13529, heq := rfl },
  { C := 3380195, D := 1824768, P := 1826219750207, Q := 1691442305280, lo := 8615567, hi := 17231132, k := 716491399715, N0 := 38105672534462841284414740040542379485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11088997, 1), (19566683999, 1), (7282707500837213, 1)], hprime := hprime_13530, heq := rfl },
  { C := 3380195, D := 1824768, P := 2256752463533, Q := 2090203315200, lo := 861692, hi := 1723381, k := 8852669818265, N0 := 58190469930680978051831973362465413735, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (641, 1), (1091, 1), (25943596259470530886912243, 1)], hprime := hprime_13531, heq := rfl },
  { C := 3380195, D := 1824768, P := 1826199754261, Q := 1691423784960, lo := 8620019, hi := 17240036, k := 716113517665, N0 := 38104838070938445208546989245213893535, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (593, 1), (58863129330253, 1), (208609979420113, 1)], hprime := hprime_13532, heq := rfl },
  { C := 3380195, D := 1824768, P := 2256512512181, Q := 2089981071360, lo := 862042, hi := 1724081, k := 8848135233665, N0 := 58178096247012068643349131076525809535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (219816913, 1), (89242805833, 1), (9460074714817, 1)], hprime := hprime_13533, heq := rfl },
  { C := 3380195, D := 1824768, P := 2256432528397, Q := 2089906990080, lo := 862159, hi := 1724315, k := 8846623705465, N0 := 58173971978170553537694398116949849735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2412356291858617190035015472400989, 1)], hprime := hprime_13534, heq := rfl },
  { C := 3380195, D := 1824768, P := 2256372540559, Q := 2089851429120, lo := 862246, hi := 1724490, k := 8845490059315, N0 := 58170878872477082030963200019931662285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (467, 1), (7573, 1), (35898799110527585983880971, 1)], hprime := hprime_13535, heq := rfl },
  { C := 3380195, D := 1824768, P := 2256252564883, Q := 2089740307200, lo := 862422, hi := 1724840, k := 8843222767015, N0 := 58164692907786991418240422284173584985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (16505141, 1), (11241119952977423401138483, 1)], hprime := hprime_13536, heq := rfl },
  { C := 3380195, D := 1824768, P := 1826159762369, Q := 1691386744320, lo := 8628937, hi := 17257872, k := 715357753565, N0 := 38103169171300414434671445261032288035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (571, 1), (1802407, 1), (22914482645149286363191, 1)], hprime := hprime_13537, heq := rfl },
  { C := 3380195, D := 1824768, P := 2255912633801, Q := 2089425461760, lo := 862919, hi := 1725834, k := 8836798772165, N0 := 58147167794099684472733122721503743035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (73867, 1), (176933, 1), (581639, 1), (45313795290931903, 1)], hprime := hprime_13538, heq := rfl },
  { C := 3380195, D := 1824768, P := 2255832650017, Q := 2089351380480, lo := 863036, hi := 1726068, k := 8835287243965, N0 := 58143044621688624481476694020942439235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (397, 1), (3708288439, 1), (12501876192122768593, 1)], hprime := hprime_13539, heq := rfl },
  { C := 3380195, D := 1824768, P := 2255732670287, Q := 2089258778880, lo := 863182, hi := 1726361, k := 8833397833715, N0 := 58137890861755509826355840193806057485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (1131721, 1), (97190101, 1), (388876811, 1), (4335659813, 1)], hprime := hprime_13540, heq := rfl },
  { C := 3380195, D := 1824768, P := 2255672682449, Q := 2089203217920, lo := 863270, hi := 1726537, k := 8832264187565, N0 := 58134798715438686544723158323425694035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1301, 1), (27329, 1), (19548257, 1), (3468485071429974653, 1)], hprime := hprime_13541, heq := rfl },
  { C := 3380195, D := 1824768, P := 2255652686503, Q := 2089184697600, lo := 863299, hi := 1726595, k := 8831886305515, N0 := 58133768018273586369418902770949150485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (8867, 1), (84631, 1), (29471926678109678600023, 1)], hprime := hprime_13542, heq := rfl },
  { C := 3380195, D := 1824768, P := 2255552706773, Q := 2089092096000, lo := 863446, hi := 1726888, k := 8829996895265, N0 := 58128614669501892382197413040943264735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (295433, 1), (2155561433021, 1), (56494802496619, 1)], hprime := hprime_13543, heq := rfl },
  { C := 3380195, D := 1824768, P := 2255372743259, Q := 2088925413120, lo := 863709, hi := 1727416, k := 8826595956815, N0 := 58119339217338832140257841262915364785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (13610142141521, 1), (4319036597728506019, 1)], hprime := hprime_13544, heq := rfl },
  { C := 3380195, D := 1824768, P := 2255352747313, Q := 2088906892800, lo := 863739, hi := 1727474, k := 8826218074765, N0 := 58118308657227538854253373742815653235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2531, 1), (10273057, 1), (13241458320602752523581, 1)], hprime := hprime_13545, heq := rfl },
  { C := 3380195, D := 1824768, P := 2255232771637, Q := 2088795770880, lo := 863915, hi := 1727826, k := 8823950782465, N0 := 58112125488435108783246271867544948735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (443591, 1), (9859279283552187152103029, 1)], hprime := hprime_13546, heq := rfl },
  { C := 3380195, D := 1824768, P := 2254832852717, Q := 2088425364480, lo := 864502, hi := 1729001, k := 8816393141465, N0 := 58091517301392994627752258177841021735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4423, 1), (303917, 1), (270590491, 1), (6622790087693669, 1)], hprime := hprime_13547, heq := rfl },
  { C := 3380195, D := 1824768, P := 2254812856771, Q := 2088406844160, lo := 864531, hi := 1729059, k := 8816015259415, N0 := 58090486987978553742487409116019607785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12343, 1), (408508757263, 1), (477744450577904651, 1)], hprime := hprime_13548, heq := rfl },
  { C := 3380195, D := 1824768, P := 2254772864879, Q := 2088369803520, lo := 864590, hi := 1729177, k := 8815259495315, N0 := 58088426388560433349817668598852146285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (401452669, 1), (209511857689, 1), (1684653027347, 1)], hprime := hprime_13549, heq := rfl },
  { C := 3380195, D := 1824768, P := 2254632893257, Q := 2088240161280, lo := 864796, hi := 1729589, k := 8812614320965, N0 := 58081214578410006443003131656757378235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (43679701904089, 1), (1778717851414623071, 1)], hprime := hprime_13550, heq := rfl },
  { C := 3380195, D := 1824768, P := 2254572905419, Q := 2088184600320, lo := 864884, hi := 1729765, k := 8811480674815, N0 := 58078123939685058943668118142522166785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5727330955505767, 1), (420506809780684877, 1)], hprime := hprime_13551, heq := rfl },
  { C := 3380195, D := 1824768, P := 2254532913527, Q := 2088147559680, lo := 864943, hi := 1729883, k := 8810724910715, N0 := 58076063559553029573878038477157636485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (686088079, 1), (113231781025174877139511, 1)], hprime := hprime_13552, heq := rfl },
  { C := 3380195, D := 1824768, P := 2254472925689, Q := 2088091998720, lo := 865031, hi := 1730059, k := 8809591264565, N0 := 58072973057881888963842812995299257035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (43, 1), (53, 1), (22871, 1), (37511, 1), (7506547, 1), (19899991799957, 1)], hprime := hprime_13553, heq := rfl },
  { C := 3380195, D := 1824768, P := 2254332954067, Q := 2087962356480, lo := 865237, hi := 1730472, k := 8806946090215, N0 := 58065762207108110282126792279842312985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (853033, 1), (97335000329725525060773127, 1)], hprime := hprime_13554, heq := rfl },
  { C := 3380195, D := 1824768, P := 2254152990553, Q := 2087795673600, lo := 865502, hi := 1731002, k := 8803545151765, N0 := 58056491771114382188559462486806464235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3263240429, 1), (102676203559, 1), (7185295729099, 1)], hprime := hprime_13555, heq := rfl },
  { C := 3380195, D := 1824768, P := 2254112998661, Q := 2087758632960, lo := 865561, hi := 1731120, k := 8802789387665, N0 := 58054431774733012108808789312097063535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (147997, 1), (223061, 1), (72924180186953839050677, 1)], hprime := hprime_13556, heq := rfl },
  { C := 3380195, D := 1824768, P := 1826039786693, Q := 1691275622400, lo := 8655805, hi := 17311606, k := 713090461265, N0 := 38098162691672413135924474160290402735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (277, 1), (8933, 1), (20327, 1), (2416145162665004322679, 1)], hprime := hprime_13557, heq := rfl },
  { C := 3380195, D := 1824768, P := 2253853051363, Q := 2087517868800, lo := 865945, hi := 1731887, k := 8797876921015, N0 := 58041042689103851370878035886935366985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (98453, 1), (24446629199919668476337456263, 1)], hprime := hprime_13558, heq := rfl },
  { C := 3380195, D := 1824768, P := 2253813059471, Q := 2087480828160, lo := 866004, hi := 1732005, k := 8797121156915, N0 := 58038982966830095069726938776979630285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2251, 1), (4104271, 1), (37215423313179951414997, 1)], hprime := hprime_13559, heq := rfl },
  { C := 3380195, D := 1824768, P := 1826019790747, Q := 1691257102080, lo := 8660299, hi := 17320595, k := 712712579215, N0 := 38097328310380301193636596184388015985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (17750772077792180816004117062851, 1)], hprime := hprime_13560, heq := rfl },
  { C := 3380195, D := 1824768, P := 2253373148659, Q := 2087073381120, lo := 866654, hi := 1733305, k := 8788807751815, N0 := 58016328433965777008741139937298769785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7213, 1), (1905773, 1), (175015241958449327821291, 1)], hprime := hprime_13561, heq := rfl },
  { C := 3380195, D := 1824768, P := 2253273168929, Q := 2086980779520, lo := 866802, hi := 1733600, k := 8786918341565, N0 := 58011180293238744814911595437612500035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (4817, 1), (8971, 1), (1483733, 1), (120639849683294849, 1)], hprime := hprime_13562, heq := rfl },
  { C := 3380195, D := 1824768, P := 2253253172983, Q := 2086962259200, lo := 866831, hi := 1733660, k := 8786540459515, N0 := 58010150692504099754005644144150612485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (151279, 1), (154213, 1), (368882431, 1), (39932921570621, 1)], hprime := hprime_13563, heq := rfl },
  { C := 3380195, D := 1824768, P := 2253073209469, Q := 2086795576320, lo := 867098, hi := 1734192, k := 8783139521065, N0 := 58000884697053714873751446600124120535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (131, 1), (193, 1), (593, 1), (1663, 1), (3001, 1), (268171, 1), (2614747, 1), (2696593, 1)], hprime := hprime_13564, heq := rfl },
  { C := 3380195, D := 1824768, P := 2253033217577, Q := 2086758535680, lo := 867157, hi := 1734311, k := 8782383756965, N0 := 57998825687459754396959247258527910235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (230006963, 1), (10456610965429987099445603, 1)], hprime := hprime_13565, heq := rfl },
  { C := 3380195, D := 1824768, P := 2253013221631, Q := 2086740015360, lo := 867187, hi := 1734370, k := 8782005874915, N0 := 57997796196368154847493126390967488285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5261827, 1), (457075202307006560848718117, 1)], hprime := hprime_13566, heq := rfl },
  { C := 3380195, D := 1824768, P := 2252973229739, Q := 2086702974720, lo := 867246, hi := 1734489, k := 8781250110815, N0 := 57995737241595717126420842262322010785, pe := [(5, 1), (7, 2), (13, 1), (53, 2), (89, 1), (107, 1), (1621, 1), (419931156976374508045463, 1)], hprime := hprime_13567, heq := rfl },
  { C := 3380195, D := 1824768, P := 2252953233793, Q := 2086684454400, lo := 867275, hi := 1734548, k := 8780872228765, N0 := 57994707777914878954814679001236955235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (24164081, 1), (1535674201, 1), (3410971778065651, 1)], hprime := hprime_13568, heq := rfl },
  { C := 3380195, D := 1824768, P := 2252613302711, Q := 2086369608960, lo := 867779, hi := 1735556, k := 8774448233915, N0 := 57977208293289460308367741493034697285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (140717, 1), (1769553299, 1), (742705200852599221, 1)], hprime := hprime_13569, heq := rfl },
  { C := 3380195, D := 1824768, P := 2252533318927, Q := 2086295527680, lo := 867898, hi := 1735793, k := 8772936705715, N0 := 57973091151245903446301986217054001485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (277, 1), (337, 1), (10781, 1), (2388748765008129349405231, 1)], hprime := hprime_13570, heq := rfl },
  { C := 3380195, D := 1824768, P := 2252433339197, Q := 2086202926080, lo := 868047, hi := 1736090, k := 8771047295465, N0 := 57967944929272167702669474170643379735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (39406766708206352554303983420049, 1)], hprime := hprime_13571, heq := rfl },
  { C := 3380195, D := 1824768, P := 2252413343251, Q := 2086184405760, lo := 868076, hi := 1736149, k := 8770669413415, N0 := 57966915712288181931802929367836621785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (16699, 1), (20563849757177014898068368863, 1)], hprime := hprime_13572, heq := rfl },
  { C := 3380195, D := 1824768, P := 2252173391899, Q := 2085962161920, lo := 868433, hi := 1736862, k := 8766134828815, N0 := 57954565821160148505763289502515052785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (238365462491899, 1), (438358290828314167, 1)], hprime := hprime_13573, heq := rfl },
  { C := 3380195, D := 1824768, P := 2252113404061, Q := 2085906600960, lo := 868522, hi := 1737041, k := 8765001182665, N0 := 57951478553958850483203061584749908535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (102736181, 1), (156988401906966474667061, 1)], hprime := hprime_13574, heq := rfl },
  { C := 3380195, D := 1824768, P := 1825899815071, Q := 1691145980160, lo := 8687366, hi := 17374730, k := 710445286915, N0 := 38092322214502959184929031574301260285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (24091, 1), (25147, 1), (16585601, 1), (798016248382811, 1)], hprime := hprime_13575, heq := rfl },
  { C := 3380195, D := 1824768, P := 2251953436493, Q := 2085758438400, lo := 868760, hi := 1737517, k := 8761978126265, N0 := 57943246243446555964988498699014897735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4051, 1), (4328106290699, 1), (137042538768864461, 1)], hprime := hprime_13576, heq := rfl },
  { C := 3380195, D := 1824768, P := 2251813464871, Q := 2085628796160, lo := 868968, hi := 1737933, k := 8759332951915, N0 := 57936043451436622374100014287315675285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (20294849693809, 1), (6230488901706448829, 1)], hprime := hprime_13577, heq := rfl },
  { C := 3380195, D := 1824768, P := 2251773472979, Q := 2085591755520, lo := 869028, hi := 1738052, k := 8758577187815, N0 := 57933985593094639767426034417684853785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (73819, 1), (181789, 1), (6853001, 1), (26123393195346149, 1)], hprime := hprime_13578, heq := rfl },
  { C := 3380195, D := 1824768, P := 2251753477033, Q := 2085573235200, lo := 869058, hi := 1738112, k := 8758199305765, N0 := 57932956677629029153019023286107126235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1035169969, 1), (80025567998132127652189, 1)], hprime := hprime_13579, heq := rfl },
  { C := 3380195, D := 1824768, P := 2251713485141, Q := 2085536194560, lo := 869117, hi := 1738231, k := 8757443541665, N0 := 57930898874108569302064958629427037535, pe := [(5, 1), (7, 3), (13, 1), (17, 1), (23, 1), (53, 1), (6761, 1), (236891, 1), (78287183028975284401, 1)], hprime := hprime_13580, heq := rfl },
  { C := 3380195, D := 1824768, P := 2251213586491, Q := 2085073186560, lo := 869862, hi := 1739722, k := 8747996490415, N0 := 57905179413813476174384381149404648785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (557, 1), (100043, 1), (1481061359, 1), (476963732541991, 1)], hprime := hprime_13581, heq := rfl },
  { C := 3380195, D := 1824768, P := 2251173594599, Q := 2085036145920, lo := 869922, hi := 1739841, k := 8747240726315, N0 := 57903122103686721124909553409281155285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (139177, 1), (594907228892959722436456523, 1)], hprime := hprime_13582, heq := rfl },
  { C := 3380195, D := 1824768, P := 2251153598653, Q := 2085017625600, lo := 869952, hi := 1739901, k := 8746862844265, N0 := 57902093462328724289102118342457091735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (417737, 1), (6451087, 1), (127283795566483527133, 1)], hprime := hprime_13583, heq := rfl },
  { C := 3380195, D := 1824768, P := 2251113606761, Q := 2084980584960, lo := 870012, hi := 1740021, k := 8746107080165, N0 := 57900036207023491995347205815284331035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (852967410103, 1), (2814875110322910561103, 1)], hprime := hprime_13584, heq := rfl },
  { C := 3380195, D := 1824768, P := 2251033622977, Q := 2084906503680, lo := 870131, hi := 1740259, k := 8744595551965, N0 := 57895921806056072919277211186840275235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (43, 1), (53, 1), (241, 1), (13627816818750631349088428659, 1)], hprime := hprime_13585, heq := rfl },
  { C := 3380195, D := 1824768, P := 2250973635139, Q := 2084850942720, lo := 870221, hi := 1740439, k := 8743461905815, N0 := 57892836101268173434734566838171015785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2339, 1), (4523, 1), (9468691447, 1), (23965736790794501, 1)], hprime := hprime_13586, heq := rfl },
  { C := 3380195, D := 1824768, P := 2250873655409, Q := 2084758341120, lo := 870370, hi := 1740738, k := 8741572495565, N0 := 57887693442693416812896543633558026035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (571, 1), (600571654561918918069918223797, 1)], hprime := hprime_13587, heq := rfl },
  { C := 3380195, D := 1824768, P := 2250733683787, Q := 2084628698880, lo := 870580, hi := 1741156, k := 8738927321215, N0 := 57880494104439416832362717637754969985, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (4003, 1), (11213729, 1), (1091222311422107144953, 1)], hprime := hprime_13588, heq := rfl },
  { C := 3380195, D := 1824768, P := 2250633704057, Q := 2084536097280, lo := 870729, hi := 1741455, k := 8737037910965, N0 := 57875351994079887767723846562649308235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (42819223, 1), (191058821, 1), (293359734152088083, 1)], hprime := hprime_13589, heq := rfl },
  { C := 3380195, D := 1824768, P := 1825799835341, Q := 1691053378560, lo := 8710055, hi := 17420107, k := 708555876665, N0 := 38088150719203820141389005791919822535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2115886237589827, 1), (25740223236911723, 1)], hprime := hprime_13590, heq := rfl },
  { C := 3380195, D := 1824768, P := 2250433744597, Q := 2084350894080, lo := 871029, hi := 1742054, k := 8733259090465, N0 := 57865068458629864084945044574322144735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (8191, 1), (10663, 1), (331005170285014774535551, 1)], hprime := hprime_13591, heq := rfl },
  { C := 3380195, D := 1824768, P := 2250333764867, Q := 2084258292480, lo := 871178, hi := 1742354, k := 8731369680215, N0 := 57859927033539369466805113661100642985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2089, 1), (15579790036303, 1), (3205256125574579, 1)], hprime := hprime_13592, heq := rfl },
  { C := 3380195, D := 1824768, P := 2250313768921, Q := 2084239772160, lo := 871208, hi := 1742414, k := 8730991798165, N0 := 57858898775932031921037085084931709035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (342755835288836420254359083468687, 1)], hprime := hprime_13593, heq := rfl },
  { C := 3380195, D := 1824768, P := 2250213789191, Q := 2084147170560, lo := 871358, hi := 1742713, k := 8729102387915, N0 := 57853757624949151081496730236463871285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12113, 1), (80907305897399, 1), (2447962994323057, 1)], hprime := hprime_13594, heq := rfl },
  { C := 3380195, D := 1824768, P := 2250153801353, Q := 2084091609600, lo := 871448, hi := 1742893, k := 8727968741765, N0 := 57850673044002468089212347753284634235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (8537187696263008447690573379969, 1)], hprime := hprime_13595, heq := rfl },
  { C := 3380195, D := 1824768, P := 2249913850001, Q := 2083869365760, lo := 871808, hi := 1743613, k := 8723434157165, N0 := 57838335542538577455873546014828678035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (28201, 1), (178850849987, 1), (25027611346581953, 1)], hprime := hprime_13596, heq := rfl },
  { C := 3380195, D := 1824768, P := 2249773878379, Q := 2083739723520, lo := 872018, hi := 1744034, k := 8720788982815, N0 := 57831139274289851795654971944266658785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (273577973, 1), (72458721679, 1), (120976965389377, 1)], hprime := hprime_13597, heq := rfl },
  { C := 3380195, D := 1824768, P := 2249473939189, Q := 2083461918720, lo := 872469, hi := 1744935, k := 8715120752065, N0 := 57815720207063029734627124434921769535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (17446547, 1), (198991682251, 1), (98654346811171, 1)], hprime := hprime_13598, heq := rfl },
  { C := 3380195, D := 1824768, P := 2249313971621, Q := 2083313756160, lo := 872710, hi := 1745417, k := 8712097695665, N0 := 57807497545138740223117639028515731535, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (113, 1), (1011725910361, 1), (487626311797410791, 1)], hprime := hprime_13599, heq := rfl }]
