-- fac_part_25.lean (t387): gap-table entries 10000..10399 (400 entries).
-- hprime_10000.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_10000 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (224579, 1), (14942127799621944282463120321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP224579
  · exact FacP27.primeP14942127799621944282463120321

private theorem hprime_10001 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3355536840182037282805485537974309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3355536840182037282805485537974309

private theorem hprime_10002 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (109, 1), (2039, 1), (27611, 1), (88138733, 1), (101690591539723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP109
  · exact FacP0.primeP2039
  · exact FacP1.primeP27611
  · exact FacP9.primeP88138733
  · exact FacP17.primeP101690591539723

private theorem hprime_10003 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (17, 1), (19, 1), (53, 2), (16519, 1), (28817, 1), (4524091571443051327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP16519
  · exact FacP2.primeP28817
  · exact FacP22.primeP4524091571443051327

private theorem hprime_10004 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (115673393142467641109766646246721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP115673393142467641109766646246721

private theorem hprime_10005 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (20682119, 1), (594451954131227906265727181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP20682119
  · exact FacP27.primeP594451954131227906265727181

private theorem hprime_10006 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5639, 1), (613892367097, 1), (968971570430263483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5639
  · exact FacP15.primeP613892367097
  · exact FacP21.primeP968971570430263483

private theorem hprime_10007 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2089, 1), (1605564499013762462574242096081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2089
  · exact FacP28.primeP1605564499013762462574242096081

private theorem hprime_10008 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (29, 1), (53, 1), (991, 1), (2593, 1), (7457, 1), (112694753, 1), (332643260297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP991
  · exact FacP0.primeP2593
  · exact FacP0.primeP7457
  · exact FacP10.primeP112694753
  · exact FacP15.primeP332643260297

private theorem hprime_10009 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (54976565973970032763646582167499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP54976565973970032763646582167499

private theorem hprime_10010 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (5570766598711, 1), (3604594573013665057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP16.primeP5570766598711
  · exact FacP21.primeP3604594573013665057

private theorem hprime_10011 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2957, 1), (47026203373, 1), (24114794168256490949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2957
  · exact FacP14.primeP47026203373
  · exact FacP22.primeP24114794168256490949

private theorem hprime_10012 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (149, 1), (88789, 1), (474448193, 1), (10902470132685367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP3.primeP88789
  · exact FacP11.primeP474448193
  · exact FacP19.primeP10902470132685367

private theorem hprime_10013 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (184913, 1), (18133483535904150995699888053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP184913
  · exact FacP27.primeP18133483535904150995699888053

private theorem hprime_10014 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (21353900515258036322781610028227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP29.primeP21353900515258036322781610028227

private theorem hprime_10015 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (115600385256541401617355693270221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP115600385256541401617355693270221

private theorem hprime_10016 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2963, 1), (144593, 1), (460280852180075858387413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP2963
  · exact FacP3.primeP144593
  · exact FacP25.primeP460280852180075858387413

private theorem hprime_10017 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 2), (83, 1), (2503, 1), (19391, 1), (506478458806085652707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP2503
  · exact FacP1.primeP19391
  · exact FacP23.primeP506478458806085652707

private theorem hprime_10018 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1253047, 1), (2674924701720296242899919687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1253047
  · exact FacP27.primeP2674924701720296242899919687

private theorem hprime_10019 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (229, 1), (4677889, 1), (446980891676407307593277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP7.primeP4677889
  · exact FacP25.primeP446980891676407307593277

private theorem hprime_10020 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (521, 1), (494855334609586416910861304183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP28.primeP494855334609586416910861304183

private theorem hprime_10021 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (141833, 1), (16944293, 1), (31511651, 1), (1079338983491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP3.primeP141833
  · exact FacP8.primeP16944293
  · exact FacP9.primeP31511651
  · exact FacP15.primeP1079338983491

private theorem hprime_10022 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (503, 1), (1487, 1), (147211, 1), (284440238089213234447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP503
  · exact FacP0.primeP1487
  · exact FacP3.primeP147211
  · exact FacP23.primeP284440238089213234447

private theorem hprime_10023 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6763, 1), (173452109, 1), (2856424887661515774977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6763
  · exact FacP10.primeP173452109
  · exact FacP24.primeP2856424887661515774977

private theorem hprime_10024 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (6053, 1), (9173, 1), (123892735991648989238963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP0.primeP6053
  · exact FacP0.primeP9173
  · exact FacP25.primeP123892735991648989238963

private theorem hprime_10025 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5527, 1), (67189, 1), (1288718689774146618066229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5527
  · exact FacP3.primeP67189
  · exact FacP25.primeP1288718689774146618066229

private theorem hprime_10026 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (85933820593, 1), (38972844754630571861173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP85933820593
  · exact FacP24.primeP38972844754630571861173

private theorem hprime_10027 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557815060251461, 1), (6002580553500096899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP557815060251461
  · exact FacP22.primeP6002580553500096899

private theorem hprime_10028 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (193, 1), (42811786169, 1), (3585939830615454479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP193
  · exact FacP14.primeP42811786169
  · exact FacP21.primeP3585939830615454479

private theorem hprime_10029 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2297, 1), (296923516202347, 1), (701238576382193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2297
  · exact FacP18.primeP296923516202347
  · exact FacP18.primeP701238576382193

private theorem hprime_10030 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (111103, 1), (740864669, 1), (1312008146230930567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP3.primeP111103
  · exact FacP11.primeP740864669
  · exact FacP21.primeP1312008146230930567

private theorem hprime_10031 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (14221, 1), (2742136717, 1), (2769167915597556367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP14221
  · exact FacP12.primeP2742136717
  · exact FacP21.primeP2769167915597556367

private theorem hprime_10032 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (263, 1), (25815575860382536665016391401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP28.primeP25815575860382536665016391401

private theorem hprime_10033 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (257466974039414728081568589424553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP257466974039414728081568589424553

private theorem hprime_10034 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (419, 1), (6947, 1), (194483, 1), (2525801779, 1), (334381264277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP0.primeP6947
  · exact FacP4.primeP194483
  · exact FacP12.primeP2525801779
  · exact FacP15.primeP334381264277

private theorem hprime_10035 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (184776817, 1), (79784707667359891869821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP10.primeP184776817
  · exact FacP24.primeP79784707667359891869821

private theorem hprime_10036 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (677, 1), (1895606057, 1), (3927816947, 1), (39051387919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP12.primeP1895606057
  · exact FacP12.primeP3927816947
  · exact FacP13.primeP39051387919

private theorem hprime_10037 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (68443811, 1), (14363635519, 1), (3403730961624551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP68443811
  · exact FacP13.primeP14363635519
  · exact FacP19.primeP3403730961624551

private theorem hprime_10038 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1033, 1), (3238829645926535390767168015823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1033
  · exact FacP29.primeP3238829645926535390767168015823

private theorem hprime_10039 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (12186932129, 1), (2429382972526843220057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP13.primeP12186932129
  · exact FacP23.primeP2429382972526843220057

private theorem hprime_10040 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11243, 1), (417383, 1), (381231177673, 1), (905210856257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11243
  · exact FacP5.primeP417383
  · exact FacP15.primeP381231177673
  · exact FacP15.primeP905210856257

private theorem hprime_10041 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2749, 1), (1216790028736888145333353523141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2749
  · exact FacP28.primeP1216790028736888145333353523141

private theorem hprime_10042 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (15413382778159964707939410408727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP15413382778159964707939410408727

private theorem hprime_10043 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (811, 1), (38417443, 1), (144705619, 1), (2201237705981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP0.primeP811
  · exact FacP9.primeP38417443
  · exact FacP10.primeP144705619
  · exact FacP16.primeP2201237705981

private theorem hprime_10044 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (63099075088380444745897919385713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP63099075088380444745897919385713

private theorem hprime_10045 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (32089960628899, 1), (165143351477626261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP17.primeP32089960628899
  · exact FacP20.primeP165143351477626261

private theorem hprime_10046 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (1283, 1), (470297, 1), (1277699, 1), (33610289, 1), (583912919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1283
  · exact FacP5.primeP470297
  · exact FacP6.primeP1277699
  · exact FacP9.primeP33610289
  · exact FacP11.primeP583912919

private theorem hprime_10047 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3348913, 1), (83736221, 1), (11923843399459921093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3348913
  · exact FacP9.primeP83736221
  · exact FacP22.primeP11923843399459921093

private theorem hprime_10048 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (996960749767, 1), (3353789586169324039877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP996960749767
  · exact FacP24.primeP3353789586169324039877

private theorem hprime_10049 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (571, 1), (1373, 1), (525937, 1), (217586689840845684287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP0.primeP1373
  · exact FacP5.primeP525937
  · exact FacP23.primeP217586689840845684287

private theorem hprime_10050 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (6427, 1), (4125994245167, 1), (947451989201537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP6427
  · exact FacP16.primeP4125994245167
  · exact FacP18.primeP947451989201537

private theorem hprime_10051 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4649, 1), (718753023208266517126075790311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4649
  · exact FacP28.primeP718753023208266517126075790311

private theorem hprime_10052 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (685759, 1), (19701678239, 1), (7977800616163039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP5.primeP685759
  · exact FacP13.primeP19701678239
  · exact FacP19.primeP7977800616163039

private theorem hprime_10053 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (6967, 1), (16111, 1), (327107339285480764996577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6967
  · exact FacP1.primeP16111
  · exact FacP25.primeP327107339285480764996577

private theorem hprime_10054 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (430081, 1), (665809301341, 1), (1666518977205637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP430081
  · exact FacP15.primeP665809301341
  · exact FacP19.primeP1666518977205637

private theorem hprime_10055 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (4583, 1), (576832609781, 1), (14196869341812637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP4583
  · exact FacP15.primeP576832609781
  · exact FacP19.primeP14196869341812637

private theorem hprime_10056 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (49451, 1), (344828873, 1), (195880168818158048233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP49451
  · exact FacP10.primeP344828873
  · exact FacP23.primeP195880168818158048233

private theorem hprime_10057 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (7523, 1), (14321773157208742218932539553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP7523
  · exact FacP27.primeP14321773157208742218932539553

private theorem hprime_10058 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (191686694509, 1), (649789720375630282027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP191686694509
  · exact FacP23.primeP649789720375630282027

private theorem hprime_10059 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83089, 1), (40193906886480283241393029031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP83089
  · exact FacP28.primeP40193906886480283241393029031

private theorem hprime_10060 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (617948663143423, 1), (5404285366163163133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP617948663143423
  · exact FacP22.primeP5404285366163163133

private theorem hprime_10061 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (11555434642983012145991671096601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP11555434642983012145991671096601

private theorem hprime_10062 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (7457, 1), (113054897, 1), (44665971528216419387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP7457
  · exact FacP10.primeP113054897
  · exact FacP22.primeP44665971528216419387

private theorem hprime_10063 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2969, 1), (48893879880350330628864741907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2969
  · exact FacP28.primeP48893879880350330628864741907

private theorem hprime_10064 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (97670299, 1), (106413709559, 1), (2155954661171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP9.primeP97670299
  · exact FacP14.primeP106413709559
  · exact FacP16.primeP2155954661171

private theorem hprime_10065 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (22391, 1), (2063993213, 1), (75797075522202691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP1.primeP22391
  · exact FacP12.primeP2063993213
  · exact FacP20.primeP75797075522202691

private theorem hprime_10066 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (179, 1), (121021, 1), (2331291371, 1), (243352442741727827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP179
  · exact FacP3.primeP121021
  · exact FacP12.primeP2331291371
  · exact FacP20.primeP243352442741727827

private theorem hprime_10067 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (167, 1), (3229, 1), (461333, 1), (7691801681, 1), (40569421667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP3229
  · exact FacP5.primeP461333
  · exact FacP12.primeP7691801681
  · exact FacP13.primeP40569421667

private theorem hprime_10068 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18232853, 1), (183062966612107583798721263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP18232853
  · exact FacP26.primeP183062966612107583798721263

private theorem hprime_10069 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (567187643849, 1), (5884222710130929572711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP567187643849
  · exact FacP24.primeP5884222710130929572711

private theorem hprime_10070 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (3547, 1), (1414737695843, 1), (51157489065538243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3547
  · exact FacP15.primeP1414737695843
  · exact FacP20.primeP51157489065538243

private theorem hprime_10071 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (83, 1), (263, 1), (1268846491673, 1), (63705466275097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP83
  · exact FacP0.primeP263
  · exact FacP15.primeP1268846491673
  · exact FacP17.primeP63705466275097

private theorem hprime_10072 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1323169, 1), (4769117, 1), (528743166293516666183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1323169
  · exact FacP7.primeP4769117
  · exact FacP23.primeP528743166293516666183

private theorem hprime_10073 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (267277, 1), (12482938727482245895172510017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP267277
  · exact FacP27.primeP12482938727482245895172510017

private theorem hprime_10074 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3433250437, 1), (3652329199, 1), (266046292110293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3433250437
  · exact FacP12.primeP3652329199
  · exact FacP18.primeP266046292110293

private theorem hprime_10075 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (67, 1), (294617141547261435727639852393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP28.primeP294617141547261435727639852393

private theorem hprime_10076 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (20952677, 1), (873204359, 1), (182307776325950323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP20952677
  · exact FacP11.primeP873204359
  · exact FacP20.primeP182307776325950323

private theorem hprime_10077 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (75277, 1), (232117, 1), (3350107, 1), (56963307776429653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP75277
  · exact FacP4.primeP232117
  · exact FacP7.primeP3350107
  · exact FacP20.primeP56963307776429653

private theorem hprime_10078 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (29418913, 1), (6667162493174591359386829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP9.primeP29418913
  · exact FacP26.primeP6667162493174591359386829

private theorem hprime_10079 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67789741, 1), (49185774502114646895450349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP67789741
  · exact FacP26.primeP49185774502114646895450349

private theorem hprime_10080 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (15363079607496598437891248140877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP15363079607496598437891248140877

private theorem hprime_10081 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2789, 1), (1195010261422061095784466837181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2789
  · exact FacP28.primeP1195010261422061095784466837181

private theorem hprime_10082 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (39076801229, 1), (51484258519, 1), (1656584461559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP39076801229
  · exact FacP14.primeP51484258519
  · exact FacP15.primeP1656584461559

private theorem hprime_10083 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (557, 1), (20847952602529159779513046721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP27.primeP20847952602529159779513046721

private theorem hprime_10084 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (40150380593993574537386398393883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP29.primeP40150380593993574537386398393883

private theorem hprime_10085 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3332180082861329694932951770909189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3332180082861329694932951770909189

private theorem hprime_10086 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (919, 1), (12137162197, 1), (298737159865827115913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP919
  · exact FacP13.primeP12137162197
  · exact FacP23.primeP298737159865827115913

private theorem hprime_10087 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 2), (31, 2), (53, 1), (3377033410123, 1), (64253076228197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP16.primeP3377033410123
  · exact FacP17.primeP64253076228197

private theorem hprime_10088 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (479, 1), (526763, 1), (12113873, 1), (12247451272415431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP479
  · exact FacP5.primeP526763
  · exact FacP8.primeP12113873
  · exact FacP19.primeP12247451272415431

private theorem hprime_10089 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (33321949, 1), (636738150098114875707163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP9.primeP33321949
  · exact FacP25.primeP636738150098114875707163

private theorem hprime_10090 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (105640273, 1), (31529388731878441466157533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP105640273
  · exact FacP26.primeP31529388731878441466157533

private theorem hprime_10091 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3313, 1), (2276741, 1), (20518370723, 1), (21517336820171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3313
  · exact FacP6.primeP2276741
  · exact FacP13.primeP20518370723
  · exact FacP17.primeP21517336820171

private theorem hprime_10092 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (409712487962363, 1), (8127698773421356693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP409712487962363
  · exact FacP22.primeP8127698773421356693

private theorem hprime_10093 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1059322619, 1), (3143394587177031064629211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1059322619
  · exact FacP25.primeP3143394587177031064629211

private theorem hprime_10094 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (978343, 1), (13079459, 1), (8972812054517323643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP5.primeP978343
  · exact FacP8.primeP13079459
  · exact FacP22.primeP8972812054517323643

private theorem hprime_10095 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (59159, 1), (134291, 1), (115664359, 1), (3623326292063059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP59159
  · exact FacP3.primeP134291
  · exact FacP10.primeP115664359
  · exact FacP19.primeP3623326292063059

private theorem hprime_10096 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (201661, 1), (16508723891387940516570710449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP201661
  · exact FacP27.primeP16508723891387940516570710449

private theorem hprime_10097 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (109, 1), (337, 1), (48239, 1), (114729833, 1), (268444723578289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP109
  · exact FacP0.primeP337
  · exact FacP2.primeP48239
  · exact FacP10.primeP114729833
  · exact FacP18.primeP268444723578289

private theorem hprime_10098 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (157, 1), (51311003, 1), (19687247873, 1), (96725549719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP9.primeP51311003
  · exact FacP13.primeP19687247873
  · exact FacP14.primeP96725549719

private theorem hprime_10099 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 2), (1361, 1), (8351830740401, 1), (190503866966137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1361
  · exact FacP16.primeP8351830740401
  · exact FacP18.primeP190503866966137

private theorem hprime_10100 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (1579, 1), (6944657, 1), (126446093, 1), (14373287181223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP1579
  · exact FacP7.primeP6944657
  · exact FacP10.primeP126446093
  · exact FacP17.primeP14373287181223

private theorem hprime_10101 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (34381, 1), (167668561, 1), (435208181, 1), (2637159653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP2.primeP34381
  · exact FacP10.primeP167668561
  · exact FacP11.primeP435208181
  · exact FacP12.primeP2637159653

private theorem hprime_10102 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (55820974093077400593427713141191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP55820974093077400593427713141191

private theorem hprime_10103 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (257, 1), (797, 1), (8669, 1), (994581083, 1), (21166220565907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP257
  · exact FacP0.primeP797
  · exact FacP0.primeP8669
  · exact FacP11.primeP994581083
  · exact FacP17.primeP21166220565907

private theorem hprime_10104 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (106321, 1), (2452908565148980289062494103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP106321
  · exact FacP27.primeP2452908565148980289062494103

private theorem hprime_10105 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (999637632619, 1), (3327659887501246742131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP999637632619
  · exact FacP24.primeP3327659887501246742131

private theorem hprime_10106 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (439, 1), (2963, 1), (111176151378298078255104569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP0.primeP2963
  · exact FacP26.primeP111176151378298078255104569

private theorem hprime_10107 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (307, 1), (2029, 1), (10501, 1), (353237, 1), (46434799056740999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP0.primeP2029
  · exact FacP1.primeP10501
  · exact FacP4.primeP353237
  · exact FacP20.primeP46434799056740999

private theorem hprime_10108 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (67, 2), (503, 1), (619, 1), (1091, 1), (10524653, 1), (12190265637763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP503
  · exact FacP0.primeP619
  · exact FacP0.primeP1091
  · exact FacP8.primeP10524653
  · exact FacP16.primeP12190265637763

private theorem hprime_10109 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (475100141939823692533687735359277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP475100141939823692533687735359277

private theorem hprime_10110 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (58217, 1), (281378849646356239357992359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP58217
  · exact FacP27.primeP281378849646356239357992359

private theorem hprime_10111 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (241, 1), (1217, 1), (235620674431, 1), (2091876343755949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP1217
  · exact FacP14.primeP235620674431
  · exact FacP19.primeP2091876343755949

private theorem hprime_10112 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3324897825117562695801411271882139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3324897825117562695801411271882139

private theorem hprime_10113 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (471769, 1), (3423317, 1), (294083707212215969099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP471769
  · exact FacP7.primeP3423317
  · exact FacP23.primeP294083707212215969099

private theorem hprime_10114 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (197, 1), (17959, 1), (124815013, 1), (18679543570528187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP1.primeP17959
  · exact FacP10.primeP124815013
  · exact FacP20.primeP18679543570528187

private theorem hprime_10115 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (128732183, 1), (262072527181, 1), (3397351927117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP10.primeP128732183
  · exact FacP15.primeP262072527181
  · exact FacP16.primeP3397351927117

private theorem hprime_10116 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (174915376088766660956507300080181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP174915376088766660956507300080181

private theorem hprime_10117 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (157, 1), (191, 1), (12919, 1), (11881913, 1), (3556457238663727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP191
  · exact FacP1.primeP12919
  · exact FacP8.primeP11881913
  · exact FacP19.primeP3556457238663727

private theorem hprime_10118 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8501, 1), (390911802407665653893135288489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8501
  · exact FacP28.primeP390911802407665653893135288489

private theorem hprime_10119 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 2), (379, 1), (383, 1), (1831, 1), (5485950853606605727073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP0.primeP383
  · exact FacP0.primeP1831
  · exact FacP24.primeP5485950853606605727073

private theorem hprime_10120 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2137, 1), (4003, 1), (388418280578686616472142249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2137
  · exact FacP0.primeP4003
  · exact FacP27.primeP388418280578686616472142249

private theorem hprime_10121 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1872691, 1), (1773857410141943676355991729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1872691
  · exact FacP27.primeP1773857410141943676355991729

private theorem hprime_10122 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (81243893, 1), (40884746262350474124081773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP81243893
  · exact FacP26.primeP40884746262350474124081773

private theorem hprime_10123 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (677, 1), (14169413, 1), (12499613219, 1), (125347621241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP8.primeP14169413
  · exact FacP13.primeP12499613219
  · exact FacP14.primeP125347621241

private theorem hprime_10124 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (331, 1), (262171103, 1), (168598738736237124649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP331
  · exact FacP10.primeP262171103
  · exact FacP23.primeP168598738736237124649

private theorem hprime_10125 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (4444697, 1), (43948379851746534204608341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP7.primeP4444697
  · exact FacP26.primeP43948379851746534204608341

private theorem hprime_10126 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (601, 1), (188877789625669, 1), (29253108814169231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP601
  · exact FacP18.primeP188877789625669
  · exact FacP20.primeP29253108814169231

private theorem hprime_10127 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8543, 1), (36583, 1), (65846257, 1), (161359096303059623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8543
  · exact FacP2.primeP36583
  · exact FacP9.primeP65846257
  · exact FacP20.primeP161359096303059623

private theorem hprime_10128 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1500681190132297, 1), (53965440976670407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP19.primeP1500681190132297
  · exact FacP20.primeP53965440976670407

private theorem hprime_10129 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (181614005639981, 1), (18281249831886266969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP181614005639981
  · exact FacP22.primeP18281249831886266969

private theorem hprime_10130 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (214189, 1), (20610827, 1), (1367333059, 1), (6626596849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP4.primeP214189
  · exact FacP8.primeP20610827
  · exact FacP11.primeP1367333059
  · exact FacP12.primeP6626596849

private theorem hprime_10131 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (151, 1), (167, 1), (2158204530819938289218867357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP151
  · exact FacP0.primeP167
  · exact FacP27.primeP2158204530819938289218867357

private theorem hprime_10132 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (4817, 1), (135675887576941, 1), (390721165131049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4817
  · exact FacP18.primeP135675887576941
  · exact FacP18.primeP390721165131049

private theorem hprime_10133 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2393, 1), (6563, 1), (211360982652280980008713001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2393
  · exact FacP0.primeP6563
  · exact FacP26.primeP211360982652280980008713001

private theorem hprime_10134 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (66373, 1), (81174967, 1), (88012668758735167747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP66373
  · exact FacP9.primeP81174967
  · exact FacP23.primeP88012668758735167747

private theorem hprime_10135 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (151, 1), (349, 1), (13877327, 1), (197330637326030453741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP349
  · exact FacP8.primeP13877327
  · exact FacP23.primeP197330637326030453741

private theorem hprime_10136 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (41, 1), (53, 1), (89, 1), (9993180523578879756200540551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP27.primeP9993180523578879756200540551

private theorem hprime_10137 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (9397656764782278341052895688863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP29.primeP9397656764782278341052895688863

private theorem hprime_10138 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (277, 1), (337, 1), (131116073521, 1), (7778339842842523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP337
  · exact FacP14.primeP131116073521
  · exact FacP19.primeP7778339842842523

private theorem hprime_10139 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1301, 1), (242731, 1), (509477, 1), (194586949, 1), (105949994593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1301
  · exact FacP4.primeP242731
  · exact FacP5.primeP509477
  · exact FacP10.primeP194586949
  · exact FacP14.primeP105949994593

private theorem hprime_10140 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8233, 1), (193051, 1), (2086853240613641108755723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8233
  · exact FacP4.primeP193051
  · exact FacP25.primeP2086853240613641108755723

private theorem hprime_10141 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (81853, 1), (1307091800997836196954786673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP3.primeP81853
  · exact FacP27.primeP1307091800997836196954786673

private theorem hprime_10142 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (331, 1), (349, 1), (125692471, 1), (17569401209102943547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP0.primeP349
  · exact FacP10.primeP125692471
  · exact FacP22.primeP17569401209102943547

private theorem hprime_10143 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3315918990526971890317504921616989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3315918990526971890317504921616989

private theorem hprime_10144 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (12953, 1), (17048845249, 1), (2145032972775149341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12953
  · exact FacP13.primeP17048845249
  · exact FacP21.primeP2145032972775149341

private theorem hprime_10145 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2459, 1), (3011, 1), (1449479, 1), (342968441, 1), (900747126599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2459
  · exact FacP0.primeP3011
  · exact FacP6.primeP1449479
  · exact FacP10.primeP342968441
  · exact FacP15.primeP900747126599

private theorem hprime_10146 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4007, 1), (1211603, 1), (35835188351, 1), (19056175817279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4007
  · exact FacP6.primeP1211603
  · exact FacP13.primeP35835188351
  · exact FacP17.primeP19056175817279

private theorem hprime_10147 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (311, 1), (916057, 1), (375337061395265208644747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP5.primeP916057
  · exact FacP25.primeP375337061395265208644747

private theorem hprime_10148 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (39936337920619905960001874889023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP29.primeP39936337920619905960001874889023

private theorem hprime_10149 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1549, 1), (6109769, 1), (50025712301528994267767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1549
  · exact FacP7.primeP6109769
  · exact FacP24.primeP50025712301528994267767

private theorem hprime_10150 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (113, 1), (419, 1), (3851, 1), (271281497836481077752841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP113
  · exact FacP0.primeP419
  · exact FacP0.primeP3851
  · exact FacP25.primeP271281497836481077752841

private theorem hprime_10151 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (29, 1), (53, 1), (1071661, 1), (895833346637373689659069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP6.primeP1071661
  · exact FacP25.primeP895833346637373689659069

private theorem hprime_10152 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (4885871257, 1), (52151333493568370620399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP4885871257
  · exact FacP24.primeP52151333493568370620399

private theorem hprime_10153 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (174313690837324912342807558326461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP174313690837324912342807558326461

private theorem hprime_10154 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (254754602760117464912229995188493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP254754602760117464912229995188493

private theorem hprime_10155 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (472994036686106796084171797897737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP472994036686106796084171797897737

private theorem hprime_10156 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (131, 2), (337, 1), (1019, 1), (63347, 1), (145382361762853399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP131
  · exact FacP0.primeP337
  · exact FacP0.primeP1019
  · exact FacP2.primeP63347
  · exact FacP20.primeP145382361762853399

private theorem hprime_10157 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (8171, 1), (1133854291, 1), (12320210252787706331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP8171
  · exact FacP11.primeP1133854291
  · exact FacP22.primeP12320210252787706331

private theorem hprime_10158 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (965577619, 1), (4755301021, 1), (55449877610297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP965577619
  · exact FacP12.primeP4755301021
  · exact FacP17.primeP55449877610297

private theorem hprime_10159 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (247450603, 1), (36961899467, 1), (361865047658509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP247450603
  · exact FacP13.primeP36961899467
  · exact FacP18.primeP361865047658509

private theorem hprime_10160 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (168310144141151, 1), (19663734416024913839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP168310144141151
  · exact FacP22.primeP19663734416024913839

private theorem hprime_10161 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (374989, 1), (8825474180069919696125534431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP374989
  · exact FacP27.primeP8825474180069919696125534431

private theorem hprime_10162 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3309155274331804172759410604935639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3309155274331804172759410604935639

private theorem hprime_10163 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (392443, 1), (13015721, 1), (28390171, 1), (42428500561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP5.primeP392443
  · exact FacP8.primeP13015721
  · exact FacP8.primeP28390171
  · exact FacP13.primeP42428500561

private theorem hprime_10164 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11301447727, 1), (292790362189789593874817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP11301447727
  · exact FacP25.primeP292790362189789593874817

private theorem hprime_10165 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (311, 1), (94141199572057426846019170423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP311
  · exact FacP28.primeP94141199572057426846019170423

private theorem hprime_10166 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3308103761322457078932852012977989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3308103761322457078932852012977989

private theorem hprime_10167 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (467, 1), (557, 1), (15107, 1), (1113521, 1), (44469450764729339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP0.primeP557
  · exact FacP1.primeP15107
  · exact FacP6.primeP1113521
  · exact FacP20.primeP44469450764729339

private theorem hprime_10168 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (263, 1), (505752463, 1), (2040977669, 1), (199733792009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP263
  · exact FacP11.primeP505752463
  · exact FacP12.primeP2040977669
  · exact FacP14.primeP199733792009

private theorem hprime_10169 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (59671, 1), (75629641, 1), (104698455354261709067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP59671
  · exact FacP9.primeP75629641
  · exact FacP23.primeP104698455354261709067

private theorem hprime_10170 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (83, 1), (262133, 1), (61861601, 1), (50134719026423599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP4.primeP262133
  · exact FacP9.primeP61861601
  · exact FacP20.primeP50134719026423599

private theorem hprime_10171 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5262560551, 1), (628240067303441925818089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP5262560551
  · exact FacP25.primeP628240067303441925818089

private theorem hprime_10172 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (661, 1), (78965049179907492152273813899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP28.primeP78965049179907492152273813899

private theorem hprime_10173 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (2857, 1), (7185904057285469558537781607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2857
  · exact FacP27.primeP7185904057285469558537781607

private theorem hprime_10174 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8731, 1), (19387, 1), (896964607103, 1), (21768812868779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8731
  · exact FacP1.primeP19387
  · exact FacP15.primeP896964607103
  · exact FacP17.primeP21768812868779

private theorem hprime_10175 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (2212265248567919, 1), (2330681068446221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP641
  · exact FacP19.primeP2212265248567919
  · exact FacP19.primeP2330681068446221

private theorem hprime_10176 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 2), (6131, 1), (417617, 1), (44192548943937361519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP6131
  · exact FacP5.primeP417617
  · exact FacP22.primeP44192548943937361519

private theorem hprime_10177 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (184627, 1), (2556737702236945978123412681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP184627
  · exact FacP27.primeP2556737702236945978123412681

private theorem hprime_10178 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (3463, 1), (41484508336147846067419014041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP3463
  · exact FacP28.primeP41484508336147846067419014041

private theorem hprime_10179 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (187669, 1), (3470963, 1), (33591320187379359347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP4.primeP187669
  · exact FacP7.primeP3470963
  · exact FacP22.primeP33591320187379359347

private theorem hprime_10180 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (659, 1), (13386927893, 1), (22028516110852182571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP659
  · exact FacP13.primeP13386927893
  · exact FacP22.primeP22028516110852182571

private theorem hprime_10181 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4049, 1), (5351, 1), (84467, 1), (1298809, 1), (73146297841423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP4049
  · exact FacP0.primeP5351
  · exact FacP3.primeP84467
  · exact FacP6.primeP1298809
  · exact FacP17.primeP73146297841423

private theorem hprime_10182 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1567, 1), (35339, 1), (427477, 1), (2213147, 1), (63049534141837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1567
  · exact FacP2.primeP35339
  · exact FacP5.primeP427477
  · exact FacP6.primeP2213147
  · exact FacP17.primeP63049534141837

private theorem hprime_10183 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3302948759960241071962672414863359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3302948759960241071962672414863359

private theorem hprime_10184 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6763, 1), (239238174705747375408989111953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6763
  · exact FacP28.primeP239238174705747375408989111953

private theorem hprime_10185 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113233, 1), (29166838223094164444183136083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP113233
  · exact FacP28.primeP29166838223094164444183136083

private theorem hprime_10186 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (4027, 1), (328619, 1), (28594381, 1), (1302546070944889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP4027
  · exact FacP4.primeP328619
  · exact FacP8.primeP28594381
  · exact FacP19.primeP1302546070944889

private theorem hprime_10187 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (7237, 1), (50359, 1), (17369861, 1), (74520044406285649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7237
  · exact FacP2.primeP50359
  · exact FacP8.primeP17369861
  · exact FacP20.primeP74520044406285649

private theorem hprime_10188 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6299, 1), (321169, 1), (172854153601, 1), (32842855575911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP6299
  · exact FacP4.primeP321169
  · exact FacP14.primeP172854153601
  · exact FacP17.primeP32842855575911

private theorem hprime_10189 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (53, 1), (449, 1), (3821223457703604821026852927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP27.primeP3821223457703604821026852927

private theorem hprime_10190 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3301648132878161489232085845174139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3301648132878161489232085845174139

private theorem hprime_10191 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3301598113874628310189464662746289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3301598113874628310189464662746289

private theorem hprime_10192 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (16252259, 1), (35354645099, 1), (11797293715927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP8.primeP16252259
  · exact FacP13.primeP35354645099
  · exact FacP16.primeP11797293715927

private theorem hprime_10193 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3301047929842470797196645230265859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3301047929842470797196645230265859

private theorem hprime_10194 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (471492540195267014444124370783837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP471492540195267014444124370783837

private theorem hprime_10195 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (9969177287274457616051532487739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP29.primeP9969177287274457616051532487739

private theorem hprime_10196 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (353, 1), (359, 1), (941, 1), (64667, 1), (80141, 1), (27664357798097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP0.primeP353
  · exact FacP0.primeP359
  · exact FacP0.primeP941
  · exact FacP2.primeP64667
  · exact FacP3.primeP80141
  · exact FacP17.primeP27664357798097

private theorem hprime_10197 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (1297, 1), (16204212898313352824223281591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP1297
  · exact FacP27.primeP16204212898313352824223281591

private theorem hprime_10198 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (580528030855427, 1), (811920349714825301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP580528030855427
  · exact FacP21.primeP811920349714825301

private theorem hprime_10199 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (1877, 1), (90411521, 1), (8076890507882584811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP1877
  · exact FacP9.primeP90411521
  · exact FacP22.primeP8076890507882584811

private theorem hprime_10200 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 2), (2549, 1), (190543, 1), (1166141611, 1), (2242861787711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2549
  · exact FacP4.primeP190543
  · exact FacP11.primeP1166141611
  · exact FacP16.primeP2242861787711

private theorem hprime_10201 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (193, 1), (66809, 1), (799172146674830508596551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP193
  · exact FacP3.primeP66809
  · exact FacP25.primeP799172146674830508596551

private theorem hprime_10202 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (24957217, 1), (6956426067480111619419793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP8.primeP24957217
  · exact FacP26.primeP6956426067480111619419793

private theorem hprime_10203 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (983, 1), (4817, 1), (40977953185077023220377647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP983
  · exact FacP0.primeP4817
  · exact FacP26.primeP40977953185077023220377647

private theorem hprime_10204 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (11867, 1), (4573441, 1), (8681891842344178528691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11867
  · exact FacP7.primeP4573441
  · exact FacP24.primeP8681891842344178528691

private theorem hprime_10205 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (36151, 1), (696378856841470235590914569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP2.primeP36151
  · exact FacP27.primeP696378856841470235590914569

private theorem hprime_10206 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17881, 1), (99349843, 1), (1856259542123036586883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP17881
  · exact FacP9.primeP99349843
  · exact FacP23.primeP1856259542123036586883

private theorem hprime_10207 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (1289711379819689, 1), (19517638795435301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP19.primeP1289711379819689
  · exact FacP20.primeP19517638795435301

private theorem hprime_10208 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (24877, 1), (1238785613025504382453253981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP1.primeP24877
  · exact FacP27.primeP1238785613025504382453253981

private theorem hprime_10209 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (43, 1), (53, 1), (113, 1), (263, 1), (88967462624567221194666373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP263
  · exact FacP26.primeP88967462624567221194666373

private theorem hprime_10210 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (13999, 1), (33644729752860687910229701463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP13999
  · exact FacP28.primeP33644729752860687910229701463

private theorem hprime_10211 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1585663, 1), (5822269, 1), (357072384518029355797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1585663
  · exact FacP7.primeP5822269
  · exact FacP23.primeP357072384518029355797

private theorem hprime_10212 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (154944242821, 1), (401410155280772619353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP154944242821
  · exact FacP23.primeP401410155280772619353

private theorem hprime_10213 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15451, 1), (213342063751456248782716244789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15451
  · exact FacP28.primeP213342063751456248782716244789

private theorem hprime_10214 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1840961, 1), (1603731109, 1), (1116359989499908091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1840961
  · exact FacP11.primeP1603731109
  · exact FacP21.primeP1116359989499908091

private theorem hprime_10215 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (109, 1), (2325263933985019320000702607117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP28.primeP2325263933985019320000702607117

private theorem hprime_10216 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (29, 1), (53, 1), (619, 1), (8713, 1), (50861369161, 1), (3114149592481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP619
  · exact FacP0.primeP8713
  · exact FacP14.primeP50861369161
  · exact FacP16.primeP3114149592481

private theorem hprime_10217 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (1049, 1), (176651, 1), (316103771, 1), (245587535091449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP1049
  · exact FacP4.primeP176651
  · exact FacP10.primeP316103771
  · exact FacP18.primeP245587535091449

private theorem hprime_10218 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3294099554268317280930434694152789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3294099554268317280930434694152789

private theorem hprime_10219 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (83, 1), (149, 1), (5479, 1), (725565284359705409490389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP83
  · exact FacP0.primeP149
  · exact FacP0.primeP5479
  · exact FacP25.primeP725565284359705409490389

private theorem hprime_10220 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (52067, 1), (316033, 1), (4653738724776586278833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP2.primeP52067
  · exact FacP4.primeP316033
  · exact FacP24.primeP4653738724776586278833

private theorem hprime_10221 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (2031217, 1), (1860908752286928212166587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP6.primeP2031217
  · exact FacP25.primeP1860908752286928212166587

private theorem hprime_10222 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (176123, 1), (18692341858632626933215213693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP176123
  · exact FacP27.primeP18692341858632626933215213693

private theorem hprime_10223 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (470293061645398561483564803165037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP470293061645398561483564803165037

private theorem hprime_10224 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3291402159733449405395407645404089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3291402159733449405395407645404089

private theorem hprime_10225 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3291152456866423168556150965444039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3291152456866423168556150965444039

private theorem hprime_10226 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (28097, 1), (166723, 1), (13255926070024812813923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP28097
  · exact FacP4.primeP166723
  · exact FacP24.primeP13255926070024812813923

private theorem hprime_10227 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (109, 1), (494932003123168254995627541641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP109
  · exact FacP28.primeP494932003123168254995627541641

private theorem hprime_10228 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (341634841, 1), (32000255669585385971879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP10.primeP341634841
  · exact FacP24.primeP32000255669585385971879

private theorem hprime_10229 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (4019, 1), (5419, 1), (272777, 1), (413269792673602690471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4019
  · exact FacP0.primeP5419
  · exact FacP4.primeP272777
  · exact FacP23.primeP413269792673602690471

private theorem hprime_10230 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (251946519757, 1), (13059135230492173126637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP251946519757
  · exact FacP24.primeP13059135230492173126637

private theorem hprime_10231 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (193, 1), (34096544507, 1), (16127744666762338639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP13.primeP34096544507
  · exact FacP22.primeP16127744666762338639

private theorem hprime_10232 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7039, 1), (293892394942571, 1), (1590317812525081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7039
  · exact FacP18.primeP293892394942571
  · exact FacP19.primeP1590317812525081

private theorem hprime_10233 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (53923031967993047375627309587769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP53923031967993047375627309587769

private theorem hprime_10234 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (20389, 1), (119168899, 1), (1353730151834760479119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP20389
  · exact FacP10.primeP119168899
  · exact FacP23.primeP1353730151834760479119

private theorem hprime_10235 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (59478142739, 1), (69906493795067130961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP14.primeP59478142739
  · exact FacP22.primeP69906493795067130961

private theorem hprime_10236 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3288855634927173402458685306281339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3288855634927173402458685306281339

private theorem hprime_10237 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11969, 1), (111612899, 1), (2461800060348680610239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11969
  · exact FacP10.primeP111612899
  · exact FacP23.primeP2461800060348680610239

private theorem hprime_10238 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (14505259, 1), (4277506848174695042469917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP14505259
  · exact FacP25.primeP4277506848174695042469917

private theorem hprime_10239 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (44491, 1), (73906110478448378622111909229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP44491
  · exact FacP28.primeP73906110478448378622111909229

private theorem hprime_10240 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (67061, 1), (2131807863828895886247390263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP3.primeP67061
  · exact FacP27.primeP2131807863828895886247390263

private theorem hprime_10241 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (31, 1), (53, 1), (797, 1), (1361, 1), (1657, 1), (14153, 1), (6249125975440031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP797
  · exact FacP0.primeP1361
  · exact FacP0.primeP1657
  · exact FacP1.primeP14153
  · exact FacP19.primeP6249125975440031

private theorem hprime_10242 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (1887211, 1), (5245901, 1), (52940911, 1), (127981279121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1887211
  · exact FacP7.primeP5245901
  · exact FacP9.primeP52940911
  · exact FacP14.primeP127981279121

private theorem hprime_10243 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (58937, 1), (1136000773, 1), (49088691554602920589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP58937
  · exact FacP11.primeP1136000773
  · exact FacP22.primeP49088691554602920589

private theorem hprime_10244 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (36114942922408852720187718298049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP36114942922408852720187718298049

private theorem hprime_10245 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2579, 1), (3041, 1), (14448507781818227211283369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2579
  · exact FacP0.primeP3041
  · exact FacP26.primeP14448507781818227211283369

private theorem hprime_10246 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (887, 1), (1879, 1), (2564519, 1), (11444369, 1), (450838856287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP887
  · exact FacP0.primeP1879
  · exact FacP6.primeP2564519
  · exact FacP8.primeP11444369
  · exact FacP15.primeP450838856287

private theorem hprime_10247 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (587309491, 1), (329104063975623828006337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP11.primeP587309491
  · exact FacP25.primeP329104063975623828006337

private theorem hprime_10248 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2468865419407, 1), (1330798175267993383337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP2468865419407
  · exact FacP23.primeP1330798175267993383337

private theorem hprime_10249 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (168599, 1), (10711681, 1), (1819214032013243876261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP168599
  · exact FacP8.primeP10711681
  · exact FacP23.primeP1819214032013243876261

private theorem hprime_10250 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (230162761, 1), (216616753579, 1), (65890552627631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP230162761
  · exact FacP14.primeP216616753579
  · exact FacP17.primeP65890552627631

private theorem hprime_10251 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (263, 1), (79532224432023873136680489749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP263
  · exact FacP28.primeP79532224432023873136680489749

private theorem hprime_10252 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (53, 1), (63761, 1), (2544011, 1), (25984896663097919851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP2.primeP63761
  · exact FacP6.primeP2544011
  · exact FacP22.primeP25984896663097919851

private theorem hprime_10253 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (22691, 1), (35069, 1), (417451, 1), (12463610157240397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP1.primeP22691
  · exact FacP2.primeP35069
  · exact FacP5.primeP417451
  · exact FacP19.primeP12463610157240397

private theorem hprime_10254 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (937, 1), (3527, 1), (1515314153993, 1), (655589581264837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP937
  · exact FacP0.primeP3527
  · exact FacP15.primeP1515314153993
  · exact FacP18.primeP655589581264837

private theorem hprime_10255 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (1613069, 1), (22866022907463110979131849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP6.primeP1613069
  · exact FacP26.primeP22866022907463110979131849

private theorem hprime_10256 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (83, 1), (883, 1), (151937, 1), (1452185205994983379091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP883
  · exact FacP3.primeP151937
  · exact FacP23.primeP1452185205994983379091

private theorem hprime_10257 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (20929, 1), (389188739584369901600860757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP20929
  · exact FacP27.primeP389188739584369901600860757

private theorem hprime_10258 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (1189677085229062082400393734651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP28.primeP1189677085229062082400393734651

private theorem hprime_10259 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4813909, 1), (9429231083, 1), (72301490487865637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4813909
  · exact FacP13.primeP9429231083
  · exact FacP20.primeP72301490487865637

private theorem hprime_10260 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (241, 1), (6644273, 1), (160225339, 1), (96168857866049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP7.primeP6644273
  · exact FacP10.primeP160225339
  · exact FacP17.primeP96168857866049

private theorem hprime_10261 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (1439, 1), (14162794096391948901181457471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1439
  · exact FacP27.primeP14162794096391948901181457471

private theorem hprime_10262 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (679596083, 1), (178514691227, 1), (27045659822029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP679596083
  · exact FacP14.primeP178514691227
  · exact FacP17.primeP27045659822029

private theorem hprime_10263 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (80660677, 1), (400302751, 1), (101612134261279007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP80660677
  · exact FacP10.primeP400302751
  · exact FacP20.primeP101612134261279007

private theorem hprime_10264 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (582541681193, 1), (5631654516400227394523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP582541681193
  · exact FacP24.primeP5631654516400227394523

private theorem hprime_10265 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (942994309, 1), (3478784570984633377643951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP942994309
  · exact FacP25.primeP3478784570984633377643951

private theorem hprime_10266 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (113, 1), (751, 1), (35805705919, 1), (2528124784383181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP113
  · exact FacP0.primeP751
  · exact FacP13.primeP35805705919
  · exact FacP19.primeP2528124784383181

private theorem hprime_10267 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (55365137, 1), (2575844164587108798924109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP9.primeP55365137
  · exact FacP25.primeP2575844164587108798924109

private theorem hprime_10268 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (521, 1), (74514991, 1), (423475691, 1), (28493806383527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP9.primeP74514991
  · exact FacP11.primeP423475691
  · exact FacP17.primeP28493806383527

private theorem hprime_10269 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (40163, 1), (81639289228007851582165836953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP40163
  · exact FacP28.primeP81639289228007851582165836953

private theorem hprime_10270 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (252206106970626483366074123895503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP252206106970626483366074123895503

private theorem hprime_10271 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (337, 1), (13903, 1), (99960742683287630676455257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP1.primeP13903
  · exact FacP26.primeP99960742683287630676455257

private theorem hprime_10272 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8387, 1), (105199, 1), (307019, 1), (12101600539943810587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8387
  · exact FacP3.primeP105199
  · exact FacP4.primeP307019
  · exact FacP22.primeP12101600539943810587

private theorem hprime_10273 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3277981599096049447538701197098359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3277981599096049447538701197098359

private theorem hprime_10274 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (518611, 1), (3291929, 1), (418091249, 1), (4592227977739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP518611
  · exact FacP7.primeP3291929
  · exact FacP11.primeP418091249
  · exact FacP16.primeP4592227977739

private theorem hprime_10275 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1447, 1), (1453453, 1), (50273100901299258323359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1447
  · exact FacP6.primeP1453453
  · exact FacP24.primeP50273100901299258323359

private theorem hprime_10276 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2371703, 1), (3307201, 1), (1444902317, 1), (9972019021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP6.primeP2371703
  · exact FacP7.primeP3307201
  · exact FacP11.primeP1444902317
  · exact FacP13.primeP9972019021

private theorem hprime_10277 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (857, 1), (1879, 1), (9137, 1), (6433291, 1), (34621288164101959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP857
  · exact FacP0.primeP1879
  · exact FacP0.primeP9137
  · exact FacP7.primeP6433291
  · exact FacP20.primeP34621288164101959

private theorem hprime_10278 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (1117, 1), (2635115727971, 1), (1153889775483923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP0.primeP1117
  · exact FacP16.primeP2635115727971
  · exact FacP19.primeP1153889775483923

private theorem hprime_10279 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4241, 1), (772574058386177301269509292699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4241
  · exact FacP28.primeP772574058386177301269509292699

private theorem hprime_10280 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (157, 1), (57791, 1), (11647711471066254559853737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP2.primeP57791
  · exact FacP26.primeP11647711471066254559853737

private theorem hprime_10281 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (94171487, 1), (20914788577891181633767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP821
  · exact FacP9.primeP94171487
  · exact FacP24.primeP20914788577891181633767

private theorem hprime_10282 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (257, 1), (18973, 1), (51672229699576687465339073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP1.primeP18973
  · exact FacP26.primeP51672229699576687465339073

private theorem hprime_10283 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (1295107066367, 1), (4798153349045806801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP15.primeP1295107066367
  · exact FacP22.primeP4798153349045806801

private theorem hprime_10284 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (141530327, 1), (23137395820169248189384207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP141530327
  · exact FacP26.primeP23137395820169248189384207

private theorem hprime_10285 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (83, 1), (1715214414821618581140298669001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP28.primeP1715214414821618581140298669001

private theorem hprime_10286 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3273646987859794459233909160839889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3273646987859794459233909160839889

private theorem hprime_10287 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (80761, 1), (2455763, 1), (23961251, 1), (7739586891457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP3.primeP80761
  · exact FacP6.primeP2455763
  · exact FacP8.primeP23961251
  · exact FacP16.primeP7739586891457

private theorem hprime_10288 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (4012013, 1), (1566001395208122525124033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP7.primeP4012013
  · exact FacP25.primeP1566001395208122525124033

private theorem hprime_10289 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2292358525507, 1), (1427786926516885328837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP2292358525507
  · exact FacP23.primeP1427786926516885328837

private theorem hprime_10290 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (35965386045958445112595655532899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP35965386045958445112595655532899

private theorem hprime_10291 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (8293, 1), (526837, 1), (11178514094935448635547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP8293
  · exact FacP5.primeP526837
  · exact FacP24.primeP11178514094935448635547

private theorem hprime_10292 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (571, 1), (150967, 1), (289697686355260711338617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP571
  · exact FacP3.primeP150967
  · exact FacP25.primeP289697686355260711338617

private theorem hprime_10293 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (467301048881629432671248449954837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP467301048881629432671248449954837

private theorem hprime_10294 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (576439, 1), (12311629073, 1), (460836205879765997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP576439
  · exact FacP13.primeP12311629073
  · exact FacP21.primeP460836205879765997

private theorem hprime_10295 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (53069, 1), (39799412797853, 1), (1548428982626777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP53069
  · exact FacP17.primeP39799412797853
  · exact FacP19.primeP1548428982626777

private theorem hprime_10296 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (107373493, 1), (11099131987, 1), (7277278950737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP9.primeP107373493
  · exact FacP13.primeP11099131987
  · exact FacP16.primeP7277278950737

private theorem hprime_10297 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (53173, 1), (61487306850487135458982988293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP53173
  · exact FacP28.primeP61487306850487135458982988293

private theorem hprime_10298 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (971, 1), (11239, 1), (125731, 1), (26772612105715046609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP971
  · exact FacP1.primeP11239
  · exact FacP3.primeP125731
  · exact FacP22.primeP26772612105715046609

private theorem hprime_10299 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (701, 1), (1831, 1), (134057224745236490634457681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP0.primeP1831
  · exact FacP26.primeP134057224745236490634457681

private theorem hprime_10300 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (12378529, 1), (15836449, 1), (91678649, 1), (291967177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP8.primeP12378529
  · exact FacP8.primeP15836449
  · exact FacP9.primeP91678649
  · exact FacP10.primeP291967177

private theorem hprime_10301 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (733, 1), (20549777875851866864186362949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP733
  · exact FacP27.primeP20549777875851866864186362949

private theorem hprime_10302 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (811, 1), (13457, 1), (26261, 1), (11403831660512222532347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP811
  · exact FacP1.primeP13457
  · exact FacP1.primeP26261
  · exact FacP24.primeP11403831660512222532347

private theorem hprime_10303 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (57211364875823, 1), (183685654680999553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP17.primeP57211364875823
  · exact FacP20.primeP183685654680999553

private theorem hprime_10304 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2089, 1), (156347, 1), (731141, 1), (44009717, 1), (44422450577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2089
  · exact FacP3.primeP156347
  · exact FacP5.primeP731141
  · exact FacP9.primeP44009717
  · exact FacP14.primeP44422450577

private theorem hprime_10305 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (5929899018789776318624612448659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP5929899018789776318624612448659

private theorem hprime_10306 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (67, 1), (168735479232066802132116767053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP28.primeP168735479232066802132116767053

private theorem hprime_10307 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (28549, 1), (873476208617, 1), (131017847392450033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP28549
  · exact FacP15.primeP873476208617
  · exact FacP20.primeP131017847392450033

private theorem hprime_10308 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (151, 1), (1069, 1), (1556878041887525824578101297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP1069
  · exact FacP27.primeP1556878041887525824578101297

private theorem hprime_10309 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (6710360483, 1), (7657115093, 1), (111731695769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP569
  · exact FacP12.primeP6710360483
  · exact FacP12.primeP7657115093
  · exact FacP14.primeP111731695769

private theorem hprime_10310 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (41489887, 1), (1290647818373267372713627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP9.primeP41489887
  · exact FacP25.primeP1290647818373267372713627

private theorem hprime_10311 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1873, 1), (26893, 1), (9262439586881158634300683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1873
  · exact FacP1.primeP26893
  · exact FacP26.primeP9262439586881158634300683

private theorem hprime_10312 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (383, 1), (6232409, 1), (11496151203923698014163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP7.primeP6232409
  · exact FacP24.primeP11496151203923698014163

private theorem hprime_10313 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (2339, 1), (3469859, 1), (74136691, 1), (27546076414517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP2339
  · exact FacP7.primeP3469859
  · exact FacP9.primeP74136691
  · exact FacP17.primeP27546076414517

private theorem hprime_10314 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (6079, 1), (1093808443084476889448719081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP0.primeP6079
  · exact FacP27.primeP1093808443084476889448719081

private theorem hprime_10315 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1637, 1), (104958965945202389482401573653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1637
  · exact FacP28.primeP104958965945202389482401573653

private theorem hprime_10316 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (227, 1), (353, 1), (2237, 1), (89712430415935802115029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP353
  · exact FacP0.primeP2237
  · exact FacP24.primeP89712430415935802115029

private theorem hprime_10317 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7541, 1), (118801, 1), (7490683, 1), (486375806090432213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7541
  · exact FacP3.primeP118801
  · exact FacP7.primeP7490683
  · exact FacP21.primeP486375806090432213

private theorem hprime_10318 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (31, 1), (53, 1), (3508358002469, 1), (329773366005143741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP16.primeP3508358002469
  · exact FacP21.primeP329773366005143741

private theorem hprime_10319 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2998063, 1), (3240617, 1), (335928993463745895709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP2998063
  · exact FacP7.primeP3240617
  · exact FacP23.primeP335928993463745895709

private theorem hprime_10320 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (948443, 1), (22470303517, 1), (153130847688232919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP948443
  · exact FacP13.primeP22470303517
  · exact FacP20.primeP153130847688232919

private theorem hprime_10321 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (10849681020864306583403369074241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP29.primeP10849681020864306583403369074241

private theorem hprime_10322 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3137941, 1), (87332339, 1), (11907573957162537011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3137941
  · exact FacP9.primeP87332339
  · exact FacP22.primeP11907573957162537011

private theorem hprime_10323 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (23209, 1), (1997459701661, 1), (70378906489965061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP23209
  · exact FacP16.primeP1997459701661
  · exact FacP20.primeP70378906489965061

private theorem hprime_10324 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (29723, 1), (239788667, 1), (866620957, 1), (528193915147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP29723
  · exact FacP10.primeP239788667
  · exact FacP11.primeP866620957
  · exact FacP15.primeP528193915147

private theorem hprime_10325 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (21921518978683, 1), (148794604177780765823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP21921518978683
  · exact FacP23.primeP148794604177780765823

private theorem hprime_10326 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3261256881268780056882678491518039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3261256881268780056882678491518039

private theorem hprime_10327 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (1125663787, 1), (3222381091186717659803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP11.primeP1125663787
  · exact FacP24.primeP3222381091186717659803

private theorem hprime_10328 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (113, 1), (659, 1), (295961, 1), (18650933591, 1), (417509425493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP659
  · exact FacP4.primeP295961
  · exact FacP13.primeP18650933591
  · exact FacP15.primeP417509425493

private theorem hprime_10329 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (601, 1), (1783, 1), (115641842599, 1), (87417473423827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP601
  · exact FacP0.primeP1783
  · exact FacP14.primeP115641842599
  · exact FacP17.primeP87417473423827

private theorem hprime_10330 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (569, 1), (17002148632208582894292955613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP0.primeP569
  · exact FacP27.primeP17002148632208582894292955613

private theorem hprime_10331 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9769149360317, 1), (333679582813642418567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP9769149360317
  · exact FacP23.primeP333679582813642418567

private theorem hprime_10332 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2447, 1), (3793, 1), (351206827264599640619108959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2447
  · exact FacP0.primeP3793
  · exact FacP27.primeP351206827264599640619108959

private theorem hprime_10333 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 2), (587, 1), (1289, 1), (1559, 1), (44257, 1), (37999979495350307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP0.primeP1289
  · exact FacP0.primeP1559
  · exact FacP2.primeP44257
  · exact FacP20.primeP37999979495350307

private theorem hprime_10334 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (2068841, 1), (2585579, 1), (739097713, 1), (9059244647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2068841
  · exact FacP6.primeP2585579
  · exact FacP11.primeP739097713
  · exact FacP13.primeP9059244647

private theorem hprime_10335 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (23719, 1), (137401248439349295769546781731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP23719
  · exact FacP28.primeP137401248439349295769546781731

private theorem hprime_10336 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (230773, 1), (18004507691, 1), (155380647033795719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP4.primeP230773
  · exact FacP13.primeP18004507691
  · exact FacP20.primeP155380647033795719

private theorem hprime_10337 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (751, 1), (25985261, 1), (166991183927698278935119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP751
  · exact FacP8.primeP25985261
  · exact FacP25.primeP166991183927698278935119

private theorem hprime_10338 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (397, 1), (1172570338213711876543579266721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP28.primeP1172570338213711876543579266721

private theorem hprime_10339 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (24198191869, 1), (511897271770633128337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP13.primeP24198191869
  · exact FacP23.primeP511897271770633128337

private theorem hprime_10340 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (462881, 1), (143622646829169981796315481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP462881
  · exact FacP26.primeP143622646829169981796315481

private theorem hprime_10341 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (27743, 1), (7585057, 1), (35722537, 1), (33332197553539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP27743
  · exact FacP7.primeP7585057
  · exact FacP9.primeP35722537
  · exact FacP17.primeP33332197553539

private theorem hprime_10342 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (48079249573879, 1), (1652217939764048831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP17.primeP48079249573879
  · exact FacP21.primeP1652217939764048831

private theorem hprime_10343 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (307, 1), (200158829171429127979050739709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP28.primeP200158829171429127979050739709

private theorem hprime_10344 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1049, 1), (270937003, 1), (85307663167, 1), (134310747841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1049
  · exact FacP10.primeP270937003
  · exact FacP14.primeP85307663167
  · exact FacP14.primeP134310747841

private theorem hprime_10345 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (839, 1), (1453, 1), (92095316991908336768752763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP839
  · exact FacP0.primeP1453
  · exact FacP26.primeP92095316991908336768752763

private theorem hprime_10346 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (14342253219851570232949728413917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP29.primeP14342253219851570232949728413917

private theorem hprime_10347 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (67, 1), (127046147, 1), (1346964742056124949477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP10.primeP127046147
  · exact FacP23.primeP1346964742056124949477

private theorem hprime_10348 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (397, 1), (29176538882269572917066512937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP0.primeP397
  · exact FacP28.primeP29176538882269572917066512937

private theorem hprime_10349 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (107, 1), (981247357510720699811669092567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP28.primeP981247357510720699811669092567

private theorem hprime_10350 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (991, 1), (3803, 1), (863596231332361145857405283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP991
  · exact FacP0.primeP3803
  · exact FacP27.primeP863596231332361145857405283

private theorem hprime_10351 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (2131, 1), (236707, 1), (144563721469, 1), (233666779573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP2131
  · exact FacP4.primeP236707
  · exact FacP14.primeP144563721469
  · exact FacP14.primeP233666779573

private theorem hprime_10352 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (9564817, 1), (5577734392166680893391757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP8.primeP9564817
  · exact FacP26.primeP5577734392166680893391757

private theorem hprime_10353 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3527, 1), (44683, 1), (20648887821375973821346999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3527
  · exact FacP2.primeP44683
  · exact FacP26.primeP20648887821375973821346999

private theorem hprime_10354 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3449, 1), (101681, 1), (1325542092519600594861683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3449
  · exact FacP3.primeP101681
  · exact FacP25.primeP1325542092519600594861683

private theorem hprime_10355 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (941, 1), (1061, 1), (1667, 1), (20008169, 1), (97711003726780993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP941
  · exact FacP0.primeP1061
  · exact FacP0.primeP1667
  · exact FacP8.primeP20008169
  · exact FacP20.primeP97711003726780993

private theorem hprime_10356 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (467, 1), (2001345923659, 1), (5219392120617139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP16.primeP2001345923659
  · exact FacP19.primeP5219392120617139

private theorem hprime_10357 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (46091, 1), (737125712779, 1), (418188170809039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP2.primeP46091
  · exact FacP15.primeP737125712779
  · exact FacP18.primeP418188170809039

private theorem hprime_10358 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (4460657, 1), (2307866717590288101663541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP7.primeP4460657
  · exact FacP25.primeP2307866717590288101663541

private theorem hprime_10359 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (248466710931443, 1), (60333349270817569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP18.primeP248466710931443
  · exact FacP20.primeP60333349270817569

private theorem hprime_10360 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (797, 1), (14347, 1), (123039184339, 1), (9593395101629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP797
  · exact FacP1.primeP14347
  · exact FacP14.primeP123039184339
  · exact FacP16.primeP9593395101629

private theorem hprime_10361 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (1483, 1), (10803273907679057721061362311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1483
  · exact FacP27.primeP10803273907679057721061362311

private theorem hprime_10362 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (67, 1), (45491, 1), (1893607970347, 1), (29658008602909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP2.primeP45491
  · exact FacP16.primeP1893607970347
  · exact FacP17.primeP29658008602909

private theorem hprime_10363 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (2659, 1), (23677, 1), (31793, 1), (588823047438799399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP2659
  · exact FacP1.primeP23677
  · exact FacP2.primeP31793
  · exact FacP21.primeP588823047438799399

private theorem hprime_10364 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (293767, 1), (11067351772976813065050407477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP293767
  · exact FacP27.primeP11067351772976813065050407477

private theorem hprime_10365 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3250627126490560743231720095956859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3250627126490560743231720095956859

private theorem hprime_10366 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (887, 1), (23341243543075815378081898951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP887
  · exact FacP28.primeP23341243543075815378081898951

private theorem hprime_10367 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (61888143137, 1), (172940453974379970757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP14.primeP61888143137
  · exact FacP23.primeP172940453974379970757

private theorem hprime_10368 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1379072741047, 1), (124048987808261842213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP15.primeP1379072741047
  · exact FacP23.primeP124048987808261842213

private theorem hprime_10369 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (331, 1), (25114389056256981220108200059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP28.primeP25114389056256981220108200059

private theorem hprime_10370 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (76243, 1), (42627278297668389737162009873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP76243
  · exact FacP28.primeP42627278297668389737162009873

private theorem hprime_10371 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (21537411013, 1), (343629382648990918187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP13.primeP21537411013
  · exact FacP23.primeP343629382648990918187

private theorem hprime_10372 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5881, 1), (552328730638560772132733900339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5881
  · exact FacP28.primeP552328730638560772132733900339

private theorem hprime_10373 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1853753497, 1), (1752172784988196910932037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP1853753497
  · exact FacP25.primeP1752172784988196910932037

private theorem hprime_10374 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (2999, 1), (41450804481945934073026475647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2999
  · exact FacP28.primeP41450804481945934073026475647

private theorem hprime_10375 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (48466463883503685368644455491377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP48466463883503685368644455491377

private theorem hprime_10376 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7741, 1), (6598203143927, 1), (63564373650372737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7741
  · exact FacP16.primeP6598203143927
  · exact FacP20.primeP63564373650372737

private theorem hprime_10377 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (359, 1), (11850533769790307991293609567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP359
  · exact FacP27.primeP11850533769790307991293609567

private theorem hprime_10378 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3373, 1), (130079, 1), (7397872214705418789317017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3373
  · exact FacP3.primeP130079
  · exact FacP26.primeP7397872214705418789317017

private theorem hprime_10379 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (53983746643, 1), (90142215506230196839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP14.primeP53983746643
  · exact FacP23.primeP90142215506230196839

private theorem hprime_10380 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (163781, 1), (164922249649, 1), (120151131090700861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP163781
  · exact FacP14.primeP164922249649
  · exact FacP20.primeP120151131090700861

private theorem hprime_10381 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2741, 1), (40824773192715114395992377701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2741
  · exact FacP28.primeP40824773192715114395992377701

private theorem hprime_10382 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (191, 1), (266999, 1), (24789131, 1), (366703619259919853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP4.primeP266999
  · exact FacP8.primeP24789131
  · exact FacP21.primeP366703619259919853

private theorem hprime_10383 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2633, 1), (196986719, 1), (6255614873218524697057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2633
  · exact FacP10.primeP196986719
  · exact FacP24.primeP6255614873218524697057

private theorem hprime_10384 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3244128689025881461551685887234589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP3244128689025881461551685887234589

private theorem hprime_10385 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (113, 1), (428467886112086612098794184279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP113
  · exact FacP28.primeP428467886112086612098794184279

private theorem hprime_10386 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (31, 1), (53, 1), (61, 1), (6944854118870105511098530667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP27.primeP6944854118870105511098530667

private theorem hprime_10387 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10753, 1), (5776149612613, 1), (52221619980653281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10753
  · exact FacP16.primeP5776149612613
  · exact FacP20.primeP52221619980653281

private theorem hprime_10388 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (3301, 1), (7171337, 1), (866327659, 1), (3227117972627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3301
  · exact FacP7.primeP7171337
  · exact FacP11.primeP866327659
  · exact FacP16.primeP3227117972627

private theorem hprime_10389 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3803, 1), (424892860222413656502530166713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3803
  · exact FacP28.primeP424892860222413656502530166713

private theorem hprime_10390 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193645103, 1), (16742975915704158802040153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP193645103
  · exact FacP26.primeP16742975915704158802040153

private theorem hprime_10391 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (11946923, 1), (86635124531, 1), (7475985325087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP8.primeP11946923
  · exact FacP14.primeP86635124531
  · exact FacP16.primeP7475985325087

private theorem hprime_10392 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (193, 1), (1543, 1), (30661, 1), (2382996661553470234919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP193
  · exact FacP0.primeP1543
  · exact FacP2.primeP30661
  · exact FacP23.primeP2382996661553470234919

private theorem hprime_10393 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (19, 1), (53, 1), (48745891, 1), (13995361733, 1), (2101728580033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP9.primeP48745891
  · exact FacP13.primeP13995361733
  · exact FacP16.primeP2101728580033

private theorem hprime_10394 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1011167, 1), (2047627, 1), (3942661, 1), (397096739682311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1011167
  · exact FacP6.primeP2047627
  · exact FacP7.primeP3942661
  · exact FacP18.primeP397096739682311

private theorem hprime_10395 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10427, 1), (310842474008933275214864827007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10427
  · exact FacP28.primeP310842474008933275214864827007

private theorem hprime_10396 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (3029153266703, 1), (1816505114291724127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP16.primeP3029153266703
  · exact FacP21.primeP1816505114291724127

private theorem hprime_10397 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (241, 1), (463701183842946197706172153531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP28.primeP463701183842946197706172153531

private theorem hprime_10398 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (109, 1), (559511, 1), (1296027862512564085872971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP5.primeP559511
  · exact FacP25.primeP1296027862512564085872971

private theorem hprime_10399 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (375120794903, 1), (664516161131596246631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP375120794903
  · exact FacP23.primeP664516161131596246631

def facTablePart_25 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 2661290447059, Q := 2464887909120, lo := 545274, hi := 1090544, k := 16497601571815, N0 := 80922418992368918112147140152012149785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (224579, 1), (14942127799621944282463120321, 1)], hprime := hprime_10000, heq := rfl },
  { C := 3380195, D := 1824768, P := 2661230459221, Q := 2464832348160, lo := 545299, hi := 1090594, k := 16496467925665, N0 := 80918770900989829074854283748250461535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3355536840182037282805485537974309, 1)], hprime := hprime_10001, heq := rfl },
  { C := 3380195, D := 1824768, P := 2661050495707, Q := 2464665665280, lo := 545374, hi := 1090746, k := 16493066987215, N0 := 80907827120246266764454951453521991985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (109, 1), (2039, 1), (27611, 1), (88138733, 1), (101690591539723, 1)], hprime := hprime_10002, heq := rfl },
  { C := 3380195, D := 1824768, P := 2660990507869, Q := 2464610104320, lo := 545399, hi := 1090796, k := 16491933341065, N0 := 80904179357796314261481586327464700535, pe := [(5, 1), (7, 2), (13, 2), (17, 1), (19, 1), (53, 2), (16519, 1), (28817, 1), (4524091571443051327, 1)], hprime := hprime_10003, heq := rfl },
  { C := 3380195, D := 1824768, P := 2660830540301, Q := 2464461941760, lo := 545467, hi := 1090930, k := 16488910284665, N0 := 80894452393287607795498657552950630535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (115673393142467641109766646246721, 1)], hprime := hprime_10004, heq := rfl },
  { C := 3380195, D := 1824768, P := 194065245019, Q := 179743280640, lo := 545483, hi := 1090964, k := 1202566784335, N0 := 430308411929360901072801531264178865, pe := [(5, 1), (7, 1), (20682119, 1), (594451954131227906265727181, 1)], hprime := hprime_10005, heq := rfl },
  { C := 3380195, D := 1824768, P := 2660750556517, Q := 2464387860480, lo := 545500, hi := 1090998, k := 16487398756465, N0 := 80889589130319345585386854017496526735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5639, 1), (613892367097, 1), (968971570430263483, 1)], hprime := hprime_10006, heq := rfl },
  { C := 3380195, D := 1824768, P := 2660630580841, Q := 2464276738560, lo := 545551, hi := 1091098, k := 16485131464165, N0 := 80882294509974566048818724779069035035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2089, 1), (1605564499013762462574242096081, 1)], hprime := hprime_10007, heq := rfl },
  { C := 3380195, D := 1824768, P := 2660570593003, Q := 2464221177600, lo := 545576, hi := 1091149, k := 16483997818015, N0 := 80878647323150602480904469388994437985, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (29, 1), (53, 1), (991, 1), (2593, 1), (7457, 1), (112694753, 1), (332643260297, 1)], hprime := hprime_10008, heq := rfl },
  { C := 3380195, D := 1824768, P := 2660450617327, Q := 2464110055680, lo := 545626, hi := 1091250, k := 16481730525715, N0 := 80871353196199527745815577067123541485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (54976565973970032763646582167499, 1)], hprime := hprime_10009, heq := rfl },
  { C := 3380195, D := 1824768, P := 2660390629489, Q := 2464054494720, lo := 545652, hi := 1091300, k := 16480596879565, N0 := 80867706256072416578640940135327242035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (5570766598711, 1), (3604594573013665057, 1)], hprime := hprime_10010, heq := rfl },
  { C := 3380195, D := 1824768, P := 2660350637597, Q := 2464017454080, lo := 545668, hi := 1091334, k := 16479841115465, N0 := 80865275008338944763624444858255319735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2957, 1), (47026203373, 1), (24114794168256490949, 1)], hprime := hprime_10011, heq := rfl },
  { C := 3380195, D := 1824768, P := 2660290649759, Q := 2463961893120, lo := 545694, hi := 1091384, k := 16478707469315, N0 := 80861628205265640485749595958835852285, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (149, 1), (88789, 1), (474448193, 1), (10902470132685367, 1)], hprime := hprime_10012, heq := rfl },
  { C := 3380195, D := 1824768, P := 2660270653813, Q := 2463943372800, lo := 545702, hi := 1091401, k := 16478329587265, N0 := 80860412622515046645031284730012940735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (184913, 1), (18133483535904150995699888053, 1)], hprime := hprime_10013, heq := rfl },
  { C := 3380195, D := 1824768, P := 2660050698407, Q := 2463739649280, lo := 545795, hi := 1091586, k := 16474172884715, N0 := 80847041815295264710048928555418974485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (21353900515258036322781610028227, 1)], hprime := hprime_10014, heq := rfl },
  { C := 3380195, D := 1824768, P := 2659990710569, Q := 2463684088320, lo := 545820, hi := 1091637, k := 16473039238565, N0 := 80843395423383381100073443753130003035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (115600385256541401617355693270221, 1)], hprime := hprime_10015, heq := rfl },
  { C := 3380195, D := 1824768, P := 2659970714623, Q := 2463665568000, lo := 545828, hi := 1091654, k := 16472661356515, N0 := 80842179977686594148654920556683923485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2963, 1), (144593, 1), (460280852180075858387413, 1)], hprime := hprime_10016, heq := rfl },
  { C := 3380195, D := 1824768, P := 2659930722731, Q := 2463628527360, lo := 545845, hi := 1091687, k := 16471905592415, N0 := 80839749113703781623677831770267130785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 2), (83, 1), (2503, 1), (19391, 1), (506478458806085652707, 1)], hprime := hprime_10017, heq := rfl },
  { C := 3380195, D := 1824768, P := 2659750759217, Q := 2463461844480, lo := 545921, hi := 1091839, k := 16468504653965, N0 := 80828810678058687995970232738235109235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1253047, 1), (2674924701720296242899919687, 1)], hprime := hprime_10018, heq := rfl },
  { C := 3380195, D := 1824768, P := 2659730763271, Q := 2463443324160, lo := 545929, hi := 1091856, k := 16468126771915, N0 := 80827595342004946555991539967690495285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (229, 1), (4677889, 1), (446980891676407307593277, 1)], hprime := hprime_10019, heq := rfl },
  { C := 3380195, D := 1824768, P := 2659690771379, Q := 2463406283520, lo := 545946, hi := 1091889, k := 16467371007815, N0 := 80825164697308225053894112033076633785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (521, 1), (494855334609586416910861304183, 1)], hprime := hprime_10020, heq := rfl },
  { C := 3380195, D := 1824768, P := 2659550799757, Q := 2463276641280, lo := 546005, hi := 1092007, k := 16464725833465, N0 := 80816657728682694264082669129919465735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (141833, 1), (16944293, 1), (31511651, 1), (1079338983491, 1)], hprime := hprime_10021, heq := rfl },
  { C := 3380195, D := 1824768, P := 2659490811919, Q := 2463221080320, lo := 546030, hi := 1092058, k := 16463592187315, N0 := 80813012022039845100606124489514654285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (503, 1), (1487, 1), (147211, 1), (284440238089213234447, 1)], hprime := hprime_10022, heq := rfl },
  { C := 3380195, D := 1824768, P := 2659330844351, Q := 2463072917760, lo := 546098, hi := 1092193, k := 16460569130915, N0 := 80803290539683414206614717010073864285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6763, 1), (173452109, 1), (2856424887661515774977, 1)], hprime := hprime_10023, heq := rfl },
  { C := 3380195, D := 1824768, P := 2659070897053, Q := 2462832153600, lo := 546207, hi := 1092412, k := 16455656664265, N0 := 80787494378043856696506750950611751735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (6053, 1), (9173, 1), (123892735991648989238963, 1)], hprime := hprime_10024, heq := rfl },
  { C := 3380195, D := 1824768, P := 2659030905161, Q := 2462795112960, lo := 546224, hi := 1092446, k := 16454900900165, N0 := 80785064336383885507328390358455951035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5527, 1), (67189, 1), (1288718689774146618066229, 1)], hprime := hprime_10025, heq := rfl },
  { C := 3380195, D := 1824768, P := 2658670978133, Q := 2462461747200, lo := 546376, hi := 1092750, k := 16448099023265, N0 := 80763195606089827476320601417575728735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (85933820593, 1), (38972844754630571861173, 1)], hprime := hprime_10026, heq := rfl },
  { C := 3380195, D := 1824768, P := 2658371038943, Q := 2462183942400, lo := 546503, hi := 1093003, k := 16442430792515, N0 := 80744973925565926123927279834393271485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557815060251461, 1), (6002580553500096899, 1)], hprime := hprime_10027, heq := rfl },
  { C := 3380195, D := 1824768, P := 2658291055159, Q := 2462109861120, lo := 546537, hi := 1093071, k := 16440919264315, N0 := 80740115157962529882848523760899257285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (193, 1), (42811786169, 1), (3585939830615454479, 1)], hprime := hprime_10028, heq := rfl },
  { C := 3380195, D := 1824768, P := 2658191075429, Q := 2462017259520, lo := 546579, hi := 1093155, k := 16439029854065, N0 := 80734041904038994915449760717596987535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2297, 1), (296923516202347, 1), (701238576382193, 1)], hprime := hprime_10029, heq := rfl },
  { C := 3380195, D := 1824768, P := 2658171079483, Q := 2461998739200, lo := 546587, hi := 1093172, k := 16438651972015, N0 := 80732827280665049299829965715411899985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (111103, 1), (740864669, 1), (1312008146230930567, 1)], hprime := hprime_10030, heq := rfl },
  { C := 3380195, D := 1824768, P := 2658071099753, Q := 2461906137600, lo := 546630, hi := 1093256, k := 16436762561765, N0 := 80726754300849128111030778736863294235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (14221, 1), (2742136717, 1), (2769167915597556367, 1)], hprime := hprime_10031, heq := rfl },
  { C := 3380195, D := 1824768, P := 2657931128131, Q := 2461776495360, lo := 546689, hi := 1093375, k := 16434117387415, N0 := 80718252512857497736751323457550375785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (263, 1), (25815575860382536665016391401, 1)], hprime := hprime_10032, heq := rfl },
  { C := 3380195, D := 1824768, P := 2657871140293, Q := 2461720934400, lo := 546714, hi := 1093426, k := 16432983741265, N0 := 80714609026486320179931344941650242735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (257466974039414728081568589424553, 1)], hprime := hprime_10033, heq := rfl },
  { C := 3380195, D := 1824768, P := 2657771160563, Q := 2461628332800, lo := 546757, hi := 1093510, k := 16431094331015, N0 := 80708536731939433437631098124985796985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (419, 1), (6947, 1), (194483, 1), (2525801779, 1), (334381264277, 1)], hprime := hprime_10034, heq := rfl },
  { C := 3380195, D := 1824768, P := 2657651184887, Q := 2461517210880, lo := 546807, hi := 1093612, k := 16428827038715, N0 := 80701250280001544503330335616217492485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (184776817, 1), (79784707667359891869821, 1)], hprime := hprime_10035, heq := rfl },
  { C := 3380195, D := 1824768, P := 2657591197049, Q := 2461461649920, lo := 546833, hi := 1093663, k := 16427693392565, N0 := 80697607177381026236549763590972489035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (677, 1), (1895606057, 1), (3927816947, 1), (39051387919, 1)], hprime := hprime_10036, heq := rfl },
  { C := 3380195, D := 1824768, P := 2657531209211, Q := 2461406088960, lo := 546858, hi := 1093713, k := 16426559746415, N0 := 80693964156992792103349064385153584785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (68443811, 1), (14363635519, 1), (3403730961624551, 1)], hprime := hprime_10037, heq := rfl },
  { C := 3380195, D := 1824768, P := 2657331249751, Q := 2461220885760, lo := 546943, hi := 1093883, k := 16422780925915, N0 := 80681821349598508179645815172723509285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1033, 1), (3238829645926535390767168015823, 1)], hprime := hprime_10038, heq := rfl },
  { C := 3380195, D := 1824768, P := 2657271261913, Q := 2461165324800, lo := 546968, hi := 1093933, k := 16421647279765, N0 := 80678178685550171958624564851084368235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (12186932129, 1), (2429382972526843220057, 1)], hprime := hprime_10039, heq := rfl },
  { C := 3380195, D := 1824768, P := 1848755181349, Q := 1712314705920, lo := 5470369, hi := 10940734, k := 1142364470065, N0 := 39051920608934914243747715950477411535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11243, 1), (417383, 1), (381231177673, 1), (905210856257, 1)], hprime := hprime_10040, heq := rfl },
  { C := 3380195, D := 1824768, P := 2657031310561, Q := 2460943080960, lo := 547070, hi := 1094137, k := 16417112695165, N0 := 80663608851679668410338291758788796035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2749, 1), (1216790028736888145333353523141, 1)], hprime := hprime_10041, heq := rfl },
  { C := 3380195, D := 1824768, P := 2656931330831, Q := 2460850479360, lo := 547112, hi := 1094222, k := 16415223284915, N0 := 80657538475886078118235077395399998285, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (15413382778159964707939410408727, 1)], hprime := hprime_10042, heq := rfl },
  { C := 3380195, D := 1824768, P := 2656851347047, Q := 2460776398080, lo := 547146, hi := 1094289, k := 16413711756715, N0 := 80652682339715774151712251543541158485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (811, 1), (38417443, 1), (144705619, 1), (2201237705981, 1)], hprime := hprime_10043, heq := rfl },
  { C := 3380195, D := 1824768, P := 2656751367317, Q := 2460683796480, lo := 547189, hi := 1094374, k := 16411822346465, N0 := 80646612375083604527508401277282856735, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (63099075088380444745897919385713, 1)], hprime := hprime_10044, heq := rfl },
  { C := 3380195, D := 1824768, P := 2656631391641, Q := 2460572674560, lo := 547240, hi := 1094476, k := 16409555054165, N0 := 80639328719043376134923314629001925035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (32089960628899, 1), (165143351477626261, 1)], hprime := hprime_10045, heq := rfl },
  { C := 3380195, D := 1824768, P := 2656571403803, Q := 2460517113600, lo := 547265, hi := 1094527, k := 16408421408015, N0 := 80635687014371688139000580534000607985, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (1283, 1), (470297, 1), (1277699, 1), (33610289, 1), (583912919, 1)], hprime := hprime_10046, heq := rfl },
  { C := 3380195, D := 1824768, P := 2656551407857, Q := 2460498593280, lo := 547273, hi := 1094544, k := 16408043525965, N0 := 80634473131088299725599640906650413235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3348913, 1), (83736221, 1), (11923843399459921093, 1)], hprime := hprime_10047, heq := rfl },
  { C := 3380195, D := 1824768, P := 2656491420019, Q := 2460443032320, lo := 547299, hi := 1094595, k := 16406909879815, N0 := 80630831536059657241116737237550561785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (996960749767, 1), (3353789586169324039877, 1)], hprime := hprime_10048, heq := rfl },
  { C := 3380195, D := 1824768, P := 1794166248769, Q := 1661754232320, lo := 54761400, hi := 109522797, k := 110746473565, N0 := 36779759338136417108125744192273968035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (571, 1), (1373, 1), (525937, 1), (217586689840845684287, 1)], hprime := hprime_10049, heq := rfl },
  { C := 3380195, D := 1824768, P := 2655671586233, Q := 2459683699200, lo := 547647, hi := 1095291, k := 16391416715765, N0 := 80581071312170464229744307440112756235, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (6427, 1), (4125994245167, 1), (947451989201537, 1)], hprime := hprime_10050, heq := rfl },
  { C := 3380195, D := 1824768, P := 2655651590287, Q := 2459665178880, lo := 547656, hi := 1095308, k := 16391038833715, N0 := 80579857840048496484242731909893057485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4649, 1), (718753023208266517126075790311, 1)], hprime := hprime_10051, heq := rfl },
  { C := 3380195, D := 1824768, P := 2655591602449, Q := 2459609617920, lo := 547681, hi := 1095359, k := 16389905187565, N0 := 80576217478504116003457920532184694035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (685759, 1), (19701678239, 1), (7977800616163039, 1)], hprime := hprime_10052, heq := rfl },
  { C := 3380195, D := 1824768, P := 2655531614611, Q := 2459554056960, lo := 547707, hi := 1095410, k := 16388771541415, N0 := 80572577199192019656252981973902429785, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (6967, 1), (16111, 1), (327107339285480764996577, 1)], hprime := hprime_10053, heq := rfl },
  { C := 3380195, D := 1824768, P := 2655251671367, Q := 2459294772480, lo := 547826, hi := 1095649, k := 16383481192715, N0 := 80555590316362438024408253758774730485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (430081, 1), (665809301341, 1), (1666518977205637, 1)], hprime := hprime_10054, heq := rfl },
  { C := 3380195, D := 1824768, P := 2655171687583, Q := 2459220691200, lo := 547860, hi := 1095717, k := 16381969664515, N0 := 80550737250197408378200679832156927485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (4583, 1), (576832609781, 1), (14196869341812637, 1)], hprime := hprime_10055, heq := rfl },
  { C := 3380195, D := 1824768, P := 2655131695691, Q := 2459183650560, lo := 547877, hi := 1095751, k := 16381213900415, N0 := 80548310771936416310816808081798758785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (49451, 1), (344828873, 1), (195880168818158048233, 1)], hprime := hprime_10056, heq := rfl },
  { C := 3380195, D := 1824768, P := 2655071707853, Q := 2459128089600, lo := 547902, hi := 1095802, k := 16380080254265, N0 := 80544671123071831654390894472449921735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (7523, 1), (14321773157208742218932539553, 1)], hprime := hprime_10057, heq := rfl },
  { C := 3380195, D := 1824768, P := 1848655201619, Q := 1712222104320, lo := 5479135, hi := 10958267, k := 1140475059815, N0 := 39047696896135350376988449832522981785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (191686694509, 1), (649789720375630282027, 1)], hprime := hprime_10058, heq := rfl },
  { C := 3380195, D := 1824768, P := 2654931736231, Q := 2458998447360, lo := 547962, hi := 1095921, k := 16377435079915, N0 := 80536178928846683531096601459515243285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83089, 1), (40193906886480283241393029031, 1)], hprime := hprime_10059, heq := rfl },
  { C := 3380195, D := 1824768, P := 2654891744339, Q := 2458961406720, lo := 547979, hi := 1095955, k := 16376679315815, N0 := 80533752669871782486592390560960005785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (617948663143423, 1), (5404285366163163133, 1)], hprime := hprime_10060, heq := rfl },
  { C := 3380195, D := 1824768, P := 2654871748393, Q := 2458942886400, lo := 547988, hi := 1095972, k := 16376301433765, N0 := 80532539554089712653270263914920070235, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (11555434642983012145991671096601, 1)], hprime := hprime_10061, heq := rfl },
  { C := 3380195, D := 1824768, P := 1848635205673, Q := 1712203584000, lo := 5480892, hi := 10961780, k := 1140097177765, N0 := 39046852180986198981496554215407462235, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (7457, 1), (113054897, 1), (44665971528216419387, 1)], hprime := hprime_10062, heq := rfl },
  { C := 3380195, D := 1824768, P := 2654591805149, Q := 2458683601920, lo := 548107, hi := 1096211, k := 16371011085065, N0 := 80515556892517383211859007096998796535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2969, 1), (48893879880350330628864741907, 1)], hprime := hprime_10063, heq := rfl },
  { C := 3380195, D := 1824768, P := 2654571809203, Q := 2458665081600, lo := 548115, hi := 1096228, k := 16370633203015, N0 := 80514343913789120267836668483335692985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (97670299, 1), (106413709559, 1), (2155954661171, 1)], hprime := hprime_10064, heq := rfl },
  { C := 3380195, D := 1824768, P := 2654391845689, Q := 2458498398720, lo := 548192, hi := 1096381, k := 16367232264565, N0 := 80503427516396174439534985057498257035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (22391, 1), (2063993213, 1), (75797075522202691, 1)], hprime := hprime_10065, heq := rfl },
  { C := 3380195, D := 1824768, P := 194028214967, Q := 179708981760, lo := 548206, hi := 1096409, k := 1196366084795, N0 := 430144207332730531633110897085793605, pe := [(5, 1), (7, 1), (179, 1), (121021, 1), (2331291371, 1), (243352442741727827, 1)], hprime := hprime_10066, heq := rfl },
  { C := 3380195, D := 1824768, P := 2654291865959, Q := 2458405797120, lo := 548235, hi := 1096466, k := 16365342854315, N0 := 80497363170970087276622444118690067285, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (167, 1), (3229, 1), (461333, 1), (7691801681, 1), (40569421667, 1)], hprime := hprime_10067, heq := rfl },
  { C := 3380195, D := 1824768, P := 2654171890283, Q := 2458294675200, lo := 548286, hi := 1096569, k := 16363075562015, N0 := 80490086257977157837586928663349269985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18232853, 1), (183062966612107583798721263, 1)], hprime := hprime_10068, heq := rfl },
  { C := 3380195, D := 1824768, P := 2654051914607, Q := 2458183553280, lo := 548337, hi := 1096671, k := 16360808269715, N0 := 80482809673913364932870904485712869485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (567187643849, 1), (5884222710130929572711, 1)], hprime := hprime_10069, heq := rfl },
  { C := 3380195, D := 1824768, P := 2653971930823, Q := 2458109472000, lo := 548371, hi := 1096739, k := 16359296741515, N0 := 80477958800609245515459939077124378485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (3547, 1), (1414737695843, 1), (51157489065538243, 1)], hprime := hprime_10070, heq := rfl },
  { C := 3380195, D := 1824768, P := 2653731979471, Q := 2457887228160, lo := 548474, hi := 1096944, k := 16354762156915, N0 := 80463407057841251354745686258570630285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (83, 1), (263, 1), (1268846491673, 1), (63705466275097, 1)], hprime := hprime_10071, heq := rfl },
  { C := 3380195, D := 1824768, P := 2653691987579, Q := 2457850187520, lo := 548491, hi := 1096978, k := 16354006392815, N0 := 80460981895296805424639779619030048785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1323169, 1), (4769117, 1), (528743166293516666183, 1)], hprime := hprime_10072, heq := rfl },
  { C := 3380195, D := 1824768, P := 2653631999741, Q := 2457794626560, lo := 548516, hi := 1097030, k := 16352872746665, N0 := 80457344220007039974130813675907592535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (267277, 1), (12482938727482245895172510017, 1)], hprime := hprime_10073, heq := rfl },
  { C := 3380195, D := 1824768, P := 2653492028119, Q := 2457664984320, lo := 548576, hi := 1097149, k := 16350227572315, N0 := 80448856630789803331309398550834469285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3433250437, 1), (3652329199, 1), (266046292110293, 1)], hprime := hprime_10074, heq := rfl },
  { C := 3380195, D := 1824768, P := 2653452036227, Q := 2457627943680, lo := 548593, hi := 1097183, k := 16349471808215, N0 := 80446431687531448424083152763096818985, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (67, 1), (294617141547261435727639852393, 1)], hprime := hprime_10075, heq := rfl },
  { C := 3380195, D := 1824768, P := 2653272072713, Q := 2457461260800, lo := 548670, hi := 1097337, k := 16346070869765, N0 := 80435519895146414076254347225120938235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (20952677, 1), (873204359, 1), (182307776325950323, 1)], hprime := hprime_10076, heq := rfl },
  { C := 3380195, D := 1824768, P := 2652852157847, Q := 2457072334080, lo := 548850, hi := 1097697, k := 16338135346715, N0 := 80410061924377945273282682983090688485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (75277, 1), (232117, 1), (3350107, 1), (56963307776429653, 1)], hprime := hprime_10077, heq := rfl },
  { C := 3380195, D := 1824768, P := 2652832161901, Q := 2457053813760, lo := 548858, hi := 1097714, k := 16337757464665, N0 := 80408849740561762287199114957213210535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (29418913, 1), (6667162493174591359386829, 1)], hprime := hprime_10078, heq := rfl },
  { C := 3380195, D := 1824768, P := 2652792170009, Q := 2457016773120, lo := 548875, hi := 1097748, k := 16337001700565, N0 := 80406425400340157692891936511933621035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67789741, 1), (49185774502114646895450349, 1)], hprime := hprime_10079, heq := rfl },
  { C := 3380195, D := 1824768, P := 2652592210549, Q := 2456831569920, lo := 548961, hi := 1097919, k := 16333222880065, N0 := 80394304247447362278555196415043001535, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (15363079607496598437891248140877, 1)], hprime := hprime_10080, heq := rfl },
  { C := 3380195, D := 1824768, P := 2652232283521, Q := 2456498204160, lo := 549115, hi := 1098228, k := 16326421003165, N0 := 80372488474744286272985503184570664035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2789, 1), (1195010261422061095784466837181, 1)], hprime := hprime_10081, heq := rfl },
  { C := 3380195, D := 1824768, P := 2652192291629, Q := 2456461163520, lo := 549132, hi := 1098262, k := 16325665239065, N0 := 80370064682737909235877476868798402535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (39076801229, 1), (51484258519, 1), (1656584461559, 1)], hprime := hprime_10082, heq := rfl },
  { C := 3380195, D := 1824768, P := 2652172295683, Q := 2456442643200, lo := 549141, hi := 1098279, k := 16325287357015, N0 := 80368852800440101406253442514149954985, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (557, 1), (20847952602529159779513046721, 1)], hprime := hprime_10083, heq := rfl },
  { C := 3380195, D := 1824768, P := 2652072315953, Q := 2456350041600, lo := 549184, hi := 1098365, k := 16323397946765, N0 := 80362793526004869147433058773284549235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (40150380593993574537386398393883, 1)], hprime := hprime_10084, heq := rfl },
  { C := 3380195, D := 1824768, P := 2651952340277, Q := 2456238919680, lo := 549235, hi := 1098468, k := 16321130654465, N0 := 80355522698200965593308131955475092735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3332180082861329694932951770909189, 1)], hprime := hprime_10085, heq := rfl },
  { C := 3380195, D := 1824768, P := 2651932344331, Q := 2456220399360, lo := 549244, hi := 1098485, k := 16320752772415, N0 := 80354310925546203275123928026728110785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (919, 1), (12137162197, 1), (298737159865827115913, 1)], hprime := hprime_10086, heq := rfl },
  { C := 3380195, D := 1824768, P := 2651872356493, Q := 2456164838400, lo := 549270, hi := 1098536, k := 16319619126265, N0 := 80350675662403439076291231453437897735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 2), (31, 2), (53, 1), (3377033410123, 1), (64253076228197, 1)], hprime := hprime_10087, heq := rfl },
  { C := 3380195, D := 1824768, P := 2651772376763, Q := 2456072236800, lo := 549312, hi := 1098622, k := 16317729716015, N0 := 80344617073237241263969787874456651985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (479, 1), (526763, 1), (12113873, 1), (12247451272415431, 1)], hprime := hprime_10088, heq := rfl },
  { C := 3380195, D := 1824768, P := 2651532425411, Q := 2455849992960, lo := 549415, hi := 1098828, k := 16313195131415, N0 := 80330077391204253361636881905064119785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (33321949, 1), (636738150098114875707163, 1)], hprime := hprime_10089, heq := rfl },
  { C := 3380195, D := 1824768, P := 2651392453789, Q := 2455720350720, lo := 549476, hi := 1098948, k := 16310549957065, N0 := 80321596517623554294505080366455764535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (105640273, 1), (31529388731878441466157533, 1)], hprime := hprime_10090, heq := rfl },
  { C := 3380195, D := 1824768, P := 2651152502437, Q := 2455498106880, lo := 549579, hi := 1099154, k := 16306015372465, N0 := 80307058918808431109528952489191078735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3313, 1), (2276741, 1), (20518370723, 1), (21517336820171, 1)], hprime := hprime_10091, heq := rfl },
  { C := 3380195, D := 1824768, P := 2651092514599, Q := 2455442545920, lo := 549604, hi := 1099206, k := 16304881726315, N0 := 80303424724685360647234602568440155285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (409712487962363, 1), (8127698773421356693, 1)], hprime := hprime_10092, heq := rfl },
  { C := 3380195, D := 1824768, P := 2651032526761, Q := 2455386984960, lo := 549630, hi := 1099257, k := 16303748080165, N0 := 80299790612794574318520125467115331035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1059322619, 1), (3143394587177031064629211, 1)], hprime := hprime_10093, heq := rfl },
  { C := 3380195, D := 1824768, P := 2650972538923, Q := 2455331424000, lo := 549656, hi := 1099309, k := 16302614434015, N0 := 80296156583136072123385521185216605985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (978343, 1), (13079459, 1), (8972812054517323643, 1)], hprime := hprime_10094, heq := rfl },
  { C := 3380195, D := 1824768, P := 2650872559193, Q := 2455238822400, lo := 549699, hi := 1099395, k := 16300725023765, N0 := 80290100049776977650560898091887840235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (59159, 1), (134291, 1), (115664359, 1), (3623326292063059, 1)], hprime := hprime_10095, heq := rfl },
  { C := 3380195, D := 1824768, P := 2650752583517, Q := 2455127700480, lo := 549750, hi := 1099498, k := 16298457731465, N0 := 80282832511264439439630884051122351735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (201661, 1), (16508723891387940516570710449, 1)], hprime := hprime_10096, heq := rfl },
  { C := 3380195, D := 1824768, P := 2650692595679, Q := 2455072139520, lo := 549776, hi := 1099550, k := 16297324085315, N0 := 80279198865356596534535686259878756285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (109, 1), (337, 1), (48239, 1), (114729833, 1), (268444723578289, 1)], hprime := hprime_10097, heq := rfl },
  { C := 3380195, D := 1824768, P := 2650632607841, Q := 2455016578560, lo := 549802, hi := 1099601, k := 16296190439165, N0 := 80275565301681037763020361288061260035, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (157, 1), (51311003, 1), (19687247873, 1), (96725549719, 1)], hprime := hprime_10098, heq := rfl },
  { C := 3380195, D := 1824768, P := 2650392656489, Q := 2454794334720, lo := 549905, hi := 1099808, k := 16291655854565, N0 := 80261031869301644012757789595052267035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 2), (1361, 1), (8351830740401, 1), (190503866966137, 1)], hprime := hprime_10099, heq := rfl },
  { C := 3380195, D := 1824768, P := 2650372660543, Q := 2454775814400, lo := 549914, hi := 1099825, k := 16291277972515, N0 := 80259820809326677518932483434664811485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (1579, 1), (6944657, 1), (126446093, 1), (14373287181223, 1)], hprime := hprime_10100, heq := rfl },
  { C := 3380195, D := 1824768, P := 2650252684867, Q := 2454664692480, lo := 549966, hi := 1099928, k := 16289010680215, N0 := 80252554641352208201000349717667642985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (34381, 1), (167668561, 1), (435208181, 1), (2637159653, 1)], hprime := hprime_10101, heq := rfl },
  { C := 3380195, D := 1824768, P := 1848415250267, Q := 1711999860480, lo := 5500293, hi := 11000583, k := 1135940475215, N0 := 39037560917382283944004769769594807985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (55820974093077400593427713141191, 1)], hprime := hprime_10102, heq := rfl },
  { C := 3380195, D := 1824768, P := 2649832770001, Q := 2454275765760, lo := 550146, hi := 1100290, k := 16281075157165, N0 := 80227125643758515796003875520099678035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (257, 1), (797, 1), (8669, 1), (994581083, 1), (21166220565907, 1)], hprime := hprime_10103, heq := rfl },
  { C := 3380195, D := 1824768, P := 135552020897, Q := 125548315200, lo := 550194, hi := 1100384, k := 832785812285, N0 := 209940531701939810317297815597675715, pe := [(5, 1), (7, 1), (23, 1), (106321, 1), (2452908565148980289062494103, 1)], hprime := hprime_10104, heq := rfl },
  { C := 3380195, D := 1824768, P := 2649672802433, Q := 2454127603200, lo := 550215, hi := 1100428, k := 16278052100765, N0 := 80217439466462739585637865180930811235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (999637632619, 1), (3327659887501246742131, 1)], hprime := hprime_10105, heq := rfl },
  { C := 3380195, D := 1824768, P := 2649532830811, Q := 2453997960960, lo := 550276, hi := 1100549, k := 16275406926415, N0 := 80208964541017259514116864247476964785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (439, 1), (2963, 1), (111176151378298078255104569, 1)], hprime := hprime_10106, heq := rfl },
  { C := 3380195, D := 1824768, P := 2649492838919, Q := 2453960920320, lo := 550293, hi := 1100583, k := 16274651162315, N0 := 80206543215979406484405022514487679285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (307, 1), (2029, 1), (10501, 1), (353237, 1), (46434799056740999, 1)], hprime := hprime_10107, heq := rfl },
  { C := 3380195, D := 1824768, P := 2649432851081, Q := 2453905359360, lo := 550319, hi := 1100635, k := 16273517516165, N0 := 80202911296949530384487153931192167035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (67, 2), (503, 1), (619, 1), (1091, 1), (10524653, 1), (12190265637763, 1)], hprime := hprime_10108, heq := rfl },
  { C := 3380195, D := 1824768, P := 2649372863243, Q := 2453849798400, lo := 550345, hi := 1100687, k := 16272383870015, N0 := 80199279460151938418149158167322753985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (475100141939823692533687735359277, 1)], hprime := hprime_10109, heq := rfl },
  { C := 3380195, D := 1824768, P := 2649232891621, Q := 2453720156160, lo := 550405, hi := 1100807, k := 16269738695665, N0 := 80190805494083106571726673460506731535, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (58217, 1), (281378849646356239357992359, 1)], hprime := hprime_10110, heq := rfl },
  { C := 3380195, D := 1824768, P := 2649072924053, Q := 2453571993600, lo := 550474, hi := 1100945, k := 16266715639265, N0 := 80181121509648240590157271639367176735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (241, 1), (1217, 1), (235620674431, 1), (2091876343755949, 1)], hprime := hprime_10111, heq := rfl },
  { C := 3380195, D := 1824768, P := 2649052928107, Q := 2453553473280, lo := 550483, hi := 1100963, k := 16266337757215, N0 := 80179911052710024409251032821437781985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3324897825117562695801411271882139, 1)], hprime := hprime_10112, heq := rfl },
  { C := 3380195, D := 1824768, P := 2648952948377, Q := 2453460871680, lo := 550526, hi := 1101049, k := 16264448346965, N0 := 80173858905072750394019626764167640235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (471769, 1), (3423317, 1), (294083707212215969099, 1)], hprime := hprime_10113, heq := rfl },
  { C := 3380195, D := 1824768, P := 2648772984863, Q := 2453294188800, lo := 550604, hi := 1101204, k := 16261047408515, N0 := 80162965614951646101662205597064079485, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (197, 1), (17959, 1), (124815013, 1), (18679543570528187, 1)], hprime := hprime_10114, heq := rfl },
  { C := 3380195, D := 1824768, P := 2648653009187, Q := 2453183066880, lo := 550656, hi := 1101308, k := 16258780116215, N0 := 80155703832698997241323288916125534985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (128732183, 1), (262072527181, 1), (3397351927117, 1)], hprime := hprime_10115, heq := rfl },
  { C := 3380195, D := 1824768, P := 2648453049727, Q := 2452997863680, lo := 550742, hi := 1101481, k := 16255001295715, N0 := 80143601593231552550357297287237731485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (174915376088766660956507300080181, 1)], hprime := hprime_10116, heq := rfl },
  { C := 3380195, D := 1824768, P := 2648393061889, Q := 2452942302720, lo := 550768, hi := 1101533, k := 16253867649565, N0 := 80139971099561268099157224240661272035, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (157, 1), (191, 1), (12919, 1), (11881913, 1), (3556457238663727, 1)], hprime := hprime_10117, heq := rfl },
  { C := 3380195, D := 1824768, P := 2648353069997, Q := 2452905262080, lo := 550785, hi := 1101567, k := 16253111885465, N0 := 80137550816132347428123771553735909735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8501, 1), (390911802407665653893135288489, 1)], hprime := hprime_10118, heq := rfl },
  { C := 3380195, D := 1824768, P := 2648273086213, Q := 2452831180800, lo := 550820, hi := 1101637, k := 16251600357265, N0 := 80132710358917551597496696605786650735, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 2), (379, 1), (383, 1), (1831, 1), (5485950853606605727073, 1)], hprime := hprime_10119, heq := rfl },
  { C := 3380195, D := 1824768, P := 2648173106483, Q := 2452738579200, lo := 550863, hi := 1101723, k := 16249710947015, N0 := 80126659992979767143162534969415324985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2137, 1), (4003, 1), (388418280578686616472142249, 1)], hprime := hprime_10120, heq := rfl },
  { C := 3380195, D := 1824768, P := 2647853171347, Q := 2452442254080, lo := 551002, hi := 1102000, k := 16243664834215, N0 := 80107300356981494049450843695647600985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1872691, 1), (1773857410141943676355991729, 1)], hprime := hprime_10121, heq := rfl },
  { C := 3380195, D := 1824768, P := 2647753191617, Q := 2452349652480, lo := 551045, hi := 1102087, k := 16241775423965, N0 := 80101250950420357820215198285914099235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (81243893, 1), (40884746262350474124081773, 1)], hprime := hprime_10122, heq := rfl },
  { C := 3380195, D := 1824768, P := 2647733195671, Q := 2452331132160, lo := 551053, hi := 1102104, k := 16241397541915, N0 := 80100041096518891952228026810442765285, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (677, 1), (14169413, 1), (12499613219, 1), (125347621241, 1)], hprime := hprime_10123, heq := rfl },
  { C := 3380195, D := 1824768, P := 2647573228103, Q := 2452182969600, lo := 551123, hi := 1102243, k := 16238374485515, N0 := 80090362594236301542650146284376490485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (331, 1), (262171103, 1), (168598738736237124649, 1)], hprime := hprime_10124, heq := rfl },
  { C := 3380195, D := 1824768, P := 2647393264589, Q := 2452016286720, lo := 551201, hi := 1102399, k := 16234973547065, N0 := 80079474978142802467303949657673774535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (4444697, 1), (43948379851746534204608341, 1)], hprime := hprime_10125, heq := rfl },
  { C := 3380195, D := 1824768, P := 2647373268643, Q := 2451997766400, lo := 551209, hi := 1102416, k := 16234595665015, N0 := 80078265288705904866476523821054638985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (601, 1), (188877789625669, 1), (29253108814169231, 1)], hprime := hprime_10126, heq := rfl },
  { C := 3380195, D := 1824768, P := 2647333276751, Q := 2451960725760, lo := 551227, hi := 1102451, k := 16233839900915, N0 := 80075845937242871042681629754291734285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8543, 1), (36583, 1), (65846257, 1), (161359096303059623, 1)], hprime := hprime_10127, heq := rfl },
  { C := 3380195, D := 1824768, P := 2647253292967, Q := 2451886644480, lo := 551261, hi := 1102520, k := 16232328372715, N0 := 80071007343959848906531672046667390485, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (1500681190132297, 1), (53965440976670407, 1)], hprime := hprime_10128, heq := rfl },
  { C := 3380195, D := 1824768, P := 2647153313237, Q := 2451794042880, lo := 551305, hi := 1102607, k := 16230438962465, N0 := 80064959307936781570293906960702208735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (181614005639981, 1), (18281249831886266969, 1)], hprime := hprime_10129, heq := rfl },
  { C := 3380195, D := 1824768, P := 2647093325399, Q := 2451738481920, lo := 551331, hi := 1102659, k := 16229305316315, N0 := 80061330595965986679991078335024565285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (214189, 1), (20610827, 1), (1367333059, 1), (6626596849, 1)], hprime := hprime_10130, heq := rfl },
  { C := 3380195, D := 1824768, P := 2647033337561, Q := 2451682920960, lo := 551357, hi := 1102711, k := 16228171670165, N0 := 80057701966227475923268122528773021035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (151, 1), (167, 1), (2158204530819938289218867357, 1)], hprime := hprime_10131, heq := rfl },
  { C := 3380195, D := 1824768, P := 2646953353777, Q := 2451608839680, lo := 551392, hi := 1102780, k := 16226660141965, N0 := 80052863921159681344317316950656005235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (4817, 1), (135675887576941, 1), (390721165131049, 1)], hprime := hprime_10132, heq := rfl },
  { C := 3380195, D := 1824768, P := 2646893365939, Q := 2451553278720, lo := 551418, hi := 1102832, k := 16225526495815, N0 := 80049235483296500232614064389732025785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2393, 1), (6563, 1), (211360982652280980008713001, 1)], hprime := hprime_10133, heq := rfl },
  { C := 3380195, D := 1824768, P := 2646853374047, Q := 2451516238080, lo := 551435, hi := 1102867, k := 16224770731715, N0 := 80046816570405648454578492026574983485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (66373, 1), (81174967, 1), (88012668758735167747, 1)], hprime := hprime_10134, heq := rfl },
  { C := 3380195, D := 1824768, P := 2646773390263, Q := 2451442156800, lo := 551470, hi := 1102936, k := 16223259203515, N0 := 80041978854266990409947177726162364485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (151, 1), (349, 1), (13877327, 1), (197330637326030453741, 1)], hprime := hprime_10135, heq := rfl },
  { C := 3380195, D := 1824768, P := 2646433459181, Q := 2451127311360, lo := 551617, hi := 1103231, k := 16216835208665, N0 := 80021420191617995702931569534693034535, pe := [(5, 1), (7, 2), (13, 2), (41, 1), (53, 1), (89, 1), (9993180523578879756200540551, 1)], hprime := hprime_10136, heq := rfl },
  { C := 3380195, D := 1824768, P := 2646053536207, Q := 2450775425280, lo := 551782, hi := 1103562, k := 16209655449715, N0 := 79998445987601798694655174576536729485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (9397656764782278341052895688863, 1)], hprime := hprime_10137, heq := rfl },
  { C := 3380195, D := 1824768, P := 1848215290807, Q := 1711814657280, lo := 5518055, hi := 11036106, k := 1132161654715, N0 := 39029115273482645771383481954584764485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (277, 1), (337, 1), (131116073521, 1), (7778339842842523, 1)], hprime := hprime_10138, heq := rfl },
  { C := 3380195, D := 1824768, P := 2645893568639, Q := 2450627262720, lo := 551852, hi := 1103701, k := 16206632393315, N0 := 79988773625329756925707797900952528285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1301, 1), (242731, 1), (509477, 1), (194586949, 1), (105949994593, 1)], hprime := hprime_10139, heq := rfl },
  { C := 3380195, D := 1824768, P := 2645833580801, Q := 2450571701760, lo := 551878, hi := 1103753, k := 16205498747165, N0 := 79985146640236928840582298483222968035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8233, 1), (193051, 1), (2086853240613641108755723, 1)], hprime := hprime_10140, heq := rfl },
  { C := 3380195, D := 1824768, P := 2645773592963, Q := 2450516140800, lo := 551904, hi := 1103805, k := 16204365101015, N0 := 79981519737376384889036671884919506985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (81853, 1), (1307091800997836196954786673, 1)], hprime := hprime_10141, heq := rfl },
  { C := 3380195, D := 1824768, P := 2645653617287, Q := 2450405018880, lo := 551956, hi := 1103910, k := 16202097808715, N0 := 79974266178352149386685037146590882485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (331, 1), (349, 1), (125692471, 1), (17569401209102943547, 1)], hprime := hprime_10142, heq := rfl },
  { C := 3380195, D := 1824768, P := 2645473653773, Q := 2450238336000, lo := 552035, hi := 1104066, k := 16198696870265, N0 := 79963386456557927135006631184793689735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3315918990526971890317504921616989, 1)], hprime := hprime_10143, heq := rfl },
  { C := 3380195, D := 1824768, P := 2645453657827, Q := 2450219815680, lo := 552043, hi := 1104084, k := 16198318988215, N0 := 79962177644265393625697848755386278985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (12953, 1), (17048845249, 1), (2145032972775149341, 1)], hprime := hprime_10144, heq := rfl },
  { C := 3380195, D := 1824768, P := 2645273694313, Q := 2450053132800, lo := 552122, hi := 1104240, k := 16194918049765, N0 := 79951298744794012709818170987850078235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2459, 1), (3011, 1), (1449479, 1), (342968441, 1), (900747126599, 1)], hprime := hprime_10145, heq := rfl },
  { C := 3380195, D := 1824768, P := 2645233702421, Q := 2450016092160, lo := 552139, hi := 1104275, k := 16194162285665, N0 := 79948881312084275336220309374362821535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4007, 1), (1211603, 1), (35835188351, 1), (19056175817279, 1)], hprime := hprime_10146, heq := rfl },
  { C := 3380195, D := 1824768, P := 2645053738907, Q := 2449849409280, lo := 552217, hi := 1104432, k := 16190761347215, N0 := 79938003317168019889719232620513711985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (311, 1), (916057, 1), (375337061395265208644747, 1)], hprime := hprime_10147, heq := rfl },
  { C := 3380195, D := 1824768, P := 2644993751069, Q := 2449793848320, lo := 552244, hi := 1104484, k := 16189627701065, N0 := 79934377483327169674711952674749540535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (39936337920619905960001874889023, 1)], hprime := hprime_10148, heq := rfl },
  { C := 3380195, D := 1824768, P := 2644753799717, Q := 2449571604480, lo := 552348, hi := 1104693, k := 16185093116465, N0 := 79919874970286610150481561085953846735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1549, 1), (6109769, 1), (50025712301528994267767, 1)], hprime := hprime_10149, heq := rfl },
  { C := 3380195, D := 1824768, P := 2644733803771, Q := 2449553084160, lo := 552357, hi := 1104711, k := 16184715234415, N0 := 79918666486923213175492269934250832785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (113, 1), (419, 1), (3851, 1), (271281497836481077752841, 1)], hprime := hprime_10150, heq := rfl },
  { C := 3380195, D := 1824768, P := 2644333884851, Q := 2449182677760, lo := 552531, hi := 1105060, k := 16177157593415, N0 := 79894498738408570125903479353466201785, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (29, 1), (53, 1), (1071661, 1), (895833346637373689659069, 1)], hprime := hprime_10151, heq := rfl },
  { C := 3380195, D := 1824768, P := 2644093933499, Q := 2448960433920, lo := 552636, hi := 1105269, k := 16172623008815, N0 := 79879999843588512479187491819418872785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (4885871257, 1), (52151333493568370620399, 1)], hprime := hprime_10152, heq := rfl },
  { C := 3380195, D := 1824768, P := 2643893974039, Q := 2448775230720, lo := 552724, hi := 1105444, k := 16168844188315, N0 := 79867918436299714961789281111809533285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (174313690837324912342807558326461, 1)], hprime := hprime_10153, heq := rfl },
  { C := 3380195, D := 1824768, P := 2643833986201, Q := 2448719669760, lo := 552750, hi := 1105497, k := 16167710542165, N0 := 79864294192283024662659542341616613035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (254754602760117464912229995188493, 1)], hprime := hprime_10154, heq := rfl },
  { C := 3380195, D := 1824768, P := 2643494055119, Q := 2448404824320, lo := 552898, hi := 1105794, k := 16161286547315, N0 := 79843758362798257712988620344127494285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (472994036686106796084171797897737, 1)], hprime := hprime_10155, heq := rfl },
  { C := 3380195, D := 1824768, P := 2643374079443, Q := 2448293702400, lo := 552951, hi := 1105899, k := 16159019255015, N0 := 79836511053427616362707319882182408985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (131, 2), (337, 1), (1019, 1), (63347, 1), (145382361762853399, 1)], hprime := hprime_10156, heq := rfl },
  { C := 3380195, D := 1824768, P := 2643174119983, Q := 2448108499200, lo := 553038, hi := 1106074, k := 16155240434515, N0 := 79824432935430184188504021951617037485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (8171, 1), (1133854291, 1), (12320210252787706331, 1)], hprime := hprime_10157, heq := rfl },
  { C := 3380195, D := 1824768, P := 2643054144307, Q := 2447997377280, lo := 553091, hi := 1106179, k := 16152973142215, N0 := 79817186503203906929741364896883676985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (965577619, 1), (4755301021, 1), (55449877610297, 1)], hprime := hprime_10158, heq := rfl },
  { C := 3380195, D := 1824768, P := 2642994156469, Q := 2447941816320, lo := 553117, hi := 1106231, k := 16151839496065, N0 := 79813563410439194500729845598656145535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (247450603, 1), (36961899467, 1), (361865047658509, 1)], hprime := hprime_10159, heq := rfl },
  { C := 3380195, D := 1824768, P := 2642954164577, Q := 2447904775680, lo := 553135, hi := 1106266, k := 16151083731965, N0 := 79811148060947321844488762077296735235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (168310144141151, 1), (19663734416024913839, 1)], hprime := hprime_10160, heq := rfl },
  { C := 3380195, D := 1824768, P := 2642894176739, Q := 2447849214720, lo := 553161, hi := 1106319, k := 16149950085815, N0 := 79807525105236416304777030811446035785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (374989, 1), (8825474180069919696125534431, 1)], hprime := hprime_10161, heq := rfl },
  { C := 3380195, D := 1824768, P := 2642774201063, Q := 2447738092800, lo := 553214, hi := 1106424, k := 16147682793515, N0 := 79800279440511457626093186738022934485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3309155274331804172759410604935639, 1)], hprime := hprime_10162, heq := rfl },
  { C := 3380195, D := 1824768, P := 1848055323239, Q := 1711666494720, lo := 5532349, hi := 11064695, k := 1129138598315, N0 := 39022359416221208301925434257985523285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (392443, 1), (13015721, 1), (28390171, 1), (42428500561, 1)], hprime := hprime_10163, heq := rfl },
  { C := 3380195, D := 1824768, P := 2642694217279, Q := 2447664011520, lo := 553249, hi := 1106494, k := 16146171265315, N0 := 79795449180099894359370341398909976285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11301447727, 1), (292790362189789593874817, 1)], hprime := hprime_10164, heq := rfl },
  { C := 3380195, D := 1824768, P := 2642474261873, Q := 2447460288000, lo := 553345, hi := 1106687, k := 16142014562765, N0 := 79782166717764033267031350894421917235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (311, 1), (94141199572057426846019170423, 1)], hprime := hprime_10165, heq := rfl },
  { C := 3380195, D := 1824768, P := 2642354286197, Q := 2447349166080, lo := 553398, hi := 1106792, k := 16139747270465, N0 := 79774922204291052458465726292964204735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3308103761322457078932852012977989, 1)], hprime := hprime_10166, heq := rfl },
  { C := 3380195, D := 1824768, P := 2642294298359, Q := 2447293605120, lo := 553424, hi := 1106845, k := 16138613624315, N0 := 79771300070902988254552723221374497285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (467, 1), (557, 1), (15107, 1), (1113521, 1), (44469450764729339, 1)], hprime := hprime_10167, heq := rfl },
  { C := 3380195, D := 1824768, P := 2642154326737, Q := 2447163962880, lo := 553485, hi := 1106968, k := 16135968449965, N0 := 79762848746123054520455221463211121235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (263, 1), (505752463, 1), (2040977669, 1), (199733792009, 1)], hprime := hprime_10168, heq := rfl },
  { C := 3380195, D := 1824768, P := 2642094338899, Q := 2447108401920, lo := 553512, hi := 1107020, k := 16134834803815, N0 := 79759226886842604095141794456375077785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (59671, 1), (75629641, 1), (104698455354261709067, 1)], hprime := hprime_10169, heq := rfl },
  { C := 3380195, D := 1824768, P := 2641674424033, Q := 2446719475200, lo := 553696, hi := 1107389, k := 16126899280765, N0 := 79733876174383406858184244352453551235, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (83, 1), (262133, 1), (61861601, 1), (50134719026423599, 1)], hprime := hprime_10170, heq := rfl },
  { C := 3380195, D := 1824768, P := 2641574444303, Q := 2446626873600, lo := 553740, hi := 1107477, k := 16125009870515, N0 := 79727840884364380226826766277533745485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5262560551, 1), (628240067303441925818089, 1)], hprime := hprime_10171, heq := rfl },
  { C := 3380195, D := 1824768, P := 1847995335401, Q := 1711610933760, lo := 5537729, hi := 11075456, k := 1128004952165, N0 := 39019826120507356829108433207375323035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (661, 1), (78965049179907492152273813899, 1)], hprime := hprime_10172, heq := rfl },
  { C := 3380195, D := 1824768, P := 2641254509167, Q := 2446330548480, lo := 553880, hi := 1107758, k := 16118963757715, N0 := 79708529491306132166640462400410885485, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (2857, 1), (7185904057285469558537781607, 1)], hprime := hprime_10173, heq := rfl },
  { C := 3380195, D := 1824768, P := 2641154529437, Q := 2446237946880, lo := 553924, hi := 1107846, k := 16117074347465, N0 := 79702495160663753760381500552128903735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8731, 1), (19387, 1), (896964607103, 1), (21768812868779, 1)], hprime := hprime_10174, heq := rfl },
  { C := 3380195, D := 1824768, P := 2641134533491, Q := 2446219426560, lo := 553933, hi := 1107863, k := 16116696465415, N0 := 79701288321946039456989665788947873785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (641, 1), (2212265248567919, 1), (2330681068446221, 1)], hprime := hprime_10175, heq := rfl },
  { C := 3380195, D := 1824768, P := 2640854590247, Q := 2445960142080, lo := 554056, hi := 1108110, k := 16111406116715, N0 := 79684393539274687434602495331051278485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 2), (6131, 1), (417617, 1), (44192548943937361519, 1)], hprime := hprime_10176, heq := rfl },
  { C := 3380195, D := 1824768, P := 2640834594301, Q := 2445941621760, lo := 554065, hi := 1108127, k := 16111028234665, N0 := 79683186837610780020510448600247080535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (184627, 1), (2556737702236945978123412681, 1)], hprime := hprime_10177, heq := rfl },
  { C := 3380195, D := 1824768, P := 2640794602409, Q := 2445904581120, lo := 554083, hi := 1108163, k := 16110272470565, N0 := 79680773461693726570186312745114051035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (3463, 1), (41484508336147846067419014041, 1)], hprime := hprime_10178, heq := rfl },
  { C := 3380195, D := 1824768, P := 2640734614571, Q := 2445849020160, lo := 554109, hi := 1108215, k := 16109138824415, N0 := 79677153466345049839350002978602922785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (187669, 1), (3470963, 1), (33591320187379359347, 1)], hprime := hprime_10179, heq := rfl },
  { C := 3380195, D := 1824768, P := 2640594642949, Q := 2445719377920, lo := 554171, hi := 1108339, k := 16106493650065, N0 := 79668707130323686875764785598956231535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (659, 1), (13386927893, 1), (22028516110852182571, 1)], hprime := hprime_10180, heq := rfl },
  { C := 3380195, D := 1824768, P := 2640474667273, Q := 2445608256000, lo := 554224, hi := 1108444, k := 16104226357765, N0 := 79661467770073845104871191014867402235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4049, 1), (5351, 1), (84467, 1), (1298809, 1), (73146297841423, 1)], hprime := hprime_10181, heq := rfl },
  { C := 3380195, D := 1824768, P := 2640374687543, Q := 2445515654400, lo := 554268, hi := 1108532, k := 16102336947515, N0 := 79655435221130956259509473587484236485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1567, 1), (35339, 1), (427477, 1), (2213147, 1), (63049534141837, 1)], hprime := hprime_10182, heq := rfl },
  { C := 3380195, D := 1824768, P := 2640294703759, Q := 2445441573120, lo := 554303, hi := 1108603, k := 16100825419315, N0 := 79650609346441213450379845284429902285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3302948759960241071962672414863359, 1)], hprime := hprime_10183, heq := rfl },
  { C := 3380195, D := 1824768, P := 1847935347563, Q := 1711555372800, lo := 5543121, hi := 11086238, k := 1126871306015, N0 := 39017292907025789489871304976191221985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6763, 1), (239238174705747375408989111953, 1)], hprime := hprime_10184, heq := rfl },
  { C := 3380195, D := 1824768, P := 2640174728083, Q := 2445330451200, lo := 554356, hi := 1108709, k := 16098558127015, N0 := 79643370808514213015284978894602064985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113233, 1), (29166838223094164444183136083, 1)], hprime := hprime_10185, heq := rfl },
  { C := 3380195, D := 1824768, P := 2640054752407, Q := 2445219329280, lo := 554409, hi := 1108814, k := 16096290834715, N0 := 79636132599516349114509603782478624485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (4027, 1), (328619, 1), (28594381, 1), (1302546070944889, 1)], hprime := hprime_10186, heq := rfl },
  { C := 3380195, D := 1824768, P := 2639994764569, Q := 2445163768320, lo := 554435, hi := 1108867, k := 16095157188565, N0 := 79632513618365843364491725455556053035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (7237, 1), (50359, 1), (17369861, 1), (74520044406285649, 1)], hprime := hprime_10187, heq := rfl },
  { C := 3380195, D := 1824768, P := 187566470893, Q := 173723827200, lo := 5544771, hi := 11089540, k := 114344015065, N0 := 401970333919536522912203979308976935, pe := [(5, 1), (7, 1), (6299, 1), (321169, 1), (172854153601, 1), (32842855575911, 1)], hprime := hprime_10188, heq := rfl },
  { C := 3380195, D := 1824768, P := 1847915351617, Q := 1711536852480, lo := 5544920, hi := 11089837, k := 1126493423965, N0 := 39016448520805774628698900636780099235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (53, 1), (449, 1), (3821223457703604821026852927, 1)], hprime := hprime_10189, heq := rfl },
  { C := 3380195, D := 1824768, P := 2639774809163, Q := 2444960044800, lo := 554532, hi := 1109061, k := 16091000486015, N0 := 79619244724356864312831750156374361985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3301648132878161489232085845174139, 1)], hprime := hprime_10190, heq := rfl },
  { C := 3380195, D := 1824768, P := 2639754813217, Q := 2444941524480, lo := 554541, hi := 1109079, k := 16090622603965, N0 := 79618038516086661700218940342126759235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3301598113874628310189464662746289, 1)], hprime := hprime_10191, heq := rfl },
  { C := 3380195, D := 1824768, P := 2639594845649, Q := 2444793361920, lo := 554612, hi := 1109220, k := 16087599547565, N0 := 79608389178854177333635953105850334035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (16252259, 1), (35354645099, 1), (11797293715927, 1)], hprime := hprime_10192, heq := rfl },
  { C := 3380195, D := 1824768, P := 2639534857811, Q := 2444737800960, lo := 554638, hi := 1109273, k := 16086465901415, N0 := 79604770828151183274397099727861189785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3301047929842470797196645230265859, 1)], hprime := hprime_10193, heq := rfl },
  { C := 3380195, D := 1824768, P := 2639294906459, Q := 2444515557120, lo := 554744, hi := 1109485, k := 16081931316815, N0 := 79590298247662048373240414410165604785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (471492540195267014444124370783837, 1)], hprime := hprime_10194, heq := rfl },
  { C := 3380195, D := 1824768, P := 2639034959161, Q := 2444274792960, lo := 554859, hi := 1109715, k := 16077018850165, N0 := 79574621103548393531068375666744401035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (9969177287274457616051532487739, 1)], hprime := hprime_10195, heq := rfl },
  { C := 3380195, D := 1824768, P := 2638994967269, Q := 2444237752320, lo := 554877, hi := 1109750, k := 16076263086065, N0 := 79572209372277022752341696200133355535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (353, 1), (359, 1), (941, 1), (64667, 1), (80141, 1), (27664357798097, 1)], hprime := hprime_10196, heq := rfl },
  { C := 3380195, D := 1824768, P := 2638974971323, Q := 2444219232000, lo := 554885, hi := 1109768, k := 16075885204015, N0 := 79571003520346718051908335270065515985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (1297, 1), (16204212898313352824223281591, 1)], hprime := hprime_10197, heq := rfl },
  { C := 3380195, D := 1824768, P := 2638874991593, Q := 2444126630400, lo := 554930, hi := 1109856, k := 16073995793765, N0 := 79564974397749001439041318652103150235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (580528030855427, 1), (811920349714825301, 1)], hprime := hprime_10198, heq := rfl },
  { C := 3380195, D := 1824768, P := 2638795007809, Q := 2444052549120, lo := 554965, hi := 1109927, k := 16072484265565, N0 := 79560151264135396415907450996585456035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (1877, 1), (90411521, 1), (8076890507882584811, 1)], hprime := hprime_10199, heq := rfl },
  { C := 3380195, D := 1824768, P := 2638735019971, Q := 2443996988160, lo := 554992, hi := 1109980, k := 16071350619415, N0 := 79556534009862857471066901877610967785, pe := [(5, 1), (7, 3), (13, 1), (53, 2), (2549, 1), (190543, 1), (1166141611, 1), (2242861787711, 1)], hprime := hprime_10200, heq := rfl },
  { C := 3380195, D := 1824768, P := 1847855363779, Q := 1711481291520, lo := 5550326, hi := 11100648, k := 1125359777815, N0 := 39013915416967252800901602831497463785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (193, 1), (66809, 1), (799172146674830508596551, 1)], hprime := hprime_10201, heq := rfl },
  { C := 3380195, D := 1824768, P := 2638575052403, Q := 2443848825600, lo := 555062, hi := 1110122, k := 16068327563015, N0 := 79546888400493920493438149121984372985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (24957217, 1), (6956426067480111619419793, 1)], hprime := hprime_10202, heq := rfl },
  { C := 3380195, D := 1824768, P := 2638555056457, Q := 2443830305280, lo := 555071, hi := 1110139, k := 16067949680965, N0 := 79545682740438945438024491437244098235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (983, 1), (4817, 1), (40977953185077023220377647, 1)], hprime := hprime_10203, heq := rfl },
  { C := 3380195, D := 1824768, P := 2638455076727, Q := 2443737703680, lo := 555115, hi := 1110228, k := 16066060270715, N0 := 79539654577217877050255991045919556485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (11867, 1), (4573441, 1), (8681891842344178528691, 1)], hprime := hprime_10204, heq := rfl },
  { C := 3380195, D := 1824768, P := 2638275113213, Q := 2443571020800, lo := 555195, hi := 1110387, k := 16062659332265, N0 := 79528804459045942887331800077518075735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (36151, 1), (696378856841470235590914569, 1)], hprime := hprime_10205, heq := rfl },
  { C := 3380195, D := 1824768, P := 2638155137537, Q := 2443459898880, lo := 555248, hi := 1110493, k := 16060392039965, N0 := 79521571458092740779948370195714251235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17881, 1), (99349843, 1), (1856259542123036586883, 1)], hprime := hprime_10206, heq := rfl },
  { C := 3380195, D := 1824768, P := 2638135141591, Q := 2443441378560, lo := 555257, hi := 1110511, k := 16060014157915, N0 := 79520365989913095369554415756301541285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (1289711379819689, 1), (19517638795435301, 1)], hprime := hprime_10207, heq := rfl },
  { C := 3380195, D := 1824768, P := 2638095149699, Q := 2443404337920, lo := 555275, hi := 1110546, k := 16059258393815, N0 := 79517955080964565926626464483951487785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (24877, 1), (1238785613025504382453253981, 1)], hprime := hprime_10208, heq := rfl },
  { C := 3380195, D := 1824768, P := 2637955178077, Q := 2443274695680, lo := 555337, hi := 1110670, k := 16056613219465, N0 := 79509517187457707343908189898717647735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (43, 1), (53, 1), (113, 1), (263, 1), (88967462624567221194666373, 1)], hprime := hprime_10209, heq := rfl },
  { C := 3380195, D := 1824768, P := 2637895190239, Q := 2443219134720, lo := 555363, hi := 1110724, k := 16055479573315, N0 := 79505901084437146269185860251708548285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (13999, 1), (33644729752860687910229701463, 1)], hprime := hprime_10210, heq := rfl },
  { C := 3380195, D := 1824768, P := 2637735222671, Q := 2443070972160, lo := 555434, hi := 1110865, k := 16052456516915, N0 := 79496258545073483611872359421322990285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1585663, 1), (5822269, 1), (357072384518029355797, 1)], hprime := hprime_10211, heq := rfl },
  { C := 3380195, D := 1824768, P := 2637675234833, Q := 2443015411200, lo := 555461, hi := 1110919, k := 16051322870765, N0 := 79492642743571297693609563445542921235, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (154944242821, 1), (401410155280772619353, 1)], hprime := hprime_10212, heq := rfl },
  { C := 3380195, D := 1824768, P := 2637655238887, Q := 2442996890880, lo := 555470, hi := 1110936, k := 16050944988715, N0 := 79491437494677743306095269857933142485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15451, 1), (213342063751456248782716244789, 1)], hprime := hprime_10213, heq := rfl },
  { C := 3380195, D := 1824768, P := 2637495271319, Q := 2442848728320, lo := 555541, hi := 1111078, k := 16047921932315, N0 := 79481795832458444740300412434759309285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1840961, 1), (1603731109, 1), (1116359989499908091, 1)], hprime := hprime_10214, heq := rfl },
  { C := 3380195, D := 1824768, P := 2637075356453, Q := 2442459801600, lo := 555727, hi := 1111451, k := 16039986409265, N0 := 79456489251325065857874608756177686735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (109, 1), (2325263933985019320000702607117, 1)], hprime := hprime_10215, heq := rfl },
  { C := 3380195, D := 1824768, P := 2637055360507, Q := 2442441281280, lo := 555736, hi := 1111469, k := 16039608527215, N0 := 79455284276539125248959891233321571985, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (29, 1), (53, 1), (619, 1), (8713, 1), (50861369161, 1), (3114149592481, 1)], hprime := hprime_10216, heq := rfl },
  { C := 3380195, D := 1824768, P := 2636835405101, Q := 2442237557760, lo := 555834, hi := 1111664, k := 16035451824665, N0 := 79442030156930528863817065824362370535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (1049, 1), (176651, 1), (316103771, 1), (245587535091449, 1)], hprime := hprime_10217, heq := rfl },
  { C := 3380195, D := 1824768, P := 2636755421317, Q := 2442163476480, lo := 555869, hi := 1111735, k := 16033940296465, N0 := 79437210751180471229637432649494506735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3294099554268317280930434694152789, 1)], hprime := hprime_10218, heq := rfl },
  { C := 3380195, D := 1824768, P := 2636695433479, Q := 2442107915520, lo := 555896, hi := 1111788, k := 16032806650315, N0 := 79433596292805592826512559391007391285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (83, 1), (149, 1), (5479, 1), (725565284359705409490389, 1)], hprime := hprime_10219, heq := rfl },
  { C := 3380195, D := 1824768, P := 2636235526721, Q := 2441681948160, lo := 556100, hi := 1112197, k := 16024115363165, N0 := 79405888177204075729264305854651024035, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (52067, 1), (316033, 1), (4653738724776586278833, 1)], hprime := hprime_10220, heq := rfl },
  { C := 3380195, D := 1824768, P := 2636035567261, Q := 2441496744960, lo := 556189, hi := 1112375, k := 16020336542665, N0 := 79393842678012683208410559629771668535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (2031217, 1), (1860908752286928212166587, 1)], hprime := hprime_10221, heq := rfl },
  { C := 3380195, D := 1824768, P := 2635975579423, Q := 2441441184000, lo := 556216, hi := 1112429, k := 16019202896515, N0 := 79390229206425214408244160204397743485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (176123, 1), (18692341858632626933215213693, 1)], hprime := hprime_10222, heq := rfl },
  { C := 3380195, D := 1824768, P := 2635935587531, Q := 2441404143360, lo := 556234, hi := 1112464, k := 16018447132415, N0 := 79387820271051504171233156598274070785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (470293061645398561483564803165037, 1)], hprime := hprime_10223, heq := rfl },
  { C := 3380195, D := 1824768, P := 2635675640233, Q := 2441163379200, lo := 556349, hi := 1112696, k := 16013534665765, N0 := 79372163081972132411110255368919606235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3291402159733449405395407645404089, 1)], hprime := hprime_10224, heq := rfl },
  { C := 3380195, D := 1824768, P := 2635575660503, Q := 2441070777600, lo := 556394, hi := 1112785, k := 16011645255515, N0 := 79366141497333794709731580531683000485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3291152456866423168556150965444039, 1)], hprime := hprime_10225, heq := rfl },
  { C := 3380195, D := 1824768, P := 2635555664557, Q := 2441052257280, lo := 556403, hi := 1112803, k := 16011267373465, N0 := 79364937207816888547315803170711045735, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (28097, 1), (166723, 1), (13255926070024812813923, 1)], hprime := hprime_10226, heq := rfl },
  { C := 3380195, D := 1824768, P := 2635435688881, Q := 2440941135360, lo := 556456, hi := 1112910, k := 16009000081165, N0 := 79357711662590781217840842250206882035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (109, 1), (494932003123168254995627541641, 1)], hprime := hprime_10227, heq := rfl },
  { C := 3380195, D := 1824768, P := 2635375701043, Q := 2440885574400, lo := 556483, hi := 1112963, k := 16007866435015, N0 := 79354099013326153753473171019093948985, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (341634841, 1), (32000255669585385971879, 1)], hprime := hprime_10228, heq := rfl },
  { C := 3380195, D := 1824768, P := 193917124811, Q := 179606085120, lo := 556546, hi := 1113088, k := 1177763986175, N0 := 429651781558884800517185511826900225, pe := [(5, 2), (7, 1), (4019, 1), (5419, 1), (272777, 1), (413269792673602690471, 1)], hprime := hprime_10229, heq := rfl },
  { C := 3380195, D := 1824768, P := 2635195737529, Q := 2440718891520, lo := 556563, hi := 1113124, k := 16004465496565, N0 := 79343261558925976161849394242311745035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (251946519757, 1), (13059135230492173126637, 1)], hprime := hprime_10230, heq := rfl },
  { C := 3380195, D := 1824768, P := 2635135749691, Q := 2440663330560, lo := 556590, hi := 1113177, k := 16003331850415, N0 := 79339649238590485231801214288903208785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (193, 1), (34096544507, 1), (16127744666762338639, 1)], hprime := hprime_10231, heq := rfl },
  { C := 3380195, D := 1824768, P := 2635075761853, Q := 2440607769600, lo := 556617, hi := 1113231, k := 16002198204265, N0 := 79336037000487278435332907154920771735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7039, 1), (293892394942571, 1), (1590317812525081, 1)], hprime := hprime_10232, heq := rfl },
  { C := 3380195, D := 1824768, P := 2634835810501, Q := 2440385525760, lo := 556724, hi := 1113445, k := 15997663619665, N0 := 79321588870397292585258406813252015535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (53923031967993047375627309587769, 1)], hprime := hprime_10233, heq := rfl },
  { C := 3380195, D := 1824768, P := 2634795818609, Q := 2440348485120, lo := 556742, hi := 1113481, k := 15996907855565, N0 := 79319180976632514706925792253192266035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (20389, 1), (119168899, 1), (1353730151834760479119, 1)], hprime := hprime_10234, heq := rfl },
  { C := 3380195, D := 1824768, P := 2634675842933, Q := 2440237363200, lo := 556795, hi := 1113588, k := 15994640563265, N0 := 79311957514624272094807609424815948735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (59478142739, 1), (69906493795067130961, 1)], hprime := hprime_10235, heq := rfl },
  { C := 3380195, D := 1824768, P := 2634655846987, Q := 2440218842880, lo := 556804, hi := 1113606, k := 15994262681215, N0 := 79310753636268786600291196160974489985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3288855634927173402458685306281339, 1)], hprime := hprime_10236, heq := rfl },
  { C := 3380195, D := 1824768, P := 2634595859149, Q := 2440163281920, lo := 556831, hi := 1113659, k := 15993129035065, N0 := 79307142056023852872461871582400846535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11969, 1), (111612899, 1), (2461800060348680610239, 1)], hprime := hprime_10237, heq := rfl },
  { C := 3380195, D := 1824768, P := 2634495879419, Q := 2440070680320, lo := 556876, hi := 1113749, k := 15991239624815, N0 := 79301122938354039178479381327947216785, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (14505259, 1), (4277506848174695042469917, 1)], hprime := hprime_10238, heq := rfl },
  { C := 3380195, D := 1824768, P := 2634375903743, Q := 2439959558400, lo := 556929, hi := 1113856, k := 15988972332515, N0 := 79293900298668637902159926693831891485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (44491, 1), (73906110478448378622111909229, 1)], hprime := hprime_10239, heq := rfl },
  { C := 3380195, D := 1824768, P := 2634355907797, Q := 2439941038080, lo := 556938, hi := 1113874, k := 15988594450465, N0 := 79292696557366959296943301462367264735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (67061, 1), (2131807863828895886247390263, 1)], hprime := hprime_10240, heq := rfl },
  { C := 3380195, D := 1824768, P := 2633896001039, Q := 2439515070720, lo := 557144, hi := 1114285, k := 15979903163315, N0 := 79265013029218398140077020934414558285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (31, 1), (53, 1), (797, 1), (1361, 1), (1657, 1), (14153, 1), (6249125975440031, 1)], hprime := hprime_10241, heq := rfl },
  { C := 3380195, D := 1824768, P := 2633836013201, Q := 2439459509760, lo := 557171, hi := 1114339, k := 15978769517165, N0 := 79261402490582396770926085401904838035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (1887211, 1), (5245901, 1), (52940911, 1), (127981279121, 1)], hprime := hprime_10242, heq := rfl },
  { C := 3380195, D := 1824768, P := 2633756029417, Q := 2439385428480, lo := 557207, hi := 1114410, k := 15977257988965, N0 := 79256588566984614708737973522110254235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (58937, 1), (1136000773, 1), (49088691554602920589, 1)], hprime := hprime_10243, heq := rfl },
  { C := 3380195, D := 1824768, P := 2633696041579, Q := 2439329867520, lo := 557233, hi := 1114464, k := 15976124342815, N0 := 79252978220223942984606741234928098785, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (36114942922408852720187718298049, 1)], hprime := hprime_10244, heq := rfl },
  { C := 3380195, D := 1824768, P := 2633576065903, Q := 2439218745600, lo := 557287, hi := 1114571, k := 15973857050515, N0 := 79245757773399451937083895118842085485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2579, 1), (3041, 1), (14448507781818227211283369, 1)], hprime := hprime_10245, heq := rfl },
  { C := 3380195, D := 1824768, P := 2633476086173, Q := 2439126144000, lo := 557332, hi := 1114661, k := 15971967640265, N0 := 79239740985644355361197801414794599735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (887, 1), (1879, 1), (2564519, 1), (11444369, 1), (450838856287, 1)], hprime := hprime_10246, heq := rfl },
  { C := 3380195, D := 1824768, P := 2633456090227, Q := 2439107623680, lo := 557341, hi := 1114679, k := 15971589758215, N0 := 79238537655504097423880540280460468985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (587309491, 1), (329104063975623828006337, 1)], hprime := hprime_10247, heq := rfl },
  { C := 3380195, D := 1824768, P := 2633336114551, Q := 2438996501760, lo := 557395, hi := 1114786, k := 15969322465915, N0 := 79231317866537879444996676719783249285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2468865419407, 1), (1330798175267993383337, 1)], hprime := hprime_10248, heq := rfl },
  { C := 3380195, D := 1824768, P := 2633296122659, Q := 2438959461120, lo := 557412, hi := 1114822, k := 15968566701815, N0 := 79228911343311170459661942483491819785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (168599, 1), (10711681, 1), (1819214032013243876261, 1)], hprime := hprime_10249, heq := rfl },
  { C := 3380195, D := 1824768, P := 2633156151037, Q := 2438829818880, lo := 557475, hi := 1114947, k := 15965921527465, N0 := 79220488799830683478519927524463163735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (230162761, 1), (216616753579, 1), (65890552627631, 1)], hprime := hprime_10250, heq := rfl },
  { C := 3380195, D := 1824768, P := 2632696244279, Q := 2438403851520, lo := 557681, hi := 1115360, k := 15957230240315, N0 := 79192817880632356137234145975179001285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (263, 1), (79532224432023873136680489749, 1)], hprime := hprime_10251, heq := rfl },
  { C := 3380195, D := 1824768, P := 2632496284819, Q := 2438218648320, lo := 557771, hi := 1115539, k := 15953451419815, N0 := 79180788553790176553755387570765821785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (53, 1), (63761, 1), (2544011, 1), (25984896663097919851, 1)], hprime := hprime_10252, heq := rfl },
  { C := 3380195, D := 1824768, P := 2632396305089, Q := 2438126046720, lo := 557816, hi := 1115629, k := 15951562009565, N0 := 79174774233003603985265478449501312035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (22691, 1), (35069, 1), (417451, 1), (12463610157240397, 1)], hprime := hprime_10253, heq := rfl },
  { C := 3380195, D := 1824768, P := 2632336317251, Q := 2438070485760, lo := 557843, hi := 1115683, k := 15950428363415, N0 := 79171165750174705955611363402644071785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (937, 1), (3527, 1), (1515314153993, 1), (655589581264837, 1)], hprime := hprime_10254, heq := rfl },
  { C := 3380195, D := 1824768, P := 2632196345629, Q := 2437940843520, lo := 557906, hi := 1115809, k := 15947783189065, N0 := 79162746276699493294784600368856452535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (1613069, 1), (22866022907463110979131849, 1)], hprime := hprime_10255, heq := rfl },
  { C := 3380195, D := 1824768, P := 2632156353737, Q := 2437903802880, lo := 557924, hi := 1115845, k := 15947027424965, N0 := 79160340795081716668128255178628946235, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (83, 1), (883, 1), (151937, 1), (1452185205994983379091, 1)], hprime := hprime_10256, heq := rfl },
  { C := 3380195, D := 1824768, P := 2632136357791, Q := 2437885282560, lo := 557933, hi := 1115863, k := 15946649542915, N0 := 79159138067978209043730061386752876285, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (20929, 1), (389188739584369901600860757, 1)], hprime := hprime_10257, heq := rfl },
  { C := 3380195, D := 1824768, P := 2632036378061, Q := 2437792680960, lo := 557978, hi := 1115952, k := 15944760132665, N0 := 79153124569514477811038880459749358535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (1189677085229062082400393734651, 1)], hprime := hprime_10258, heq := rfl },
  { C := 3380195, D := 1824768, P := 2631856414547, Q := 2437625998080, lo := 558059, hi := 1116114, k := 15941359194215, N0 := 79142300847905750527253864527125720985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4813909, 1), (9429231083, 1), (72301490487865637, 1)], hprime := hprime_10259, heq := rfl },
  { C := 3380195, D := 1824768, P := 2631736438871, Q := 2437514876160, lo := 558112, hi := 1116222, k := 15939091901915, N0 := 79135085444661353005963218002507125285, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (241, 1), (6644273, 1), (160225339, 1), (96168857866049, 1)], hprime := hprime_10260, heq := rfl },
  { C := 3380195, D := 1824768, P := 2631596467249, Q := 2437385233920, lo := 558175, hi := 1116348, k := 15936446727565, N0 := 79126667889939436795333487421995154035, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (1439, 1), (14162794096391948901181457471, 1)], hprime := hprime_10261, heq := rfl },
  { C := 3380195, D := 1824768, P := 2631556475357, Q := 2437348193280, lo := 558193, hi := 1116384, k := 15935690963465, N0 := 79124262956536887725876294361274975735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (679596083, 1), (178514691227, 1), (27045659822029, 1)], hprime := hprime_10262, heq := rfl },
  { C := 3380195, D := 1824768, P := 2631476491573, Q := 2437274112000, lo := 558229, hi := 1116456, k := 15934179435265, N0 := 79119453199374835098401738665736084735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (80660677, 1), (400302751, 1), (101612134261279007, 1)], hprime := hprime_10263, heq := rfl },
  { C := 3380195, D := 1824768, P := 2631376511843, Q := 2437181510400, lo := 558274, hi := 1116546, k := 15932290025015, N0 := 79113441208502979648008226094877718985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (582541681193, 1), (5631654516400227394523, 1)], hprime := hprime_10264, heq := rfl },
  { C := 3380195, D := 1824768, P := 2631296528059, Q := 2437107429120, lo := 558310, hi := 1116618, k := 15930778496815, N0 := 79108631780270063554853161677043224785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (942994309, 1), (3478784570984633377643951, 1)], hprime := hprime_10265, heq := rfl },
  { C := 3380195, D := 1824768, P := 2631176552383, Q := 2436996307200, lo := 558364, hi := 1116726, k := 15928511204515, N0 := 79101417912028303193720141115045147485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (113, 1), (751, 1), (35805705919, 1), (2528124784383181, 1)], hprime := hprime_10266, heq := rfl },
  { C := 3380195, D := 1824768, P := 2631136560491, Q := 2436959266560, lo := 558382, hi := 1116762, k := 15927755440415, N0 := 79099013362376413414302354544980098785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (55365137, 1), (2575844164587108798924109, 1)], hprime := hprime_10267, heq := rfl },
  { C := 3380195, D := 1824768, P := 2630756637517, Q := 2436607380480, lo := 558554, hi := 1117104, k := 15920575681465, N0 := 79076171963499092137520562959974001735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (521, 1), (74514991, 1), (423475691, 1), (28493806383527, 1)], hprime := hprime_10268, heq := rfl },
  { C := 3380195, D := 1824768, P := 2630656657787, Q := 2436514778880, lo := 558599, hi := 1117194, k := 15918686271215, N0 := 79070161617272919358724506777637619985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (40163, 1), (81639289228007851582165836953, 1)], hprime := hprime_10269, heq := rfl },
  { C := 3380195, D := 1824768, P := 2630576674003, Q := 2436440697600, lo := 558635, hi := 1117266, k := 15917174743015, N0 := 79065353504756549402847407470620712985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (252206106970626483366074123895503, 1)], hprime := hprime_10270, heq := rfl },
  { C := 3380195, D := 1824768, P := 2630476694273, Q := 2436348096000, lo := 558680, hi := 1117357, k := 15915285332765, N0 := 79059343569691797291950715385414827235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (337, 1), (13903, 1), (99960742683287630676455257, 1)], hprime := hprime_10271, heq := rfl },
  { C := 3380195, D := 1824768, P := 2630356718597, Q := 2436236974080, lo := 558734, hi := 1117465, k := 15913018040465, N0 := 79052131949132469915334218554396794735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8387, 1), (105199, 1), (307019, 1), (12101600539943810587, 1)], hprime := hprime_10272, heq := rfl },
  { C := 3380195, D := 1824768, P := 2630296730759, Q := 2436181413120, lo := 558761, hi := 1117519, k := 15911884394315, N0 := 79048526262201232427395779368026927285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3277981599096049447538701197098359, 1)], hprime := hprime_10273, heq := rfl },
  { C := 3380195, D := 1824768, P := 2630236742921, Q := 2436125852160, lo := 558788, hi := 1117573, k := 15910750748165, N0 := 79044920657502279073037213001083159035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (518611, 1), (3291929, 1), (418091249, 1), (4592227977739, 1)], hprime := hprime_10274, heq := rfl },
  { C := 3380195, D := 1824768, P := 2630176755083, Q := 2436070291200, lo := 558815, hi := 1117627, k := 15909617102015, N0 := 79041315135035609852258519453565489985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1447, 1), (1453453, 1), (50273100901299258323359, 1)], hprime := hprime_10275, heq := rfl },
  { C := 3380195, D := 1824768, P := 2630096771299, Q := 2435996209920, lo := 558851, hi := 1117699, k := 15908105573815, N0 := 79036507899663603987900063553760307785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2371703, 1), (3307201, 1), (1444902317, 1), (9972019021, 1)], hprime := hprime_10276, heq := rfl },
  { C := 3380195, D := 1824768, P := 2629936803731, Q := 2435848047360, lo := 558923, hi := 1117844, k := 15905082517415, N0 := 79026893867491774304942473457755805785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (857, 1), (1879, 1), (9137, 1), (6433291, 1), (34621288164101959, 1)], hprime := hprime_10277, heq := rfl },
  { C := 3380195, D := 1824768, P := 1794046273093, Q := 1661643110400, lo := 55902214, hi := 111804425, k := 108479181265, N0 := 36774840572944824961243113812704562735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (1117, 1), (2635115727971, 1), (1153889775483923, 1)], hprime := hprime_10278, heq := rfl },
  { C := 3380195, D := 1824768, P := 2629696852379, Q := 2435625803520, lo := 559032, hi := 1118061, k := 15900547932815, N0 := 79012473915664484894904392572763708785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4241, 1), (772574058386177301269509292699, 1)], hprime := hprime_10279, heq := rfl },
  { C := 3380195, D := 1824768, P := 2629556880757, Q := 2435496161280, lo := 559095, hi := 1118187, k := 15897902758465, N0 := 79004062884703776614944572333388940735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (157, 1), (57791, 1), (11647711471066254559853737, 1)], hprime := hprime_10280, heq := rfl },
  { C := 3380195, D := 1824768, P := 1847395457021, Q := 1711055324160, lo := 5592133, hi := 11184263, k := 1116668490665, N0 := 38994497686144469447831427769708776535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (821, 1), (94171487, 1), (20914788577891181633767, 1)], hprime := hprime_10281, heq := rfl },
  { C := 3380195, D := 1824768, P := 2629276937513, Q := 2435236876800, lo := 559222, hi := 1118440, k := 15892612409765, N0 := 78987242165909667570162854571932358235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (257, 1), (18973, 1), (51672229699576687465339073, 1)], hprime := hprime_10282, heq := rfl },
  { C := 3380195, D := 1824768, P := 2629036986161, Q := 2435014632960, lo := 559330, hi := 1118657, k := 15888077825165, N0 := 78972825832302880037639177741688626035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (1295107066367, 1), (4798153349045806801, 1)], hprime := hprime_10283, heq := rfl },
  { C := 3380195, D := 1824768, P := 2628957002377, Q := 2434940551680, lo := 559366, hi := 1118730, k := 15886566296965, N0 := 78968020680148738890637499934011290235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (141530327, 1), (23137395820169248189384207, 1)], hprime := hprime_10284, heq := rfl },
  { C := 3380195, D := 1824768, P := 2628837026701, Q := 2434829429760, lo := 559421, hi := 1118838, k := 15884299004665, N0 := 78960813226025140948734559287248950535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (83, 1), (1715214414821618581140298669001, 1)], hprime := hprime_10285, heq := rfl },
  { C := 3380195, D := 1824768, P := 2628557083457, Q := 2434570145280, lo := 559547, hi := 1119092, k := 15879008655965, N0 := 78943997112238943384425719413653923235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3273646987859794459233909160839889, 1)], hprime := hprime_10286, heq := rfl },
  { C := 3380195, D := 1824768, P := 2628477099673, Q := 2434496064000, lo := 559584, hi := 1119164, k := 15877497127765, N0 := 78939192837229166328942685013188312235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (80761, 1), (2455763, 1), (23961251, 1), (7739586891457, 1)], hprime := hprime_10287, heq := rfl },
  { C := 3380195, D := 1824768, P := 2628437107781, Q := 2434459023360, lo := 559602, hi := 1119201, k := 15876741363665, N0 := 78936790754545800556921083025906239535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (521, 1), (4012013, 1), (1566001395208122525124033, 1)], hprime := hprime_10288, heq := rfl },
  { C := 3380195, D := 1824768, P := 2628297136159, Q := 2434329381120, lo := 559665, hi := 1119328, k := 15874096189315, N0 := 78928383752967014822375030938410332285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2292358525507, 1), (1427786926516885328837, 1)], hprime := hprime_10289, heq := rfl },
  { C := 3380195, D := 1824768, P := 2628237148321, Q := 2434273820160, lo := 559692, hi := 1119382, k := 15872962543165, N0 := 78924780889344199254012225219003204035, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (35965386045958445112595655532899, 1)], hprime := hprime_10290, heq := rfl },
  { C := 3380195, D := 1824768, P := 2627997196969, Q := 2434051576320, lo := 559801, hi := 1119600, k := 15868427958565, N0 := 78910370257175778316359730535635683035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (8293, 1), (526837, 1), (11178514094935448635547, 1)], hprime := hprime_10291, heq := rfl },
  { C := 3380195, D := 1824768, P := 2627657265887, Q := 2433736730880, lo := 559956, hi := 1119908, k := 15862003963715, N0 := 78889957447188075202178546399590967485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (571, 1), (150967, 1), (289697686355260711338617, 1)], hprime := hprime_10292, heq := rfl },
  { C := 3380195, D := 1824768, P := 2627537290211, Q := 2433625608960, lo := 560010, hi := 1120017, k := 15859736671415, N0 := 78882753556463456382070094594626259785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (467301048881629432671248449954837, 1)], hprime := hprime_10293, heq := rfl },
  { C := 3380195, D := 1824768, P := 2627297338859, Q := 2433403365120, lo := 560119, hi := 1120235, k := 15855202086815, N0 := 78868346761801628344811664817810034785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (576439, 1), (12311629073, 1), (460836205879765997, 1)], hprime := hprime_10294, heq := rfl },
  { C := 3380195, D := 1824768, P := 2627277342913, Q := 2433384844800, lo := 560128, hi := 1120253, k := 15854824204765, N0 := 78867146254969792327070037150438643235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (53069, 1), (39799412797853, 1), (1548428982626777, 1)], hprime := hprime_10295, heq := rfl },
  { C := 3380195, D := 1824768, P := 2626937411831, Q := 2433069999360, lo := 560283, hi := 1120562, k := 15848400209915, N0 := 78846739036777410296320204735368673285, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (107373493, 1), (11099131987, 1), (7277278950737, 1)], hprime := hprime_10296, heq := rfl },
  { C := 3380195, D := 1824768, P := 2626877423993, Q := 2433014438400, lo := 560310, hi := 1120617, k := 15847266563765, N0 := 78843138037086368422434516256286460235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (53173, 1), (61487306850487135458982988293, 1)], hprime := hprime_10297, heq := rfl },
  { C := 3380195, D := 1824768, P := 2626857428047, Q := 2432995918080, lo := 560319, hi := 1120635, k := 15846888681715, N0 := 78841937722129862049712591834242633485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (971, 1), (11239, 1), (125731, 1), (26772612105715046609, 1)], hprime := hprime_10298, heq := rfl },
  { C := 3380195, D := 1824768, P := 2626797440209, Q := 2432940357120, lo := 560346, hi := 1120690, k := 15845755035565, N0 := 78838336832081865687266733781061886035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (701, 1), (1831, 1), (134057224745236490634457681, 1)], hprime := hprime_10299, heq := rfl },
  { C := 3380195, D := 1824768, P := 2626697460479, Q := 2432847755520, lo := 560392, hi := 1120781, k := 15843865625315, N0 := 78832335531406947602256687735596416285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (12378529, 1), (15836449, 1), (91678649, 1), (291967177, 1)], hprime := hprime_10300, heq := rfl },
  { C := 3380195, D := 1824768, P := 2626557488857, Q := 2432718113280, lo := 560456, hi := 1120908, k := 15841220450965, N0 := 78823934094212721573282029762599888235, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (733, 1), (20549777875851866864186362949, 1)], hprime := hprime_10301, heq := rfl },
  { C := 3380195, D := 1824768, P := 2626437513181, Q := 2432606991360, lo := 560510, hi := 1121017, k := 15838953158665, N0 := 78816733218671854317768914669925484535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (811, 1), (13457, 1), (26261, 1), (11403831660512222532347, 1)], hprime := hprime_10302, heq := rfl },
  { C := 3380195, D := 1824768, P := 2626397521289, Q := 2432569950720, lo := 560528, hi := 1121054, k := 15838197394565, N0 := 78814332999920262240224429922968327035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (57211364875823, 1), (183685654680999553, 1)], hprime := hprime_10303, heq := rfl },
  { C := 3380195, D := 1824768, P := 2626277545613, Q := 2432458828800, lo := 560583, hi := 1121163, k := 15835930102265, N0 := 78807132562951577030470636533899785735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2089, 1), (156347, 1), (731141, 1), (44009717, 1), (44422450577, 1)], hprime := hprime_10304, heq := rfl },
  { C := 3380195, D := 1824768, P := 2626037594261, Q := 2432236584960, lo := 560692, hi := 1121382, k := 15831395517665, N0 := 78792732675801616213921523588875893535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (5929899018789776318624612448659, 1)], hprime := hprime_10305, heq := rfl },
  { C := 3380195, D := 1824768, P := 2625977606423, Q := 2432181024000, lo := 560720, hi := 1121436, k := 15830261871515, N0 := 78789132909594836343733927401185168485, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (67, 1), (168735479232066802132116767053, 1)], hprime := hprime_10306, heq := rfl },
  { C := 3380195, D := 1824768, P := 2625957610477, Q := 2432162503680, lo := 560729, hi := 1121455, k := 15829883989465, N0 := 78787933005799750638911367076271837735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (28549, 1), (873476208617, 1), (131017847392450033, 1)], hprime := hprime_10307, heq := rfl },
  { C := 3380195, D := 1824768, P := 2625897622639, Q := 2432106942720, lo := 560756, hi := 1121509, k := 15828750343315, N0 := 78784333349236016280163601314482578285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (151, 1), (1069, 1), (1556878041887525824578101297, 1)], hprime := hprime_10308, heq := rfl },
  { C := 3380195, D := 1824768, P := 2625737655071, Q := 2431958780160, lo := 560829, hi := 1121655, k := 15825727286915, N0 := 78774734667090558198782270844683260285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (6710360483, 1), (7657115093, 1), (111731695769, 1)], hprime := hprime_10309, heq := rfl },
  { C := 3380195, D := 1824768, P := 2625677667233, Q := 2431903219200, lo := 560857, hi := 1121710, k := 15824593640765, N0 := 78771135312045198996494038754123031235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (41489887, 1), (1290647818373267372713627, 1)], hprime := hprime_10310, heq := rfl },
  { C := 3380195, D := 1824768, P := 2625437715881, Q := 2431680975360, lo := 560966, hi := 1121929, k := 15820059056165, N0 := 78756738714186603523139838586143107035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1873, 1), (26893, 1), (9262439586881158634300683, 1)], hprime := hprime_10311, heq := rfl },
  { C := 3380195, D := 1824768, P := 2625297744259, Q := 2431551333120, lo := 561030, hi := 1122057, k := 15817413881815, N0 := 78748341306374300039578948765025439785, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (383, 1), (6232409, 1), (11496151203923698014163, 1)], hprime := hprime_10312, heq := rfl },
  { C := 3380195, D := 1824768, P := 2625137776691, Q := 2431403170560, lo := 561103, hi := 1122203, k := 15814390825415, N0 := 78738744817089752186994226813255433785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (2339, 1), (3469859, 1), (74136691, 1), (27546076414517, 1)], hprime := hprime_10313, heq := rfl },
  { C := 3380195, D := 1824768, P := 2624997805069, Q := 2431273528320, lo := 561167, hi := 1122331, k := 15811745651065, N0 := 78730348368654096928531853218775590535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (6079, 1), (1093808443084476889448719081, 1)], hprime := hprime_10314, heq := rfl },
  { C := 3380195, D := 1824768, P := 2624897825339, Q := 2431180926720, lo := 561213, hi := 1122422, k := 15809856240815, N0 := 78724351179593385522515448144615080785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1637, 1), (104958965945202389482401573653, 1)], hprime := hprime_10315, heq := rfl },
  { C := 3380195, D := 1824768, P := 2624877829393, Q := 2431162406400, lo := 561222, hi := 1122440, k := 15809478358765, N0 := 78723151769192004619172124736258345235, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (227, 1), (353, 1), (2237, 1), (89712430415935802115029, 1)], hprime := hprime_10316, heq := rfl },
  { C := 3380195, D := 1824768, P := 2624657873987, Q := 2430958682880, lo := 561322, hi := 1122642, k := 15805321656215, N0 := 78709958857813564995314634586792314985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7541, 1), (118801, 1), (7490683, 1), (486375806090432213, 1)], hprime := hprime_10317, heq := rfl },
  { C := 3380195, D := 1824768, P := 2624597886149, Q := 2430903121920, lo := 561350, hi := 1122696, k := 15804188010065, N0 := 78706360982949320197464113245901871535, pe := [(5, 1), (7, 2), (13, 2), (31, 1), (53, 1), (3508358002469, 1), (329773366005143741, 1)], hprime := hprime_10318, heq := rfl },
  { C := 3380195, D := 1824768, P := 2624577890203, Q := 2430884601600, lo := 561359, hi := 1122715, k := 15803810128015, N0 := 78705161709601746183420577869921967985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2998063, 1), (3240617, 1), (335928993463745895709, 1)], hprime := hprime_10319, heq := rfl },
  { C := 3380195, D := 1824768, P := 2624477910473, Q := 2430792000000, lo := 561405, hi := 1122806, k := 15801920717765, N0 := 78699165479917683002502689022399282235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (948443, 1), (22470303517, 1), (153130847688232919, 1)], hprime := hprime_10320, heq := rfl },
  { C := 3380195, D := 1824768, P := 1847155505669, Q := 1710833080320, lo := 5614205, hi := 11228407, k := 1112133906065, N0 := 38984368614903270235557064538572935535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (10849681020864306583403369074241, 1)], hprime := hprime_10321, heq := rfl },
  { C := 3380195, D := 1824768, P := 2624357934797, Q := 2430680878080, lo := 561459, hi := 1122916, k := 15799653425465, N0 := 78691970305815182341860756076601089735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3137941, 1), (87332339, 1), (11907573957162537011, 1)], hprime := hprime_10322, heq := rfl },
  { C := 3380195, D := 1824768, P := 2624157975337, Q := 2430495674880, lo := 561551, hi := 1123099, k := 15795874604965, N0 := 78679979079931317983723070672947206235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (23209, 1), (1997459701661, 1), (70378906489965061, 1)], hprime := hprime_10323, heq := rfl },
  { C := 3380195, D := 1824768, P := 2624057995607, Q := 2430403073280, lo := 561597, hi := 1123191, k := 15793985194715, N0 := 78673983809623903027903698052062344485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (29723, 1), (239788667, 1), (866620957, 1), (528193915147, 1)], hprime := hprime_10324, heq := rfl },
  { C := 3380195, D := 1824768, P := 2623798048309, Q := 2430162309120, lo := 561716, hi := 1123429, k := 15789072728065, N0 := 78658397175844317879311675890300993535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (21921518978683, 1), (148794604177780765823, 1)], hprime := hprime_10325, heq := rfl },
  { C := 3380195, D := 1824768, P := 2623578092903, Q := 2429958585600, lo := 561817, hi := 1123630, k := 15784916025515, N0 := 78645209691796631071725791822957510485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3261256881268780056882678491518039, 1)], hprime := hprime_10326, heq := rfl },
  { C := 3380195, D := 1824768, P := 2623458117227, Q := 2429847463680, lo := 561872, hi := 1123740, k := 15782648733215, N0 := 78638016984662654418480043459942293985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (1125663787, 1), (3222381091186717659803, 1)], hprime := hprime_10327, heq := rfl },
  { C := 3380195, D := 1824768, P := 2623378133443, Q := 2429773382400, lo := 561908, hi := 1123814, k := 15781137205015, N0 := 78633222029311745835382595261101258985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (113, 1), (659, 1), (295961, 1), (18650933591, 1), (417509425493, 1)], hprime := hprime_10328, heq := rfl },
  { C := 3380195, D := 1824768, P := 2623338141551, Q := 2429736341760, lo := 561927, hi := 1123850, k := 15780381440915, N0 := 78630824606457814299553786374631474285, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (601, 1), (1783, 1), (115641842599, 1), (87417473423827, 1)], hprime := hprime_10329, heq := rfl },
  { C := 3380195, D := 1824768, P := 2623158178037, Q := 2429569658880, lo := 562009, hi := 1124016, k := 15776980502465, N0 := 78620036655892685123013446892360988735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337, 1), (569, 1), (17002148632208582894292955613, 1)], hprime := hprime_10330, heq := rfl },
  { C := 3380195, D := 1824768, P := 2622978214523, Q := 2429402976000, lo := 562092, hi := 1124181, k := 15773579564015, N0 := 78609249445418113148691962784925395985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9769149360317, 1), (333679582813642418567, 1)], hprime := hprime_10331, heq := rfl },
  { C := 3380195, D := 1824768, P := 2622958218577, Q := 2429384455680, lo := 562101, hi := 1124199, k := 15773201681965, N0 := 78608050912161096336867282783780385235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2447, 1), (3793, 1), (351206827264599640619108959, 1)], hprime := hprime_10332, heq := rfl },
  { C := 3380195, D := 1824768, P := 2622838242901, Q := 2429273333760, lo := 562156, hi := 1124309, k := 15770934389665, N0 := 78600859904494325110938906022237885535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 2), (587, 1), (1289, 1), (1559, 1), (44257, 1), (37999979495350307, 1)], hprime := hprime_10333, heq := rfl },
  { C := 3380195, D := 1824768, P := 2622778255063, Q := 2429217772800, lo := 562184, hi := 1124364, k := 15769800743515, N0 := 78597264524009365698344526870605784485, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (2068841, 1), (2585579, 1), (739097713, 1), (9059244647, 1)], hprime := hprime_10334, heq := rfl },
  { C := 3380195, D := 1824768, P := 2622678275333, Q := 2429125171200, lo := 562230, hi := 1124456, k := 15767911333265, N0 := 78591272405939509196420278994388058735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (23719, 1), (137401248439349295769546781731, 1)], hprime := hprime_10335, heq := rfl },
  { C := 3380195, D := 1824768, P := 193843064707, Q := 179537487360, lo := 562253, hi := 1124504, k := 1165362587095, N0 := 429323654389692127442524019384523305, pe := [(5, 1), (7, 1), (19, 1), (230773, 1), (18004507691, 1), (155380647033795719, 1)], hprime := hprime_10336, heq := rfl },
  { C := 3380195, D := 1824768, P := 2622598291549, Q := 2429051089920, lo := 562266, hi := 1124530, k := 15766399805065, N0 := 78586478875948192262040626332266076535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (751, 1), (25985261, 1), (166991183927698278935119, 1)], hprime := hprime_10337, heq := rfl },
  { C := 3380195, D := 1824768, P := 2622498311819, Q := 2428958488320, lo := 562312, hi := 1124622, k := 15764510394815, N0 := 78580487169039756428015742553178846785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (397, 1), (1172570338213711876543579266721, 1)], hprime := hprime_10338, heq := rfl },
  { C := 3380195, D := 1824768, P := 2622178376683, Q := 2428662163200, lo := 562459, hi := 1124916, k := 15758464282015, N0 := 78561315241935398919293740422720229985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (24198191869, 1), (511897271770633128337, 1)], hprime := hprime_10339, heq := rfl },
  { C := 3380195, D := 1824768, P := 2622078396953, Q := 2428569561600, lo := 562505, hi := 1125008, k := 15756574871765, N0 := 78555324494403611310367372870270824235, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (462881, 1), (143622646829169981796315481, 1)], hprime := hprime_10340, heq := rfl },
  { C := 3380195, D := 1824768, P := 2621998413169, Q := 2428495480320, lo := 562542, hi := 1125082, k := 15755063343565, N0 := 78550532060842749490386024467163498035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (27743, 1), (7585057, 1), (35722537, 1), (33332197553539, 1)], hprime := hprime_10341, heq := rfl },
  { C := 3380195, D := 1824768, P := 2621838445601, Q := 2428347317760, lo := 562616, hi := 1125229, k := 15752040287165, N0 := 78540947632293207896182649364554708035, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (48079249573879, 1), (1652217939764048831, 1)], hprime := hprime_10342, heq := rfl },
  { C := 3380195, D := 1824768, P := 2621778457763, Q := 2428291756800, lo := 562644, hi := 1125284, k := 15750906641015, N0 := 78537353622346317376586150536690926985, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (307, 1), (200158829171429127979050739709, 1)], hprime := hprime_10343, heq := rfl },
  { C := 3380195, D := 1824768, P := 2621638486141, Q := 2428162114560, lo := 562708, hi := 1125413, k := 15748261466665, N0 := 78528967918929122239227158680554712535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1049, 1), (270937003, 1), (85307663167, 1), (134310747841, 1)], hprime := hprime_10344, heq := rfl },
  { C := 3380195, D := 1824768, P := 2621398534789, Q := 2427939870720, lo := 562819, hi := 1125634, k := 15743726882065, N0 := 78514593468965720076718704544670839535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (839, 1), (1453, 1), (92095316991908336768752763, 1)], hprime := hprime_10345, heq := rfl },
  { C := 3380195, D := 1824768, P := 2621338546951, Q := 2427884309760, lo := 562846, hi := 1125689, k := 15742593235915, N0 := 78511000062055579870041273059265119285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (14342253219851570232949728413917, 1)], hprime := hprime_10346, heq := rfl },
  { C := 3380195, D := 1824768, P := 1794006281201, Q := 1661606069760, lo := 56293157, hi := 112586311, k := 107723417165, N0 := 36773201057642991253242123970115738035, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (67, 1), (127046147, 1), (1346964742056124949477, 1)], hprime := hprime_10347, heq := rfl },
  { C := 3380195, D := 1824768, P := 2620998615869, Q := 2427569464320, lo := 563003, hi := 1126003, k := 15736169241065, N0 := 78490638976174596777600092342236800535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (397, 1), (29176538882269572917066512937, 1)], hprime := hprime_10348, heq := rfl },
  { C := 3380195, D := 1824768, P := 2620978619923, Q := 2427550944000, lo := 563012, hi := 1126021, k := 15735791359015, N0 := 78489441347472705435154013354778880985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (107, 1), (981247357510720699811669092567, 1)], hprime := hprime_10349, heq := rfl },
  { C := 3380195, D := 1824768, P := 2620938628031, Q := 2427513903360, lo := 563031, hi := 1126058, k := 15735035594915, N0 := 78487046117479684128121812986338408285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (991, 1), (3803, 1), (863596231332361145857405283, 1)], hprime := hprime_10350, heq := rfl },
  { C := 3380195, D := 1824768, P := 2620858644247, Q := 2427439822080, lo := 563068, hi := 1126132, k := 15733524066715, N0 := 78482255767136687025497242675358928485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (2131, 1), (236707, 1), (144563721469, 1), (233666779573, 1)], hprime := hprime_10351, heq := rfl },
  { C := 3380195, D := 1824768, P := 2620798656409, Q := 2427384261120, lo := 563095, hi := 1126187, k := 15732390420565, N0 := 78478663100317104021038666564788101035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (9564817, 1), (5577734392166680893391757, 1)], hprime := hprime_10352, heq := rfl },
  { C := 3380195, D := 1824768, P := 2620738668571, Q := 2427328700160, lo := 563123, hi := 1126243, k := 15731256774415, N0 := 78475070515729805150159963273643372785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3527, 1), (44683, 1), (20648887821375973821346999, 1)], hprime := hprime_10353, heq := rfl },
  { C := 3380195, D := 1824768, P := 2620678680733, Q := 2427273139200, lo := 563151, hi := 1126298, k := 15730123128265, N0 := 78471478013374790412861132801924743735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3449, 1), (101681, 1), (1325542092519600594861683, 1)], hprime := hprime_10354, heq := rfl },
  { C := 3380195, D := 1824768, P := 2620578701003, Q := 2427180537600, lo := 563197, hi := 1126391, k := 15728233718015, N0 := 78465490692188175036429466058896137985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (941, 1), (1061, 1), (1667, 1), (20008169, 1), (97711003726780993, 1)], hprime := hprime_10355, heq := rfl },
  { C := 3380195, D := 1824768, P := 2620558705057, Q := 2427162017280, lo := 563206, hi := 1126409, k := 15727855835965, N0 := 78464293255361613339003090316765783235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (467, 1), (2001345923659, 1), (5219392120617139, 1)], hprime := hprime_10356, heq := rfl },
  { C := 3380195, D := 1824768, P := 2620498717219, Q := 2427106456320, lo := 563234, hi := 1126464, k := 15726722189815, N0 := 78460700999703451002443878303325451785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (46091, 1), (737125712779, 1), (418188170809039, 1)], hprime := hprime_10357, heq := rfl },
  { C := 3380195, D := 1824768, P := 1846955546209, Q := 1710647877120, lo := 5632736, hi := 11265469, k := 1108355085565, N0 := 38975928727263521413526874083389836035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (4460657, 1), (2307866717590288101663541, 1)], hprime := hprime_10358, heq := rfl },
  { C := 3380195, D := 1824768, P := 2620258765867, Q := 2426884212480, lo := 563345, hi := 1126686, k := 15722187605215, N0 := 78446332799393642992005758443825117985, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (248466710931443, 1), (60333349270817569, 1)], hprime := hprime_10359, heq := rfl },
  { C := 3380195, D := 1824768, P := 2620158786137, Q := 2426791610880, lo := 563391, hi := 1126779, k := 15720298194965, N0 := 78440346437583675840672607927434336235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (797, 1), (14347, 1), (123039184339, 1), (9593395101629, 1)], hprime := hprime_10360, heq := rfl },
  { C := 3380195, D := 1824768, P := 2619978822623, Q := 2426624928000, lo := 563474, hi := 1126945, k := 15716897256515, N0 := 78429571561951723903332046733913623485, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (1483, 1), (10803273907679057721061362311, 1)], hprime := hprime_10361, heq := rfl },
  { C := 3380195, D := 1824768, P := 2619958826677, Q := 2426606407680, lo := 563483, hi := 1126963, k := 15716519374465, N0 := 78428374399232775984505247056536932735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (67, 1), (45491, 1), (1893607970347, 1), (29658008602909, 1)], hprime := hprime_10362, heq := rfl },
  { C := 3380195, D := 1824768, P := 2619738871271, Q := 2426402684160, lo := 563585, hi := 1127167, k := 15712362671915, N0 := 78415206212361099190329517947851395285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (89, 1), (2659, 1), (23677, 1), (31793, 1), (588823047438799399, 1)], hprime := hprime_10363, heq := rfl },
  { C := 3380195, D := 1824768, P := 2619538911811, Q := 2426217480960, lo := 563678, hi := 1127352, k := 15708583851415, N0 := 78403236092763495784359189530229639785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (293767, 1), (11067351772976813065050407477, 1)], hprime := hprime_10364, heq := rfl },
  { C := 3380195, D := 1824768, P := 2619298960459, Q := 2425995237120, lo := 563789, hi := 1127574, k := 15704049266815, N0 := 78388873155319872323032930113999654785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3250627126490560743231720095956859, 1)], hprime := hprime_10365, heq := rfl },
  { C := 3380195, D := 1824768, P := 2619238972621, Q := 2425939676160, lo := 563816, hi := 1127630, k := 15702915620665, N0 := 78385282626539676791651047308507406535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (887, 1), (23341243543075815378081898951, 1)], hprime := hprime_10366, heq := rfl },
  { C := 3380195, D := 1824768, P := 1846895558371, Q := 1710592316160, lo := 5638320, hi := 11276637, k := 1107221439415, N0 := 38973396939141545723007541388924787785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (61888143137, 1), (172940453974379970757, 1)], hprime := hprime_10367, heq := rfl },
  { C := 3380195, D := 1824768, P := 2619198980729, Q := 2425902635520, lo := 563835, hi := 1127667, k := 15702159856565, N0 := 78382888986370815400496388115638185035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (1379072741047, 1), (124048987808261842213, 1)], hprime := hprime_10368, heq := rfl },
  { C := 3380195, D := 1824768, P := 2619178984783, Q := 2425884115200, lo := 563844, hi := 1127685, k := 15701781974515, N0 := 78381692179991765393849037322441257485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (331, 1), (25114389056256981220108200059, 1)], hprime := hprime_10369, heq := rfl },
  { C := 3380195, D := 1824768, P := 2619059009107, Q := 2425772993280, lo := 563900, hi := 1127797, k := 15699514682215, N0 := 78374511533592794998984635808587256985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (76243, 1), (42627278297668389737162009873, 1)], hprime := hprime_10370, heq := rfl },
  { C := 3380195, D := 1824768, P := 2618639094241, Q := 2425384066560, lo := 564095, hi := 1128186, k := 15691579159165, N0 := 78349381861513348824725224322020380035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (439, 1), (21537411013, 1), (343629382648990918187, 1)], hprime := hprime_10371, heq := rfl },
  { C := 3380195, D := 1824768, P := 2618339155051, Q := 2425106261760, lo := 564234, hi := 1128465, k := 15685910928415, N0 := 78331434562710839850507543557255586785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5881, 1), (552328730638560772132733900339, 1)], hprime := hprime_10372, heq := rfl },
  { C := 3380195, D := 1824768, P := 2618279167213, Q := 2425050700800, lo := 564262, hi := 1128520, k := 15684777282265, N0 := 78327845349647190456403625862580925735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1853753497, 1), (1752172784988196910932037, 1)], hprime := hprime_10373, heq := rfl },
  { C := 3380195, D := 1824768, P := 1846835570533, Q := 1710536755200, lo := 5643915, hi := 11287828, k := 1106087793265, N0 := 38970865233251854166068081513885838735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (2999, 1), (41450804481945934073026475647, 1)], hprime := hprime_10374, heq := rfl },
  { C := 3380195, D := 1824768, P := 2617939236131, Q := 2424735855360, lo := 564420, hi := 1128836, k := 15678353287415, N0 := 78307508028896321968545689959695275785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (48466463883503685368644455491377, 1)], hprime := hprime_10375, heq := rfl },
  { C := 3380195, D := 1824768, P := 2617699284779, Q := 2424513611520, lo := 564531, hi := 1129059, k := 15673818702815, N0 := 78293153862896339422405864615582538785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7741, 1), (6598203143927, 1), (63564373650372737, 1)], hprime := hprime_10376, heq := rfl },
  { C := 3380195, D := 1824768, P := 2617459333427, Q := 2424291367680, lo := 564643, hi := 1129282, k := 15669284118215, N0 := 78278801012612903013544004382287388985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (109, 1), (359, 1), (11850533769790307991293609567, 1)], hprime := hprime_10377, heq := rfl },
  { C := 3380195, D := 1824768, P := 2617379349643, Q := 2424217286400, lo := 564680, hi := 1129357, k := 15667772590015, N0 := 78274017021566545574429598773592913985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3373, 1), (130079, 1), (7397872214705418789317017, 1)], hprime := hprime_10378, heq := rfl },
  { C := 3380195, D := 1824768, P := 2617339357751, Q := 2424180245760, lo := 564699, hi := 1129394, k := 15667016825915, N0 := 78271625080864889610592311182196409285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (53983746643, 1), (90142215506230196839, 1)], hprime := hprime_10379, heq := rfl },
  { C := 3380195, D := 1824768, P := 2617199386129, Q := 2424050603520, lo := 564764, hi := 1129524, k := 15664371651565, N0 := 78263253576222088204691359480299990035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (163781, 1), (164922249649, 1), (120151131090700861, 1)], hprime := hprime_10380, heq := rfl },
  { C := 3380195, D := 1824768, P := 2617079410453, Q := 2423939481600, lo := 564820, hi := 1129636, k := 15662104359265, N0 := 78256078357153870626098564048568536735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2741, 1), (40824773192715114395992377701, 1)], hprime := hprime_10381, heq := rfl },
  { C := 3380195, D := 1824768, P := 2617039418561, Q := 2423902440960, lo := 564838, hi := 1129673, k := 15661348595165, N0 := 78253686690559828440860852521925696035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (191, 1), (266999, 1), (24789131, 1), (366703619259919853, 1)], hprime := hprime_10382, heq := rfl },
  { C := 3380195, D := 1824768, P := 2616859455047, Q := 2423735758080, lo := 564922, hi := 1129841, k := 15657947656715, N0 := 78242924643164201341980451158876458485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2633, 1), (196986719, 1), (6255614873218524697057, 1)], hprime := hprime_10383, heq := rfl },
  { C := 3380195, D := 1824768, P := 2616679491533, Q := 2423569075200, lo := 565006, hi := 1130009, k := 15654546718265, N0 := 78232163335859131445318905170662113735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3244128689025881461551685887234589, 1)], hprime := hprime_10384, heq := rfl },
  { C := 3380195, D := 1824768, P := 2616599507749, Q := 2423494993920, lo := 565043, hi := 1130083, k := 15653035190065, N0 := 78227380770172365654922295098686691535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (113, 1), (428467886112086612098794184279, 1)], hprime := hprime_10385, heq := rfl },
  { C := 3380195, D := 1824768, P := 2616539519911, Q := 2423439432960, lo := 565071, hi := 1130139, k := 15651901543915, N0 := 78223793941844956134634689167368907285, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (31, 1), (53, 1), (61, 1), (6944854118870105511098530667, 1)], hprime := hprime_10386, heq := rfl },
  { C := 3380195, D := 1824768, P := 2616439540181, Q := 2423346831360, lo := 565118, hi := 1130232, k := 15650012133665, N0 := 78217816077371016119888396658341709535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10753, 1), (5776149612613, 1), (52221619980653281, 1)], hprime := hprime_10387, heq := rfl },
  { C := 3380195, D := 1824768, P := 2616199588829, Q := 2423124587520, lo := 565230, hi := 1130456, k := 15645477549065, N0 := 78203470134599446931735853256838892535, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (3301, 1), (7171337, 1), (866327659, 1), (3227117972627, 1)], hprime := hprime_10388, heq := rfl },
  { C := 3380195, D := 1824768, P := 1846735590803, Q := 1710444153600, lo := 5653267, hi := 11306531, k := 1104198383015, N0 := 38966645906174110756902032431990032985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3803, 1), (424892860222413656502530166713, 1)], hprime := hprime_10389, heq := rfl },
  { C := 3380195, D := 1824768, P := 2615899649639, Q := 2422846782720, lo := 565370, hi := 1130736, k := 15639809318315, N0 := 78185539556361378452092312442047603285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193645103, 1), (16742975915704158802040153, 1)], hprime := hprime_10390, heq := rfl },
  { C := 3380195, D := 1824768, P := 2615879653693, Q := 2422828262400, lo := 565379, hi := 1130755, k := 15639431436265, N0 := 78184344257574204227742630004995827735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (11946923, 1), (86635124531, 1), (7475985325087, 1)], hprime := hprime_10391, heq := rfl },
  { C := 3380195, D := 1824768, P := 2615839661801, Q := 2422791221760, lo := 565398, hi := 1130792, k := 15638675672165, N0 := 78181953687410617156903222737367643035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (193, 1), (1543, 1), (30661, 1), (2382996661553470234919, 1)], hprime := hprime_10392, heq := rfl },
  { C := 3380195, D := 1824768, P := 2615779673963, Q := 2422735660800, lo := 565426, hi := 1130848, k := 15637542026015, N0 := 78178367900692139995294005852113781985, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (19, 1), (53, 1), (48745891, 1), (13995361733, 1), (2101728580033, 1)], hprime := hprime_10393, heq := rfl },
  { C := 3380195, D := 1824768, P := 2615659698287, Q := 2422624538880, lo := 565482, hi := 1130961, k := 15635274733715, N0 := 78171196573952038072815190539884357485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1011167, 1), (2047627, 1), (3942661, 1), (397096739682311, 1)], hprime := hprime_10394, heq := rfl },
  { C := 3380195, D := 1824768, P := 2615479734773, Q := 2422457856000, lo := 565566, hi := 1131129, k := 15631873795265, N0 := 78160440200584016190946013717235964735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10427, 1), (310842474008933275214864827007, 1)], hprime := hprime_10395, heq := rfl },
  { C := 3380195, D := 1824768, P := 2615399750989, Q := 2422383774720, lo := 565603, hi := 1131204, k := 15630362267065, N0 := 78155659827758160629346012163289854535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (3029153266703, 1), (1816505114291724127, 1)], hprime := hprime_10396, heq := rfl },
  { C := 3380195, D := 1824768, P := 2615339763151, Q := 2422328213760, lo := 565631, hi := 1131260, k := 15629228620915, N0 := 78152074644076433780655862620494054285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (241, 1), (463701183842946197706172153531, 1)], hprime := hprime_10397, heq := rfl },
  { C := 3380195, D := 1824768, P := 2615279775313, Q := 2422272652800, lo := 565659, hi := 1131316, k := 15628094974765, N0 := 78148489542626991065545585897124353235, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (109, 1), (559511, 1), (1296027862512564085872971, 1)], hprime := hprime_10398, heq := rfl },
  { C := 3380195, D := 1824768, P := 2615239783421, Q := 2422235612160, lo := 565678, hi := 1131353, k := 15627339210665, N0 := 78146099520678631551905330759003496535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (375120794903, 1), (664516161131596246631, 1)], hprime := hprime_10399, heq := rfl }]
