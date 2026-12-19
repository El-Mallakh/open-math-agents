-- fac_part_00.lean (t387): gap-table entries 0..399 (400 entries).
-- hprime_0.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_0 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (79, 1), (384244829417, 1), (622747691152012914827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP15.primeP384244829417
  · exact FacP23.primeP622747691152012914827

private theorem hprime_1 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (4286011, 1), (33540289, 1), (15016654209877633441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP7.primeP4286011
  · exact FacP9.primeP33540289
  · exact FacP22.primeP15016654209877633441

private theorem hprime_2 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4971709, 1), (143658662265638717116502199961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP4971709
  · exact FacP28.primeP143658662265638717116502199961

private theorem hprime_3 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (686479, 1), (7354077688651, 1), (1498540317752700259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP686479
  · exact FacP16.primeP7354077688651
  · exact FacP21.primeP1498540317752700259

private theorem hprime_4 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (89, 1), (24436957, 1), (183067104441346108697276971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP89
  · exact FacP8.primeP24436957
  · exact FacP26.primeP183067104441346108697276971

private theorem hprime_5 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (10120614571, 1), (747391996410802500650847379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP10120614571
  · exact FacP27.primeP747391996410802500650847379

private theorem hprime_6 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1402307593, 1), (843319441244722764988967387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP1402307593
  · exact FacP27.primeP843319441244722764988967387

private theorem hprime_7 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (8059, 1), (4254887489, 1), (20817881995774071927689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP8059
  · exact FacP12.primeP4254887489
  · exact FacP24.primeP20817881995774071927689

private theorem hprime_8 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6629415295417991561777128784722251959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6629415295417991561777128784722251959

private theorem hprime_9 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (223, 1), (3209, 1), (10915197805447938674451111103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP0.primeP223
  · exact FacP0.primeP3209
  · exact FacP27.primeP10915197805447938674451111103

private theorem hprime_10 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (444874823235635433532028273204631971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP444874823235635433532028273204631971

private theorem hprime_11 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (11621, 1), (20987171, 1), (168364301634894861670831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP1.primeP11621
  · exact FacP8.primeP20987171
  · exact FacP25.primeP168364301634894861670831

private theorem hprime_12 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (167449, 1), (34114897, 1), (28166923123185084841903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP4.primeP167449
  · exact FacP9.primeP34114897
  · exact FacP24.primeP28166923123185084841903

private theorem hprime_13 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7162646266965733, 1), (7014076083721080019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP7162646266965733
  · exact FacP22.primeP7014076083721080019

private theorem hprime_14 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13687, 1), (17633521, 1), (2095499669720832879154999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP13687
  · exact FacP8.primeP17633521
  · exact FacP25.primeP2095499669720832879154999

private theorem hprime_15 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (277, 1), (607, 1), (3071833, 1), (14639601039177547613220233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP277
  · exact FacP0.primeP607
  · exact FacP7.primeP3071833
  · exact FacP26.primeP14639601039177547613220233

private theorem hprime_16 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (17928930811709, 1), (925511971116070242451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP17.primeP17928930811709
  · exact FacP23.primeP925511971116070242451

private theorem hprime_17 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (83, 1), (149, 1), (8353, 1), (162713, 1), (287768919376034002457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP83
  · exact FacP0.primeP149
  · exact FacP0.primeP8353
  · exact FacP4.primeP162713
  · exact FacP23.primeP287768919376034002457

private theorem hprime_18 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (50233994078095950434862686430845321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP50233994078095950434862686430845321

private theorem hprime_19 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (37, 1), (59, 1), (97, 1), (181, 1), (431, 1), (88454171411822688202903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP37
  · exact FacP0.primeP59
  · exact FacP0.primeP97
  · exact FacP0.primeP181
  · exact FacP0.primeP431
  · exact FacP24.primeP88454171411822688202903

private theorem hprime_20 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (9497, 1), (204231959, 1), (73566208850156746840297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP9497
  · exact FacP10.primeP204231959
  · exact FacP24.primeP73566208850156746840297

private theorem hprime_21 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (191, 1), (298307, 1), (4280466185703853090699677949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP191
  · exact FacP4.primeP298307
  · exact FacP27.primeP4280466185703853090699677949

private theorem hprime_22 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (28879, 1), (1335046825203515875648681484383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP28879
  · exact FacP28.primeP1335046825203515875648681484383

private theorem hprime_23 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (24521112330047, 1), (82570880773003133180513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP24521112330047
  · exact FacP24.primeP82570880773003133180513

private theorem hprime_24 : ∀ q e, (q, e) ∈ [(5, 1), (7, 5), (67, 1), (373, 1), (401, 1), (10955602981, 1), (3266101691508779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP0.primeP373
  · exact FacP0.primeP401
  · exact FacP13.primeP10955602981
  · exact FacP19.primeP3266101691508779

private theorem hprime_25 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (429259, 1), (805993622956399, 1), (21845468636764639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP429259
  · exact FacP18.primeP805993622956399
  · exact FacP20.primeP21845468636764639

private theorem hprime_26 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (8459067163, 1), (648210481397, 1), (130034086334387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP8459067163
  · exact FacP15.primeP648210481397
  · exact FacP18.primeP130034086334387

private theorem hprime_27 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (712984801553830095802791024688950743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP712984801553830095802791024688950743

private theorem hprime_28 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (43, 1), (197, 1), (187927575499, 1), (23624693041345684027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP197
  · exact FacP14.primeP187927575499
  · exact FacP22.primeP23624693041345684027

private theorem hprime_29 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2889707, 1), (215295298214341, 1), (1145774486370517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP2889707
  · exact FacP18.primeP215295298214341
  · exact FacP19.primeP1145774486370517

private theorem hprime_30 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (569, 1), (97151, 1), (15032579, 1), (49053199360566920621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP569
  · exact FacP3.primeP97151
  · exact FacP8.primeP15032579
  · exact FacP22.primeP49053199360566920621

private theorem hprime_31 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (20143, 1), (35382297890010913271626536960163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP20143
  · exact FacP29.primeP35382297890010913271626536960163

private theorem hprime_32 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (29, 1), (863, 1), (24593, 1), (199831, 1), (822005159, 1), (82931226689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP863
  · exact FacP1.primeP24593
  · exact FacP4.primeP199831
  · exact FacP11.primeP822005159
  · exact FacP14.primeP82931226689

private theorem hprime_33 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (223, 1), (35534203, 1), (1723600139089, 1), (148198881646021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP223
  · exact FacP9.primeP35534203
  · exact FacP15.primeP1723600139089
  · exact FacP18.primeP148198881646021

private theorem hprime_34 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (379915537, 1), (1875690916305119375211446309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP379915537
  · exact FacP27.primeP1875690916305119375211446309

private theorem hprime_35 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (39883, 1), (57751, 1), (518099, 1), (13598962696702144507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP2.primeP39883
  · exact FacP2.primeP57751
  · exact FacP5.primeP518099
  · exact FacP22.primeP13598962696702144507

private theorem hprime_36 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (75421313809, 1), (2835114502594849621101229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP14.primeP75421313809
  · exact FacP25.primeP2835114502594849621101229

private theorem hprime_37 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (19813, 1), (756649, 1), (9506106890347045091229209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP19813
  · exact FacP5.primeP756649
  · exact FacP26.primeP9506106890347045091229209

private theorem hprime_38 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (19, 1), (2830320572357, 1), (10084816636556035667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP16.primeP2830320572357
  · exact FacP22.primeP10084816636556035667

private theorem hprime_39 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (83, 1), (976321549328551, 1), (8607691928798046641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP18.primeP976321549328551
  · exact FacP22.primeP8607691928798046641

private theorem hprime_40 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (1063, 1), (239945483, 1), (5972170349, 1), (6718073591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP1063
  · exact FacP10.primeP239945483
  · exact FacP12.primeP5972170349
  · exact FacP12.primeP6718073591

private theorem hprime_41 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (52623902097682853401650664436477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP29.primeP52623902097682853401650664436477

private theorem hprime_42 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (2203, 1), (3691, 1), (781531, 1), (3296230117, 1), (1104606195023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2203
  · exact FacP0.primeP3691
  · exact FacP5.primeP781531
  · exact FacP12.primeP3296230117
  · exact FacP15.primeP1104606195023

private theorem hprime_43 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (503, 1), (21319, 1), (51283, 1), (1055783, 1), (1669035881038847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP503
  · exact FacP1.primeP21319
  · exact FacP2.primeP51283
  · exact FacP6.primeP1055783
  · exact FacP19.primeP1669035881038847

private theorem hprime_44 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7552922877816837403562674182719237657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7552922877816837403562674182719237657

private theorem hprime_45 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3779, 1), (4973541663138864508727775607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3779
  · exact FacP27.primeP4973541663138864508727775607

private theorem hprime_46 : ∀ q e, (q, e) ∈ [(5, 1), (824281, 1), (1049201, 1), (4113425149, 1), (3543063188531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP5.primeP824281
  · exact FacP6.primeP1049201
  · exact FacP12.primeP4113425149
  · exact FacP16.primeP3543063188531

private theorem hprime_47 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 2), (23, 1), (9696060427307, 1), (779014157034587479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP16.primeP9696060427307
  · exact FacP21.primeP779014157034587479

private theorem hprime_48 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (94244977739489277444992945969833513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP30.primeP94244977739489277444992945969833513

private theorem hprime_49 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (547, 1), (593, 1), (3080947, 1), (106366543, 1), (71045734131492179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP547
  · exact FacP0.primeP593
  · exact FacP7.primeP3080947
  · exact FacP9.primeP106366543
  · exact FacP20.primeP71045734131492179

private theorem hprime_50 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (68891861, 1), (608155945125976291888539901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP9.primeP68891861
  · exact FacP27.primeP608155945125976291888539901

private theorem hprime_51 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (9059899922709373122734901250022707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP30.primeP9059899922709373122734901250022707

private theorem hprime_52 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (551444477, 1), (3247104299, 1), (79545818108996117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP551444477
  · exact FacP12.primeP3247104299
  · exact FacP20.primeP79545818108996117

private theorem hprime_53 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (5483531, 1), (128284399, 1), (382043647, 1), (139456334909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP7.primeP5483531
  · exact FacP10.primeP128284399
  · exact FacP10.primeP382043647
  · exact FacP14.primeP139456334909

private theorem hprime_54 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (45887829784273, 1), (1509651310876078171891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP17.primeP45887829784273
  · exact FacP23.primeP1509651310876078171891

private theorem hprime_55 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (103460243, 1), (277631089, 1), (24790307626502336917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP103460243
  · exact FacP10.primeP277631089
  · exact FacP22.primeP24790307626502336917

private theorem hprime_56 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (7880599730789799179823421296784069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP30.primeP7880599730789799179823421296784069

private theorem hprime_57 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (47, 1), (2027, 1), (15767, 1), (117779953, 1), (178050017, 1), (779352767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP47
  · exact FacP0.primeP2027
  · exact FacP1.primeP15767
  · exact FacP10.primeP117779953
  · exact FacP10.primeP178050017
  · exact FacP11.primeP779352767

private theorem hprime_58 : ∀ q e, (q, e) ∈ [(7, 1), (13, 2), (17, 1), (43, 1), (103, 1), (241, 1), (14422469, 1), (9904481639696129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP43
  · exact FacP0.primeP103
  · exact FacP0.primeP241
  · exact FacP8.primeP14422469
  · exact FacP19.primeP9904481639696129

private theorem hprime_59 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (79, 1), (199, 1), (114031, 1), (108306727, 1), (81982008608642587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP79
  · exact FacP0.primeP199
  · exact FacP3.primeP114031
  · exact FacP10.primeP108306727
  · exact FacP20.primeP81982008608642587

private theorem hprime_60 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (701, 1), (4271, 1), (5167, 1), (46006674199618649132756599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP701
  · exact FacP0.primeP4271
  · exact FacP0.primeP5167
  · exact FacP26.primeP46006674199618649132756599

private theorem hprime_61 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (149, 1), (293, 1), (1736240214871, 1), (3042319179465180319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP149
  · exact FacP0.primeP293
  · exact FacP15.primeP1736240214871
  · exact FacP21.primeP3042319179465180319

private theorem hprime_62 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (139, 1), (18132952379579, 1), (446962087808398711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP139
  · exact FacP17.primeP18132952379579
  · exact FacP21.primeP446962087808398711

private theorem hprime_63 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (557, 1), (1841829563999, 1), (36507891758489364011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP557
  · exact FacP16.primeP1841829563999
  · exact FacP22.primeP36507891758489364011

private theorem hprime_64 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8053, 1), (937210261089229805969731605982777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP8053
  · exact FacP30.primeP937210261089229805969731605982777

private theorem hprime_65 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (44867, 1), (389874764891, 1), (40678214372702912407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP44867
  · exact FacP15.primeP389874764891
  · exact FacP22.primeP40678214372702912407

private theorem hprime_66 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (358596767, 1), (396846165076153094879619563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP358596767
  · exact FacP27.primeP396846165076153094879619563

private theorem hprime_67 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101195826481, 1), (2044114438633, 1), (3439412963111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP101195826481
  · exact FacP16.primeP2044114438633
  · exact FacP16.primeP3439412963111

private theorem hprime_68 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (797, 1), (1093, 1), (1964102383, 1), (83158867451486100649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP797
  · exact FacP0.primeP1093
  · exact FacP12.primeP1964102383
  · exact FacP22.primeP83158867451486100649

private theorem hprime_69 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (7422887, 1), (3814676076863, 1), (30039913459873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP7.primeP7422887
  · exact FacP16.primeP3814676076863
  · exact FacP17.primeP30039913459873

private theorem hprime_70 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (79, 1), (11093, 1), (30168137347, 1), (1627953432073472227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP79
  · exact FacP1.primeP11093
  · exact FacP13.primeP30168137347
  · exact FacP21.primeP1627953432073472227

private theorem hprime_71 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (127, 1), (320789809843389782403524654701751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP127
  · exact FacP29.primeP320789809843389782403524654701751

private theorem hprime_72 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (397, 1), (571, 1), (10723, 1), (90830049253, 1), (3221368101866609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP397
  · exact FacP0.primeP571
  · exact FacP1.primeP10723
  · exact FacP14.primeP90830049253
  · exact FacP19.primeP3221368101866609

private theorem hprime_73 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (90511, 1), (1828516290241, 1), (13032141006687119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP3.primeP90511
  · exact FacP16.primeP1828516290241
  · exact FacP19.primeP13032141006687119

private theorem hprime_74 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1289, 1), (1699, 1), (238816173661869130048316054323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1289
  · exact FacP0.primeP1699
  · exact FacP28.primeP238816173661869130048316054323

private theorem hprime_75 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (1438059907, 1), (4895951085852730433642501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP11.primeP1438059907
  · exact FacP26.primeP4895951085852730433642501

private theorem hprime_76 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (29, 1), (139, 1), (204821, 1), (41749864379, 1), (5320165923431011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP139
  · exact FacP4.primeP204821
  · exact FacP13.primeP41749864379
  · exact FacP19.primeP5320165923431011

private theorem hprime_77 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (797, 1), (427913, 1), (2840151032148821563976249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP797
  · exact FacP5.primeP427913
  · exact FacP25.primeP2840151032148821563976249

private theorem hprime_78 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (739, 1), (12941, 1), (2973970754463102023231016287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP739
  · exact FacP1.primeP12941
  · exact FacP27.primeP2973970754463102023231016287

private theorem hprime_79 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (137947, 1), (153335059, 1), (33610372277703844908473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP137947
  · exact FacP10.primeP153335059
  · exact FacP24.primeP33610372277703844908473

private theorem hprime_80 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (9041, 1), (96292911804662769444002827169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP9041
  · exact FacP28.primeP96292911804662769444002827169

private theorem hprime_81 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (383, 1), (11107782953, 1), (649845347647, 1), (2727817013407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP383
  · exact FacP13.primeP11107782953
  · exact FacP15.primeP649845347647
  · exact FacP16.primeP2727817013407

private theorem hprime_82 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (43, 1), (149173, 1), (933939409159, 1), (116297953495279147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP3.primeP149173
  · exact FacP15.primeP933939409159
  · exact FacP20.primeP116297953495279147

private theorem hprime_83 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (311, 1), (619, 1), (91218629, 1), (40471854968889150289403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP311
  · exact FacP0.primeP619
  · exact FacP9.primeP91218629
  · exact FacP24.primeP40471854968889150289403

private theorem hprime_84 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (193696055765892903802670738854871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP29.primeP193696055765892903802670738854871

private theorem hprime_85 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (53, 1), (404254511, 1), (1007966101, 1), (1134419383678951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP10.primeP404254511
  · exact FacP11.primeP1007966101
  · exact FacP19.primeP1134419383678951

private theorem hprime_86 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (1171, 1), (36332201377, 1), (13630104358408509962423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP1171
  · exact FacP13.primeP36332201377
  · exact FacP24.primeP13630104358408509962423

private theorem hprime_87 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (6883, 1), (46769, 1), (37400981430668753814344359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP6883
  · exact FacP2.primeP46769
  · exact FacP26.primeP37400981430668753814344359

private theorem hprime_88 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (54248734085389568467465913932999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP54248734085389568467465913932999

private theorem hprime_89 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3991469, 1), (4486303, 1), (1006833461, 1), (65503751052913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP3991469
  · exact FacP7.primeP4486303
  · exact FacP11.primeP1006833461
  · exact FacP17.primeP65503751052913

private theorem hprime_90 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131, 1), (54521, 1), (4465499, 1), (1572527746393140436519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP2.primeP54521
  · exact FacP7.primeP4465499
  · exact FacP23.primeP1572527746393140436519

private theorem hprime_91 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 3), (71, 1), (3889, 1), (208213, 1), (5730539, 1), (35881427, 1), (113542901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP3889
  · exact FacP4.primeP208213
  · exact FacP7.primeP5730539
  · exact FacP9.primeP35881427
  · exact FacP10.primeP113542901

private theorem hprime_92 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (773, 1), (5751928057304551, 1), (159672475429577581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP773
  · exact FacP19.primeP5751928057304551
  · exact FacP20.primeP159672475429577581

private theorem hprime_93 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (307, 1), (367603, 1), (645599, 1), (2405244426103096412213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP307
  · exact FacP4.primeP367603
  · exact FacP5.primeP645599
  · exact FacP23.primeP2405244426103096412213

private theorem hprime_94 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (79, 1), (242838034778436170416939907511091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP79
  · exact FacP29.primeP242838034778436170416939907511091

private theorem hprime_95 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (3438451, 1), (4201814106239, 1), (29181061680359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP7.primeP3438451
  · exact FacP16.primeP4201814106239
  · exact FacP17.primeP29181061680359

private theorem hprime_96 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (101, 1), (34468858952112012948356266894264139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP30.primeP34468858952112012948356266894264139

private theorem hprime_97 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (29, 1), (2156993, 1), (15478009975950879016717931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP6.primeP2156993
  · exact FacP26.primeP15478009975950879016717931

private theorem hprime_98 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3549040271387669, 1), (199973576719855320373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP19.primeP3549040271387669
  · exact FacP23.primeP199973576719855320373

private theorem hprime_99 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (8928209401, 1), (103037941670335688837647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP13.primeP8928209401
  · exact FacP24.primeP103037941670335688837647

private theorem hprime_100 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (23, 1), (41, 1), (71, 1), (397, 1), (2114878246669, 1), (1889657101861367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP71
  · exact FacP0.primeP397
  · exact FacP16.primeP2114878246669
  · exact FacP19.primeP1889657101861367

private theorem hprime_101 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (2027099, 1), (70015160358441707389347829289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP2027099
  · exact FacP28.primeP70015160358441707389347829289

private theorem hprime_102 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (773, 1), (5129489, 1), (7871394469, 1), (937264444364791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP773
  · exact FacP7.primeP5129489
  · exact FacP12.primeP7871394469
  · exact FacP18.primeP937264444364791

private theorem hprime_103 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (19, 1), (23, 1), (5443, 1), (69318617, 1), (657064324680113930873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP5443
  · exact FacP9.primeP69318617
  · exact FacP23.primeP657064324680113930873

private theorem hprime_104 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (4249335179334067, 1), (2568769978233424307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP19.primeP4249335179334067
  · exact FacP21.primeP2568769978233424307

private theorem hprime_105 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (193, 1), (1453736098371110802172677808207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP193
  · exact FacP28.primeP1453736098371110802172677808207

private theorem hprime_106 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (367, 1), (101879, 1), (14200891, 1), (543747446567820863471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP367
  · exact FacP3.primeP101879
  · exact FacP8.primeP14200891
  · exact FacP23.primeP543747446567820863471

private theorem hprime_107 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (73, 1), (12689, 1), (20128525507, 1), (115618489718161153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP73
  · exact FacP1.primeP12689
  · exact FacP13.primeP20128525507
  · exact FacP20.primeP115618489718161153

private theorem hprime_108 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (1753, 1), (10007, 1), (51609355560871, 1), (286857786774089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP1753
  · exact FacP1.primeP10007
  · exact FacP17.primeP51609355560871
  · exact FacP18.primeP286857786774089

private theorem hprime_109 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (157, 1), (49331, 1), (924798009182225510547377677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP157
  · exact FacP2.primeP49331
  · exact FacP27.primeP924798009182225510547377677

private theorem hprime_110 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1039, 1), (29917, 1), (188189, 1), (2495473679, 1), (48589143891523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1039
  · exact FacP2.primeP29917
  · exact FacP4.primeP188189
  · exact FacP12.primeP2495473679
  · exact FacP17.primeP48589143891523

private theorem hprime_111 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (251, 1), (8539, 1), (217827507967, 1), (303837308732895263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP0.primeP8539
  · exact FacP14.primeP217827507967
  · exact FacP21.primeP303837308732895263

private theorem hprime_112 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (1693, 1), (3253, 1), (163147, 1), (5620414834424737331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP1693
  · exact FacP0.primeP3253
  · exact FacP4.primeP163147
  · exact FacP22.primeP5620414834424737331

private theorem hprime_113 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (71, 1), (161725793, 1), (86342424239, 1), (827313212002063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP71
  · exact FacP10.primeP161725793
  · exact FacP14.primeP86342424239
  · exact FacP18.primeP827313212002063

private theorem hprime_114 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1453, 1), (268940597179, 1), (264128706149439443591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1453
  · exact FacP15.primeP268940597179
  · exact FacP23.primeP264128706149439443591

private theorem hprime_115 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (566998705543261, 1), (96212752226135364251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP18.primeP566998705543261
  · exact FacP23.primeP96212752226135364251

private theorem hprime_116 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (103, 1), (10771, 1), (399208023905000749862096642077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP103
  · exact FacP1.primeP10771
  · exact FacP28.primeP399208023905000749862096642077

private theorem hprime_117 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1400017, 1), (41560271, 1), (239001577, 1), (250225978171733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1400017
  · exact FacP9.primeP41560271
  · exact FacP10.primeP239001577
  · exact FacP18.primeP250225978171733

private theorem hprime_118 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (101, 1), (68597, 1), (71671, 1), (984119, 1), (5451497873310949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP3.primeP68597
  · exact FacP3.primeP71671
  · exact FacP5.primeP984119
  · exact FacP19.primeP5451497873310949

private theorem hprime_119 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (181, 1), (16843, 1), (29717, 1), (2982611, 1), (9763795291150099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP181
  · exact FacP1.primeP16843
  · exact FacP2.primeP29717
  · exact FacP7.primeP2982611
  · exact FacP19.primeP9763795291150099

private theorem hprime_120 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1451, 1), (589239128159687, 1), (221505395182454209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1451
  · exact FacP18.primeP589239128159687
  · exact FacP20.primeP221505395182454209

private theorem hprime_121 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (6089, 1), (2984710875667, 1), (2294184445950903923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP6089
  · exact FacP16.primeP2984710875667
  · exact FacP21.primeP2294184445950903923

private theorem hprime_122 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (71, 1), (1117106167, 1), (3644630903, 1), (88547131443931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP11.primeP1117106167
  · exact FacP12.primeP3644630903
  · exact FacP17.primeP88547131443931

private theorem hprime_123 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (571, 1), (1241070188167067308487668153667639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP571
  · exact FacP30.primeP1241070188167067308487668153667639

private theorem hprime_124 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13487, 1), (68406269, 1), (931855440721945728990817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP13487
  · exact FacP9.primeP68406269
  · exact FacP25.primeP931855440721945728990817

private theorem hprime_125 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (2395433, 1), (12996238552413736006499973151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP6.primeP2395433
  · exact FacP27.primeP12996238552413736006499973151

private theorem hprime_126 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (14660879, 1), (1225184453, 1), (3095059433, 1), (135343053379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP14660879
  · exact FacP11.primeP1225184453
  · exact FacP12.primeP3095059433
  · exact FacP14.primeP135343053379

private theorem hprime_127 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 2), (23, 1), (47, 1), (1193, 1), (7451, 1), (1173386630026450560872659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP1193
  · exact FacP0.primeP7451
  · exact FacP25.primeP1173386630026450560872659

private theorem hprime_128 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (98000839139059, 1), (7098090910294496815121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP98000839139059
  · exact FacP24.primeP7098090910294496815121

private theorem hprime_129 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (59, 1), (127, 1), (871249, 1), (37175848655442871560868223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP59
  · exact FacP0.primeP127
  · exact FacP5.primeP871249
  · exact FacP26.primeP37175848655442871560868223

private theorem hprime_130 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (338851, 1), (3293167, 1), (44906621395623083857099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP338851
  · exact FacP7.primeP3293167
  · exact FacP24.primeP44906621395623083857099

private theorem hprime_131 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6001557892609429, 1), (336533996089541131699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP6001557892609429
  · exact FacP23.primeP336533996089541131699

private theorem hprime_132 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (109, 1), (3074927, 1), (1186368011, 1), (980225031720225133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP109
  · exact FacP7.primeP3074927
  · exact FacP11.primeP1186368011
  · exact FacP21.primeP980225031720225133

private theorem hprime_133 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (2063, 1), (14347, 1), (4784938861172620150061512463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2063
  · exact FacP1.primeP14347
  · exact FacP27.primeP4784938861172620150061512463

private theorem hprime_134 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (47, 1), (737083, 1), (12772875326329198667567569867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP47
  · exact FacP5.primeP737083
  · exact FacP27.primeP12772875326329198667567569867

private theorem hprime_135 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (3793, 1), (4341345972918226895463077403073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP3793
  · exact FacP29.primeP4341345972918226895463077403073

private theorem hprime_136 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (59, 1), (127, 1), (5023, 1), (10091, 1), (56944399028801773104089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP127
  · exact FacP0.primeP5023
  · exact FacP1.primeP10091
  · exact FacP24.primeP56944399028801773104089

private theorem hprime_137 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (59, 1), (1176494532540789400539503938996729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP59
  · exact FacP30.primeP1176494532540789400539503938996729

private theorem hprime_138 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (11311, 1), (79447164719495286651769364447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP1.primeP11311
  · exact FacP28.primeP79447164719495286651769364447

private theorem hprime_139 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1077040927, 1), (2979290029283, 1), (2343894655584557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP1077040927
  · exact FacP16.primeP2979290029283
  · exact FacP19.primeP2343894655584557

private theorem hprime_140 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1532131, 1), (36360253, 1), (295172791322125174309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1532131
  · exact FacP9.primeP36360253
  · exact FacP23.primeP295172791322125174309

private theorem hprime_141 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1950283, 1), (9841172123, 1), (36882693161017234561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1950283
  · exact FacP13.primeP9841172123
  · exact FacP22.primeP36882693161017234561

private theorem hprime_142 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (79, 1), (67637981, 1), (2818415079439050230449979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP79
  · exact FacP9.primeP67637981
  · exact FacP25.primeP2818415079439050230449979

private theorem hprime_143 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (659, 1), (769, 1), (823219, 1), (157368761939, 1), (567401180131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP659
  · exact FacP0.primeP769
  · exact FacP5.primeP823219
  · exact FacP14.primeP157368761939
  · exact FacP15.primeP567401180131

private theorem hprime_144 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (241, 1), (13232738242904463262755212736427901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP241
  · exact FacP30.primeP13232738242904463262755212736427901

private theorem hprime_145 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (31, 2), (197, 1), (353, 1), (37447, 1), (1912583, 1), (82686790745125279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP197
  · exact FacP0.primeP353
  · exact FacP2.primeP37447
  · exact FacP6.primeP1912583
  · exact FacP20.primeP82686790745125279

private theorem hprime_146 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (167777, 1), (3150122569669, 1), (330821909894337061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP4.primeP167777
  · exact FacP16.primeP3150122569669
  · exact FacP21.primeP330821909894337061

private theorem hprime_147 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (823, 1), (96581, 1), (220667, 1), (198186912339575741948381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP823
  · exact FacP3.primeP96581
  · exact FacP4.primeP220667
  · exact FacP25.primeP198186912339575741948381

private theorem hprime_148 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (20627, 1), (2593247, 1), (199219687, 1), (66381108665218723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP20627
  · exact FacP6.primeP2593247
  · exact FacP10.primeP199219687
  · exact FacP20.primeP66381108665218723

private theorem hprime_149 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (59, 1), (769, 1), (7627549, 1), (11133735039928888443517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP59
  · exact FacP0.primeP769
  · exact FacP7.primeP7627549
  · exact FacP24.primeP11133735039928888443517

private theorem hprime_150 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (233, 1), (2273, 1), (164477, 1), (23176788446701513807062427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP233
  · exact FacP0.primeP2273
  · exact FacP4.primeP164477
  · exact FacP26.primeP23176788446701513807062427

private theorem hprime_151 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3469, 1), (31123, 1), (6551253253895197810100427361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3469
  · exact FacP2.primeP31123
  · exact FacP27.primeP6551253253895197810100427361

private theorem hprime_152 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (21872113, 1), (563020891, 1), (12271367170344395573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP21872113
  · exact FacP11.primeP563020891
  · exact FacP22.primeP12271367170344395573

private theorem hprime_153 : ∀ q e, (q, e) ∈ [(5, 3), (7, 2), (148829, 1), (2903324903, 1), (45960088361165663303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP148829
  · exact FacP12.primeP2903324903
  · exact FacP22.primeP45960088361165663303

private theorem hprime_154 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (23357, 1), (38699, 1), (5971271272958936338113799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP1.primeP23357
  · exact FacP2.primeP38699
  · exact FacP26.primeP5971271272958936338113799

private theorem hprime_155 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14274354442129, 1), (2847443617326092903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP14274354442129
  · exact FacP21.primeP2847443617326092903

private theorem hprime_156 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5800321, 1), (31480907175050355364570821473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP5800321
  · exact FacP28.primeP31480907175050355364570821473

private theorem hprime_157 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (103, 1), (113, 1), (645552769543098588132638042867869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP0.primeP113
  · exact FacP30.primeP645552769543098588132638042867869

private theorem hprime_158 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 2), (71, 1), (12474499, 1), (25596332418375599864927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP71
  · exact FacP8.primeP12474499
  · exact FacP24.primeP25596332418375599864927

private theorem hprime_159 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (193, 1), (2815906742858689, 1), (6393794357522554183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP193
  · exact FacP19.primeP2815906742858689
  · exact FacP22.primeP6393794357522554183

private theorem hprime_160 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (229, 1), (3086374498717899793127603225930797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP229
  · exact FacP30.primeP3086374498717899793127603225930797

private theorem hprime_161 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (38039, 1), (109304957761, 1), (169980703992891372661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP38039
  · exact FacP14.primeP109304957761
  · exact FacP23.primeP169980703992891372661

private theorem hprime_162 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1361, 1), (17167, 1), (1030400509, 1), (29353736493158315779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1361
  · exact FacP1.primeP17167
  · exact FacP11.primeP1030400509
  · exact FacP22.primeP29353736493158315779

private theorem hprime_163 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (23, 1), (59, 1), (97, 1), (6894649, 1), (143261494601062905821609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP97
  · exact FacP7.primeP6894649
  · exact FacP25.primeP143261494601062905821609

private theorem hprime_164 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (1854371904244138843442451222235063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP1854371904244138843442451222235063

private theorem hprime_165 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (58439, 1), (4146153002461872110854902197143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP2.primeP58439
  · exact FacP29.primeP4146153002461872110854902197143

private theorem hprime_166 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1891260377658419, 1), (74709600521413271719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP19.primeP1891260377658419
  · exact FacP22.primeP74709600521413271719

private theorem hprime_167 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (706299686024037678274883272772355047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP706299686024037678274883272772355047

private theorem hprime_168 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (15877, 1), (2483993093, 1), (3227187891902507774383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP1.primeP15877
  · exact FacP12.primeP2483993093
  · exact FacP24.primeP3227187891902507774383

private theorem hprime_169 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12373, 1), (102049740223, 1), (559333754381660922241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12373
  · exact FacP14.primeP102049740223
  · exact FacP23.primeP559333754381660922241

private theorem hprime_170 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (17, 1), (23, 1), (173, 1), (67343, 1), (54858202096473046261435007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP3.primeP67343
  · exact FacP26.primeP54858202096473046261435007

private theorem hprime_171 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (640625929, 1), (11163833181181558103652343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP640625929
  · exact FacP26.primeP11163833181181558103652343

private theorem hprime_172 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (168608248031, 1), (3430493590313397453973427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP168608248031
  · exact FacP25.primeP3430493590313397453973427

private theorem hprime_173 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (158867, 1), (6627590018923, 1), (12654080890797431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP3.primeP158867
  · exact FacP16.primeP6627590018923
  · exact FacP19.primeP12654080890797431

private theorem hprime_174 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1303098714733289, 1), (904936585687358833153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP1303098714733289
  · exact FacP23.primeP904936585687358833153

private theorem hprime_175 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (360163, 1), (8826947, 1), (1181888137, 1), (32660859713059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP360163
  · exact FacP8.primeP8826947
  · exact FacP11.primeP1181888137
  · exact FacP17.primeP32660859713059

private theorem hprime_176 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (387173, 1), (449107, 1), (600818039029419906159383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP387173
  · exact FacP5.primeP449107
  · exact FacP25.primeP600818039029419906159383

private theorem hprime_177 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (409, 1), (64919, 1), (307033, 1), (427759516157, 1), (2152670521363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP409
  · exact FacP2.primeP64919
  · exact FacP4.primeP307033
  · exact FacP15.primeP427759516157
  · exact FacP16.primeP2152670521363

private theorem hprime_178 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (109, 1), (52528366883, 1), (27894348885927430464431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP109
  · exact FacP14.primeP52528366883
  · exact FacP24.primeP27894348885927430464431

private theorem hprime_179 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (101, 1), (142711519, 1), (830027507165958419308849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP101
  · exact FacP10.primeP142711519
  · exact FacP25.primeP830027507165958419308849

private theorem hprime_180 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (1087, 1), (72408176315291, 1), (84793910730181753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1087
  · exact FacP17.primeP72408176315291
  · exact FacP20.primeP84793910730181753

private theorem hprime_181 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (3217, 1), (3204973, 1), (24395071, 1), (806509231589579773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP3217
  · exact FacP7.primeP3204973
  · exact FacP8.primeP24395071
  · exact FacP21.primeP806509231589579773

private theorem hprime_182 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (523, 1), (14293, 1), (22532700895830190352763268951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP523
  · exact FacP1.primeP14293
  · exact FacP27.primeP22532700895830190352763268951

private theorem hprime_183 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3613, 1), (195341618453301453207973627070981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3613
  · exact FacP29.primeP195341618453301453207973627070981

private theorem hprime_184 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (4153, 1), (6991, 1), (62297, 1), (345487, 1), (248320139643812771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP4153
  · exact FacP0.primeP6991
  · exact FacP2.primeP62297
  · exact FacP4.primeP345487
  · exact FacP21.primeP248320139643812771

private theorem hprime_185 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (823, 1), (341287, 1), (39364408367, 1), (63820724819618549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP823
  · exact FacP4.primeP341287
  · exact FacP13.primeP39364408367
  · exact FacP20.primeP63820724819618549

private theorem hprime_186 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (387053969161, 1), (20483679341740163167741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP15.primeP387053969161
  · exact FacP24.primeP20483679341740163167741

private theorem hprime_187 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (149563, 1), (4717356607099569680932919209529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP149563
  · exact FacP29.primeP4717356607099569680932919209529

private theorem hprime_188 : ∀ q e, (q, e) ∈ [(5, 1), (1321, 1), (344177, 1), (756043, 1), (333010939, 1), (110045524489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP1321
  · exact FacP4.primeP344177
  · exact FacP5.primeP756043
  · exact FacP10.primeP333010939
  · exact FacP14.primeP110045524489

private theorem hprime_189 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (31, 1), (1301, 1), (667282387, 1), (147856392193374469519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP1301
  · exact FacP11.primeP667282387
  · exact FacP23.primeP147856392193374469519

private theorem hprime_190 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (41, 1), (31087858678727, 1), (110695910831842412107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP17.primeP31087858678727
  · exact FacP23.primeP110695910831842412107

private theorem hprime_191 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (507558619, 1), (433039501567, 1), (559608608032541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP11.primeP507558619
  · exact FacP15.primeP433039501567
  · exact FacP18.primeP559608608032541

private theorem hprime_192 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (141539, 1), (6573937375909474994463027703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP3.primeP141539
  · exact FacP27.primeP6573937375909474994463027703

private theorem hprime_193 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (211, 1), (4581782662642473402844260706297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP211
  · exact FacP29.primeP4581782662642473402844260706297

private theorem hprime_194 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (719, 1), (818450870426513643682734716928431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP719
  · exact FacP30.primeP818450870426513643682734716928431

private theorem hprime_195 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (705264292182411897281568561199897273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP705264292182411897281568561199897273

private theorem hprime_196 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (25819, 1), (59581, 1), (564360527, 1), (8640825781307939407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP25819
  · exact FacP2.primeP59581
  · exact FacP11.primeP564360527
  · exact FacP22.primeP8640825781307939407

private theorem hprime_197 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1123, 1), (19387, 1), (467293, 1), (216734533, 1), (3401773708773787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1123
  · exact FacP1.primeP19387
  · exact FacP5.primeP467293
  · exact FacP10.primeP216734533
  · exact FacP19.primeP3401773708773787

private theorem hprime_198 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (9052971026219834707113274501684291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP30.primeP9052971026219834707113274501684291

private theorem hprime_199 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (814171, 1), (865957043743451862582614536657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP814171
  · exact FacP28.primeP865957043743451862582614536657

private theorem hprime_200 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (3132868523993059, 1), (35837618408217283643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP19.primeP3132868523993059
  · exact FacP22.primeP35837618408217283643

private theorem hprime_201 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (827, 1), (541711, 1), (3254291, 1), (483578385946181658179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP827
  · exact FacP5.primeP541711
  · exact FacP7.primeP3254291
  · exact FacP23.primeP483578385946181658179

private theorem hprime_202 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (33347, 1), (652937, 1), (1589591, 1), (1071893512024871873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP2.primeP33347
  · exact FacP5.primeP652937
  · exact FacP6.primeP1589591
  · exact FacP21.primeP1071893512024871873

private theorem hprime_203 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (693989988688413670416715334592103727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP693989988688413670416715334592103727

private theorem hprime_204 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (26387, 1), (410798360618540857725633666421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP1.primeP26387
  · exact FacP28.primeP410798360618540857725633666421

private theorem hprime_205 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (29, 1), (2897, 1), (186701, 1), (229373, 1), (109671697667288456873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP2897
  · exact FacP4.primeP186701
  · exact FacP4.primeP229373
  · exact FacP23.primeP109671697667288456873

private theorem hprime_206 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (227, 1), (2803, 1), (4603, 1), (59042531, 1), (1561750534510097231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP227
  · exact FacP0.primeP2803
  · exact FacP0.primeP4603
  · exact FacP9.primeP59042531
  · exact FacP21.primeP1561750534510097231

private theorem hprime_207 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (179, 1), (317, 1), (1481, 1), (1523, 1), (58566255669218873596855229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP179
  · exact FacP0.primeP317
  · exact FacP0.primeP1481
  · exact FacP0.primeP1523
  · exact FacP26.primeP58566255669218873596855229

private theorem hprime_208 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (204863612359013, 1), (16933880986288310463773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP204863612359013
  · exact FacP24.primeP16933880986288310463773

private theorem hprime_209 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9227, 1), (182041, 1), (6039533711, 1), (37253913636409571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP9227
  · exact FacP4.primeP182041
  · exact FacP12.primeP6039533711
  · exact FacP20.primeP37253913636409571

private theorem hprime_210 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (37, 1), (620574359, 1), (6133850665492772876291923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP11.primeP620574359
  · exact FacP26.primeP6133850665492772876291923

private theorem hprime_211 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (12589, 1), (1611625754333823278683725657073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP1.primeP12589
  · exact FacP28.primeP1611625754333823278683725657073

private theorem hprime_212 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1361, 1), (8219, 1), (101719, 1), (219647, 1), (2817293291175097927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1361
  · exact FacP0.primeP8219
  · exact FacP3.primeP101719
  · exact FacP4.primeP219647
  · exact FacP21.primeP2817293291175097927

private theorem hprime_213 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3203, 1), (22209643, 1), (105336385324247520876199933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3203
  · exact FacP8.primeP22209643
  · exact FacP26.primeP105336385324247520876199933

private theorem hprime_214 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (193265069514949984582442773727129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP29.primeP193265069514949984582442773727129

private theorem hprime_215 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (47, 1), (19139, 1), (155809, 1), (15356779561992019090253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP47
  · exact FacP1.primeP19139
  · exact FacP3.primeP155809
  · exact FacP24.primeP15356779561992019090253

private theorem hprime_216 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (293, 1), (2884991, 1), (3227013379, 1), (258093460423223531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP293
  · exact FacP7.primeP2884991
  · exact FacP12.primeP3227013379
  · exact FacP21.primeP258093460423223531

private theorem hprime_217 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1913, 1), (3313, 1), (7890706639673955427343403301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1913
  · exact FacP0.primeP3313
  · exact FacP27.primeP7890706639673955427343403301

private theorem hprime_218 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (83, 1), (151897, 1), (93457375688618575103124729703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP3.primeP151897
  · exact FacP28.primeP93457375688618575103124729703

private theorem hprime_219 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (1613, 1), (344479, 1), (43681885356225758122488641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP1613
  · exact FacP4.primeP344479
  · exact FacP26.primeP43681885356225758122488641

private theorem hprime_220 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (79, 1), (13987403, 1), (127388782475582770634101891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP8.primeP13987403
  · exact FacP26.primeP127388782475582770634101891

private theorem hprime_221 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (41, 1), (3557, 1), (35603783, 1), (410729060929157028607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP3557
  · exact FacP9.primeP35603783
  · exact FacP23.primeP410729060929157028607

private theorem hprime_222 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53, 1), (113, 1), (193, 1), (28711, 1), (82129, 1), (739427334466969589047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP193
  · exact FacP2.primeP28711
  · exact FacP3.primeP82129
  · exact FacP23.primeP739427334466969589047

private theorem hprime_223 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (7499, 1), (98911, 1), (419171, 1), (651175751934921262451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP7499
  · exact FacP3.primeP98911
  · exact FacP5.primeP419171
  · exact FacP23.primeP651175751934921262451

private theorem hprime_224 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 2), (570901, 1), (723913, 1), (315115783, 1), (13818545837693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP5.primeP570901
  · exact FacP5.primeP723913
  · exact FacP10.primeP315115783
  · exact FacP17.primeP13818545837693

private theorem hprime_225 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (211, 1), (461, 1), (26940428131, 1), (449566440183412882559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP211
  · exact FacP0.primeP461
  · exact FacP13.primeP26940428131
  · exact FacP23.primeP449566440183412882559

private theorem hprime_226 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (509, 1), (36758768558129, 1), (15386164375572951353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP509
  · exact FacP17.primeP36758768558129
  · exact FacP22.primeP15386164375572951353

private theorem hprime_227 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (311, 1), (151131227273923596612804978402467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP311
  · exact FacP29.primeP151131227273923596612804978402467

private theorem hprime_228 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (242106049, 1), (2169594926579, 1), (1339302737167783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP242106049
  · exact FacP16.primeP2169594926579
  · exact FacP19.primeP1339302737167783

private theorem hprime_229 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (571, 1), (23933809, 1), (547994668331288148138912397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP571
  · exact FacP8.primeP23933809
  · exact FacP27.primeP547994668331288148138912397

private theorem hprime_230 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (61, 1), (200579, 1), (7848629, 1), (20465143, 1), (314948757337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP61
  · exact FacP4.primeP200579
  · exact FacP7.primeP7848629
  · exact FacP8.primeP20465143
  · exact FacP15.primeP314948757337

private theorem hprime_231 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (29, 1), (1406587127893913537299312512305311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP30.primeP1406587127893913537299312512305311

private theorem hprime_232 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7061583521, 1), (48659142797, 1), (1519252943888063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP7061583521
  · exact FacP14.primeP48659142797
  · exact FacP19.primeP1519252943888063

private theorem hprime_233 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19039073, 1), (245416891, 1), (94276210731990983279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP8.primeP19039073
  · exact FacP10.primeP245416891
  · exact FacP23.primeP94276210731990983279

private theorem hprime_234 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1283, 1), (3571, 1), (153515826097324851578282404153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1283
  · exact FacP0.primeP3571
  · exact FacP28.primeP153515826097324851578282404153

private theorem hprime_235 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (67, 1), (23314049749971828010426360396099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP29.primeP23314049749971828010426360396099

private theorem hprime_236 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (270744113, 1), (2330570006753750187634193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP10.primeP270744113
  · exact FacP25.primeP2330570006753750187634193

private theorem hprime_237 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (37, 1), (131, 1), (2729, 1), (7908147938969, 1), (517163978142397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP131
  · exact FacP0.primeP2729
  · exact FacP16.primeP7908147938969
  · exact FacP18.primeP517163978142397

private theorem hprime_238 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2281, 1), (3012842839, 1), (1089508449061338007001033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2281
  · exact FacP12.primeP3012842839
  · exact FacP25.primeP1089508449061338007001033

private theorem hprime_239 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (241, 1), (635879, 1), (6282137, 1), (3600946662014002441117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP241
  · exact FacP5.primeP635879
  · exact FacP7.primeP6282137
  · exact FacP24.primeP3600946662014002441117

private theorem hprime_240 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (11087, 1), (63418432699992359835042321681709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP11087
  · exact FacP29.primeP63418432699992359835042321681709

private theorem hprime_241 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (433, 1), (36177613, 1), (221285948362364489237002601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP433
  · exact FacP9.primeP36177613
  · exact FacP26.primeP221285948362364489237002601

private theorem hprime_242 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (47, 1), (13971929, 1), (9309928503662985210582667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP8.primeP13971929
  · exact FacP26.primeP9309928503662985210582667

private theorem hprime_243 : ∀ q e, (q, e) ∈ [(7, 1), (13, 1), (79, 1), (5417, 1), (7901, 1), (2247614234707484807911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP79
  · exact FacP0.primeP5417
  · exact FacP0.primeP7901
  · exact FacP23.primeP2247614234707484807911

private theorem hprime_244 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (309174241, 1), (11776010465641, 1), (323490874420991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP309174241
  · exact FacP16.primeP11776010465641
  · exact FacP18.primeP323490874420991

private theorem hprime_245 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (151, 1), (293, 1), (462117713172796344247322759861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP151
  · exact FacP0.primeP293
  · exact FacP28.primeP462117713172796344247322759861

private theorem hprime_246 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (231214370341, 1), (2544213229663868927172823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP231214370341
  · exact FacP25.primeP2544213229663868927172823

private theorem hprime_247 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (30701337463031233909041339313620869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP30701337463031233909041339313620869

private theorem hprime_248 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (227, 1), (3347, 1), (924742836633621111871991330261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP227
  · exact FacP0.primeP3347
  · exact FacP28.primeP924742836633621111871991330261

private theorem hprime_249 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (208379, 1), (1643531731, 1), (2051274481202980793203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP208379
  · exact FacP11.primeP1643531731
  · exact FacP23.primeP2051274481202980793203

private theorem hprime_250 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (186391, 1), (10805826856333744727560134747391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP186391
  · exact FacP29.primeP10805826856333744727560134747391

private theorem hprime_251 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (1030349, 1), (1344099973, 1), (1286615710682698477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP6.primeP1030349
  · exact FacP11.primeP1344099973
  · exact FacP21.primeP1286615710682698477

private theorem hprime_252 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (41, 1), (9293, 1), (2041283, 1), (2677133, 1), (19842686931609877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP9293
  · exact FacP6.primeP2041283
  · exact FacP6.primeP2677133
  · exact FacP20.primeP19842686931609877

private theorem hprime_253 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (5851, 1), (50777, 1), (11195893, 1), (176846077846836743659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5851
  · exact FacP2.primeP50777
  · exact FacP8.primeP11195893
  · exact FacP23.primeP176846077846836743659

private theorem hprime_254 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (77611, 1), (4171421, 1), (2031217351, 1), (11375696499937349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP77611
  · exact FacP7.primeP4171421
  · exact FacP12.primeP2031217351
  · exact FacP19.primeP11375696499937349

private theorem hprime_255 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (307, 1), (2321831461638967, 1), (11069036503680439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP307
  · exact FacP19.primeP2321831461638967
  · exact FacP19.primeP11069036503680439

private theorem hprime_256 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (49966767580931635736666898493345021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP49966767580931635736666898493345021

private theorem hprime_257 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41411, 1), (171308117317, 1), (1054336099854698857841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP41411
  · exact FacP14.primeP171308117317
  · exact FacP23.primeP1054336099854698857841

private theorem hprime_258 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (67, 1), (2327225903, 1), (900517311363320609881271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP12.primeP2327225903
  · exact FacP25.primeP900517311363320609881271

private theorem hprime_259 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (312652293536881, 1), (65224917336569449763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP18.primeP312652293536881
  · exact FacP22.primeP65224917336569449763

private theorem hprime_260 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (937, 1), (3206873, 1), (141183109, 1), (87093663539439077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP937
  · exact FacP7.primeP3206873
  · exact FacP10.primeP141183109
  · exact FacP20.primeP87093663539439077

private theorem hprime_261 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (727, 1), (7376297, 1), (130904888930344654190976787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP727
  · exact FacP7.primeP7376297
  · exact FacP26.primeP130904888930344654190976787

private theorem hprime_262 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (8258070443480254304597741758450621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP8258070443480254304597741758450621

private theorem hprime_263 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (83, 1), (171593021, 1), (3788912900012788746101011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP10.primeP171593021
  · exact FacP25.primeP3788912900012788746101011

private theorem hprime_264 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (163, 1), (167307922798675455202508851828567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP0.primeP163
  · exact FacP29.primeP167307922798675455202508851828567

private theorem hprime_265 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (59, 1), (1093, 1), (256349, 1), (981707, 1), (35439106863563364613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP59
  · exact FacP0.primeP1093
  · exact FacP4.primeP256349
  · exact FacP5.primeP981707
  · exact FacP22.primeP35439106863563364613

private theorem hprime_266 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (19, 1), (83, 1), (805891, 1), (10181452450183710331192589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP83
  · exact FacP5.primeP805891
  · exact FacP26.primeP10181452450183710331192589

private theorem hprime_267 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (29, 1), (7075805245807, 1), (683908186312356407243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP16.primeP7075805245807
  · exact FacP23.primeP683908186312356407243

private theorem hprime_268 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (149, 1), (150090407, 1), (90025250093853455011476827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP149
  · exact FacP10.primeP150090407
  · exact FacP26.primeP90025250093853455011476827

private theorem hprime_269 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (847321, 1), (8823032005816386672139363484941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP847321
  · exact FacP29.primeP8823032005816386672139363484941

private theorem hprime_270 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (79, 1), (163, 1), (5669, 1), (124349, 1), (8638516939549348387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP79
  · exact FacP0.primeP163
  · exact FacP0.primeP5669
  · exact FacP3.primeP124349
  · exact FacP22.primeP8638516939549348387

private theorem hprime_271 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (97, 1), (12899, 1), (184009382923078719266971219501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP97
  · exact FacP1.primeP12899
  · exact FacP28.primeP184009382923078719266971219501

private theorem hprime_272 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (466777, 1), (138443444281, 1), (137387019839647379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP5.primeP466777
  · exact FacP14.primeP138443444281
  · exact FacP20.primeP137387019839647379

private theorem hprime_273 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (491, 1), (1423, 1), (10696494289060490333196280279349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP491
  · exact FacP0.primeP1423
  · exact FacP29.primeP10696494289060490333196280279349

private theorem hprime_274 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (41, 1), (307, 1), (587, 1), (1511, 1), (2731308948619082839989337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP307
  · exact FacP0.primeP587
  · exact FacP0.primeP1511
  · exact FacP25.primeP2731308948619082839989337

private theorem hprime_275 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (3433, 1), (178093, 1), (96245511470423522091005021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP0.primeP3433
  · exact FacP4.primeP178093
  · exact FacP26.primeP96245511470423522091005021

private theorem hprime_276 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (478320249565250097030127762483423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP30.primeP478320249565250097030127762483423

private theorem hprime_277 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (220361, 1), (3182191929325709278994162949553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP220361
  · exact FacP29.primeP3182191929325709278994162949553

private theorem hprime_278 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3391, 1), (20719, 1), (45372536291138491023701960839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3391
  · exact FacP1.primeP20719
  · exact FacP28.primeP45372536291138491023701960839

private theorem hprime_279 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (653, 1), (291257, 1), (737344367132874609059042213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP653
  · exact FacP4.primeP291257
  · exact FacP27.primeP737344367132874609059042213

private theorem hprime_280 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (1373, 1), (3457, 1), (537913, 1), (6565487948615693453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1373
  · exact FacP0.primeP3457
  · exact FacP5.primeP537913
  · exact FacP22.primeP6565487948615693453

private theorem hprime_281 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (24410558075023199, 1), (13308537111538886873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP20.primeP24410558075023199
  · exact FacP22.primeP13308537111538886873

private theorem hprime_282 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (2897, 1), (36565108612751740204800923689177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP2897
  · exact FacP29.primeP36565108612751740204800923689177

private theorem hprime_283 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (74439146279317, 1), (677742284704969170389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP17.primeP74439146279317
  · exact FacP23.primeP677742284704969170389

private theorem hprime_284 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (97, 1), (24179, 1), (5589403093, 1), (168231244551623291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP97
  · exact FacP1.primeP24179
  · exact FacP12.primeP5589403093
  · exact FacP20.primeP168231244551623291

private theorem hprime_285 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7470795773490526641001602558454836419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7470795773490526641001602558454836419

private theorem hprime_286 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (13633, 1), (7245526733, 1), (244697878513586206279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP1.primeP13633
  · exact FacP12.primeP7245526733
  · exact FacP23.primeP244697878513586206279

private theorem hprime_287 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (20356631, 1), (28206221, 1), (908603764983319397387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP20356631
  · exact FacP8.primeP28206221
  · exact FacP23.primeP908603764983319397387

private theorem hprime_288 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (977, 1), (211028998532563, 1), (7378086331988989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP977
  · exact FacP18.primeP211028998532563
  · exact FacP19.primeP7378086331988989

private theorem hprime_289 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5059391653818157, 1), (1476384778470488755481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP5059391653818157
  · exact FacP23.primeP1476384778470488755481

private theorem hprime_290 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (101, 1), (599, 1), (4264264684249, 1), (84449008622379647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP0.primeP599
  · exact FacP16.primeP4264264684249
  · exact FacP20.primeP84449008622379647

private theorem hprime_291 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (31, 1), (67404629, 1), (190292183, 1), (7972047686597989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP9.primeP67404629
  · exact FacP10.primeP190292183
  · exact FacP19.primeP7972047686597989

private theorem hprime_292 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1613, 1), (1267500471984767829428998202609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1613
  · exact FacP28.primeP1267500471984767829428998202609

private theorem hprime_293 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2333, 1), (113761, 1), (238500161, 1), (117973923007371808879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2333
  · exact FacP3.primeP113761
  · exact FacP10.primeP238500161
  · exact FacP23.primeP117973923007371808879

private theorem hprime_294 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (937, 1), (28885653509, 1), (96003815503, 1), (269586785873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP937
  · exact FacP13.primeP28885653509
  · exact FacP14.primeP96003815503
  · exact FacP15.primeP269586785873

private theorem hprime_295 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (43, 1), (337, 1), (465319, 1), (4951733, 1), (12351811267677779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP337
  · exact FacP5.primeP465319
  · exact FacP7.primeP4951733
  · exact FacP19.primeP12351811267677779

private theorem hprime_296 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (1433, 1), (768732748974125319890719204591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP1433
  · exact FacP28.primeP768732748974125319890719204591

private theorem hprime_297 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (191, 1), (39089259420864195410663986631855221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP191
  · exact FacP30.primeP39089259420864195410663986631855221

private theorem hprime_298 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (398693, 1), (107654410662084726347317231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP5.primeP398693
  · exact FacP26.primeP107654410662084726347317231

private theorem hprime_299 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (139, 1), (3673, 1), (22379011, 1), (1713872477, 1), (49281882071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP139
  · exact FacP0.primeP3673
  · exact FacP8.primeP22379011
  · exact FacP11.primeP1713872477
  · exact FacP14.primeP49281882071

private theorem hprime_300 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (6088471060370325366724622815871807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP6088471060370325366724622815871807

private theorem hprime_301 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (331, 1), (5939, 1), (14866731917, 1), (1260807694010364629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP331
  · exact FacP0.primeP5939
  · exact FacP13.primeP14866731917
  · exact FacP21.primeP1260807694010364629

private theorem hprime_302 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (67, 1), (82493474803, 1), (25331661191813360219747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP14.primeP82493474803
  · exact FacP24.primeP25331661191813360219747

private theorem hprime_303 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (49261, 1), (1600451, 1), (10875014980887355212168187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP49261
  · exact FacP6.primeP1600451
  · exact FacP26.primeP10875014980887355212168187

private theorem hprime_304 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (66499319, 1), (30250142577918458584629864119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP66499319
  · exact FacP28.primeP30250142577918458584629864119

private theorem hprime_305 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (94385762182442907712760742381937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP29.primeP94385762182442907712760742381937

private theorem hprime_306 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (5415233, 1), (108592036682226990244307413349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP5415233
  · exact FacP28.primeP108592036682226990244307413349

private theorem hprime_307 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (151, 1), (21109466608439624132496462300536879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP151
  · exact FacP30.primeP21109466608439624132496462300536879

private theorem hprime_308 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (587, 1), (357958631, 1), (4940786689, 1), (674142649673369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP587
  · exact FacP10.primeP357958631
  · exact FacP12.primeP4940786689
  · exact FacP18.primeP674142649673369

private theorem hprime_309 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (27631, 1), (65581, 1), (525622157, 1), (143555748090152549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP27631
  · exact FacP2.primeP65581
  · exact FacP11.primeP525622157
  · exact FacP20.primeP143555748090152549

private theorem hprime_310 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (18204253933, 1), (1241471795020472382490483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP13.primeP18204253933
  · exact FacP25.primeP1241471795020472382490483

private theorem hprime_311 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (1483, 1), (5551520590343750850560382417629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP1483
  · exact FacP29.primeP5551520590343750850560382417629

private theorem hprime_312 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (577, 1), (787, 1), (3063921799, 1), (31732167679480574687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP577
  · exact FacP0.primeP787
  · exact FacP12.primeP3063921799
  · exact FacP22.primeP31732167679480574687

private theorem hprime_313 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (644107, 1), (1375751008096298266812394097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP644107
  · exact FacP27.primeP1375751008096298266812394097

private theorem hprime_314 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (52808029, 1), (575995887176882286330374369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP52808029
  · exact FacP27.primeP575995887176882286330374369

private theorem hprime_315 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (101, 1), (9002830259, 1), (543329526341007867871913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP13.primeP9002830259
  · exact FacP25.primeP543329526341007867871913

private theorem hprime_316 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (2015863, 1), (2370889, 1), (35872654349462641607189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2015863
  · exact FacP6.primeP2370889
  · exact FacP24.primeP35872654349462641607189

private theorem hprime_317 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37181, 1), (1342156995965246847292130207129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP37181
  · exact FacP28.primeP1342156995965246847292130207129

private theorem hprime_318 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (6793, 1), (40463239, 1), (8688872744703084620749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP6793
  · exact FacP9.primeP40463239
  · exact FacP24.primeP8688872744703084620749

private theorem hprime_319 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (79, 1), (3163, 1), (534923, 1), (681179, 1), (7596397, 1), (2907525503347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP0.primeP3163
  · exact FacP5.primeP534923
  · exact FacP5.primeP681179
  · exact FacP7.primeP7596397
  · exact FacP16.primeP2907525503347

private theorem hprime_320 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (431, 1), (5347, 1), (90198421609, 1), (5658296458150234487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP431
  · exact FacP0.primeP5347
  · exact FacP14.primeP90198421609
  · exact FacP22.primeP5658296458150234487

private theorem hprime_321 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (397, 1), (1761256132904572171150936449658429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP397
  · exact FacP30.primeP1761256132904572171150936449658429

private theorem hprime_322 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (283, 1), (2470648583652609688786050679624193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP30.primeP2470648583652609688786050679624193

private theorem hprime_323 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (5197, 1), (78774738389, 1), (54362493787129565179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP5197
  · exact FacP14.primeP78774738389
  · exact FacP22.primeP54362493787129565179

private theorem hprime_324 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7229, 1), (96710215121896272491960813166133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7229
  · exact FacP29.primeP96710215121896272491960813166133

private theorem hprime_325 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89231, 1), (7833516162801630752078771731877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP89231
  · exact FacP29.primeP7833516162801630752078771731877

private theorem hprime_326 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (137, 1), (18793781394809, 1), (3080057415581142229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP137
  · exact FacP17.primeP18793781394809
  · exact FacP21.primeP3080057415581142229

private theorem hprime_327 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (181, 1), (3331, 1), (28867, 1), (16252801, 1), (14360813811666557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP181
  · exact FacP0.primeP3331
  · exact FacP2.primeP28867
  · exact FacP8.primeP16252801
  · exact FacP19.primeP14360813811666557

private theorem hprime_328 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (15544433, 1), (222373371886516042410605649949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP15544433
  · exact FacP28.primeP222373371886516042410605649949

private theorem hprime_329 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (559049, 1), (132847661, 1), (2076523611768059168053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP559049
  · exact FacP10.primeP132847661
  · exact FacP23.primeP2076523611768059168053

private theorem hprime_330 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (67, 1), (421, 1), (443, 1), (415271, 1), (10357370839663087855093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP421
  · exact FacP0.primeP443
  · exact FacP5.primeP415271
  · exact FacP24.primeP10357370839663087855093

private theorem hprime_331 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (1221999967751, 1), (6018311866644581699597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP15.primeP1221999967751
  · exact FacP24.primeP6018311866644581699597

private theorem hprime_332 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (83, 1), (467, 1), (1889, 1), (27453866616480106329428108059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP0.primeP467
  · exact FacP0.primeP1889
  · exact FacP28.primeP27453866616480106329428108059

private theorem hprime_333 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (173, 1), (229, 1), (111659, 1), (298687, 1), (105737673006177184439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP0.primeP229
  · exact FacP3.primeP111659
  · exact FacP4.primeP298687
  · exact FacP23.primeP105737673006177184439

private theorem hprime_334 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (381726677, 1), (19524444875638279468887040957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP381726677
  · exact FacP27.primeP19524444875638279468887040957

private theorem hprime_335 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (6581, 1), (184388573, 1), (575597154847225854567061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP6581
  · exact FacP10.primeP184388573
  · exact FacP25.primeP575597154847225854567061

private theorem hprime_336 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (21622241629, 1), (18138768640712651794172837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP13.primeP21622241629
  · exact FacP26.primeP18138768640712651794172837

private theorem hprime_337 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (42504388444103, 1), (16426859417247947686351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP17.primeP42504388444103
  · exact FacP24.primeP16426859417247947686351

private theorem hprime_338 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (107621, 1), (435604307, 1), (2978501836789944183671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP107621
  · exact FacP11.primeP435604307
  · exact FacP24.primeP2978501836789944183671

private theorem hprime_339 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (1319, 1), (57179, 1), (382103, 1), (5302655509, 1), (202490271341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP1319
  · exact FacP2.primeP57179
  · exact FacP4.primeP382103
  · exact FacP12.primeP5302655509
  · exact FacP14.primeP202490271341

private theorem hprime_340 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (1256237471869763, 1), (131564531925639779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP19.primeP1256237471869763
  · exact FacP20.primeP131564531925639779

private theorem hprime_341 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (1303453, 1), (108273479, 1), (1037509241, 1), (943852331963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1303453
  · exact FacP10.primeP108273479
  · exact FacP11.primeP1037509241
  · exact FacP15.primeP943852331963

private theorem hprime_342 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (31907, 1), (30222717392068053834891984667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP2.primeP31907
  · exact FacP28.primeP30222717392068053834891984667

private theorem hprime_343 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (46414764107, 1), (435723366443, 1), (2465655414707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP46414764107
  · exact FacP15.primeP435723366443
  · exact FacP16.primeP2465655414707

private theorem hprime_344 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (29, 1), (404775544167769, 1), (10070118589751593433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP18.primeP404775544167769
  · exact FacP22.primeP10070118589751593433

private theorem hprime_345 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (211, 1), (1201, 1), (10861, 1), (64567, 1), (70373685703871087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP211
  · exact FacP0.primeP1201
  · exact FacP1.primeP10861
  · exact FacP2.primeP64567
  · exact FacP20.primeP70373685703871087

private theorem hprime_346 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (205365229489631699, 1), (2403037139231847737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP205365229489631699
  · exact FacP21.primeP2403037139231847737

private theorem hprime_347 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (883, 1), (1306387, 1), (51701756712155326447459541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP883
  · exact FacP6.primeP1306387
  · exact FacP26.primeP51701756712155326447459541

private theorem hprime_348 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 2), (59, 1), (44389, 1), (277331, 1), (2922754453, 1), (240070384787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP59
  · exact FacP2.primeP44389
  · exact FacP4.primeP277331
  · exact FacP12.primeP2922754453
  · exact FacP14.primeP240070384787

private theorem hprime_349 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (75989, 1), (168555727, 1), (8272724633, 1), (1899508220933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP3.primeP75989
  · exact FacP10.primeP168555727
  · exact FacP13.primeP8272724633
  · exact FacP16.primeP1899508220933

private theorem hprime_350 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (854951112370637, 1), (815965857892559215741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP854951112370637
  · exact FacP23.primeP815965857892559215741

private theorem hprime_351 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (1694556547, 1), (113796475913255228002121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP11.primeP1694556547
  · exact FacP25.primeP113796475913255228002121

private theorem hprime_352 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (80527, 1), (2836793, 1), (436197803, 1), (74728625788785667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP80527
  · exact FacP6.primeP2836793
  · exact FacP11.primeP436197803
  · exact FacP20.primeP74728625788785667

private theorem hprime_353 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (487, 1), (20365193, 1), (1571323253, 1), (1185573606232733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP487
  · exact FacP8.primeP20365193
  · exact FacP11.primeP1571323253
  · exact FacP19.primeP1185573606232733

private theorem hprime_354 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (79, 1), (14669, 1), (120362337714933414851822080903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP1.primeP14669
  · exact FacP28.primeP120362337714933414851822080903

private theorem hprime_355 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (54287, 1), (112603, 1), (2987985983, 1), (424429820755669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP2.primeP54287
  · exact FacP3.primeP112603
  · exact FacP12.primeP2987985983
  · exact FacP18.primeP424429820755669

private theorem hprime_356 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (311, 1), (1230541323902927, 1), (1822152528570725479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP311
  · exact FacP19.primeP1230541323902927
  · exact FacP21.primeP1822152528570725479

private theorem hprime_357 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (22453, 1), (366479, 1), (18157093781, 1), (160937733813763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP1.primeP22453
  · exact FacP4.primeP366479
  · exact FacP13.primeP18157093781
  · exact FacP18.primeP160937733813763

private theorem hprime_358 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (367644787, 1), (20247573335166495524966859961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP367644787
  · exact FacP27.primeP20247573335166495524966859961

private theorem hprime_359 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (367, 1), (20282070405748843266926750236806719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP367
  · exact FacP30.primeP20282070405748843266926750236806719

private theorem hprime_360 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2427137, 1), (4206411247, 1), (68287544139676375541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP2427137
  · exact FacP12.primeP4206411247
  · exact FacP22.primeP68287544139676375541

private theorem hprime_361 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (139, 1), (2351441, 1), (364279159255954002870511399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP139
  · exact FacP6.primeP2351441
  · exact FacP27.primeP364279159255954002870511399

private theorem hprime_362 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (2909, 1), (4521484204609868529186672487681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2909
  · exact FacP29.primeP4521484204609868529186672487681

private theorem hprime_363 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (443987, 1), (385848507182365789227890682503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP443987
  · exact FacP28.primeP385848507182365789227890682503

private theorem hprime_364 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (194768410037947, 1), (593875497212924213333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP194768410037947
  · exact FacP23.primeP593875497212924213333

private theorem hprime_365 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (199, 1), (5181541, 1), (207740012251, 1), (55147091076263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP199
  · exact FacP7.primeP5181541
  · exact FacP14.primeP207740012251
  · exact FacP17.primeP55147091076263

private theorem hprime_366 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (98519, 1), (177319, 1), (6698491, 1), (1092317041, 1), (4598793547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP98519
  · exact FacP4.primeP177319
  · exact FacP7.primeP6698491
  · exact FacP11.primeP1092317041
  · exact FacP12.primeP4598793547

private theorem hprime_367 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (6105861684029722008129195928518977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP30.primeP6105861684029722008129195928518977

private theorem hprime_368 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (45501631783, 1), (163535901557087194403913443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP45501631783
  · exact FacP26.primeP163535901557087194403913443

private theorem hprime_369 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (584990881, 1), (418042864919, 1), (126850550606011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP11.primeP584990881
  · exact FacP15.primeP418042864919
  · exact FacP18.primeP126850550606011

private theorem hprime_370 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (18797, 1), (69623, 1), (38078464987185940812287141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP18797
  · exact FacP3.primeP69623
  · exact FacP26.primeP38078464987185940812287141

private theorem hprime_371 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (273979, 1), (460209471183509538528831304859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP4.primeP273979
  · exact FacP28.primeP460209471183509538528831304859

private theorem hprime_372 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (359, 1), (1439, 1), (1348200186972629246650591334987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP359
  · exact FacP0.primeP1439
  · exact FacP28.primeP1348200186972629246650591334987

private theorem hprime_373 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (696431392554843653653937389294213879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP696431392554843653653937389294213879

private theorem hprime_374 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (59, 1), (557, 1), (84103672985858578831067049389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP59
  · exact FacP0.primeP557
  · exact FacP28.primeP84103672985858578831067049389

private theorem hprime_375 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7372568654953, 1), (79724533728427964165173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP16.primeP7372568654953
  · exact FacP24.primeP79724533728427964165173

private theorem hprime_376 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (696356137590212574435606097600328317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP696356137590212574435606097600328317

private theorem hprime_377 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (239, 1), (3119308042817159, 1), (1575950200856685179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP239
  · exact FacP19.primeP3119308042817159
  · exact FacP21.primeP1575950200856685179

private theorem hprime_378 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (23, 1), (53, 1), (131, 1), (3652869365755332051163507399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP27.primeP3652869365755332051163507399

private theorem hprime_379 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (286839184523061096072208291876119883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP286839184523061096072208291876119883

private theorem hprime_380 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (6912602069, 1), (2633189307367, 1), (6697458050587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP12.primeP6912602069
  · exact FacP16.primeP2633189307367
  · exact FacP16.primeP6697458050587

private theorem hprime_381 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (45061, 1), (261869367986468777316916348367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP2.primeP45061
  · exact FacP28.primeP261869367986468777316916348367

private theorem hprime_382 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5419018509227, 1), (71298570628155320129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP16.primeP5419018509227
  · exact FacP22.primeP71298570628155320129

private theorem hprime_383 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (463, 1), (2500031371, 1), (14669374127232173619223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP463
  · exact FacP12.primeP2500031371
  · exact FacP24.primeP14669374127232173619223

private theorem hprime_384 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (811, 1), (238943, 1), (1385978259766780086544386763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP811
  · exact FacP4.primeP238943
  · exact FacP27.primeP1385978259766780086544386763

private theorem hprime_385 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (85742177, 1), (128377321, 1), (1206549151, 1), (559843292377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP85742177
  · exact FacP10.primeP128377321
  · exact FacP11.primeP1206549151
  · exact FacP15.primeP559843292377

private theorem hprime_386 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (172866392796358089801215508786280423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP30.primeP172866392796358089801215508786280423

private theorem hprime_387 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (819335581, 1), (8078021997441249000265780633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP819335581
  · exact FacP27.primeP8078021997441249000265780633

private theorem hprime_388 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (275069804698684751909997877780866233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP275069804698684751909997877780866233

private theorem hprime_389 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (463, 1), (1502546492194698045520775511769693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP463
  · exact FacP30.primeP1502546492194698045520775511769693

private theorem hprime_390 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (33785371121, 1), (59411848927826946185323751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP33785371121
  · exact FacP26.primeP59411848927826946185323751

private theorem hprime_391 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (382601, 1), (54325949, 1), (436278052780156023511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP4.primeP382601
  · exact FacP9.primeP54325949
  · exact FacP23.primeP436278052780156023511

private theorem hprime_392 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2741, 1), (5273, 1), (514185680455126055295439448921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2741
  · exact FacP0.primeP5273
  · exact FacP28.primeP514185680455126055295439448921

private theorem hprime_393 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (325900973, 1), (1131892158797, 1), (22182237940459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP10.primeP325900973
  · exact FacP15.primeP1131892158797
  · exact FacP17.primeP22182237940459

private theorem hprime_394 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (103450793, 1), (195897054373210781940047431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP9.primeP103450793
  · exact FacP26.primeP195897054373210781940047431

private theorem hprime_395 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (192691167878646469469983138636273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP29.primeP192691167878646469469983138636273

private theorem hprime_396 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (233, 1), (95027, 1), (4892641801, 1), (18527229315672157271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP233
  · exact FacP3.primeP95027
  · exact FacP12.primeP4892641801
  · exact FacP22.primeP18527229315672157271

private theorem hprime_397 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (79, 1), (677145401514989069972283322674797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP30.primeP677145401514989069972283322674797

private theorem hprime_398 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (61, 1), (2898541, 1), (17338403, 1), (10197486641, 1), (18283642649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP61
  · exact FacP7.primeP2898541
  · exact FacP8.primeP17338403
  · exact FacP13.primeP10197486641
  · exact FacP13.primeP18283642649

private theorem hprime_399 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (193, 1), (2066907890221, 1), (72651575557175726357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP193
  · exact FacP16.primeP2066907890221
  · exact FacP22.primeP72651575557175726357

def facTablePart_00 : List BandCFacEntry := [
  { C := 125067215, D := 65691648, P := 6503754601, Q := 6191095680, lo := 10005093, hi := 20010183, k := 81299255065, N0 := 661630159685821494393282527407100135, pe := [(5, 1), (7, 1), (79, 1), (384244829417, 1), (622747691152012914827, 1)], hprime := hprime_0, heq := rfl },
  { C := 125067215, D := 65691648, P := 7924258483, Q := 7543317600, lo := 1001427, hi := 2002852, k := 989653874755, N0 := 982210694936893115478694449386637245, pe := [(5, 1), (7, 1), (13, 1), (4286011, 1), (33540289, 1), (15016654209877633441, 1)], hprime := hprime_1, heq := rfl },
  { C := 125067215, D := 65691648, P := 191722464839, Q := 182505839040, lo := 1001514, hi := 2003026, k := 23941971522455, N0 := 574954396611799302512437269033052195945, pe := [(5, 1), (7, 1), (23, 1), (4971709, 1), (143658662265638717116502199961, 1)], hprime := hprime_2, heq := rfl },
  { C := 125067215, D := 65691648, P := 130107483619, Q := 123852859200, lo := 1002364, hi := 2004724, k := 16233833472115, N0 := 264784126513889261269766676767923199885, pe := [(5, 1), (7, 1), (686479, 1), (7354077688651, 1), (1498540317752700259, 1)], hprime := hprime_3, heq := rfl },
  { C := 125067215, D := 65691648, P := 130104059873, Q := 123849600000, lo := 1002712, hi := 2005420, k := 16227772236305, N0 := 264770191148992670458673564508739763695, pe := [(5, 1), (7, 1), (19, 1), (89, 1), (24436957, 1), (183067104441346108697276971, 1)], hprime := hprime_4, heq := rfl },
  { C := 125067215, D := 65691648, P := 130097212381, Q := 123843081600, lo := 1003408, hi := 2006814, k := 16215649764685, N0 := 264742321519338162146157103859159579315, pe := [(5, 1), (7, 1), (10120614571, 1), (747391996410802500650847379, 1)], hprime := hprime_5, heq := rfl },
  { C := 125067215, D := 65691648, P := 51440836919, Q := 48967934400, lo := 1003825, hi := 2007648, k := 6409055271815, N0 := 41390763952369723658339423480681432185, pe := [(5, 1), (7, 1), (1402307593, 1), (843319441244722764988967387, 1)], hprime := hprime_6, heq := rfl },
  { C := 125067215, D := 65691648, P := 191671320209, Q := 182457152640, lo := 1003900, hi := 2007797, k := 23878705453505, N0 := 574647682024063947245921298054006072895, pe := [(5, 1), (7, 1), (23, 1), (8059, 1), (4254887489, 1), (20817881995774071927689, 1)], hprime := hprime_7, heq := rfl },
  { C := 125067215, D := 65691648, P := 121794628331, Q := 115939521600, lo := 10040199, hi := 20080395, k := 1517152925435, N0 := 232029535339629704662199507465278818565, pe := [(5, 1), (7, 1), (6629415295417991561777128784722251959, 1)], hprime := hprime_8, heq := rfl },
  { C := 125067215, D := 65691648, P := 34220064479, Q := 32575011840, lo := 1004352, hi := 2008701, k := 4261269268655, N0 := 18316776136733664254613610536933201745, pe := [(5, 1), (7, 1), (67, 1), (223, 1), (3209, 1), (10915197805447938674451111103, 1)], hprime := hprime_9, heq := rfl },
  { C := 125067215, D := 65691648, P := 130086941143, Q := 123833304000, lo := 1004456, hi := 2008908, k := 16197466057255, N0 := 264700519825203082951556822556756022745, pe := [(5, 1), (7, 1), (17, 1), (444874823235635433532028273204631971, 1)], hprime := hprime_10, heq := rfl },
  { C := 125067215, D := 65691648, P := 88373793457, Q := 84125422080, lo := 1004460, hi := 2008916, k := 11003609363425, N0 := 122161508126317120376439159190496594975, pe := [(5, 2), (7, 1), (17, 1), (11621, 1), (20987171, 1), (168364301634894861670831, 1)], hprime := hprime_11, heq := rfl },
  { C := 125067215, D := 65691648, P := 130083517397, Q := 123830044800, lo := 1004805, hi := 2009607, k := 16191404821445, N0 := 264686586660583838759803238035145962555, pe := [(5, 1), (7, 1), (47, 1), (167449, 1), (34114897, 1), (28166923123185084841903, 1)], hprime := hprime_12, heq := rfl },
  { C := 125067215, D := 65691648, P := 10602598483, Q := 10092902400, lo := 1004966, hi := 2009930, k := 1319486275555, N0 := 1758377105704744767274821908839612445, pe := [(5, 1), (7, 1), (7162646266965733, 1), (7014076083721080019, 1)], hprime := hprime_13, heq := rfl },
  { C := 125067215, D := 65691648, P := 33640153837, Q := 32022950400, lo := 10050085, hi := 20100168, k := 418631364445, N0 := 17701209726380280762763638837358907555, pe := [(5, 1), (7, 1), (13687, 1), (17633521, 1), (2095499669720832879154999, 1)], hprime := hprime_14, heq := rfl },
  { C := 125067215, D := 65691648, P := 130073246159, Q := 123820267200, lo := 1005855, hi := 2011708, k := 16173221114015, N0 := 264644789367003452803882012207889157985, pe := [(5, 1), (7, 1), (277, 1), (607, 1), (3071833, 1), (14639601039177547613220233, 1)], hprime := hprime_15, heq := rfl },
  { C := 125067215, D := 65691648, P := 191626994863, Q := 182414957760, lo := 1005978, hi := 2011953, k := 23823874860415, N0 := 574381928907409313413807486962087942785, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (17928930811709, 1), (925511971116070242451, 1)], hprime := hprime_16, heq := rfl },
  { C := 125067215, D := 65691648, P := 65052709573, Q := 61925391360, lo := 10063434, hi := 20126866, k := 808467773365, N0 := 66193871461493663662768604764632565835, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (83, 1), (149, 1), (8353, 1), (162713, 1), (287768919376034002457, 1)], hprime := hprime_17, heq := rfl },
  { C := 125067215, D := 65691648, P := 10602033749, Q := 10092364800, lo := 1006401, hi := 2012799, k := 1317534941765, N0 := 1758189792733358265220194025079586235, pe := [(5, 1), (7, 1), (50233994078095950434862686430845321, 1)], hprime := hprime_18, heq := rfl },
  { C := 125067215, D := 65691648, P := 6519462931, Q := 6206054400, lo := 1006444, hi := 2012886, k := 810151395235, N0 := 664830645752225873556760400630300765, pe := [(5, 1), (7, 1), (13, 1), (37, 1), (59, 1), (97, 1), (181, 1), (431, 1), (88454171411822688202903, 1)], hprime := hprime_19, heq := rfl },
  { C := 125067215, D := 65691648, P := 191616765937, Q := 182405220480, lo := 1006459, hi := 2012914, k := 23811221646625, N0 := 574320609993814201087565842260426199775, pe := [(5, 2), (7, 1), (23, 1), (9497, 1), (204231959, 1), (73566208850156746840297, 1)], hprime := hprime_20, heq := rfl },
  { C := 125067215, D := 65691648, P := 130066398667, Q := 123813748800, lo := 1006557, hi := 2013111, k := 16161098642395, N0 := 264616926338180984349384134771029101605, pe := [(5, 1), (7, 1), (31, 1), (191, 1), (298307, 1), (4280466185703853090699677949, 1)], hprime := hprime_21, heq := rfl },
  { C := 125067215, D := 65691648, P := 9288159229, Q := 8841651840, lo := 1006996, hi := 2013988, k := 1153576087405, N0 := 1349418604276831724050039540562382995, pe := [(5, 1), (7, 1), (28879, 1), (1335046825203515875648681484383, 1)], hprime := hprime_22, heq := rfl },
  { C := 125067215, D := 65691648, P := 67309113331, Q := 64073378880, lo := 1007600, hi := 2015196, k := 8354683645315, N0 := 70865544491900476204517420554967093885, pe := [(5, 1), (7, 1), (24521112330047, 1), (82570880773003133180513, 1)], hprime := hprime_23, heq := rfl },
  { C := 125067215, D := 65691648, P := 43891801381, Q := 41781801600, lo := 1007796, hi := 2015588, k := 5446971249685, N0 := 30133820684355146689029269414858894315, pe := [(5, 1), (7, 5), (67, 1), (373, 1), (401, 1), (10955602981, 1), (3266101691508779, 1)], hprime := hprime_24, heq := rfl },
  { C := 125067215, D := 65691648, P := 130045856191, Q := 123794193600, lo := 1008668, hi := 2017333, k := 16124731227535, N0 := 264533346052822965463248613410742436465, pe := [(5, 1), (7, 1), (429259, 1), (805993622956399, 1), (21845468636764639, 1)], hprime := hprime_25, heq := rfl },
  { C := 125067215, D := 65691648, P := 191558802023, Q := 182350042560, lo := 1009193, hi := 2018383, k := 23739520101815, N0 := 573973197978469670384324755829874381385, pe := [(5, 1), (7, 1), (23, 1), (8459067163, 1), (648210481397, 1), (130034086334387, 1)], hprime := hprime_26, heq := rfl },
  { C := 125067215, D := 65691648, P := 191555392381, Q := 182346796800, lo := 1009355, hi := 2018706, k := 23735302363885, N0 := 573952765250833227121246774874605348115, pe := [(5, 1), (7, 1), (23, 1), (712984801553830095802791024688950743, 1)], hprime := hprime_27, heq := rfl },
  { C := 125067215, D := 65691648, P := 24270852533, Q := 23104085760, lo := 1009731, hi := 2019460, k := 3006237459365, N0 := 9214196110581637684779918800168991835, pe := [(5, 1), (7, 2), (43, 1), (197, 1), (187927575499, 1), (23624693041345684027, 1)], hprime := hprime_28, heq := rfl },
  { C := 125067215, D := 65691648, P := 191534934529, Q := 182327322240, lo := 1010324, hi := 2020645, k := 23709995936305, N0 := 573830176522635645319571200345674438095, pe := [(5, 1), (7, 1), (23, 1), (2889707, 1), (215295298214341, 1), (1145774486370517, 1)], hprime := hprime_29, heq := rfl },
  { C := 125067215, D := 65691648, P := 51430354121, Q := 48957955200, lo := 1010850, hi := 2021697, k := 6363219096185, N0 := 41373895868539769692517053419551591815, pe := [(5, 1), (7, 1), (29, 1), (569, 1), (97151, 1), (15032579, 1), (49053199360566920621, 1)], hprime := hprime_30, heq := rfl },
  { C := 125067215, D := 65691648, P := 191517886319, Q := 182311093440, lo := 1011133, hi := 2022264, k := 23688907246655, N0 := 573728029250784309954450533860793463745, pe := [(5, 1), (7, 1), (23, 1), (20143, 1), (35382297890010913271626536960163, 1)], hprime := hprime_31, heq := rfl },
  { C := 125067215, D := 65691648, P := 191514476677, Q := 182307847680, lo := 1011295, hi := 2022588, k := 23684689508725, N0 := 573707600887502768278111016449914881675, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (29, 1), (863, 1), (24593, 1), (199831, 1), (822005159, 1), (82931226689, 1)], hprime := hprime_32, heq := rfl },
  { C := 125067215, D := 65691648, P := 67298715157, Q := 64063480320, lo := 1011655, hi := 2023307, k := 8319908456965, N0 := 70843650730614997082918460036603696635, pe := [(5, 1), (7, 1), (223, 1), (35534203, 1), (1723600139089, 1), (148198881646021, 1)], hprime := hprime_33, heq := rfl },
  { C := 125067215, D := 65691648, P := 191504247751, Q := 182298110400, lo := 1011782, hi := 2023561, k := 23672036294935, N0 := 573646317979835594042461695989474361065, pe := [(5, 1), (7, 1), (23, 1), (379915537, 1), (1875690916305119375211446309, 1)], hprime := hprime_34, heq := rfl },
  { C := 125067215, D := 65691648, P := 24845498857, Q := 23651107200, lo := 1011954, hi := 2023905, k := 3070654657945, N0 := 9655679225631230826421693339502398055, pe := [(5, 1), (7, 1), (17, 1), (39883, 1), (57751, 1), (518099, 1), (13598962696702144507, 1)], hprime := hprime_35, heq := rfl },
  { C := 125067215, D := 65691648, P := 121787780839, Q := 115933003200, lo := 10120500, hi := 20240997, k := 1505030453815, N0 := 232003445734348611395360986512559818185, pe := [(5, 1), (7, 1), (31, 1), (75421313809, 1), (2835114502594849621101229, 1)], hprime := hprime_36, heq := rfl },
  { C := 125067215, D := 65691648, P := 191497428467, Q := 182291618880, lo := 1012107, hi := 2024210, k := 23663600819075, N0 := 573605464526538686879836508826010035325, pe := [(5, 2), (7, 1), (23, 1), (19813, 1), (756649, 1), (9506106890347045091229209, 1)], hprime := hprime_37, heq := rfl },
  { C := 125067215, D := 65691648, P := 1501210531, Q := 1429043200, lo := 1012134, hi := 2024266, k := 185501546035, N0 := 35250931033692453030133037627541965, pe := [(5, 1), (13, 1), (19, 1), (2830320572357, 1), (10084816636556035667, 1)], hprime := hprime_38, heq := rfl },
  { C := 125067215, D := 65691648, P := 88339344437, Q := 84092628480, lo := 1012187, hi := 2024371, k := 10915344537125, N0 := 122066286118972774046291809347007949275, pe := [(5, 2), (7, 1), (83, 1), (976321549328551, 1), (8607691928798046641, 1)], hprime := hprime_39, heq := rfl },
  { C := 125067215, D := 65691648, P := 6690757897, Q := 6369108480, lo := 101222241, hi := 202444479, k := 8266903225, N0 := 700224969207999718902606421574095175, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (1063, 1), (239945483, 1), (5972170349, 1), (6718073591, 1)], hprime := hprime_40, heq := rfl },
  { C := 125067215, D := 65691648, P := 7922193709, Q := 7541352000, lo := 1012909, hi := 2025815, k := 978181041565, N0 := 981698893632273630207793145062478435, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (52623902097682853401650664436477, 1)], hprime := hprime_41, heq := rfl },
  { C := 125067215, D := 65691648, P := 172539818947, Q := 164245193280, lo := 101320710, hi := 202641417, k := 212977928275, N0 := 465656466582478334894247047823269214125, pe := [(5, 3), (7, 1), (23, 1), (2203, 1), (3691, 1), (781531, 1), (3296230117, 1), (1104606195023, 1)], hprime := hprime_42, heq := rfl },
  { C := 125067215, D := 65691648, P := 13021709221, Q := 12395719728, lo := 1013217, hi := 2026432, k := 1607346573973, N0 := 2652304445092333638163028070266154347, pe := [(7, 1), (17, 1), (23, 1), (503, 1), (21319, 1), (51283, 1), (1055783, 1), (1669035881038847, 1)], hprime := hprime_43, heq := rfl },
  { C := 125067215, D := 65691648, P := 130001347493, Q := 123751824000, lo := 1013274, hi := 2026545, k := 16045935162005, N0 := 264352300723589309124693596395173317995, pe := [(5, 1), (7, 1), (7552922877816837403562674182719237657, 1)], hprime := hprime_44, heq := rfl },
  { C := 125067215, D := 65691648, P := 205074497, Q := 195216000, lo := 1013575, hi := 2027147, k := 25304620145, N0 := 657825488075061914246879240659855, pe := [(5, 1), (7, 1), (3779, 1), (4973541663138864508727775607, 1)], hprime := hprime_45, heq := rfl },
  { C := 125067215, D := 65691648, P := 2007241141, Q := 1910747520, lo := 1013637, hi := 2027270, k := 247663133605, N0 := 63021173565941082654752115114671195, pe := [(5, 1), (824281, 1), (1049201, 1), (4113425149, 1), (3543063188531, 1)], hprime := hprime_46, heq := rfl },
  { C := 125067215, D := 65691648, P := 10599210079, Q := 10089676800, lo := 1013639, hi := 2027276, k := 1307778272815, N0 := 1757253377537232508926990389928735185, pe := [(5, 1), (7, 1), (17, 2), (23, 1), (9696060427307, 1), (779014157034587479, 1)], hprime := hprime_47, heq := rfl },
  { C := 125067215, D := 65691648, P := 88332454633, Q := 84086069760, lo := 1013748, hi := 2027493, k := 10897691571865, N0 := 122047246172638614291265865030934399335, pe := [(5, 1), (7, 1), (37, 1), (94244977739489277444992945969833513, 1)], hprime := hprime_48, heq := rfl },
  { C := 125067215, D := 65691648, P := 129994500001, Q := 123745305600, lo := 1013987, hi := 2027971, k := 16033812690385, N0 := 264324453096708267005572413121326893615, pe := [(5, 1), (7, 1), (547, 1), (593, 1), (3080947, 1), (106366543, 1), (71045734131492179, 1)], hprime := hprime_49, heq := rfl },
  { C := 125067215, D := 65691648, P := 191456512763, Q := 182252669760, lo := 1014059, hi := 2028115, k := 23612987963915, N0 := 573360374357241555011254630655957239285, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (68891861, 1), (608155945125976291888539901, 1)], hprime := hprime_50, heq := rfl },
  { C := 125067215, D := 65691648, P := 43884770537, Q := 41775108480, lo := 1014355, hi := 2028706, k := 5410883305625, N0 := 30124167243008665633093546656325500775, pe := [(5, 2), (7, 1), (19, 1), (9059899922709373122734901250022707, 1)], hprime := hprime_51, heq := rfl },
  { C := 125067215, D := 65691648, P := 191446283837, Q := 182242932480, lo := 1014549, hi := 2029094, k := 23600334750125, N0 := 573299109998082712519243780259176136275, pe := [(5, 2), (7, 1), (23, 1), (551444477, 1), (3247104299, 1), (79545818108996117, 1)], hprime := hprime_52, heq := rfl },
  { C := 125067215, D := 65691648, P := 191436054911, Q := 182233195200, lo := 1015039, hi := 2030074, k := 23587681536335, N0 := 573237848912190046217286777520687871665, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (5483531, 1), (128284399, 1), (382043647, 1), (139456334909, 1)], hprime := hprime_53, heq := rfl },
  { C := 125067215, D := 65691648, P := 129984228763, Q := 123735528000, lo := 1015058, hi := 2030113, k := 16015628982955, N0 := 264282684406733387101065047882523977045, pe := [(5, 1), (7, 1), (109, 1), (45887829784273, 1), (1509651310876078171891, 1)], hprime := hprime_54, heq := rfl },
  { C := 125067215, D := 65691648, P := 191432645269, Q := 182229949440, lo := 1015202, hi := 2030401, k := 23583463798405, N0 := 573217429277618307714424187198590191995, pe := [(5, 1), (7, 1), (23, 1), (103460243, 1), (277631089, 1), (24790307626502336917, 1)], hprime := hprime_55, heq := rfl },
  { C := 125067215, D := 65691648, P := 18304031923, Q := 17424106560, lo := 1015711, hi := 2031419, k := 2253827317315, N0 := 5240598820975216454582575162361405885, pe := [(5, 1), (7, 1), (19, 1), (7880599730789799179823421296784069, 1)], hprime := hprime_56, heq := rfl },
  { C := 125067215, D := 65691648, P := 191415597059, Q := 182213720640, lo := 1016020, hi := 2032038, k := 23562375108755, N0 := 573115336560203242183534315018589857645, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (47, 1), (2027, 1), (15767, 1), (117779953, 1), (178050017, 1), (779352767, 1)], hprime := hprime_57, heq := rfl },
  { C := 125067215, D := 65691648, P := 442761841, Q := 421477056, lo := 1017111, hi := 2034218, k := 54443513761, N0 := 3066392572416459446105785912387679, pe := [(7, 1), (13, 2), (17, 1), (43, 1), (103, 1), (241, 1), (14422469, 1), (9904481639696129, 1)], hprime := hprime_58, heq := rfl },
  { C := 125067215, D := 65691648, P := 174098025341, Q := 165728505600, lo := 10172445, hi := 20344888, k := 2140484162285, N0 := 474105170195129200198637259577281981715, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (79, 1), (199, 1), (114031, 1), (108306727, 1), (81982008608642587, 1)], hprime := hprime_59, heq := rfl },
  { C := 125067215, D := 65691648, P := 191384910281, Q := 182184508800, lo := 1017497, hi := 2034990, k := 23524415467385, N0 := 572931592581719357558309478702639124615, pe := [(5, 1), (7, 1), (23, 1), (701, 1), (4271, 1), (5167, 1), (46006674199618649132756599, 1)], hprime := hprime_60, heq := rfl },
  { C := 125067215, D := 65691648, P := 22715618557, Q := 21623616000, lo := 1017693, hi := 2035383, k := 2791592027245, N0 := 8071170461170756422401393838239652755, pe := [(5, 1), (7, 1), (149, 1), (293, 1), (1736240214871, 1), (3042319179465180319, 1)], hprime := hprime_61, heq := rfl },
  { C := 125067215, D := 65691648, P := 31394670101, Q := 29885412480, lo := 101810774, hi := 203621545, k := 38566095365, N0 := 15416962286135073354627090650675811835, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (139, 1), (18132952379579, 1), (446962087808398711, 1)], hprime := hprime_62, heq := rfl },
  { C := 125067215, D := 65691648, P := 191371271713, Q := 182171525760, lo := 1018154, hi := 2036306, k := 23507544515665, N0 := 572849938047384362273920666908395887535, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (557, 1), (1841829563999, 1), (36507891758489364011, 1)], hprime := hprime_63, heq := rfl },
  { C := 125067215, D := 65691648, P := 129953415049, Q := 123706195200, lo := 1018286, hi := 2036568, k := 15961077860665, N0 := 264157398139304866961598701804275611335, pe := [(5, 1), (7, 1), (8053, 1), (937210261089229805969731605982777, 1)], hprime := hprime_64, heq := rfl },
  { C := 125067215, D := 65691648, P := 191364452429, Q := 182165034240, lo := 1018483, hi := 2036964, k := 23499109039805, N0 := 572809112962394315425095492783469494595, pe := [(5, 1), (7, 1), (23, 1), (44867, 1), (389874764891, 1), (40678214372702912407, 1)], hprime := hprime_65, heq := rfl },
  { C := 125067215, D := 65691648, P := 191361042787, Q := 182161788480, lo := 1018648, hi := 2037293, k := 23494891301875, N0 := 572788700965443654699025213664055104525, pe := [(5, 2), (7, 1), (23, 1), (358596767, 1), (396846165076153094879619563, 1)], hprime := hprime_66, heq := rfl },
  { C := 125067215, D := 65691648, P := 191350813861, Q := 182152051200, lo := 1019143, hi := 2038282, k := 23482238088085, N0 := 572727467156769123314183608078007159915, pe := [(5, 1), (7, 1), (23, 1), (101195826481, 1), (2044114438633, 1), (3439412963111, 1)], hprime := hprime_67, heq := rfl },
  { C := 125067215, D := 65691648, P := 191343994577, Q := 182145559680, lo := 1019472, hi := 2038942, k := 23473802612225, N0 := 572686646436133978052096897497471218175, pe := [(5, 2), (7, 1), (23, 1), (797, 1), (1093, 1), (1964102383, 1), (83158867451486100649, 1)], hprime := hprime_68, heq := rfl },
  { C := 125067215, D := 65691648, P := 10596951143, Q := 10087526400, lo := 1019508, hi := 2039013, k := 1299972937655, N0 := 1756504424973300008668350422187190345, pe := [(5, 1), (7, 1), (59, 1), (7422887, 1), (3814676076863, 1), (30039913459873, 1)], hprime := hprime_69, heq := rfl },
  { C := 125067215, D := 65691648, P := 67277918809, Q := 64043683200, lo := 1019868, hi := 2039733, k := 8250358080265, N0 := 70799873355659059597125201777231551735, pe := [(5, 1), (7, 1), (47, 1), (79, 1), (11093, 1), (30168137347, 1), (1627953432073472227, 1)], hprime := hprime_70, heq := rfl },
  { C := 125067215, D := 65691648, P := 51416377057, Q := 48944649600, lo := 1020375, hi := 2040748, k := 6302104195345, N0 := 41351410437862159900726345614329212655, pe := [(5, 1), (7, 1), (29, 1), (127, 1), (320789809843389782403524654701751, 1)], hprime := hprime_71, heq := rfl },
  { C := 125067215, D := 65691648, P := 191320127083, Q := 182122839360, lo := 1020629, hi := 2041255, k := 23444278446715, N0 := 572543785370342586299981877269620356485, pe := [(5, 1), (7, 1), (23, 1), (397, 1), (571, 1), (10723, 1), (90830049253, 1), (3221368101866609, 1)], hprime := hprime_72, heq := rfl },
  { C := 125067215, D := 65691648, P := 7920817193, Q := 7540041600, lo := 1020714, hi := 2041425, k := 970532486105, N0 := 981357766860920197940522988525945895, pe := [(5, 1), (7, 1), (13, 1), (90511, 1), (1828516290241, 1), (13032141006687119, 1)], hprime := hprime_73, heq := rfl },
  { C := 125067215, D := 65691648, P := 34209391277, Q := 32564851200, lo := 1020984, hi := 2041965, k := 4190545871645, N0 := 18305351655409128637818494165538864355, pe := [(5, 1), (7, 1), (1289, 1), (1699, 1), (238816173661869130048316054323, 1)], hprime := hprime_74, heq := rfl },
  { C := 125067215, D := 65691648, P := 191303078873, Q := 182106610560, lo := 1021457, hi := 2042911, k := 23423189757065, N0 := 572441752662807417586745878824988726135, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (1438059907, 1), (4895951085852730433642501, 1)], hprime := hprime_75, heq := rfl },
  { C := 125067215, D := 65691648, P := 88298005613, Q := 84053276160, lo := 1021627, hi := 2043251, k := 10809426745565, N0 := 121952068716641363071153771713687545635, pe := [(5, 1), (7, 1), (19, 1), (29, 1), (139, 1), (204821, 1), (41749864379, 1), (5320165923431011, 1)], hprime := hprime_76, heq := rfl },
  { C := 125067215, D := 65691648, P := 13018811107, Q := 12392960832, lo := 1021766, hi := 2043529, k := 1593543505267, N0 := 2651123959846412165823742744213310093, pe := [(7, 1), (17, 1), (23, 1), (797, 1), (427913, 1), (2840151032148821563976249, 1)], hprime := hprime_77, heq := rfl },
  { C := 125067215, D := 65691648, P := 191292849947, Q := 182096873280, lo := 1021954, hi := 2043906, k := 23410536543275, N0 := 572380537402641217945542743302600199125, pe := [(5, 3), (7, 1), (23, 1), (739, 1), (12941, 1), (2973970754463102023231016287, 1)], hprime := hprime_78, heq := rfl },
  { C := 125067215, D := 65691648, P := 191279211379, Q := 182083890240, lo := 1022618, hi := 2045234, k := 23393665591555, N0 := 572298922147500336941800103407871022845, pe := [(5, 1), (7, 1), (23, 1), (137947, 1), (153335059, 1), (33610372277703844908473, 1)], hprime := hprime_79, heq := rfl },
  { C := 125067215, D := 65691648, P := 13314241231, Q := 12674188800, lo := 1022792, hi := 2045580, k := 1628070943135, N0 := 2772810726768670173860186149985248865, pe := [(5, 1), (7, 2), (13, 1), (9041, 1), (96292911804662769444002827169, 1)], hprime := hprime_80, heq := rfl },
  { C := 125067215, D := 65691648, P := 129902058859, Q := 123657307200, lo := 1023715, hi := 2047426, k := 15870159323515, N0 := 263948653701911065309340623801062948485, pe := [(5, 1), (7, 1), (383, 1), (11107782953, 1), (649845347647, 1), (2727817013407, 1)], hprime := hprime_81, heq := rfl },
  { C := 125067215, D := 65691648, P := 88287670907, Q := 84043438080, lo := 1024016, hi := 2048029, k := 10782947297675, N0 := 121923522719436090660500872904027780725, pe := [(5, 2), (7, 1), (43, 1), (149173, 1), (933939409159, 1), (116297953495279147, 1)], hprime := hprime_82, heq := rfl },
  { C := 125067215, D := 65691648, P := 191248524601, Q := 182054678400, lo := 1024116, hi := 2048229, k := 23355705950185, N0 := 572115309099663499918729173423633825815, pe := [(5, 1), (7, 1), (23, 1), (311, 1), (619, 1), (91218629, 1), (40471854968889150289403, 1)], hprime := hprime_83, heq := rfl },
  { C := 125067215, D := 65691648, P := 13017845069, Q := 12392041200, lo := 1024649, hi := 2049295, k := 1588942482365, N0 := 2650730523156244388539549061228909635, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (193696055765892903802670738854871, 1)], hprime := hprime_84, heq := rfl },
  { C := 125067215, D := 65691648, P := 191217837823, Q := 182025466560, lo := 1025619, hi := 2051234, k := 23317746308815, N0 := 571931725511222248606142872364032174385, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (53, 1), (404254511, 1), (1007966101, 1), (1134419383678951, 1)], hprime := hprime_85, heq := rfl },
  { C := 125067215, D := 65691648, P := 129878092637, Q := 123634492800, lo := 1026269, hi := 2052536, k := 15827730672845, N0 := 263851267868019906153144126698422031155, pe := [(5, 1), (7, 1), (13, 1), (1171, 1), (36332201377, 1), (13630104358408509962423, 1)], hprime := hprime_86, heq := rfl },
  { C := 125067215, D := 65691648, P := 191200789613, Q := 182009237760, lo := 1026456, hi := 2052908, k := 23296657619165, N0 := 571829747358123349727137668224281184035, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (6883, 1), (46769, 1), (37400981430668753814344359, 1)], hprime := hprime_87, heq := rfl },
  { C := 125067215, D := 65691648, P := 191176922119, Q := 181986517440, lo := 1027630, hi := 2055257, k := 23267133453655, N0 := 571686993219027046850115004833996376745, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (53, 1), (54248734085389568467465913932999, 1)], hprime := hprime_88, heq := rfl },
  { C := 125067215, D := 65691648, P := 51405894259, Q := 48934670400, lo := 1027642, hi := 2055280, k := 6256268019715, N0 := 41334550375675699178862653967625484285, pe := [(5, 1), (7, 1), (3991469, 1), (4486303, 1), (1006833461, 1), (65503751052913, 1)], hprime := hprime_89, heq := rfl },
  { C := 125067215, D := 65691648, P := 10593562739, Q := 10084300800, lo := 1028445, hi := 2056887, k := 1288264934915, N0 := 1755381295449014766240262037873433085, pe := [(5, 1), (7, 1), (131, 1), (54521, 1), (4465499, 1), (1572527746393140436519, 1)], hprime := hprime_90, heq := rfl },
  { C := 125067215, D := 65691648, P := 191159873909, Q := 181970288640, lo := 1028470, hi := 2056938, k := 23246044764005, N0 := 571585036887702655904802118416197642395, pe := [(5, 1), (7, 1), (23, 3), (71, 1), (3889, 1), (208213, 1), (5730539, 1), (35881427, 1), (113542901, 1)], hprime := hprime_91, heq := rfl },
  { C := 125067215, D := 65691648, P := 191146235341, Q := 181957305600, lo := 1029144, hi := 2058285, k := 23229173812285, N0 := 571503478369175495528659504598544331715, pe := [(5, 1), (7, 1), (23, 1), (773, 1), (5751928057304551, 1), (159672475429577581, 1)], hprime := hprime_92, heq := rfl },
  { C := 125067215, D := 65691648, P := 129850702669, Q := 123608419200, lo := 1029206, hi := 2058409, k := 15779240786365, N0 := 263739991774917761882314835956851885635, pe := [(5, 1), (7, 1), (43, 1), (307, 1), (367603, 1), (645599, 1), (2405244426103096412213, 1)], hprime := hprime_93, heq := rfl },
  { C := 125067215, D := 65691648, P := 191129187131, Q := 181941076800, lo := 1029987, hi := 2059971, k := 23208085122635, N0 := 571401538404181985533615856472209789365, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (79, 1), (242838034778436170416939907511091, 1)], hprime := hprime_94, heq := rfl },
  { C := 125067215, D := 65691648, P := 31934017639, Q := 30398860800, lo := 1030239, hi := 2060474, k := 3876678591415, N0 := 15951241908499636778333955524826176585, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (3438451, 1), (4201814106239, 1), (29181061680359, 1)], hprime := hprime_95, heq := rfl },
  { C := 125067215, D := 65691648, P := 88260111691, Q := 84017203200, lo := 1030444, hi := 2060885, k := 10712335436635, N0 := 121847416395715965772439403471223731365, pe := [(5, 1), (7, 1), (101, 1), (34468858952112012948356266894264139, 1)], hprime := hprime_96, heq := rfl },
  { C := 125067215, D := 65691648, P := 13015912993, Q := 12390201936, lo := 1030464, hi := 2060926, k := 1579740436561, N0 := 2649943737363617904214513833809930159, pe := [(7, 1), (17, 1), (23, 1), (29, 1), (2156993, 1), (15478009975950879016717931, 1)], hprime := hprime_97, heq := rfl },
  { C := 125067215, D := 65691648, P := 191115548563, Q := 181928093760, lo := 1030663, hi := 2061323, k := 23191214170915, N0 := 571319992978719529917688633287727832285, pe := [(5, 1), (7, 1), (23, 1), (3549040271387669, 1), (199973576719855320373, 1)], hprime := hprime_98, heq := rfl },
  { C := 125067215, D := 65691648, P := 12687460073, Q := 12077527056, lo := 103087209, hi := 206174416, k := 15392649881, N0 := 2517887602418896885122970268122926439, pe := [(7, 1), (17, 1), (23, 1), (8928209401, 1), (103037941670335688837647, 1)], hprime := hprime_99, heq := rfl },
  { C := 125067215, D := 65691648, P := 172369336847, Q := 164082905280, lo := 10309624737, hi := 20619249472, k := 2091031775, N0 := 464736710610390087166356364424412750625, pe := [(5, 4), (7, 1), (23, 1), (41, 1), (71, 1), (397, 1), (2114878246669, 1), (1889657101861367, 1)], hprime := hprime_100, heq := rfl },
  { C := 125067215, D := 65691648, P := 191105319637, Q := 181918356480, lo := 1031170, hi := 2062338, k := 23178560957125, N0 := 571258837728433227094139371500708009275, pe := [(5, 2), (7, 1), (23, 1), (2027099, 1), (70015160358441707389347829289, 1)], hprime := hprime_101, heq := rfl },
  { C := 125067215, D := 65691648, P := 88256666789, Q := 84013923840, lo := 1031254, hi := 2062504, k := 10703508954005, N0 := 121837904775926466228058041911857292395, pe := [(5, 1), (7, 2), (17, 1), (773, 1), (5129489, 1), (7871394469, 1), (937264444364791, 1)], hprime := hprime_102, heq := rfl },
  { C := 125067215, D := 65691648, P := 174074157847, Q := 165705785280, lo := 10313305, hi := 20626606, k := 2110959996775, N0 := 473975186158474940118358927073457385625, pe := [(5, 4), (7, 1), (19, 1), (23, 1), (5443, 1), (69318617, 1), (657064324680113930873, 1)], hprime := hprime_103, heq := rfl },
  { C := 125067215, D := 65691648, P := 191088271427, Q := 181902127680, lo := 1032017, hi := 2064032, k := 23157472267475, N0 := 571156919585214225032788041096325722925, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (4249335179334067, 1), (2568769978233424307, 1)], hprime := hprime_104, heq := rfl },
  { C := 125067215, D := 65691648, P := 8496903673, Q := 8088433920, lo := 1032353, hi := 2064702, k := 1029382419625, N0 := 1129298544617138148897790438360402775, pe := [(5, 2), (7, 1), (23, 1), (193, 1), (1453736098371110802172677808207, 1)], hprime := hprime_105, heq := rfl },
  { C := 125067215, D := 65691648, P := 67246724287, Q := 64013987520, lo := 1032450, hi := 2064897, k := 8146032515215, N0 := 70734232662262705261946971331559958385, pe := [(5, 1), (7, 2), (367, 1), (101879, 1), (14200891, 1), (543747446567820863471, 1)], hprime := hprime_106, heq := rfl },
  { C := 125067215, D := 65691648, P := 7918752419, Q := 7538076000, lo := 1032655, hi := 2065307, k := 959059652915, N0 := 980846187851479386409613823240507085, pe := [(5, 1), (7, 1), (13, 1), (73, 1), (12689, 1), (20128525507, 1), (115618489718161153, 1)], hprime := hprime_107, heq := rfl },
  { C := 125067215, D := 65691648, P := 129816465209, Q := 123575827200, lo := 1032902, hi := 2065802, k := 15718628428265, N0 := 263600929662700280833871138593489843735, pe := [(5, 1), (7, 1), (29, 1), (1753, 1), (10007, 1), (51609355560871, 1), (286857786774089, 1)], hprime := hprime_108, heq := rfl },
  { C := 125067215, D := 65691648, P := 10591868537, Q := 10082688000, lo := 1032974, hi := 2065945, k := 1282410933545, N0 := 1754819865381598223608160051000906455, pe := [(5, 1), (7, 2), (157, 1), (49331, 1), (924798009182225510547377677, 1)], hprime := hprime_109, heq := rfl },
  { C := 125067215, D := 65691648, P := 191057584649, Q := 181872915840, lo := 1033546, hi := 2067089, k := 23119512626105, N0 := 570973489840283254652732579976487476295, pe := [(5, 1), (7, 1), (23, 1), (1039, 1), (29917, 1), (188189, 1), (2495473679, 1), (48589143891523, 1)], hprime := hprime_110, heq := rfl },
  { C := 125067215, D := 65691648, P := 191054175007, Q := 181869670080, lo := 1033716, hi := 2067429, k := 23115294888175, N0 := 570953110575994355827200777440001470225, pe := [(5, 2), (7, 1), (23, 1), (251, 1), (8539, 1), (217827507967, 1), (303837308732895263, 1)], hprime := hprime_111, heq := rfl },
  { C := 125067215, D := 65691648, P := 694738153, Q := 661340160, lo := 1033803, hi := 2067603, k := 84048013465, N0 := 7549699706697227492601151666853735, pe := [(5, 1), (13, 1), (23, 1), (1693, 1), (3253, 1), (163147, 1), (5620414834424737331, 1)], hprime := hprime_112, heq := rfl },
  { C := 125067215, D := 65691648, P := 42840690203, Q := 40781180160, lo := 103388506, hi := 206777009, k := 51823612715, N0 := 28707797924162654066646326428593974485, pe := [(5, 1), (7, 1), (71, 1), (161725793, 1), (86342424239, 1), (827313212002063, 1)], hprime := hprime_113, heq := rfl },
  { C := 125067215, D := 65691648, P := 15197044133, Q := 14466480000, lo := 1034104, hi := 2068206, k := 1837971680405, N0 := 3612481465026517238580070387205919595, pe := [(5, 1), (7, 1), (1453, 1), (268940597179, 1), (264128706149439443591, 1)], hprime := hprime_114, heq := rfl },
  { C := 125067215, D := 65691648, P := 191043946081, Q := 181859932800, lo := 1034227, hi := 2068450, k := 23102641674385, N0 := 570891974965305110143974601602738677615, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (566998705543261, 1), (96212752226135364251, 1)], hprime := hprime_115, heq := rfl },
  { C := 125067215, D := 65691648, P := 129795922733, Q := 123556272000, lo := 1035134, hi := 2070265, k := 15682261013405, N0 := 263517509997588565159521142076059626595, pe := [(5, 1), (7, 1), (17, 1), (103, 1), (10771, 1), (399208023905000749862096642077, 1)], hprime := hprime_116, heq := rfl },
  { C := 125067215, D := 65691648, P := 88239442279, Q := 83997527040, lo := 1035321, hi := 2070639, k := 10659376540855, N0 := 121790352245897355394905641180805321545, pe := [(5, 1), (7, 1), (1400017, 1), (41560271, 1), (239001577, 1), (250225978171733, 1)], hprime := hprime_117, heq := rfl },
  { C := 125067215, D := 65691648, P := 174067338563, Q := 165699293760, lo := 10354277, hi := 20708550, k := 2102524520915, N0 := 473938051135554184856904679730657482285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (101, 1), (68597, 1), (71671, 1), (984119, 1), (5451497873310949, 1)], hprime := hprime_118, heq := rfl },
  { C := 125067215, D := 65691648, P := 10590739069, Q := 10081612800, lo := 1036017, hi := 2072031, k := 1278508265965, N0 := 1754445628556922779846737320968982035, pe := [(5, 1), (7, 1), (19, 1), (181, 1), (16843, 1), (29717, 1), (2982611, 1), (9763795291150099, 1)], hprime := hprime_119, heq := rfl },
  { C := 125067215, D := 65691648, P := 20585526697, Q := 19595923200, lo := 1036099, hi := 2072195, k := 2484876928345, N0 := 6628440219061693909655014262688127655, pe := [(5, 1), (7, 1), (1451, 1), (589239128159687, 1), (221505395182454209, 1)], hprime := hprime_120, heq := rfl },
  { C := 125067215, D := 65691648, P := 190992801451, Q := 181811246400, lo := 1036789, hi := 2073575, k := 23039375605435, N0 := 570586346010851524578651437290817290565, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (6089, 1), (2984710875667, 1), (2294184445950903923, 1)], hprime := hprime_121, heq := rfl },
  { C := 125067215, D := 65691648, P := 174063928921, Q := 165696048000, lo := 10374886, hi := 20749769, k := 2098306782985, N0 := 473919484169638169924519864002306337015, pe := [(5, 1), (7, 1), (23, 2), (71, 1), (1117106167, 1), (3644630903, 1), (88547131443931, 1)], hprime := hprime_122, heq := rfl },
  { C := 125067215, D := 65691648, P := 190972343599, Q := 181791771840, lo := 1037818, hi := 2075633, k := 23014069177855, N0 := 570464117341933323682899105174098604545, pe := [(5, 1), (7, 1), (23, 1), (571, 1), (1241070188167067308487668153667639, 1)], hprime := hprime_123, heq := rfl },
  { C := 125067215, D := 65691648, P := 43860162583, Q := 41751682560, lo := 1038016, hi := 2076030, k := 5284575501415, N0 := 30090392376977216859450882793077285785, pe := [(5, 1), (7, 1), (13487, 1), (68406269, 1), (931855440721945728990817, 1)], hprime := hprime_124, heq := rfl },
  { C := 125067215, D := 65691648, P := 15128855803, Q := 14401569600, lo := 1039514, hi := 2079024, k := 1820203602955, N0 := 3580136150997270681574698771277229045, pe := [(5, 1), (23, 1), (2395433, 1), (12996238552413736006499973151, 1)], hprime := hprime_125, heq := rfl },
  { C := 125067215, D := 65691648, P := 129754837781, Q := 123517161600, lo := 1039628, hi := 2079253, k := 15609526183685, N0 := 263350710272357372958932648317519960315, pe := [(5, 1), (7, 1), (14660879, 1), (1225184453, 1), (3095059433, 1), (135343053379, 1)], hprime := hprime_126, heq := rfl },
  { C := 125067215, D := 65691648, P := 190934837537, Q := 181756068480, lo := 1039710, hi := 2079417, k := 22967674060625, N0 := 570240065454515230237357024743489945775, pe := [(5, 2), (7, 1), (17, 2), (23, 1), (47, 1), (1193, 1), (7451, 1), (1173386630026450560872659, 1)], hprime := hprime_127, heq := rfl },
  { C := 125067215, D := 65691648, P := 88218772867, Q := 83977850880, lo := 1040247, hi := 2080491, k := 10606417645075, N0 := 121733301461482873550382455848259449325, pe := [(5, 2), (7, 1), (98000839139059, 1), (7098090910294496815121, 1)], hprime := hprime_128, heq := rfl },
  { C := 125067215, D := 65691648, P := 129747990289, Q := 123510643200, lo := 1040381, hi := 2080759, k := 15597403712065, N0 := 263322915452132649703960130745434559935, pe := [(5, 1), (7, 1), (31, 1), (59, 1), (127, 1), (871249, 1), (37175848655442871560868223, 1)], hprime := hprime_129, heq := rfl },
  { C := 125067215, D := 65691648, P := 10589044867, Q := 10080000000, lo := 1040616, hi := 2081229, k := 1272654264595, N0 := 1753884348150312991194571117745735405, pe := [(5, 1), (7, 1), (338851, 1), (3293167, 1), (44906621395623083857099, 1)], hprime := hprime_130, heq := rfl },
  { C := 125067215, D := 65691648, P := 67225927939, Q := 63994190400, lo := 1041019, hi := 2082035, k := 8076482138515, N0 := 70690489112690170300835922330036645485, pe := [(5, 1), (7, 1), (6001557892609429, 1), (336533996089541131699, 1)], hprime := hprime_131, heq := rfl },
  { C := 125067215, D := 65691648, P := 121763814617, Q := 115910188800, lo := 10412037, hi := 20824070, k := 1462601803145, N0 := 231912143667320854712958683800303540855, pe := [(5, 1), (7, 1), (17, 1), (109, 1), (3074927, 1), (1186368011, 1), (980225031720225133, 1)], hprime := hprime_132, heq := rfl },
  { C := 125067215, D := 65691648, P := 190900741117, Q := 181723610880, lo := 1041437, hi := 2082871, k := 22925496681325, N0 := 570036420108604170534462144001807613075, pe := [(5, 2), (7, 1), (23, 1), (2063, 1), (14347, 1), (4784938861172620150061512463, 1)], hprime := hprime_133, heq := rfl },
  { C := 125067215, D := 65691648, P := 129737719051, Q := 123500865600, lo := 1041513, hi := 2083023, k := 15579220004635, N0 := 263281225972142248095675764059273179365, pe := [(5, 1), (7, 1), (17, 1), (47, 1), (737083, 1), (12772875326329198667567569867, 1)], hprime := hprime_134, heq := rfl },
  { C := 125067215, D := 65691648, P := 190893921833, Q := 181717119360, lo := 1041783, hi := 2083563, k := 22917061205465, N0 := 569995695403776860180621631397861597735, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (3793, 1), (4341345972918226895463077403073, 1)], hprime := hprime_135, heq := rfl },
  { C := 125067215, D := 65691648, P := 15555264577, Q := 14807479680, lo := 1042258, hi := 2084514, k := 1866577882225, N0 := 3784793415929588080046995867217548175, pe := [(5, 2), (7, 1), (59, 1), (127, 1), (5023, 1), (10091, 1), (56944399028801773104089, 1)], hprime := hprime_136, heq := rfl },
  { C := 125067215, D := 65691648, P := 51384928663, Q := 48914712000, lo := 1042498, hi := 2084993, k := 6164595668455, N0 := 41300840564844411905939285778480171545, pe := [(5, 1), (7, 1), (17, 1), (59, 1), (1176494532540789400539503938996729, 1)], hprime := hprime_137, heq := rfl },
  { C := 125067215, D := 65691648, P := 13821075523, Q := 13156657920, lo := 1042619, hi := 2085235, k := 1657907825875, N0 := 2987934376472852197832892910189556525, pe := [(5, 2), (7, 1), (19, 1), (11311, 1), (79447164719495286651769364447, 1)], hprime := hprime_138, heq := rfl },
  { C := 125067215, D := 65691648, P := 129727447813, Q := 123491088000, lo := 1042647, hi := 2085292, k := 15561036297205, N0 := 263239539792567866416400688979471862795, pe := [(5, 1), (7, 1), (1077040927, 1), (2979290029283, 1), (2343894655584557, 1)], hprime := hprime_139, heq := rfl },
  { C := 125067215, D := 65691648, P := 29090675921, Q := 27692206080, lo := 1042971, hi := 2085939, k := 3488394609665, N0 := 13237165505429725062753650295080385535, pe := [(5, 1), (7, 1), (23, 1), (1532131, 1), (36360253, 1), (295172791322125174309, 1)], hprime := hprime_140, heq := rfl },
  { C := 125067215, D := 65691648, P := 190870054339, Q := 181694399040, lo := 1042996, hi := 2085990, k := 22887537039955, N0 := 569853170393312890607368304088075478445, pe := [(5, 1), (7, 1), (23, 1), (1950283, 1), (9841172123, 1), (36882693161017234561, 1)], hprime := hprime_141, heq := rfl },
  { C := 125067215, D := 65691648, P := 190859825413, Q := 181684661760, lo := 1043517, hi := 2087032, k := 22874883826165, N0 := 569792093701414816345111386100083777035, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (79, 1), (67637981, 1), (2818415079439050230449979, 1)], hprime := hprime_142, heq := rfl },
  { C := 125067215, D := 65691648, P := 190853006129, Q := 181678170240, lo := 1043865, hi := 2087727, k := 22866448350305, N0 := 569751377725297309164747800584918664095, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (659, 1), (769, 1), (823219, 1), (157368761939, 1), (567401180131, 1)], hprime := hprime_143, heq := rfl },
  { C := 125067215, D := 65691648, P := 84474164393, Q := 80413186560, lo := 10439354, hi := 20878705, k := 1012031026265, N0 := 111618147078899147621340219431769344935, pe := [(5, 1), (7, 1), (241, 1), (13232738242904463262755212736427901, 1)], hprime := hprime_144, heq := rfl },
  { C := 125067215, D := 65691648, P := 129713752829, Q := 123478051200, lo := 1044164, hi := 2088325, k := 15536791353965, N0 := 263183963353782499622492820260741318035, pe := [(5, 1), (7, 1), (19, 1), (31, 2), (197, 1), (353, 1), (37447, 1), (1912583, 1), (82686790745125279, 1)], hprime := hprime_145, heq := rfl },
  { C := 125067215, D := 65691648, P := 129703481591, Q := 123468273600, lo := 1045305, hi := 2090607, k := 15518607646535, N0 := 263142284875178831110906092262446817465, pe := [(5, 1), (7, 1), (43, 1), (167777, 1), (3150122569669, 1), (330821909894337061, 1)], hprime := hprime_146, heq := rfl },
  { C := 125067215, D := 65691648, P := 88194658553, Q := 83954895360, lo := 1046056, hi := 2092109, k := 10544632266665, N0 := 121666759105385084960993774393155944535, pe := [(5, 1), (7, 1), (823, 1), (96581, 1), (220667, 1), (198186912339575741948381, 1)], hprime := hprime_147, heq := rfl },
  { C := 125067215, D := 65691648, P := 190801861499, Q := 181629483840, lo := 1046481, hi := 2092959, k := 22803182281355, N0 := 569446054275686834671117084380328861045, pe := [(5, 1), (7, 1), (23, 1), (20627, 1), (2593247, 1), (199219687, 1), (66381108665218723, 1)], hprime := hprime_148, heq := rfl },
  { C := 125067215, D := 65691648, P := 10586785931, Q := 10077849600, lo := 1046814, hi := 2093625, k := 1264848929435, N0 := 1753136113958252910039622911520734565, pe := [(5, 1), (7, 1), (13, 1), (59, 1), (769, 1), (7627549, 1), (11133735039928888443517, 1)], hprime := hprime_149, heq := rfl },
  { C := 125067215, D := 65691648, P := 67212063707, Q := 63980992320, lo := 1046814, hi := 2093625, k := 8030115220715, N0 := 70661334263060347554469047275209732885, pe := [(5, 1), (7, 1), (233, 1), (2273, 1), (164477, 1), (23176788446701513807062427, 1)], hprime := hprime_150, heq := rfl },
  { C := 125067215, D := 65691648, P := 190791632573, Q := 181619746560, lo := 1047006, hi := 2094008, k := 22790529067565, N0 := 569384999405563268342552484114289415635, pe := [(5, 1), (7, 1), (23, 1), (3469, 1), (31123, 1), (6551253253895197810100427361, 1)], hprime := hprime_151, heq := rfl },
  { C := 125067215, D := 65691648, P := 88187768749, Q := 83948336640, lo := 1047728, hi := 2095454, k := 10526979301405, N0 := 121647750344993891782992509645451648995, pe := [(5, 1), (7, 1), (23, 1), (21872113, 1), (563020891, 1), (12271367170344395573, 1)], hprime := hprime_152, heq := rfl },
  { C := 125067215, D := 65691648, P := 88184323847, Q := 83945057280, lo := 1048567, hi := 2097130, k := 10518152818775, N0 := 121638246521690133882867317978177523625, pe := [(5, 3), (7, 2), (148829, 1), (2903324903, 1), (45960088361165663303, 1)], hprime := hprime_153, heq := rfl },
  { C := 125067215, D := 65691648, P := 190757536153, Q := 181587288960, lo := 1048759, hi := 2097516, k := 22748351688265, N0 := 569181506812073764175503827426272874935, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (23357, 1), (38699, 1), (5971271272958936338113799, 1)], hprime := hprime_154, heq := rfl },
  { C := 125067215, D := 65691648, P := 7915999387, Q := 7535455200, lo := 1049028, hi := 2098053, k := 943762541995, N0 := 980164289981058399859060932629394005, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14274354442129, 1), (2847443617326092903, 1)], hprime := hprime_155, heq := rfl },
  { C := 125067215, D := 65691648, P := 20213427917, Q := 19241712000, lo := 1049825, hi := 2099646, k := 2408060310845, N0 := 6390977844527333829750397712198249155, pe := [(5, 1), (7, 1), (5800321, 1), (31480907175050355364570821473, 1)], hprime := hprime_156, heq := rfl },
  { C := 125067215, D := 65691648, P := 129662396639, Q := 123429163200, lo := 1049895, hi := 2099786, k := 15445872816815, N0 := 262975603964924356354652096332869455185, pe := [(5, 1), (7, 1), (103, 1), (113, 1), (645552769543098588132638042867869, 1)], hprime := hprime_157, heq := rfl },
  { C := 125067215, D := 65691648, P := 10585656463, Q := 10076774400, lo := 1049942, hi := 2099881, k := 1260946261855, N0 := 1752762056726545571054123121867946145, pe := [(5, 1), (7, 1), (47, 2), (71, 1), (12474499, 1), (25596332418375599864927, 1)], hprime := hprime_158, heq := rfl },
  { C := 125067215, D := 65691648, P := 88177434043, Q := 83938498560, lo := 1050247, hi := 2100492, k := 10500499853515, N0 := 121619239988866295460367816056785317685, pe := [(5, 1), (7, 1), (193, 1), (2815906742858689, 1), (6393794357522554183, 1)], hprime := hprime_159, heq := rfl },
  { C := 125067215, D := 65691648, P := 190720030091, Q := 181551585600, lo := 1050696, hi := 2101389, k := 22701956571035, N0 := 568957706966151237364108016684212772965, pe := [(5, 1), (7, 1), (23, 1), (229, 1), (3086374498717899793127603225930797, 1)], hprime := hprime_160, heq := rfl },
  { C := 125067215, D := 65691648, P := 190716620449, Q := 181548339840, lo := 1050873, hi := 2101742, k := 22697738833105, N0 := 568937363707790276629168538388947989295, pe := [(5, 1), (7, 1), (23, 1), (38039, 1), (109304957761, 1), (169980703992891372661, 1)], hprime := hprime_161, heq := rfl },
  { C := 125067215, D := 65691648, P := 190706391523, Q := 181538602560, lo := 1051402, hi := 2102802, k := 22685085619315, N0 := 568876336114884845217719335275348863885, pe := [(5, 1), (7, 1), (23, 1), (1361, 1), (17167, 1), (1030400509, 1), (29353736493158315779, 1)], hprime := hprime_162, heq := rfl },
  { C := 125067215, D := 65691648, P := 190696162597, Q := 181528865280, lo := 1051933, hi := 2103862, k := 22672432405525, N0 := 568815311795245589996323979820042576875, pe := [(5, 4), (7, 1), (23, 1), (59, 1), (97, 1), (6894649, 1), (143261494601062905821609, 1)], hprime := hprime_163, heq := rfl },
  { C := 125067215, D := 65691648, P := 8398722203, Q := 7994972160, lo := 1052173, hi := 2104342, k := 998321164715, N0 := 1103351283025262611848258477229862485, pe := [(5, 1), (7, 1), (17, 1), (1854371904244138843442451222235063, 1)], hprime := hprime_164, heq := rfl },
  { C := 125067215, D := 65691648, P := 129641854163, Q := 123409608000, lo := 1052206, hi := 2104408, k := 15409505401955, N0 := 262892283312293238550580848006241158045, pe := [(5, 1), (7, 1), (31, 1), (58439, 1), (4146153002461872110854902197143, 1)], hprime := hprime_165, heq := rfl },
  { C := 125067215, D := 65691648, P := 190679114387, Q := 181512636480, lo := 1052818, hi := 2105633, k := 22651343715875, N0 := 568713611869771667271895826635182850525, pe := [(5, 2), (7, 1), (23, 1), (1891260377658419, 1), (74709600521413271719, 1)], hprime := hprime_166, heq := rfl },
  { C := 125067215, D := 65691648, P := 190655246893, Q := 181489916160, lo := 1054060, hi := 2108117, k := 22621819550365, N0 := 568571247249350331011281034581745812835, pe := [(5, 1), (7, 1), (23, 1), (706299686024037678274883272772355047, 1)], hprime := hprime_167, heq := rfl },
  { C := 125067215, D := 65691648, P := 129624735433, Q := 123393312000, lo := 1054140, hi := 2108277, k := 15379199222905, N0 := 262822859519705145719160976531262217095, pe := [(5, 1), (7, 1), (59, 1), (15877, 1), (2483993093, 1), (3227187891902507774383, 1)], hprime := hprime_168, heq := rfl },
  { C := 125067215, D := 65691648, P := 190648427609, Q := 181483424640, lo := 1054415, hi := 2108828, k := 22613384074505, N0 := 568530574916781839698302084510485211895, pe := [(5, 1), (7, 1), (23, 1), (12373, 1), (102049740223, 1), (559333754381660922241, 1)], hprime := hprime_169, heq := rfl },
  { C := 125067215, D := 65691648, P := 190645017967, Q := 181480178880, lo := 1054593, hi := 2109184, k := 22609166336575, N0 := 568510239296041956740154917417903717825, pe := [(5, 2), (7, 1), (13, 1), (17, 1), (23, 1), (173, 1), (67343, 1), (54858202096473046261435007, 1)], hprime := hprime_170, heq := rfl },
  { C := 125067215, D := 65691648, P := 10583962261, Q := 10075161600, lo := 1054670, hi := 2109338, k := 1255092260485, N0 := 1752201045709387939565841329213403515, pe := [(5, 1), (7, 2), (640625929, 1), (11163833181181558103652343, 1)], hprime := hprime_171, heq := rfl },
  { C := 125067215, D := 65691648, P := 172532999663, Q := 164238701760, lo := 105495078, hi := 210990154, k := 204542452415, N0 := 465619658886175198638177566309753150785, pe := [(5, 1), (7, 1), (23, 1), (168608248031, 1), (3430493590313397453973427, 1)], hprime := hprime_172, heq := rfl },
  { C := 125067215, D := 65691648, P := 190634789041, Q := 181470441600, lo := 1055127, hi := 2110251, k := 22596513122785, N0 := 568449234615999758659082647912354461215, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (158867, 1), (6627590018923, 1), (12654080890797431, 1)], hprime := hprime_173, heq := rfl },
  { C := 125067215, D := 65691648, P := 51367457333, Q := 48898080000, lo := 1055220, hi := 2110437, k := 6088202042405, N0 := 41272759560351485093210938782607557595, pe := [(5, 1), (7, 1), (1303098714733289, 1), (904936585687358833153, 1)], hprime := hprime_174, heq := rfl },
  { C := 125067215, D := 65691648, P := 43842585473, Q := 41734949760, lo := 1055622, hi := 2111242, k := 5194355641265, N0 := 30066279071413072423165518882774905935, pe := [(5, 1), (7, 2), (360163, 1), (8826947, 1), (1181888137, 1), (32660859713059, 1)], hprime := hprime_175, heq := rfl },
  { C := 125067215, D := 65691648, P := 34188044873, Q := 32544529920, lo := 1055990, hi := 2111978, k := 4049099077625, N0 := 18282513384556342097139188300123424775, pe := [(5, 2), (7, 1), (387173, 1), (449107, 1), (600818039029419906159383, 1)], hprime := hprime_176, heq := rfl },
  { C := 125067215, D := 65691648, P := 129604192957, Q := 123373756800, lo := 1056471, hi := 2112939, k := 15342831808045, N0 := 262739563070124840727824533317941055955, pe := [(5, 1), (7, 1), (409, 1), (64919, 1), (307033, 1), (427759516157, 1), (2152670521363, 1)], hprime := hprime_177, heq := rfl },
  { C := 125067215, D := 65691648, P := 129600769211, Q := 123370497600, lo := 1056861, hi := 2113718, k := 15336770572235, N0 := 262725681612023242090549850629305331765, pe := [(5, 1), (7, 1), (47, 1), (109, 1), (52528366883, 1), (27894348885927430464431, 1)], hprime := hprime_178, heq := rfl },
  { C := 125067215, D := 65691648, P := 190597282979, Q := 181434738240, lo := 1057090, hi := 2114177, k := 22550118005555, N0 := 568225578793788984210056134135179248845, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (101, 1), (142711519, 1), (830027507165958419308849, 1)], hprime := hprime_179, heq := rfl },
  { C := 125067215, D := 65691648, P := 10224226703, Q := 9732710400, lo := 105743326, hi := 211486649, k := 12092636255, N0 := 1635113496989499604894683293514531745, pe := [(5, 1), (7, 2), (1087, 1), (72408176315291, 1), (84793910730181753, 1)], hprime := hprime_180, heq := rfl },
  { C := 125067215, D := 65691648, P := 129593921719, Q := 123363979200, lo := 1057641, hi := 2115279, k := 15324648100615, N0 := 262697919795958718125670249120820571385, pe := [(5, 1), (7, 1), (37, 1), (3217, 1), (3204973, 1), (24395071, 1), (806509231589579773, 1)], hprime := hprime_181, heq := rfl },
  { C := 125067215, D := 65691648, P := 51363963067, Q := 48894753600, lo := 1057803, hi := 2115603, k := 6072923317195, N0 := 41267144505401970194087937728351050805, pe := [(5, 1), (7, 2), (523, 1), (14293, 1), (22532700895830190352763268951, 1)], hprime := hprime_182, heq := rfl },
  { C := 125067215, D := 65691648, P := 190583644411, Q := 181421755200, lo := 1057806, hi := 2115609, k := 22533247053835, N0 := 568144260314781411104529015259000754165, pe := [(5, 1), (7, 1), (23, 1), (3613, 1), (195341618453301453207973627070981, 1)], hprime := hprime_183, heq := rfl },
  { C := 125067215, D := 65691648, P := 67184335243, Q := 63954596160, lo := 1058607, hi := 2117212, k := 7937381385115, N0 := 70603042604005183408232475436408618085, pe := [(5, 1), (7, 1), (13, 1), (4153, 1), (6991, 1), (62297, 1), (345487, 1), (248320139643812771, 1)], hprime := hprime_184, heq := rfl },
  { C := 125067215, D := 65691648, P := 190566596201, Q := 181405526400, lo := 1058702, hi := 2117401, k := 22512158364185, N0 := 568042620399187385197754735809509731815, pe := [(5, 1), (7, 1), (23, 1), (823, 1), (341287, 1), (39364408367, 1), (63820724819618549, 1)], hprime := hprime_185, heq := rfl },
  { C := 125067215, D := 65691648, P := 190563186559, Q := 181402280640, lo := 1058881, hi := 2117760, k := 22507940626255, N0 := 568022293507157305413084495805709140145, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (387053969161, 1), (20483679341740163167741, 1)], hprime := hprime_186, heq := rfl },
  { C := 125067215, D := 65691648, P := 190552957633, Q := 181392543360, lo := 1059420, hi := 2118837, k := 22495287412465, N0 := 567961315013244516852443007566502590735, pe := [(5, 1), (7, 1), (23, 1), (149563, 1), (4717356607099569680932919209529, 1)], hprime := hprime_187, heq := rfl },
  { C := 125067215, D := 65691648, P := 2006653283, Q := 1910187840, lo := 1059724, hi := 2119445, k := 236822903795, N0 := 62984262417217299160531879144277005, pe := [(5, 1), (1321, 1), (344177, 1), (756043, 1), (333010939, 1), (110045524489, 1)], hprime := hprime_188, heq := rfl },
  { C := 125067215, D := 65691648, P := 29083489933, Q := 27685365120, lo := 1059839, hi := 2119674, k := 3432028188925, N0 := 13230626413606644945069079155297865475, pe := [(5, 2), (7, 1), (19, 1), (31, 1), (1301, 1), (667282387, 1), (147856392193374469519, 1)], hprime := hprime_189, heq := rfl },
  { C := 125067215, D := 65691648, P := 190542728707, Q := 181382806080, lo := 1059960, hi := 2119916, k := 22482634198675, N0 := 567900339792597904481855366985588879725, pe := [(5, 2), (7, 1), (23, 1), (41, 1), (31087858678727, 1), (110695910831842412107, 1)], hprime := hprime_190, heq := rfl },
  { C := 125067215, D := 65691648, P := 129569955497, Q := 123341164800, lo := 1060381, hi := 2120759, k := 15282219449945, N0 := 262600764991188954000124164463384134055, pe := [(5, 1), (7, 1), (61, 1), (507558619, 1), (433039501567, 1), (559608608032541, 1)], hprime := hprime_191, heq := rfl },
  { C := 125067215, D := 65691648, P := 88136095219, Q := 83899146240, lo := 1060452, hi := 2120900, k := 10394582061955, N0 := 121505231977866231502395484096801336445, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (141539, 1), (6573937375909474994463027703, 1)], hprime := hprime_192, heq := rfl },
  { C := 125067215, D := 65691648, P := 13006252613, Q := 12381005616, lo := 1060589, hi := 2121176, k := 1533730207541, N0 := 2646011560154666887456380467711461579, pe := [(7, 1), (17, 1), (23, 1), (211, 1), (4581782662642473402844260706297, 1)], hprime := hprime_193, heq := rfl },
  { C := 125067215, D := 65691648, P := 174026422859, Q := 165660344640, lo := 10607183, hi := 21214364, k := 2051911665755, N0 := 473715271548513964395348440484591220645, pe := [(5, 1), (7, 1), (23, 1), (719, 1), (818450870426513643682734716928431, 1)], hprime := hprime_194, heq := rfl },
  { C := 125067215, D := 65691648, P := 190515451571, Q := 181356840000, lo := 1061401, hi := 2122798, k := 22448892295235, N0 := 567737755206841577311662691765917304765, pe := [(5, 1), (7, 1), (23, 1), (705264292182411897281568561199897273, 1)], hprime := hprime_195, heq := rfl },
  { C := 125067215, D := 65691648, P := 129559684259, Q := 123331387200, lo := 1061560, hi := 2123117, k := 15264035742515, N0 := 262559132718409564494667518954130529485, pe := [(5, 1), (7, 1), (25819, 1), (59581, 1), (564360527, 1), (8640825781307939407, 1)], hprime := hprime_196, heq := rfl },
  { C := 125067215, D := 65691648, P := 129552836767, Q := 123324868800, lo := 1062348, hi := 2124692, k := 15251913270895, N0 := 262531379703454427007146028395939273105, pe := [(5, 1), (7, 1), (1123, 1), (19387, 1), (467293, 1), (216734533, 1), (3401773708773787, 1)], hprime := hprime_197, heq := rfl },
  { C := 125067215, D := 65691648, P := 174023013217, Q := 165657098880, lo := 10628823, hi := 21257643, k := 2047693927825, N0 := 473696708946952851049702088300630526575, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (9052971026219834707113274501684291, 1)], hprime := hprime_198, heq := rfl },
  { C := 125067215, D := 65691648, P := 190484764793, Q := 181327628160, lo := 1063027, hi := 2126052, k := 22410932653865, N0 := 567554875370628206860653637239275909335, pe := [(5, 1), (7, 1), (23, 1), (814171, 1), (865957043743451862582614536657, 1)], hprime := hprime_199, heq := rfl },
  { C := 125067215, D := 65691648, P := 121746695887, Q := 115893892800, lo := 10630852, hi := 21261700, k := 1432295624095, N0 := 231846938906544904465083249122273079905, pe := [(5, 1), (7, 1), (59, 1), (3132868523993059, 1), (35837618408217283643, 1)], hprime := hprime_200, heq := rfl },
  { C := 125067215, D := 65691648, P := 190481355151, Q := 181324382400, lo := 1063208, hi := 2126414, k := 22406714915935, N0 := 567534557207307930249460324324256220065, pe := [(5, 1), (7, 1), (23, 1), (827, 1), (541711, 1), (3254291, 1), (483578385946181658179, 1)], hprime := hprime_201, heq := rfl },
  { C := 125067215, D := 65691648, P := 190464306941, Q := 181308153600, lo := 1064115, hi := 2128226, k := 22385626226285, N0 := 567432971846150174176916839179645837715, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (33347, 1), (652937, 1), (1589591, 1), (1071893512024871873, 1)], hprime := hprime_202, heq := rfl },
  { C := 125067215, D := 65691648, P := 88115425807, Q := 83879470080, lo := 1065632, hi := 2131261, k := 10341623166175, N0 := 121448248020472392322925183553618152225, pe := [(5, 2), (7, 1), (693989988688413670416715334592103727, 1)], hprime := hprime_203, heq := rfl },
  { C := 125067215, D := 65691648, P := 190423391237, Q := 181269204480, lo := 1066297, hi := 2132591, k := 22335013371125, N0 := 567189204076388223090089414959899755275, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (26387, 1), (410798360618540857725633666421, 1)], hprime := hprime_204, heq := rfl },
  { C := 125067215, D := 65691648, P := 129518599307, Q := 123292276800, lo := 1066305, hi := 2132606, k := 15191300912795, N0 := 262392636631452205762933852980716751205, pe := [(5, 1), (7, 1), (19, 1), (29, 1), (2897, 1), (186701, 1), (229373, 1), (109671697667288456873, 1)], hprime := hprime_205, heq := rfl },
  { C := 125067215, D := 65691648, P := 65038845341, Q := 61912193280, lo := 10673428, hi := 21346852, k := 762100855565, N0 := 66165659212547991270879294361859771635, pe := [(5, 1), (7, 2), (227, 1), (2803, 1), (4603, 1), (59042531, 1), (1561750534510097231, 1)], hprime := hprime_206, heq := rfl },
  { C := 125067215, D := 65691648, P := 129508328069, Q := 123282499200, lo := 1067498, hi := 2134993, k := 15173117205365, N0 := 262351020860752915902523665503263466635, pe := [(5, 1), (7, 1), (179, 1), (317, 1), (1481, 1), (1523, 1), (58566255669218873596855229, 1)], hprime := hprime_207, heq := rfl },
  { C := 125067215, D := 65691648, P := 88105091101, Q := 83869632000, lo := 1068242, hi := 2136482, k := 10315143718285, N0 := 121419761053802020933068999641228761715, pe := [(5, 1), (7, 1), (204863612359013, 1), (16933880986288310463773, 1)], hprime := hprime_208, heq := rfl },
  { C := 125067215, D := 65691648, P := 29079896939, Q := 27681944640, lo := 1068482, hi := 2136961, k := 3403844978555, N0 := 13227357473521838749923191278917875845, pe := [(5, 1), (7, 1), (9227, 1), (182041, 1), (6039533711, 1), (37253913636409571, 1)], hprime := hprime_209, heq := rfl },
  { C := 125067215, D := 65691648, P := 190372246607, Q := 181220518080, lo := 1069039, hi := 2138074, k := 22271747302175, N0 := 566884568012674748507766706996806016225, pe := [(5, 2), (7, 1), (23, 1), (37, 1), (620574359, 1), (6133850665492772876291923, 1)], hprime := hprime_210, heq := rfl },
  { C := 125067215, D := 65691648, P := 174012784291, Q := 165647361600, lo := 10694281, hi := 21388559, k := 2035040714035, N0 := 473641023324446961806132263520943669965, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (12589, 1), (1611625754333823278683725657073, 1)], hprime := hprime_211, heq := rfl },
  { C := 125067215, D := 65691648, P := 190358608039, Q := 181207535040, lo := 1069772, hi := 2139542, k := 22254876350455, N0 := 566803345549475010310485786097217447945, pe := [(5, 1), (7, 1), (23, 1), (1361, 1), (8219, 1), (101719, 1), (219647, 1), (2817293291175097927, 1)], hprime := hprime_212, heq := rfl },
  { C := 125067215, D := 65691648, P := 129487785593, Q := 123262944000, lo := 1069893, hi := 2139783, k := 15136749790505, N0 := 262267799220602395968731165367437089495, pe := [(5, 1), (7, 1), (3203, 1), (22209643, 1), (105336385324247520876199933, 1)], hprime := hprime_213, heq := rfl },
  { C := 125067215, D := 65691648, P := 13003354499, Q := 12378246720, lo := 1069983, hi := 2139962, k := 1519927138835, N0 := 2644832476312090539010729358455760365, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (193265069514949984582442773727129, 1)], hprime := hprime_214, heq := rfl },
  { C := 125067215, D := 65691648, P := 7912558097, Q := 7532179200, lo := 1070256, hi := 2140510, k := 924641153345, N0 := 979312251085800177280858027923582655, pe := [(5, 1), (7, 1), (13, 1), (47, 1), (19139, 1), (155809, 1), (15356779561992019090253, 1)], hprime := hprime_215, heq := rfl },
  { C := 125067215, D := 65691648, P := 190348379113, Q := 181197797760, lo := 1070324, hi := 2140644, k := 22242223136665, N0 := 566742432520885745550921251023867666535, pe := [(5, 1), (7, 1), (23, 1), (293, 1), (2884991, 1), (3227013379, 1), (258093460423223531, 1)], hprime := hprime_216, heq := rfl },
  { C := 125067215, D := 65691648, P := 10578314921, Q := 10069785600, lo := 1070755, hi := 2141507, k := 1235578922585, N0 := 1750331657515691768517957082845141415, pe := [(5, 1), (7, 1), (1913, 1), (3313, 1), (7890706639673955427343403301, 1)], hprime := hprime_217, heq := rfl },
  { C := 125067215, D := 65691648, P := 51346491737, Q := 48878121600, lo := 1070915, hi := 2141826, k := 5996529691145, N0 := 41239074960399748015586274181658596855, pe := [(5, 1), (7, 1), (83, 1), (151897, 1), (93457375688618575103124729703, 1)], hprime := hprime_218, heq := rfl },
  { C := 125067215, D := 65691648, P := 190327921261, Q := 181178323200, lo := 1071428, hi := 2142852, k := 22216916709085, N0 := 566620616283505744601953723852046618915, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (1613, 1), (344479, 1), (43681885356225758122488641, 1)], hprime := hprime_219, heq := rfl },
  { C := 125067215, D := 65691648, P := 190321101977, Q := 181171831680, lo := 1071796, hi := 2143589, k := 22208481233225, N0 := 566580013780615678676790190491033237175, pe := [(5, 2), (7, 1), (23, 1), (79, 1), (13987403, 1), (127388782475582770634101891, 1)], hprime := hprime_220, heq := rfl },
  { C := 125067215, D := 65691648, P := 84463829687, Q := 80403348480, lo := 10718523, hi := 21437043, k := 985551578375, N0 := 111590837381575764514165689225319308025, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (41, 1), (3557, 1), (35603783, 1), (410729060929157028607, 1)], hprime := hprime_221, heq := rfl },
  { C := 125067215, D := 65691648, P := 67153140721, Q := 63924900480, lo := 1072208, hi := 2144414, k := 7833055820065, N0 := 70537493239144015889696209986928871135, pe := [(5, 1), (7, 1), (53, 1), (113, 1), (193, 1), (28711, 1), (82129, 1), (739427334466969589047, 1)], hprime := hprime_222, heq := rfl },
  { C := 125067215, D := 65691648, P := 129467243117, Q := 123243388800, lo := 1072299, hi := 2144596, k := 15100382375645, N0 := 262184590782115955750975831657050968355, pe := [(5, 1), (7, 1), (37, 1), (7499, 1), (98911, 1), (419171, 1), (651175751934921262451, 1)], hprime := hprime_223, heq := rfl },
  { C := 125067215, D := 65691648, P := 190297234483, Q := 181149111360, lo := 1073088, hi := 2146174, k := 22178957067715, N0 := 566437916476932064603906290531511335485, pe := [(5, 1), (7, 1), (17, 1), (23, 2), (570901, 1), (723913, 1), (315115783, 1), (13818545837693, 1)], hprime := hprime_224, heq := rfl },
  { C := 125067215, D := 65691648, P := 51342997471, Q := 48874795200, lo := 1073577, hi := 2147151, k := 5981250965935, N0 := 41233462197348374043308609817238122065, pe := [(5, 1), (7, 1), (211, 1), (461, 1), (26940428131, 1), (449566440183412882559, 1)], hprime := hprime_225, heq := rfl },
  { C := 125067215, D := 65691648, P := 67149674663, Q := 63921600960, lo := 1073742, hi := 2147481, k := 7821464090615, N0 := 70530211855569630750118969895756056585, pe := [(5, 1), (7, 2), (509, 1), (36758768558129, 1), (15386164375572951353, 1)], hprime := hprime_226, heq := rfl },
  { C := 125067215, D := 65691648, P := 10255287073, Q := 9762278400, lo := 10740608, hi := 21481213, k := 119415994705, N0 := 1645063408876658349130382189910853295, pe := [(5, 1), (7, 1), (311, 1), (151131227273923596612804978402467, 1)], hprime := hprime_227, heq := rfl },
  { C := 125067215, D := 65691648, P := 190276776631, Q := 181129636800, lo := 1074199, hi := 2148394, k := 22153650640135, N0 := 566316132972213825555477239942618671865, pe := [(5, 1), (7, 1), (23, 1), (242106049, 1), (2169594926579, 1), (1339302737167783, 1)], hprime := hprime_228, heq := rfl },
  { C := 125067215, D := 65691648, P := 129450124387, Q := 123227092800, lo := 1074314, hi := 2148624, k := 15070076196595, N0 := 262115260501315094241485889028940507405, pe := [(5, 1), (7, 1), (571, 1), (23933809, 1), (547994668331288148138912397, 1)], hprime := hprime_229, heq := rfl },
  { C := 125067215, D := 65691648, P := 17495178101, Q := 16654135680, lo := 1074351, hi := 2148700, k := 2036648542565, N0 := 4787668789362638305951936640870612635, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (61, 1), (200579, 1), (7848629, 1), (20465143, 1), (314948757337, 1)], hprime := hprime_230, heq := rfl },
  { C := 125067215, D := 65691648, P := 88080976787, Q := 83846676480, lo := 1074385, hi := 2148768, k := 10253358339875, N0 := 121353304459047390430498186999140706525, pe := [(5, 2), (7, 1), (17, 1), (29, 1), (1406587127893913537299312512305311, 1)], hprime := hprime_231, heq := rfl },
  { C := 125067215, D := 65691648, P := 34177371671, Q := 32534369280, lo := 1074427, hi := 2148851, k := 3978375680615, N0 := 18271099595028091173254998806102322585, pe := [(5, 1), (7, 1), (7061583521, 1), (48659142797, 1), (1519252943888063, 1)], hprime := hprime_232, heq := rfl },
  { C := 125067215, D := 65691648, P := 129446700641, Q := 123223833600, lo := 1074718, hi := 2149432, k := 15064014960785, N0 := 262101395545293595249257664372105103215, pe := [(5, 1), (7, 1), (17, 1), (19039073, 1), (245416891, 1), (94276210731990983279, 1)], hprime := hprime_233, heq := rfl },
  { C := 125067215, D := 65691648, P := 190256318779, Q := 181110162240, lo := 1075311, hi := 2150620, k := 22128344212555, N0 := 566194362560560291267263579986897361845, pe := [(5, 1), (7, 1), (23, 1), (1283, 1), (3571, 1), (153515826097324851578282404153, 1)], hprime := hprime_234, heq := rfl },
  { C := 125067215, D := 65691648, P := 3388843397, Q := 3225932160, lo := 1075395, hi := 2150787, k := 394119270005, N0 := 179634753323532934820335106851942795, pe := [(5, 1), (23, 1), (67, 1), (23314049749971828010426360396099, 1)], hprime := hprime_235, heq := rfl },
  { C := 125067215, D := 65691648, P := 12962071403, Q := 12338948160, lo := 1075428, hi := 2150854, k := 1507429582715, N0 := 2628065475080178853054222129145444485, pe := [(5, 1), (7, 2), (17, 1), (270744113, 1), (2330570006753750187634193, 1)], hprime := hprime_236, heq := rfl },
  { C := 125067215, D := 65691648, P := 190246089853, Q := 181100424960, lo := 1075869, hi := 2151735, k := 22115690998765, N0 := 566133482264632788408237521496475964435, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (37, 1), (131, 1), (2729, 1), (7908147938969, 1), (517163978142397, 1)], hprime := hprime_237, heq := rfl },
  { C := 125067215, D := 65691648, P := 129436429403, Q := 123214056000, lo := 1075931, hi := 2151859, k := 15045831253355, N0 := 262059802877506444891912518139172266645, pe := [(5, 1), (7, 1), (2281, 1), (3012842839, 1), (1089508449061338007001033, 1)], hprime := hprime_238, heq := rfl },
  { C := 125067215, D := 65691648, P := 88074086983, Q := 83840117760, lo := 1076154, hi := 2152305, k := 10235705374615, N0 := 121334320201897099563016313340869396585, pe := [(5, 1), (7, 1), (241, 1), (635879, 1), (6282137, 1), (3600946662014002441117, 1)], hprime := hprime_239, heq := rfl },
  { C := 125067215, D := 65691648, P := 190225632001, Q := 181080950400, lo := 1076985, hi := 2153968, k := 22090384571185, N0 := 566011731492576311260346947490511684815, pe := [(5, 1), (7, 1), (23, 1), (11087, 1), (63418432699992359835042321681709, 1)], hprime := hprime_240, heq := rfl },
  { C := 125067215, D := 65691648, P := 88070642081, Q := 83836838400, lo := 1077041, hi := 2154078, k := 10226878891985, N0 := 121324828630213792818150817218311764015, pe := [(5, 1), (7, 1), (433, 1), (36177613, 1), (221285948362364489237002601, 1)], hprime := hprime_241, heq := rfl },
  { C := 125067215, D := 65691648, P := 190218812717, Q := 181074458880, lo := 1077358, hi := 2154714, k := 22081949095325, N0 := 565971150811460753268875731851450559075, pe := [(5, 2), (7, 1), (23, 2), (47, 1), (13971929, 1), (9309928503662985210582667, 1)], hprime := hprime_242, heq := rfl },
  { C := 125067215, D := 65691648, P := 210267377, Q := 200159232, lo := 1078732, hi := 2157461, k := 24378243617, N0 := 691562053043816707231644868773343, pe := [(7, 1), (13, 1), (79, 1), (5417, 1), (7901, 1), (2247614234707484807911, 1)], hprime := hprime_243, heq := rfl },
  { C := 125067215, D := 65691648, P := 51336008939, Q := 48868142400, lo := 1078943, hi := 2157883, k := 5950693515515, N0 := 41222237817194696562175949433315188485, pe := [(5, 1), (7, 1), (309174241, 1), (11776010465641, 1), (323490874420991, 1)], hprime := hprime_244, heq := rfl },
  { C := 125067215, D := 65691648, P := 27887756339, Q := 26547091200, lo := 10793225, hi := 21586448, k := 323151269315, N0 := 12165057020422897051827909014395482685, pe := [(5, 1), (7, 1), (17, 1), (151, 1), (293, 1), (462117713172796344247322759861, 1)], hprime := hprime_245, heq := rfl },
  { C := 125067215, D := 65691648, P := 173995736081, Q := 165631132800, lo := 10805205, hi := 21610408, k := 2013952024385, N0 := 473548221227528649044746661462116327615, pe := [(5, 1), (7, 1), (23, 1), (231214370341, 1), (2544213229663868927172823, 1)], hprime := hprime_246, heq := rfl },
  { C := 125067215, D := 65691648, P := 34173813937, Q := 32530982400, lo := 1080719, hi := 2161435, k := 3954801214945, N0 := 18267295790503584175879596891604417055, pe := [(5, 1), (7, 1), (17, 1), (30701337463031233909041339313620869, 1)], hprime := hprime_247, heq := rfl },
  { C := 125067215, D := 65691648, P := 190154029519, Q := 181012789440, lo := 1080914, hi := 2161825, k := 22001812074655, N0 := 565585706898263191229426139705861115745, pe := [(5, 1), (7, 1), (23, 1), (227, 1), (3347, 1), (924742836633621111871991330261, 1)], hprime := hprime_248, heq := rfl },
  { C := 125067215, D := 65691648, P := 190143800593, Q := 181003052160, lo := 1081478, hi := 2162953, k := 21989158860865, N0 := 565524859334997450270938557798368102335, pe := [(5, 1), (7, 1), (23, 1), (208379, 1), (1643531731, 1), (2051274481202980793203, 1)], hprime := hprime_249, heq := rfl },
  { C := 125067215, D := 65691648, P := 67132344373, Q := 63905103360, lo := 1081479, hi := 2162955, k := 7763505443365, N0 := 70493810575261605473013137649533455835, pe := [(5, 1), (7, 1), (186391, 1), (10805826856333744727560134747391, 1)], hprime := hprime_250, heq := rfl },
  { C := 125067215, D := 65691648, P := 129388496959, Q := 123168427200, lo := 1081633, hi := 2163263, k := 14960973952015, N0 := 261865747400000451174535802514024319985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (1030349, 1), (1344099973, 1), (1286615710682698477, 1)], hprime := hprime_251, heq := rfl },
  { C := 125067215, D := 65691648, P := 190123342741, Q := 180983577600, lo := 1082607, hi := 2165212, k := 21963852433285, N0 := 565403174028264496924124936958260590715, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (41, 1), (9293, 1), (2041283, 1), (2677133, 1), (19842686931609877, 1)], hprime := hprime_252, heq := rfl },
  { C := 125067215, D := 65691648, P := 173992326439, Q := 165627887040, lo := 10827670, hi := 21655336, k := 2009734286455, N0 := 473529661899233711889154156936448471945, pe := [(5, 1), (7, 1), (23, 1), (5851, 1), (50777, 1), (11195893, 1), (176846077846836743659, 1)], hprime := hprime_253, heq := rfl },
  { C := 125067215, D := 65691648, P := 129378225721, Q := 123158649600, lo := 1082863, hi := 2165723, k := 14942790244585, N0 := 261824173434570747081576642050465179415, pe := [(5, 1), (7, 1), (77611, 1), (4171421, 1), (2031217351, 1), (11375696499937349, 1)], hprime := hprime_254, heq := rfl },
  { C := 125067215, D := 65691648, P := 190102884889, Q := 180964103040, lo := 1083740, hi := 2167476, k := 21938546005705, N0 := 565281501814596248337526706751324432695, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (307, 1), (2321831461638967, 1), (11069036503680439, 1)], hprime := hprime_255, heq := rfl },
  { C := 125067215, D := 65691648, P := 10573797049, Q := 10065484800, lo := 1083993, hi := 2167983, k := 1219968252265, N0 := 1748836865332607250783341447267075735, pe := [(5, 1), (7, 1), (49966767580931635736666898493345021, 1)], hprime := hprime_256, heq := rfl },
  { C := 125067215, D := 65691648, P := 129367954483, Q := 123148872000, lo := 1084096, hi := 2168190, k := 14924606537155, N0 := 261782602769557062917626773193266102845, pe := [(5, 1), (7, 1), (41411, 1), (171308117317, 1), (1054336099854698857841, 1)], hprime := hprime_257, heq := rfl },
  { C := 125067215, D := 65691648, P := 190082427037, Q := 180944628480, lo := 1084874, hi := 2169746, k := 21913239578125, N0 := 565159842693992704511143867177559628275, pe := [(5, 2), (7, 1), (23, 1), (67, 1), (2327225903, 1), (900517311363320609881271, 1)], hprime := hprime_258, heq := rfl },
  { C := 125067215, D := 65691648, P := 27851755879, Q := 26512819200, lo := 108509648, hi := 217019293, k := 32101676215, N0 := 12133668400613986489701374593739475785, pe := [(5, 1), (7, 1), (17, 1), (312652293536881, 1), (65224917336569449763, 1)], hprime := hprime_259, heq := rfl },
  { C := 125067215, D := 65691648, P := 190075607753, Q := 180938136960, lo := 1085253, hi := 2170503, k := 21904804102265, N0 := 565119292563361457626841896349231660935, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (937, 1), (3206873, 1), (141183109, 1), (87093663539439077, 1)], hprime := hprime_260, heq := rfl },
  { C := 125067215, D := 65691648, P := 190072198111, Q := 180934891200, lo := 1085443, hi := 2170883, k := 21900586364335, N0 := 565099018043590196883033218878116483665, pe := [(5, 1), (7, 1), (23, 1), (727, 1), (7376297, 1), (130904888930344654190976787, 1)], hprime := hprime_261, heq := rfl },
  { C := 125067215, D := 65691648, P := 190065378827, Q := 180928399680, lo := 1085822, hi := 2171641, k := 21892150888475, N0 := 565058470095136400792100479821983741925, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (8258070443480254304597741758450621, 1)], hprime := hprime_262, heq := rfl },
  { C := 125067215, D := 65691648, P := 29072710951, Q := 27675103680, lo := 1086205, hi := 2172407, k := 3347478557815, N0 := 13220820805005694087024210913180437385, pe := [(5, 1), (7, 2), (83, 1), (171593021, 1), (3788912900012788746101011, 1)], hprime := hprime_263, heq := rfl },
  { C := 125067215, D := 65691648, P := 88032748159, Q := 83800765440, lo := 1086896, hi := 2173789, k := 10129787583055, N0 := 121220445844938320935149750959610791345, pe := [(5, 1), (7, 1), (127, 1), (163, 1), (167307922798675455202508851828567, 1)], hprime := hprime_264, heq := rfl },
  { C := 125067215, D := 65691648, P := 129343988261, Q := 123126057600, lo := 1086986, hi := 2173968, k := 14882177886485, N0 := 261685617386142988481224324328979617515, pe := [(5, 1), (7, 1), (13, 1), (59, 1), (1093, 1), (256349, 1), (981707, 1), (35439106863563364613, 1)], hprime := hprime_265, heq := rfl },
  { C := 125067215, D := 65691648, P := 14236336069, Q := 13551955200, lo := 1087351, hi := 2174700, k := 1637466461365, N0 := 3170179262488200009154256943595170635, pe := [(5, 1), (7, 2), (19, 1), (83, 1), (805891, 1), (10181452450183710331192589, 1)], hprime := hprime_266, heq := rfl },
  { C := 125067215, D := 65691648, P := 190031282407, Q := 180895942080, lo := 1087723, hi := 2175443, k := 21849973509175, N0 := 564855752174641928271129102263272289225, pe := [(5, 2), (7, 1), (23, 1), (29, 1), (7075805245807, 1), (683908186312356407243, 1)], hprime := hprime_267, heq := rfl },
  { C := 125067215, D := 65691648, P := 67118480141, Q := 63891905280, lo := 1087752, hi := 2175501, k := 7717138525565, N0 := 70464696316091865756264913704125141635, pe := [(5, 1), (7, 1), (149, 1), (150090407, 1), (90025250093853455011476827, 1)], hprime := hprime_268, heq := rfl },
  { C := 125067215, D := 65691648, P := 129337140769, Q := 123119539200, lo := 1087814, hi := 2175626, k := 14870055414865, N0 := 261657910577012129999832916259829257135, pe := [(5, 1), (7, 1), (847321, 1), (8823032005816386672139363484941, 1)], hprime := hprime_269, heq := rfl },
  { C := 125067215, D := 65691648, P := 10572102847, Q := 10063872000, lo := 1089045, hi := 2178087, k := 1214114250895, N0 := 1748276482890837986010789945939509105, pe := [(5, 1), (7, 3), (13, 1), (79, 1), (163, 1), (5669, 1), (124349, 1), (8638516939549348387, 1)], hprime := hprime_270, heq := rfl },
  { C := 125067215, D := 65691648, P := 22697300987, Q := 21606177600, lo := 1089881, hi := 2179759, k := 2604588528395, N0 := 8058158217952670197404726676365839605, pe := [(5, 1), (7, 1), (97, 1), (12899, 1), (184009382923078719266971219501, 1)], hprime := hprime_271, heq := rfl },
  { C := 125067215, D := 65691648, P := 189990366703, Q := 180856992960, lo := 1090014, hi := 2180024, k := 21799360654015, N0 := 564612538677952478700086548181113509185, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (466777, 1), (138443444281, 1), (137387019839647379, 1)], hprime := hprime_272, heq := rfl },
  { C := 125067215, D := 65691648, P := 129316598293, Q := 123099984000, lo := 1090308, hi := 2180613, k := 14833688000005, N0 := 261574798950728941033016803002671679995, pe := [(5, 1), (7, 1), (491, 1), (1423, 1), (10696494289060490333196280279349, 1)], hprime := hprime_273, heq := rfl },
  { C := 125067215, D := 65691648, P := 189983547419, Q := 180850501440, lo := 1090396, hi := 2180790, k := 21790925178155, N0 := 564572008186918288956107663302542572245, pe := [(5, 1), (7, 1), (23, 2), (41, 1), (307, 1), (587, 1), (1511, 1), (2731308948619082839989337, 1)], hprime := hprime_274, heq := rfl },
  { C := 125067215, D := 65691648, P := 129313174547, Q := 123096724800, lo := 1090725, hi := 2181447, k := 14827626764195, N0 := 261560948296510195066495508640063219805, pe := [(5, 1), (7, 1), (127, 1), (3433, 1), (178093, 1), (96245511470423522091005021, 1)], hprime := hprime_275, heq := rfl },
  { C := 125067215, D := 65691648, P := 1875273539, Q := 1785123840, lo := 1090957, hi := 2181911, k := 214981452755, N0 := 55006828700003761158464692685593645, pe := [(5, 1), (23, 1), (478320249565250097030127762483423, 1)], hprime := hprime_276, heq := rfl },
  { C := 125067215, D := 65691648, P := 189969908851, Q := 180837518400, lo := 1091163, hi := 2182323, k := 21774054226435, N0 := 564490951569204811054888357089791149565, pe := [(5, 1), (7, 1), (23, 1), (220361, 1), (3182191929325709278994162949553, 1)], hprime := hprime_277, heq := rfl },
  { C := 125067215, D := 65691648, P := 84456939883, Q := 80396789760, lo := 10913122, hi := 21826241, k := 967898613115, N0 := 111572632772999638072300804776279358085, pe := [(5, 1), (7, 1), (3391, 1), (20719, 1), (45372536291138491023701960839, 1)], hprime := hprime_278, heq := rfl },
  { C := 125067215, D := 65691648, P := 189963089567, Q := 180831026880, lo := 1091547, hi := 2183090, k := 21765618750575, N0 := 564450425442525522897647935755610663825, pe := [(5, 2), (7, 1), (23, 1), (653, 1), (291257, 1), (737344367132874609059042213, 1)], hprime := hprime_279, heq := rfl },
  { C := 125067215, D := 65691648, P := 6761867863, Q := 6436805760, lo := 1091723, hi := 2183443, k := 774637173415, N0 := 715188817701902686447703978880189785, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (1373, 1), (3457, 1), (537913, 1), (6565487948615693453, 1)], hprime := hprime_280, heq := rfl },
  { C := 125067215, D := 65691648, P := 129302903309, Q := 123086947200, lo := 1091977, hi := 2183952, k := 14809443056765, N0 := 261519398534131303786271153289811215235, pe := [(5, 1), (7, 1), (23, 1), (24410558075023199, 1), (13308537111538886873, 1)], hprime := hprime_281, heq := rfl },
  { C := 125067215, D := 65691648, P := 67108081967, Q := 63882006720, lo := 1092507, hi := 2185010, k := 7682363337215, N0 := 70442864568009291263250003491817936385, pe := [(5, 1), (7, 1), (19, 1), (2897, 1), (36565108612751740204800923689177, 1)], hprime := hprime_282, heq := rfl },
  { C := 125067215, D := 65691648, P := 43807431253, Q := 41701484160, lo := 1092735, hi := 2185467, k := 5013915920965, N0 := 30018081457144866698528995327928866235, pe := [(5, 1), (7, 1), (17, 1), (74439146279317, 1), (677742284704969170389, 1)], hprime := hprime_283, heq := rfl },
  { C := 125067215, D := 65691648, P := 9682961923, Q := 9217474560, lo := 1093150, hi := 2186297, k := 1107828295315, N0 := 1466573399407918698239792184497387885, pe := [(5, 1), (7, 1), (19, 1), (97, 1), (24179, 1), (5589403093, 1), (168231244551623291, 1)], hprime := hprime_284, heq := rfl },
  { C := 125067215, D := 65691648, P := 129292632071, Q := 123077169600, lo := 1093233, hi := 2186463, k := 14791259349335, N0 := 261477852072168432435056089545919274665, pe := [(5, 1), (7, 1), (7470795773490526641001602558454836419, 1)], hprime := hprime_285, heq := rfl },
  { C := 125067215, D := 65691648, P := 189932402789, Q := 180801815040, lo := 1093277, hi := 2186551, k := 21727659109205, N0 := 564268075875432695235362201872409089195, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (13633, 1), (7245526733, 1), (244697878513586206279, 1)], hprime := hprime_286, heq := rfl },
  { C := 125067215, D := 65691648, P := 34166698469, Q := 32524208640, lo := 1093531, hi := 2187059, k := 3907652283605, N0 := 18259689369431935147007784937872298795, pe := [(5, 1), (7, 1), (20356631, 1), (28206221, 1), (908603764983319397387, 1)], hprime := hprime_287, heq := rfl },
  { C := 125067215, D := 65691648, P := 31901871097, Q := 30368257920, lo := 1093743, hi := 2187483, k := 3647916919465, N0 := 15919142377284761186715692505157154135, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (977, 1), (211028998532563, 1), (7378086331988989, 1)], hprime := hprime_288, heq := rfl },
  { C := 125067215, D := 65691648, P := 129282360833, Q := 123067392000, lo := 1094492, hi := 2188980, k := 14773075641905, N0 := 261436308910621581012850317408387398095, pe := [(5, 1), (7, 1), (5059391653818157, 1), (1476384778470488755481, 1)], hprime := hprime_289, heq := rfl },
  { C := 125067215, D := 65691648, P := 6982063553, Q := 6646416000, lo := 1095451, hi := 2190899, k := 797140421105, N0 := 762526514921997265737093471050298895, pe := [(5, 1), (7, 1), (101, 1), (599, 1), (4264264684249, 1), (84449008622379647, 1)], hprime := hprime_290, heq := rfl },
  { C := 125067215, D := 65691648, P := 7046289643, Q := 6707554560, lo := 1095470, hi := 2190937, k := 804459275515, N0 := 776619582339141034986595377750055685, pe := [(5, 1), (7, 2), (31, 1), (67404629, 1), (190292183, 1), (7972047686597989, 1)], hprime := hprime_291, heq := rfl },
  { C := 125067215, D := 65691648, P := 10257594143, Q := 9764482560, lo := 1096111, hi := 2192219, k := 1170401996015, N0 := 1645805000355701559639524151150695185, pe := [(5, 1), (7, 1), (23, 1), (1613, 1), (1267500471984767829428998202609, 1)], hprime := hprime_292, heq := rfl },
  { C := 125067215, D := 65691648, P := 129265242103, Q := 123051096000, lo := 1096596, hi := 2193190, k := 14742769462855, N0 := 261367077642301317373639122971078857145, pe := [(5, 1), (7, 1), (2333, 1), (113761, 1), (238500161, 1), (117973923007371808879, 1)], hprime := hprime_293, heq := rfl },
  { C := 125067215, D := 65691648, P := 189871029233, Q := 180743391360, lo := 1096756, hi := 2193509, k := 21651739826465, N0 := 563903465119433797042244620879912576735, pe := [(5, 1), (7, 1), (23, 1), (937, 1), (28885653509, 1), (96003815503, 1), (269586785873, 1)], hprime := hprime_294, heq := rfl },
  { C := 125067215, D := 65691648, P := 24245356027, Q := 23079813120, lo := 1097154, hi := 2194306, k := 2763789288715, N0 := 9194846545930498522854119029179824885, pe := [(5, 1), (7, 3), (13, 1), (43, 1), (337, 1), (465319, 1), (4951733, 1), (12351811267677779, 1)], hprime := hprime_295, heq := rfl },
  { C := 125067215, D := 65691648, P := 6473300539, Q := 6162105600, lo := 10976506, hi := 21953010, k := 73757328715, N0 := 655448447421553342125023369006447285, pe := [(5, 1), (7, 1), (17, 1), (1433, 1), (768732748974125319890719204591, 1)], hprime := hprime_296, heq := rfl },
  { C := 125067215, D := 65691648, P := 129251547119, Q := 123038059200, lo := 1098286, hi := 2196570, k := 14718524519615, N0 := 261311699228477146320288750633952152385, pe := [(5, 1), (7, 1), (191, 1), (39089259420864195410663986631855221, 1)], hprime := hprime_297, heq := rfl },
  { C := 125067215, D := 65691648, P := 6478377979, Q := 6166944000, lo := 1098746, hi := 2197490, k := 737416565515, N0 := 656477611936757258035333561576074485, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (398693, 1), (107654410662084726347317231, 1)], hprime := hprime_298, heq := rfl },
  { C := 125067215, D := 65691648, P := 12994660157, Q := 12369970032, lo := 1099214, hi := 2198426, k := 1478517932717, N0 := 2641296801363124758054114524585442643, pe := [(7, 1), (17, 1), (23, 1), (139, 1), (3673, 1), (22379011, 1), (1713872477, 1), (49281882071, 1)], hprime := hprime_299, heq := rfl },
  { C := 125067215, D := 65691648, P := 189826703887, Q := 180701196480, lo := 1099284, hi := 2198564, k := 21596909233375, N0 := 563640208413782870824531957179332533025, pe := [(5, 2), (7, 1), (23, 2), (6088471060370325366724622815871807, 1)], hprime := hprime_300, heq := rfl },
  { C := 125067215, D := 65691648, P := 189816474961, Q := 180691459200, lo := 1099869, hi := 2199735, k := 21584256019585, N0 := 563579465595034767947767500337210348415, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (331, 1), (5939, 1), (14866731917, 1), (1260807694010364629, 1)], hprime := hprime_301, heq := rfl },
  { C := 125067215, D := 65691648, P := 189809655677, Q := 180684967680, lo := 1100259, hi := 2200516, k := 21575820543725, N0 := 563538972201017241691065555585958246675, pe := [(5, 2), (7, 1), (23, 1), (67, 1), (82493474803, 1), (25331661191813360219747, 1)], hprime := hprime_302, heq := rfl },
  { C := 125067215, D := 65691648, P := 43800400409, Q := 41694791040, lo := 1100480, hi := 2200958, k := 4977827976905, N0 := 30008446573788838857271163299481053495, pe := [(5, 1), (7, 1), (49261, 1), (1600451, 1), (10875014980887355212168187, 1)], hprime := hprime_303, heq := rfl },
  { C := 125067215, D := 65691648, P := 67090751677, Q := 63865509120, lo := 1100527, hi := 2201051, k := 7624404689965, N0 := 70406485837956867669265644084161223635, pe := [(5, 1), (7, 1), (66499319, 1), (30250142577918458584629864119, 1)], hprime := hprime_304, heq := rfl },
  { C := 125067215, D := 65691648, P := 15109720693, Q := 14383353600, lo := 1100602, hi := 2201200, k := 1717000085605, N0 := 3571085312172727413312302688020586395, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (94385762182442907712760742381937, 1)], hprime := hprime_305, heq := rfl },
  { C := 125067215, D := 65691648, P := 173965049303, Q := 165601920960, lo := 11010836, hi := 22021668, k := 1975992383015, N0 := 473381200365938919404629511364276980185, pe := [(5, 1), (7, 1), (23, 1), (5415233, 1), (108592036682226990244307413349, 1)], hprime := hprime_306, heq := rfl },
  { C := 125067215, D := 65691648, P := 84453494981, Q := 80393510400, lo := 11013108, hi := 22026213, k := 959072130485, N0 := 111563531025603413540243803258337405515, pe := [(5, 1), (7, 1), (151, 1), (21109466608439624132496462300536879, 1)], hprime := hprime_307, heq := rfl },
  { C := 125067215, D := 65691648, P := 189785788183, Q := 180662247360, lo := 1101628, hi := 2203254, k := 21546296378215, N0 := 563397256778387516457797215760600824985, pe := [(5, 1), (7, 1), (23, 1), (587, 1), (357958631, 1), (4940786689, 1), (674142649673369, 1)], hprime := hprime_308, heq := rfl },
  { C := 125067215, D := 65691648, P := 17491408807, Q := 16650547200, lo := 1101834, hi := 2203665, k := 1985421608695, N0 := 4785605917063316036140909998956247305, pe := [(5, 1), (7, 1), (27631, 1), (65581, 1), (525622157, 1), (143555748090152549, 1)], hprime := hprime_309, heq := rfl },
  { C := 125067215, D := 65691648, P := 67087285619, Q := 63862209600, lo := 1102146, hi := 2204289, k := 7612812960515, N0 := 70399211219459163034624845844558175485, pe := [(5, 1), (7, 1), (89, 1), (18204253933, 1), (1241471795020472382490483, 1)], hprime := hprime_310, heq := rfl },
  { C := 125067215, D := 65691648, P := 189775559257, Q := 180652510080, lo := 1102216, hi := 2204430, k := 21533643164425, N0 := 563336527052704118341248149551649993975, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (1483, 1), (5551520590343750850560382417629, 1)], hprime := hprime_311, heq := rfl },
  { C := 125067215, D := 65691648, P := 129210462167, Q := 122998948800, lo := 1103390, hi := 2206777, k := 14645789689895, N0 := 261145599191442179069670077423746054105, pe := [(5, 1), (7, 1), (13, 2), (577, 1), (787, 1), (3063921799, 1), (31732167679480574687, 1)], hprime := hprime_312, heq := rfl },
  { C := 125067215, D := 65691648, P := 6753100201, Q := 6428459520, lo := 1103775, hi := 2207548, k := 765185167705, N0 := 713335337930365322132093233332285095, pe := [(5, 1), (7, 1), (23, 1), (644107, 1), (1375751008096298266812394097, 1)], hprime := hprime_313, heq := rfl },
  { C := 125067215, D := 65691648, P := 189748282121, Q := 180626544000, lo := 1103787, hi := 2207572, k := 21499901260985, N0 := 563174597120183029181825005990546099015, pe := [(5, 1), (7, 1), (23, 2), (52808029, 1), (575995887176882286330374369, 1)], hprime := hprime_314, heq := rfl },
  { C := 125067215, D := 65691648, P := 87967295021, Q := 83738457600, lo := 1104371, hi := 2208739, k := 9962084413085, N0 := 121040254116184584023572552580769730915, pe := [(5, 1), (7, 2), (101, 1), (9002830259, 1), (543329526341007867871913, 1)], hprime := hprime_315, heq := rfl },
  { C := 125067215, D := 65691648, P := 43796884987, Q := 41691444480, lo := 1104395, hi := 2208787, k := 4959784004875, N0 := 30003629712048026599600931370572321525, pe := [(5, 2), (7, 1), (2015863, 1), (2370889, 1), (35872654349462641607189, 1)], hprime := hprime_316, heq := rfl },
  { C := 125067215, D := 65691648, P := 10567020241, Q := 10059033600, lo := 1104498, hi := 2208993, k := 1196552246785, N0 := 1746595874344434506020904263094217215, pe := [(5, 1), (7, 1), (37181, 1), (1342156995965246847292130207129, 1)], hprime := hprime_317, heq := rfl },
  { C := 125067215, D := 65691648, P := 15108445019, Q := 14382139200, lo := 1104936, hi := 2209870, k := 1710119851115, N0 := 3570482330209005125698053014004820885, pe := [(5, 1), (13, 1), (23, 1), (6793, 1), (40463239, 1), (8688872744703084620749, 1)], hprime := hprime_318, heq := rfl },
  { C := 125067215, D := 65691648, P := 67080353503, Q := 63855610560, lo := 1105398, hi := 2210794, k := 7589629501615, N0 := 70384663109976533849499323007280373585, pe := [(5, 1), (7, 1), (79, 1), (3163, 1), (534923, 1), (681179, 1), (7596397, 1), (2907525503347, 1)], hprime := hprime_319, heq := rfl },
  { C := 125067215, D := 65691648, P := 51301066279, Q := 48834878400, lo := 1106622, hi := 2213241, k := 5797906263415, N0 := 41166138835407718424966014412060840585, pe := [(5, 1), (7, 1), (431, 1), (5347, 1), (90198421609, 1), (5658296458150234487, 1)], hprime := hprime_320, heq := rfl },
  { C := 125067215, D := 65691648, P := 189697137491, Q := 180577857600, lo := 1106747, hi := 2213490, k := 21436635192035, N0 := 562871041234307697317272025264089031965, pe := [(5, 1), (7, 1), (23, 1), (397, 1), (1761256132904572171150936449658429, 1)], hprime := hprime_321, heq := rfl },
  { C := 125067215, D := 65691648, P := 189693727849, Q := 180574611840, lo := 1106945, hi := 2213886, k := 21432417454105, N0 := 562850807084819276250794135578585528295, pe := [(5, 1), (7, 1), (23, 1), (283, 1), (2470648583652609688786050679624193, 1)], hprime := hprime_322, heq := rfl },
  { C := 125067215, D := 65691648, P := 42925060331, Q := 40861497600, lo := 11071874, hi := 22143745, k := 484878941435, N0 := 28820985427685617038936625128756642565, pe := [(5, 1), (7, 1), (37, 1), (5197, 1), (78774738389, 1), (54362493787129565179, 1)], hprime := hprime_323, heq := rfl },
  { C := 125067215, D := 65691648, P := 189683498923, Q := 180564874560, lo := 1107539, hi := 2215075, k := 21419764240315, N0 := 562790106818531463844729698294270242885, pe := [(5, 1), (7, 1), (23, 1), (7229, 1), (96710215121896272491960813166133, 1)], hprime := hprime_324, heq := rfl },
  { C := 125067215, D := 65691648, P := 189666450713, Q := 180548645760, lo := 1108531, hi := 2217058, k := 21398675550665, N0 := 562688946981976612479186408727728852535, pe := [(5, 1), (7, 1), (23, 1), (89231, 1), (7833516162801630752078771731877, 1)], hprime := hprime_325, heq := rfl },
  { C := 125067215, D := 65691648, P := 20202310439, Q := 19231128000, lo := 1108536, hi := 2217070, k := 2279266730615, N0 := 6383949321547449250130241555736149385, pe := [(5, 1), (7, 1), (23, 1), (137, 1), (18793781394809, 1), (3080057415581142229, 1)], hprime := hprime_326, heq := rfl },
  { C := 125067215, D := 65691648, P := 87950070511, Q := 83722060800, lo := 1109068, hi := 2218133, k := 9917951999935, N0 := 120992857515870306075543549691564032065, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (181, 1), (3331, 1), (28867, 1), (16252801, 1), (14360813811666557, 1)], hprime := hprime_327, heq := rfl },
  { C := 125067215, D := 65691648, P := 87946625609, Q := 83718781440, lo := 1110013, hi := 2220022, k := 9909125517305, N0 := 120983379309591127863688630526878937095, pe := [(5, 1), (7, 1), (15544433, 1), (222373371886516042410605649949, 1)], hprime := hprime_328, heq := rfl },
  { C := 125067215, D := 65691648, P := 18576362533, Q := 17683344000, lo := 1110462, hi := 2220921, k := 2092189168405, N0 := 5397699531227889589720770088516111595, pe := [(5, 1), (7, 1), (559049, 1), (132847661, 1), (2076523611768059168053, 1)], hprime := hprime_329, heq := rfl },
  { C := 125067215, D := 65691648, P := 189625535009, Q := 180509696640, lo := 1110919, hi := 2221835, k := 21348062695505, N0 := 562446200471261632689159453895348350895, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (67, 1), (421, 1), (443, 1), (415271, 1), (10357370839663087855093, 1)], hprime := hprime_330, heq := rfl },
  { C := 125067215, D := 65691648, P := 189622125367, Q := 180506450880, lo := 1111119, hi := 2222234, k := 21343844957575, N0 := 562425973959394289399473875412528136825, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (1221999967751, 1), (6018311866644581699597, 1)], hprime := hprime_331, heq := rfl },
  { C := 125067215, D := 65691648, P := 67066489271, Q := 63842412480, lo := 1111963, hi := 2223923, k := 7543262583815, N0 := 70355571401062395815872571900437947385, pe := [(5, 1), (7, 1), (83, 1), (467, 1), (1889, 1), (27453866616480106329428108059, 1)], hprime := hprime_332, heq := rfl },
  { C := 125067215, D := 65691648, P := 189605077157, Q := 180490222080, lo := 1112118, hi := 2224232, k := 21322756267925, N0 := 562324846855501199934469062428915130475, pe := [(5, 2), (7, 1), (23, 1), (173, 1), (229, 1), (111659, 1), (298687, 1), (105737673006177184439, 1)], hprime := hprime_333, heq := rfl },
  { C := 125067215, D := 65691648, P := 129138563501, Q := 122930505600, lo := 1112444, hi := 2224885, k := 14518503737885, N0 := 260855051192647753647945126150747846115, pe := [(5, 1), (7, 1), (381726677, 1), (19524444875638279468887040957, 1)], hprime := hprime_334, heq := rfl },
  { C := 125067215, D := 65691648, P := 189594848231, Q := 180480484800, lo := 1112718, hi := 2225433, k := 21310103054135, N0 := 562264174957520247842204638183137777865, pe := [(5, 1), (7, 1), (23, 1), (6581, 1), (184388573, 1), (575597154847225854567061, 1)], hprime := hprime_335, heq := rfl },
  { C := 125067215, D := 65691648, P := 129128292263, Q := 122920728000, lo := 1113750, hi := 2227498, k := 14500320030455, N0 := 260813557537341201160878728108616929545, pe := [(5, 1), (7, 1), (19, 1), (21622241629, 1), (18138768640712651794172837, 1)], hprime := hprime_336, heq := rfl },
  { C := 125067215, D := 65691648, P := 189560751811, Q := 180448027200, lo := 1114724, hi := 2229445, k := 21267925674835, N0 := 562061958937839457796156568229328213165, pe := [(5, 1), (7, 1), (23, 1), (42504388444103, 1), (16426859417247947686351, 1)], hprime := hprime_337, heq := rfl },
  { C := 125067215, D := 65691648, P := 189553932527, Q := 180441535680, lo := 1115126, hi := 2230249, k := 21259490198975, N0 := 562021520098258201373685417782956751425, pe := [(5, 2), (7, 1), (23, 1), (107621, 1), (435604307, 1), (2978501836789944183671, 1)], hprime := hprime_338, heq := rfl },
  { C := 125067215, D := 65691648, P := 173944591451, Q := 165582446400, lo := 11152368, hi := 22304734, k := 1950685955435, N0 := 473269869491209980594820649590514940565, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (1319, 1), (57179, 1), (382103, 1), (5302655509, 1), (202490271341, 1)], hprime := hprime_339, heq := rfl },
  { C := 125067215, D := 65691648, P := 7905675517, Q := 7525627200, lo := 1115460, hi := 2230917, k := 886398376045, N0 := 977609284771177100824412913705559955, pe := [(5, 1), (7, 1), (13, 2), (1256237471869763, 1), (131564531925639779, 1)], hprime := hprime_340, heq := rfl },
  { C := 125067215, D := 65691648, P := 87925956197, Q := 83699105280, lo := 1115715, hi := 2231426, k := 9856166621525, N0 := 120926517868401800236815285430860680875, pe := [(5, 3), (7, 1), (1303453, 1), (108273479, 1), (1037509241, 1), (943852331963, 1)], hprime := hprime_341, heq := rfl },
  { C := 125067215, D := 65691648, P := 12989829967, Q := 12365371872, lo := 1116173, hi := 2232343, k := 1455512818207, N0 := 2639333559359194032583992344405405153, pe := [(7, 1), (17, 1), (23, 1), (31907, 1), (30222717392068053834891984667, 1)], hprime := hprime_342, heq := rfl },
  { C := 125067215, D := 65691648, P := 10563067103, Q := 10055270400, lo := 1116834, hi := 2233665, k := 1182892910255, N0 := 1745289293097577014220531213171857745, pe := [(5, 1), (7, 1), (46414764107, 1), (435723366443, 1), (2465655414707, 1)], hprime := hprime_343, heq := rfl },
  { C := 125067215, D := 65691648, P := 67056091097, Q := 63832513920, lo := 1116940, hi := 2233877, k := 7508487395465, N0 := 70333756565671522585198766317055158135, pe := [(5, 1), (7, 1), (17, 1), (29, 1), (404775544167769, 1), (10070118589751593433, 1)], hprime := hprime_344, heq := rfl },
  { C := 125067215, D := 65691648, P := 6759919619, Q := 6434951040, lo := 1117041, hi := 2234079, k := 756861636755, N0 := 714776738733968179789435225611169645, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (211, 1), (1201, 1), (10861, 1), (64567, 1), (70373685703871087, 1)], hprime := hprime_345, heq := rfl },
  { C := 125067215, D := 65691648, P := 87919066393, Q := 83692546560, lo := 1117629, hi := 2235255, k := 9838513656265, N0 := 120907567024761830701859854167270714935, pe := [(5, 1), (7, 2), (205365229489631699, 1), (2403037139231847737, 1)], hprime := hprime_346, heq := rfl },
  { C := 125067215, D := 65691648, P := 11552055737, Q := 10996715520, lo := 1118566, hi := 2237129, k := 1291640591465, N0 := 2087401050453233640260324002937482135, pe := [(5, 1), (7, 1), (883, 1), (1306387, 1), (51701756712155326447459541, 1)], hprime := hprime_347, heq := rfl },
  { C := 125067215, D := 65691648, P := 189489149329, Q := 180379866240, lo := 1118963, hi := 2237923, k := 21179353178305, N0 := 561637423679636504239736444967919116095, pe := [(5, 1), (7, 1), (23, 1), (37, 2), (59, 1), (44389, 1), (277331, 1), (2922754453, 1), (240070384787, 1)], hprime := hprime_348, heq := rfl },
  { C := 125067215, D := 65691648, P := 129087207311, Q := 122881617600, lo := 1119009, hi := 2238015, k := 14427585200735, N0 := 260647615920275190502706052003693903265, pe := [(5, 1), (7, 1), (37, 1), (75989, 1), (168555727, 1), (8272724633, 1), (1899508220933, 1)], hprime := hprime_349, heq := rfl },
  { C := 125067215, D := 65691648, P := 189478920403, Q := 180370128960, lo := 1119571, hi := 2239140, k := 21166699964515, N0 := 561576788878672215634748960849460598685, pe := [(5, 1), (7, 1), (23, 1), (854951112370637, 1), (815965857892559215741, 1)], hprime := hprime_350, heq := rfl },
  { C := 125067215, D := 65691648, P := 12988863929, Q := 12364452240, lo := 1119629, hi := 2239255, k := 1450911795305, N0 := 2638940998546116957733320046919219095, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (1694556547, 1), (113796475913255228002121, 1)], hprime := hprime_351, heq := rfl },
  { C := 125067215, D := 65691648, P := 129080359819, Q := 122875099200, lo := 1119891, hi := 2239778, k := 14415462729115, N0 := 260619964118077997504802837373877942885, pe := [(5, 1), (7, 1), (80527, 1), (2836793, 1), (436197803, 1), (74728625788785667, 1)], hprime := hprime_352, heq := rfl },
  { C := 125067215, D := 65691648, P := 129076936073, Q := 122871840000, lo := 1120332, hi := 2240661, k := 14409401493305, N0 := 260606138767048737660686111993363306695, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (487, 1), (20365193, 1), (1571323253, 1), (1185573606232733, 1)], hprime := hprime_353, heq := rfl },
  { C := 125067215, D := 65691648, P := 189451643267, Q := 180344162880, lo := 1121198, hi := 2242392, k := 21132958061075, N0 := 561415112078735418506156702863002873325, pe := [(5, 2), (7, 1), (23, 1), (79, 1), (14669, 1), (120362337714933414851822080903, 1)], hprime := hprime_354, heq := rfl },
  { C := 125067215, D := 65691648, P := 15016791487, Q := 14294891520, lo := 1121699, hi := 2243394, k := 1674345251215, N0 := 3527293891745898767948535705706102385, pe := [(5, 1), (7, 1), (13, 1), (54287, 1), (112603, 1), (2987985983, 1), (424429820755669, 1)], hprime := hprime_355, heq := rfl },
  { C := 125067215, D := 65691648, P := 189441414341, Q := 180334425600, lo := 1121809, hi := 2243614, k := 21120304847285, N0 := 561354489279747109264699993491618096715, pe := [(5, 1), (7, 1), (23, 1), (311, 1), (1230541323902927, 1), (1822152528570725479, 1)], hprime := hprime_356, heq := rfl },
  { C := 125067215, D := 65691648, P := 189438004699, Q := 180331179840, lo := 1122013, hi := 2244022, k := 21116087109355, N0 := 561334282407476823115337500958554913045, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (22453, 1), (366479, 1), (18157093781, 1), (160937733813763, 1)], hprime := hprime_357, heq := rfl },
  { C := 125067215, D := 65691648, P := 129059817343, Q := 122855544000, lo := 1122544, hi := 2245086, k := 14379095314255, N0 := 260537017512595804988451304434723565745, pe := [(5, 1), (7, 1), (367644787, 1), (20247573335166495524966859961, 1)], hprime := hprime_358, heq := rfl },
  { C := 125067215, D := 65691648, P := 129056393597, Q := 122852284800, lo := 1122988, hi := 2245973, k := 14373034078445, N0 := 260523194361843891763674106791782305555, pe := [(5, 1), (7, 1), (367, 1), (20282070405748843266926750236806719, 1)], hprime := hprime_359, heq := rfl },
  { C := 125067215, D := 65691648, P := 189420956489, Q := 180314951040, lo := 1123033, hi := 2246063, k := 21094998419705, N0 := 561233253501569019351948117723727058695, pe := [(5, 1), (7, 1), (23, 1), (2427137, 1), (4206411247, 1), (68287544139676375541, 1)], hprime := hprime_360, heq := rfl },
  { C := 125067215, D := 65691648, P := 87898396981, Q := 83672870400, lo := 1123413, hi := 2246824, k := 9785554760485, N0 := 120850723404111341119000611681749175515, pe := [(5, 1), (7, 1), (29, 1), (139, 1), (2351441, 1), (364279159255954002870511399, 1)], hprime := hprime_361, heq := rfl },
  { C := 125067215, D := 65691648, P := 189410727563, Q := 180305213760, lo := 1123647, hi := 2247290, k := 21082345205915, N0 := 561172640522379238680652951327220797285, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (2909, 1), (4521484204609868529186672487681, 1)], hprime := hprime_362, heq := rfl },
  { C := 125067215, D := 65691648, P := 43779307877, Q := 41674711680, lo := 1124405, hi := 2248807, k := 4869564144725, N0 := 29979551202715981940836612579180405675, pe := [(5, 2), (7, 1), (443987, 1), (385848507182365789227890682503, 1)], hprime := hprime_363, heq := rfl },
  { C := 125067215, D := 65691648, P := 172522770737, Q := 164228964480, lo := 112444778, hi := 224889552, k := 191889238625, N0 := 465564450069442307745784883754723087775, pe := [(5, 2), (7, 1), (23, 1), (194768410037947, 1), (593875497212924213333, 1)], hprime := hprime_364, heq := rfl },
  { C := 125067215, D := 65691648, P := 189390269711, Q := 180285739200, lo := 1124875, hi := 2249748, k := 21057038778335, N0 := 561051424383798205908224161509086789665, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (199, 1), (5181541, 1), (207740012251, 1), (55147091076263, 1)], hprime := hprime_365, heq := rfl },
  { C := 125067215, D := 65691648, P := 173930952883, Q := 165569463360, lo := 11248782, hi := 22497560, k := 1933815003715, N0 := 473195656181982190699512180981990999485, pe := [(5, 1), (7, 1), (23, 1), (98519, 1), (177319, 1), (6698491, 1), (1092317041, 1), (4598793547, 1)], hprime := hprime_366, heq := rfl },
  { C := 125067215, D := 65691648, P := 24238071311, Q := 23072878080, lo := 1125022, hi := 2250041, k := 2694518382815, N0 := 9189321834464731622234439872421060385, pe := [(5, 1), (7, 1), (43, 1), (6105861684029722008129195928518977, 1)], hprime := hprime_367, heq := rfl },
  { C := 125067215, D := 65691648, P := 129035851121, Q := 122832729600, lo := 1125657, hi := 2251312, k := 14336666663585, N0 := 260440263158303125582699268015641560415, pe := [(5, 1), (7, 1), (45501631783, 1), (163535901557087194403913443, 1)], hprime := hprime_368, heq := rfl },
  { C := 125067215, D := 65691648, P := 15102066649, Q := 14376067200, lo := 1127144, hi := 2254285, k := 1675718678665, N0 := 3567468184061482306882886015553513335, pe := [(5, 1), (23, 1), (584990881, 1), (418042864919, 1), (126850550606011, 1)], hprime := hprime_369, heq := rfl },
  { C := 125067215, D := 65691648, P := 10559678699, Q := 10052044800, lo := 1127637, hi := 2255271, k := 1171184907515, N0 := 1744169755432653867310901636440820485, pe := [(5, 1), (7, 1), (18797, 1), (69623, 1), (38078464987185940812287141, 1)], hprime := hprime_370, heq := rfl },
  { C := 125067215, D := 65691648, P := 129018732391, Q := 122816433600, lo := 1127892, hi := 2255782, k := 14306360484535, N0 := 260371163906623659103859737832735579465, pe := [(5, 1), (7, 1), (59, 1), (273979, 1), (460209471183509538528831304859, 1)], hprime := hprime_371, heq := rfl },
  { C := 125067215, D := 65691648, P := 189325486513, Q := 180224069760, lo := 1128786, hi := 2257570, k := 20976901757665, N0 := 560667659656149029366398418067723445535, pe := [(5, 1), (7, 1), (23, 1), (359, 1), (1439, 1), (1348200186972629246650591334987, 1)], hprime := hprime_372, heq := rfl },
  { C := 125067215, D := 65691648, P := 189318667229, Q := 180217578240, lo := 1129200, hi := 2258397, k := 20968466281805, N0 := 560627271006649141191419598381842172595, pe := [(5, 1), (7, 1), (23, 1), (696431392554843653653937389294213879, 1)], hprime := hprime_373, heq := rfl },
  { C := 125067215, D := 65691648, P := 10253592871, Q := 9760665600, lo := 11292409, hi := 22584815, k := 113561993335, N0 := 1644519908173890933294587084222070665, pe := [(5, 1), (7, 1), (17, 1), (59, 1), (557, 1), (84103672985858578831067049389, 1)], hprime := hprime_374, heq := rfl },
  { C := 125067215, D := 65691648, P := 173924133599, Q := 165562971840, lo := 11297622, hi := 22595241, k := 1925379527855, N0 := 473158551709545746545227178449924254545, pe := [(5, 1), (7, 1), (23, 1), (7372568654953, 1), (79724533728427964165173, 1)], hprime := hprime_375, heq := rfl },
  { C := 125067215, D := 65691648, P := 189308438303, Q := 180207840960, lo := 1129821, hi := 2259638, k := 20955813068015, N0 := 560566690760121122420662908568264295185, pe := [(5, 1), (7, 1), (23, 1), (696356137590212574435606097600328317, 1)], hprime := hprime_376, heq := rfl },
  { C := 125067215, D := 65691648, P := 51273112151, Q := 48808267200, lo := 1129838, hi := 2259673, k := 5675676461735, N0 := 41121287152755827037342106673089746265, pe := [(5, 1), (7, 1), (239, 1), (3119308042817159, 1), (1575950200856685179, 1)], hprime := hprime_377, heq := rfl },
  { C := 125067215, D := 65691648, P := 6758945497, Q := 6434023680, lo := 1130151, hi := 2260300, k := 747973868425, N0 := 714570743781426444399855432972665975, pe := [(5, 2), (7, 2), (23, 1), (53, 1), (131, 1), (3652869365755332051163507399, 1)], hprime := hprime_378, heq := rfl },
  { C := 125067215, D := 65691648, P := 67028362633, Q := 63806117760, lo := 1130440, hi := 2260876, k := 7415753559865, N0 := 70275600208149968537691031509649371335, pe := [(5, 1), (7, 2), (286839184523061096072208291876119883, 1)], hprime := hprime_379, heq := rfl },
  { C := 125067215, D := 65691648, P := 128994766169, Q := 122793619200, lo := 1131037, hi := 2262071, k := 14263931833865, N0 := 260274440356213832368861089739680838135, pe := [(5, 1), (7, 1), (61, 1), (6912602069, 1), (2633189307367, 1), (6697458050587, 1)], hprime := hprime_380, heq := rfl },
  { C := 125067215, D := 65691648, P := 189287980451, Q := 180188366400, lo := 1131064, hi := 2262126, k := 20930506640435, N0 := 560445540086863613449311071915987055565, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (45061, 1), (261869367986468777316916348367, 1)], hprime := hprime_381, heq := rfl },
  { C := 125067215, D := 65691648, P := 929803663, Q := 885104640, lo := 11312186, hi := 22624369, k := 10279884895, N0 := 13522889587039077414346188386559905, pe := [(5, 1), (7, 1), (5419018509227, 1), (71298570628155320129, 1)], hprime := hprime_382, heq := rfl },
  { C := 125067215, D := 65691648, P := 189284570809, Q := 180185120640, lo := 1131272, hi := 2262541, k := 20926288902505, N0 := 560425349580924208250217817674388063895, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (463, 1), (2500031371, 1), (14669374127232173619223, 1)], hprime := hprime_383, heq := rfl },
  { C := 125067215, D := 65691648, P := 24514686011, Q := 23336174400, lo := 1132364972, hi := 2264729940, k := 2707593035, N0 := 9400254867336234245811293908152182965, pe := [(5, 1), (7, 1), (811, 1), (238943, 1), (1385978259766780086544386763, 1)], hprime := hprime_384, heq := rfl },
  { C := 125067215, D := 65691648, P := 128984494931, Q := 122783841600, lo := 1132391, hi := 2264778, k := 14245748126435, N0 := 260232992906731558887924774186590817565, pe := [(5, 1), (7, 1), (85742177, 1), (128377321, 1), (1206549151, 1), (559843292377, 1)], hprime := hprime_385, heq := rfl },
  { C := 125067215, D := 65691648, P := 128967376201, Q := 122767545600, lo := 1134654, hi := 2269306, k := 14215441947385, N0 := 260163921158518925150829340723352036615, pe := [(5, 1), (7, 1), (43, 1), (172866392796358089801215508786280423, 1)], hprime := hprime_386, heq := rfl },
  { C := 125067215, D := 65691648, P := 121695339697, Q := 115845004800, lo := 11346622, hi := 22693242, k := 1341377086945, N0 := 231651379631150719204945138527516097055, pe := [(5, 1), (7, 1), (819335581, 1), (8078021997441249000265780633, 1)], hprime := hprime_387, heq := rfl },
  { C := 125067215, D := 65691648, P := 24809145797, Q := 23616499200, lo := 1135100, hi := 2270196, k := 2733517617845, N0 := 9627443164453966316849925722330318155, pe := [(5, 1), (7, 1), (275069804698684751909997877780866233, 1)], hprime := hprime_388, heq := rfl },
  { C := 125067215, D := 65691648, P := 189216377969, Q := 180120205440, lo := 1135441, hi := 2270880, k := 20841934143905, N0 := 560021615838346882036275844869241126495, pe := [(5, 1), (7, 1), (23, 1), (463, 1), (1502546492194698045520775511769693, 1)], hprime := hprime_389, heq := rfl },
  { C := 125067215, D := 65691648, P := 67017964459, Q := 63796219200, lo := 1135589, hi := 2271176, k := 7380978371515, N0 := 70253797775399676232734035987477820485, pe := [(5, 1), (7, 1), (33785371121, 1), (59411848927826946185323751, 1)], hprime := hprime_390, heq := rfl },
  { C := 125067215, D := 65691648, P := 18572621447, Q := 17679782400, lo := 1136053, hi := 2272102, k := 2044649230295, N0 := 5395525559727038152683110286827761705, pe := [(5, 1), (7, 1), (17, 1), (382601, 1), (54325949, 1), (436278052780156023511, 1)], hprime := hprime_391, heq := rfl },
  { C := 125067215, D := 65691648, P := 128953681217, Q := 122754508800, lo := 1136472, hi := 2272941, k := 14191197004145, N0 := 260108670360780858019171577165481139855, pe := [(5, 1), (7, 1), (2741, 1), (5273, 1), (514185680455126055295439448921, 1)], hprime := hprime_392, heq := rfl },
  { C := 125067215, D := 65691648, P := 189195920117, Q := 180100730880, lo := 1136699, hi := 2273395, k := 20816627716325, N0 := 559900524083880544485893266066234978075, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (325900973, 1), (1131892158797, 1), (22182237940459, 1)], hprime := hprime_393, heq := rfl },
  { C := 125067215, D := 65691648, P := 173913904673, Q := 165553234560, lo := 11371690, hi := 22743377, k := 1912726314065, N0 := 473102897728612893805511214367068169135, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (103450793, 1), (195897054373210781940047431, 1)], hprime := hprime_394, heq := rfl },
  { C := 125067215, D := 65691648, P := 12984033739, Q := 12359854080, lo := 1137245, hi := 2274486, k := 1427906680795, N0 := 2636978632419276934696719252237396005, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (192691167878646469469983138636273, 1)], hprime := hprime_395, heq := rfl },
  { C := 125067215, D := 65691648, P := 67014498401, Q := 63792919680, lo := 1137317, hi := 2274631, k := 7369386642065, N0 := 70246531049491432187185753241372833135, pe := [(5, 1), (7, 1), (233, 1), (95027, 1), (4892641801, 1), (18527229315672157271, 1)], hprime := hprime_396, heq := rfl },
  { C := 125067215, D := 65691648, P := 189182281549, Q := 180087747840, lo := 1137539, hi := 2275075, k := 20799756764605, N0 := 559819803521494488763535652771548297795, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (79, 1), (677145401514989069972283322674797, 1)], hprime := hprime_397, heq := rfl },
  { C := 125067215, D := 65691648, P := 128943409979, Q := 122744731200, lo := 1137840, hi := 2275676, k := 14173013296715, N0 := 260067236112962664254272428037831375285, pe := [(5, 1), (7, 1), (13, 1), (61, 1), (2898541, 1), (17338403, 1), (10197486641, 1), (18283642649, 1)], hprime := hprime_398, heq := rfl },
  { C := 125067215, D := 65691648, P := 87846723451, Q := 83623680000, lo := 1138152, hi := 2276301, k := 9653157521035, N0 := 120708672826128179493773779658637678965, pe := [(5, 1), (7, 2), (17, 1), (193, 1), (2066907890221, 1), (72651575557175726357, 1)], hprime := hprime_399, heq := rfl }]
