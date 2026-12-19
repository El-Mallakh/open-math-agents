-- fac_part_35.lean (t387): gap-table entries 14000..14242 (243 entries).
-- hprime_14000.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_14000 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (503210744347, 1), (51433210557761968223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP15.primeP503210744347
  · exact FacP22.primeP51433210557761968223

private theorem hprime_14001 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (2166513967, 1), (6771593700999560080631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP12.primeP2166513967
  · exact FacP24.primeP6771593700999560080631

private theorem hprime_14002 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (101, 1), (127, 1), (6779, 1), (36011, 1), (1175721193, 1), (646660690189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP0.primeP127
  · exact FacP0.primeP6779
  · exact FacP2.primeP36011
  · exact FacP11.primeP1175721193
  · exact FacP15.primeP646660690189

private theorem hprime_14003 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (149, 1), (315432667377089296146995132609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP28.primeP315432667377089296146995132609

private theorem hprime_14004 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2302932129773376763968701819868539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2302932129773376763968701819868539

private theorem hprime_14005 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (353, 1), (16189, 1), (953111819674792396650253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP1.primeP16189
  · exact FacP25.primeP953111819674792396650253

private theorem hprime_14006 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (61, 1), (16189, 1), (124793399, 1), (205277193194257799, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP1.primeP16189
  · exact FacP10.primeP124793399
  · exact FacP20.primeP205277193194257799

private theorem hprime_14007 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (31189, 1), (19377850148299, 1), (3808979559495599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP31189
  · exact FacP17.primeP19377850148299
  · exact FacP19.primeP3808979559495599

private theorem hprime_14008 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4027501, 1), (18720342788731, 1), (30526678522789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4027501
  · exact FacP17.primeP18720342788731
  · exact FacP17.primeP30526678522789

private theorem hprime_14009 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1538248939, 1), (13980289201440890745793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP11.primeP1538248939
  · exact FacP24.primeP13980289201440890745793

private theorem hprime_14010 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17072627445113, 1), (134768001171284267903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP17072627445113
  · exact FacP23.primeP134768001171284267903

private theorem hprime_14011 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1485683, 1), (1548565108505432468333747173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1485683
  · exact FacP27.primeP1548565108505432468333747173

private theorem hprime_14012 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2300593348662907319160126407620939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2300593348662907319160126407620939

private theorem hprime_14013 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2300426338336043188773045052091939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2300426338336043188773045052091939

private theorem hprime_14014 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (223247, 1), (1471816666399378939026441121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP223247
  · exact FacP27.primeP1471816666399378939026441121

private theorem hprime_14015 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2879, 1), (285916032789251, 1), (2794096800105241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2879
  · exact FacP18.primeP285916032789251
  · exact FacP19.primeP2794096800105241

private theorem hprime_14016 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (1657, 1), (63331, 1), (184975353113, 1), (2235432190403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1657
  · exact FacP2.primeP63331
  · exact FacP14.primeP184975353113
  · exact FacP16.primeP2235432190403

private theorem hprime_14017 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (574363, 1), (229594203077, 1), (17439215668738559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP574363
  · exact FacP14.primeP229594203077
  · exact FacP20.primeP17439215668738559

private theorem hprime_14018 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157595055308123, 1), (14591773664085736193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP157595055308123
  · exact FacP22.primeP14591773664085736193

private theorem hprime_14019 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (11287, 1), (4737320141436448400027616949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP1.primeP11287
  · exact FacP27.primeP4737320141436448400027616949

private theorem hprime_14020 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (25742489, 1), (181896370772479728569041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP8.primeP25742489
  · exact FacP25.primeP181896370772479728569041

private theorem hprime_14021 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (976691119, 1), (1611469214781685927957811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP976691119
  · exact FacP25.primeP1611469214781685927957811

private theorem hprime_14022 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (9948941, 1), (3448462873618098441155497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP8.primeP9948941
  · exact FacP25.primeP3448462873618098441155497

private theorem hprime_14023 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (3083, 1), (91968659289937, 1), (261504088133389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP3083
  · exact FacP17.primeP91968659289937
  · exact FacP18.primeP261504088133389

private theorem hprime_14024 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (178672033, 1), (1344076399, 1), (10645692127883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP10.primeP178672033
  · exact FacP11.primeP1344076399
  · exact FacP16.primeP10645692127883

private theorem hprime_14025 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (389111, 1), (7946483, 1), (8839931, 1), (84075502139813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP389111
  · exact FacP7.primeP7946483
  · exact FacP8.primeP8839931
  · exact FacP17.primeP84075502139813

private theorem hprime_14026 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (10141, 1), (3859952467303, 1), (69952001789147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP839
  · exact FacP1.primeP10141
  · exact FacP16.primeP3859952467303
  · exact FacP17.primeP69952001789147

private theorem hprime_14027 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12689658701, 1), (180997410385817868423409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP12689658701
  · exact FacP25.primeP180997410385817868423409

private theorem hprime_14028 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3925611167, 1), (584930916221926041865967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3925611167
  · exact FacP25.primeP584930916221926041865967

private theorem hprime_14029 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (1153, 1), (127913411, 1), (181798691, 1), (394610507509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1153
  · exact FacP10.primeP127913411
  · exact FacP10.primeP181798691
  · exact FacP15.primeP394610507509

private theorem hprime_14030 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (202931, 1), (11313176498552914359249897919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP202931
  · exact FacP27.primeP11313176498552914359249897919

private theorem hprime_14031 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5124443629, 1), (296800070006494796706571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP5124443629
  · exact FacP25.primeP296800070006494796706571

private theorem hprime_14032 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (327952727490176998828113082102937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP327952727490176998828113082102937

private theorem hprime_14033 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (673041397793, 1), (200618622463820539619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP15.primeP673041397793
  · exact FacP23.primeP200618622463820539619

private theorem hprime_14034 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2295335435511437370673735397857759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2295335435511437370673735397857759

private theorem hprime_14035 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (8930779456880111388605419163777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP29.primeP8930779456880111388605419163777

private theorem hprime_14036 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (180757899403771, 1), (12695627705167946629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP180757899403771
  · exact FacP22.primeP12695627705167946629

private theorem hprime_14037 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13580991540691, 1), (168881935287602992249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP13580991540691
  · exact FacP23.primeP168881935287602992249

private theorem hprime_14038 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (44893, 1), (5007452227438296598470949289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP44893
  · exact FacP27.primeP5007452227438296598470949289

private theorem hprime_14039 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (32619299, 1), (356902954867252900274803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP9.primeP32619299
  · exact FacP25.primeP356902954867252900274803

private theorem hprime_14040 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (367, 1), (328798040248728212052467411293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP28.primeP328798040248728212052467411293

private theorem hprime_14041 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (89, 1), (26863, 1), (1265063, 1), (32957668516686567673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP1.primeP26863
  · exact FacP6.primeP1265063
  · exact FacP22.primeP32957668516686567673

private theorem hprime_14042 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (588231011, 1), (3897349796078644553100619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP588231011
  · exact FacP25.primeP3897349796078644553100619

private theorem hprime_14043 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (327494093014017644520988890715627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP327494093014017644520988890715627

private theorem hprime_14044 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (8963, 1), (9609704747, 1), (22958947806820541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP8963
  · exact FacP13.primeP9609704747
  · exact FacP20.primeP22958947806820541

private theorem hprime_14045 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1052628163, 1), (2177248892287689127197853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1052628163
  · exact FacP25.primeP2177248892287689127197853

private theorem hprime_14046 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (719, 1), (13196093, 1), (4184408771, 1), (4440413890249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP719
  · exact FacP8.primeP13196093
  · exact FacP12.primeP4184408771
  · exact FacP16.primeP4440413890249

private theorem hprime_14047 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11717, 1), (48063839, 1), (4069270769194455861053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11717
  · exact FacP9.primeP48063839
  · exact FacP24.primeP4069270769194455861053

private theorem hprime_14048 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (863, 1), (1175467, 1), (2258826388530985264685959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP863
  · exact FacP6.primeP1175467
  · exact FacP25.primeP2258826388530985264685959

private theorem hprime_14049 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (7321, 1), (224515017589, 1), (199143691531200623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7321
  · exact FacP14.primeP224515017589
  · exact FacP20.primeP199143691531200623

private theorem hprime_14050 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (109, 1), (3413, 1), (2558597839733903835815861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP109
  · exact FacP0.primeP3413
  · exact FacP25.primeP2558597839733903835815861

private theorem hprime_14051 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3089, 1), (1739201, 1), (426447254021393632880201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3089
  · exact FacP6.primeP1739201
  · exact FacP25.primeP426447254021393632880201

private theorem hprime_14052 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (6409433058979, 1), (6744064642529154107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP6409433058979
  · exact FacP22.primeP6744064642529154107

private theorem hprime_14053 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2290833440457986809235947145833639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2290833440457986809235947145833639

private theorem hprime_14054 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (1019, 1), (15086127319093773554705160839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP1019
  · exact FacP27.primeP15086127319093773554705160839

private theorem hprime_14055 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (11282841441423437807423216814313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP11282841441423437807423216814313

private theorem hprime_14056 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (937, 1), (1543, 1), (5687722387, 1), (278473399588631017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP937
  · exact FacP0.primeP1543
  · exact FacP12.primeP5687722387
  · exact FacP21.primeP278473399588631017

private theorem hprime_14057 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 2), (53, 1), (35129, 1), (4161151, 1), (3054112189, 1), (9695631511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP2.primeP35129
  · exact FacP7.primeP4161151
  · exact FacP12.primeP3054112189
  · exact FacP13.primeP9695631511

private theorem hprime_14058 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15639848093725201, 1), (146394239691902539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP15639848093725201
  · exact FacP20.primeP146394239691902539

private theorem hprime_14059 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (449, 1), (4603, 1), (130261, 1), (64908935506303454507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP449
  · exact FacP0.primeP4603
  · exact FacP3.primeP130261
  · exact FacP22.primeP64908935506303454507

private theorem hprime_14060 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (241, 1), (23291, 1), (31369902769140293643735053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP1.primeP23291
  · exact FacP26.primeP31369902769140293643735053

private theorem hprime_14061 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1091009891789, 1), (31313138887977035053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP15.primeP1091009891789
  · exact FacP22.primeP31313138887977035053

private theorem hprime_14062 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (88427, 1), (15832154621333, 1), (1634803918627279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP88427
  · exact FacP17.primeP15832154621333
  · exact FacP19.primeP1634803918627279

private theorem hprime_14063 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (99041, 1), (574180802387, 1), (40244190102775177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP99041
  · exact FacP15.primeP574180802387
  · exact FacP20.primeP40244190102775177

private theorem hprime_14064 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (1300925183, 1), (3496964715998160469661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP11.primeP1300925183
  · exact FacP24.primeP3496964715998160469661

private theorem hprime_14065 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (466213421, 1), (11493687711779817542717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP11.primeP466213421
  · exact FacP24.primeP11493687711779817542717

private theorem hprime_14066 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (9439, 1), (546912367, 1), (3671858048004988291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP1.primeP9439
  · exact FacP11.primeP546912367
  · exact FacP21.primeP3671858048004988291

private theorem hprime_14067 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2288042757359006405912447548568009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2288042757359006405912447548568009

private theorem hprime_14068 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (34501, 1), (38239, 1), (1734148991603964520065781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP34501
  · exact FacP2.primeP38239
  · exact FacP25.primeP1734148991603964520065781

private theorem hprime_14069 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (204726953, 1), (11173019365836866456294203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP204726953
  · exact FacP26.primeP11173019365836866456294203

private theorem hprime_14070 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2287334944114731256742517837054559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2287334944114731256742517837054559

private theorem hprime_14071 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (277, 1), (1493, 1), (8828653212683, 1), (15279317950783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP1493
  · exact FacP16.primeP8828653212683
  · exact FacP17.primeP15279317950783

private theorem hprime_14072 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (691, 1), (1321, 1), (16607, 1), (21554401059868904369531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP0.primeP1321
  · exact FacP1.primeP16607
  · exact FacP24.primeP21554401059868904369531

private theorem hprime_14073 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (1251557103804407, 1), (1917480072648359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP19.primeP1251557103804407
  · exact FacP19.primeP1917480072648359

private theorem hprime_14074 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (53178345743499502076980644176573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP53178345743499502076980644176573

private theorem hprime_14075 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (503, 1), (3963119, 1), (3249433573743907942979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP0.primeP503
  · exact FacP7.primeP3963119
  · exact FacP24.primeP3249433573743907942979

private theorem hprime_14076 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2286460737754598743843478170224589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2286460737754598743843478170224589

private theorem hprime_14077 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4057, 1), (563512293015954215103487488287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4057
  · exact FacP28.primeP563512293015954215103487488287

private theorem hprime_14078 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (133723, 1), (387720079, 1), (44087232171965313017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP133723
  · exact FacP10.primeP387720079
  · exact FacP22.primeP44087232171965313017

private theorem hprime_14079 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2285669933121062907987195760497359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2285669933121062907987195760497359

private theorem hprime_14080 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (41, 1), (53, 1), (1049, 1), (141961591, 1), (679384912775386331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP1049
  · exact FacP10.primeP141961591
  · exact FacP21.primeP679384912775386331

private theorem hprime_14081 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (113, 1), (157, 1), (50839387, 1), (90120623, 1), (460953769109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP113
  · exact FacP0.primeP157
  · exact FacP9.primeP50839387
  · exact FacP9.primeP90120623
  · exact FacP15.primeP460953769109

private theorem hprime_14082 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (52202147, 1), (3879878383, 1), (11281649337758489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP52202147
  · exact FacP12.primeP3879878383
  · exact FacP19.primeP11281649337758489

private theorem hprime_14083 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (367, 1), (15364763, 1), (142428661, 1), (31966260740651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP367
  · exact FacP8.primeP15364763
  · exact FacP10.primeP142428661
  · exact FacP17.primeP31966260740651

private theorem hprime_14084 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2437, 1), (4044751, 1), (85704907, 1), (2704250842512521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2437
  · exact FacP7.primeP4044751
  · exact FacP9.primeP85704907
  · exact FacP19.primeP2704250842512521

private theorem hprime_14085 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 2), (149, 1), (4283, 1), (26591, 1), (79194649, 1), (1034565563341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP4283
  · exact FacP1.primeP26591
  · exact FacP9.primeP79194649
  · exact FacP15.primeP1034565563341

private theorem hprime_14086 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (751, 1), (305044207009, 1), (766991642097431227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP751
  · exact FacP15.primeP305044207009
  · exact FacP21.primeP766991642097431227

private theorem hprime_14087 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (436627, 1), (3665881, 1), (83941185680904071321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP5.primeP436627
  · exact FacP7.primeP3665881
  · exact FacP22.primeP83941185680904071321

private theorem hprime_14088 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2281133573, 1), (1001222528596505844188143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2281133573
  · exact FacP25.primeP1001222528596505844188143

private theorem hprime_14089 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (157, 1), (1789, 1), (625432605906282718171624691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP1789
  · exact FacP27.primeP625432605906282718171624691

private theorem hprime_14090 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12553, 1), (197767, 1), (919799042217149560123459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12553
  · exact FacP4.primeP197767
  · exact FacP25.primeP919799042217149560123459

private theorem hprime_14091 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (10520003712968184846860049417727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP10520003712968184846860049417727

private theorem hprime_14092 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1020893, 1), (53130474668811226168645847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP6.primeP1020893
  · exact FacP26.primeP53130474668811226168645847

private theorem hprime_14093 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (7413331, 1), (13382407517, 1), (469544237359783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP7413331
  · exact FacP13.primeP13382407517
  · exact FacP18.primeP469544237359783

private theorem hprime_14094 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149714209, 1), (992196523, 1), (15365393612531527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP149714209
  · exact FacP11.primeP992196523
  · exact FacP20.primeP15365393612531527

private theorem hprime_14095 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1283, 1), (6141061, 1), (66966311897, 1), (4325678340169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1283
  · exact FacP7.primeP6141061
  · exact FacP14.primeP66966311897
  · exact FacP16.primeP4325678340169

private theorem hprime_14096 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (3111518893163, 1), (2358436018353629413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP16.primeP3111518893163
  · exact FacP21.primeP2358436018353629413

private theorem hprime_14097 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (12329, 1), (15661741, 1), (176383858931075855893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP1.primeP12329
  · exact FacP8.primeP15661741
  · exact FacP23.primeP176383858931075855893

private theorem hprime_14098 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (767527, 1), (287772308947, 1), (1475751873462533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP767527
  · exact FacP15.primeP287772308947
  · exact FacP19.primeP1475751873462533

private theorem hprime_14099 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (116027, 1), (13556381804172727846387118657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP116027
  · exact FacP27.primeP13556381804172727846387118657

private theorem hprime_14100 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (54525547, 1), (1818993717890184291238339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP9.primeP54525547
  · exact FacP25.primeP1818993717890184291238339

private theorem hprime_14101 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (325870611246701001201679546886437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP325870611246701001201679546886437

private theorem hprime_14102 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (113, 1), (467, 1), (6361, 1), (6264295651, 1), (57088571127901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP467
  · exact FacP0.primeP6361
  · exact FacP12.primeP6264295651
  · exact FacP17.primeP57088571127901

private theorem hprime_14103 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (67, 1), (359, 1), (2593, 1), (111792463, 1), (19240090579581251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP359
  · exact FacP0.primeP2593
  · exact FacP10.primeP111792463
  · exact FacP20.primeP19240090579581251

private theorem hprime_14104 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (41, 1), (53, 1), (61, 1), (2294861183, 1), (12817186022222585833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP12.primeP2294861183
  · exact FacP22.primeP12817186022222585833

private theorem hprime_14105 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (3037, 1), (122901230069, 1), (6450278809621879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP0.primeP3037
  · exact FacP14.primeP122901230069
  · exact FacP19.primeP6450278809621879

private theorem hprime_14106 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 2), (3766703, 1), (1631497011195252588706343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3766703
  · exact FacP25.primeP1631497011195252588706343

private theorem hprime_14107 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (197, 1), (677, 1), (658613, 1), (329950721, 1), (1750565189647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP677
  · exact FacP5.primeP658613
  · exact FacP10.primeP329950721
  · exact FacP15.primeP1750565189647

private theorem hprime_14108 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (4519, 1), (17394420686344701966724511539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP4519
  · exact FacP27.primeP17394420686344701966724511539

private theorem hprime_14109 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10337, 1), (32939, 1), (108798941, 1), (61528057325558443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10337
  · exact FacP2.primeP32939
  · exact FacP10.primeP108798941
  · exact FacP20.primeP61528057325558443

private theorem hprime_14110 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (431, 1), (199999, 1), (25045681, 1), (34054884228836521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP4.primeP199999
  · exact FacP8.primeP25045681
  · exact FacP20.primeP34054884228836521

private theorem hprime_14111 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (349, 1), (9907, 1), (194805661, 1), (109146192117415153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP1.primeP9907
  · exact FacP10.primeP194805661
  · exact FacP20.primeP109146192117415153

private theorem hprime_14112 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (175292936210843591642305430006993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP175292936210843591642305430006993

private theorem hprime_14113 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9341, 1), (12161555565277, 1), (20052423195764237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP9341
  · exact FacP16.primeP12161555565277
  · exact FacP20.primeP20052423195764237

private theorem hprime_14114 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (229, 1), (641, 1), (12277, 1), (20721721778085164243983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP229
  · exact FacP0.primeP641
  · exact FacP1.primeP12277
  · exact FacP24.primeP20721721778085164243983

private theorem hprime_14115 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 2), (43, 1), (53, 2), (659, 1), (25163, 1), (63929, 1), (250940391455491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP659
  · exact FacP1.primeP25163
  · exact FacP2.primeP63929
  · exact FacP18.primeP250940391455491

private theorem hprime_14116 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (366397, 1), (17210331337, 1), (361184419424093981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP366397
  · exact FacP13.primeP17210331337
  · exact FacP21.primeP361184419424093981

private theorem hprime_14117 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1768517, 1), (162974936941, 1), (1128741560164291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1768517
  · exact FacP14.primeP162974936941
  · exact FacP19.primeP1128741560164291

private theorem hprime_14118 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (86467, 1), (200351, 1), (780807023, 1), (424063260967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP3.primeP86467
  · exact FacP4.primeP200351
  · exact FacP11.primeP780807023
  · exact FacP15.primeP424063260967

private theorem hprime_14119 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (307, 1), (2237, 1), (54346249875003065519520061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP307
  · exact FacP0.primeP2237
  · exact FacP26.primeP54346249875003065519520061

private theorem hprime_14120 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (213553, 1), (1450021007, 1), (29758834563716507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP4.primeP213553
  · exact FacP11.primeP1450021007
  · exact FacP20.primeP29758834563716507

private theorem hprime_14121 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (279906117618367, 1), (8131238123124612427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP279906117618367
  · exact FacP22.primeP8131238123124612427

private theorem hprime_14122 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (55496595021033905871350291656199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP29.primeP55496595021033905871350291656199

private theorem hprime_14123 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (135919721807, 1), (35688109428674251583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP14.primeP135919721807
  · exact FacP22.primeP35688109428674251583

private theorem hprime_14124 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (967349, 1), (165289248583, 1), (14224860701660977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP967349
  · exact FacP14.primeP165289248583
  · exact FacP19.primeP14224860701660977

private theorem hprime_14125 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (521, 1), (907, 1), (779231, 1), (53032813, 1), (351845732779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP0.primeP521
  · exact FacP0.primeP907
  · exact FacP5.primeP779231
  · exact FacP9.primeP53032813
  · exact FacP15.primeP351845732779

private theorem hprime_14126 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (883, 1), (198096420241928222254699431341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP883
  · exact FacP28.primeP198096420241928222254699431341

private theorem hprime_14127 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (5063734372560965088242654831291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP29.primeP5063734372560965088242654831291

private theorem hprime_14128 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (6582047, 1), (20318122306360212611398291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP7.primeP6582047
  · exact FacP26.primeP20318122306360212611398291

private theorem hprime_14129 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3193601, 1), (18152017976303, 1), (39216074177713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3193601
  · exact FacP17.primeP18152017976303
  · exact FacP17.primeP39216074177713

private theorem hprime_14130 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2273201674033403023787314815438359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2273201674033403023787314815438359

private theorem hprime_14131 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (109, 1), (1689253, 1), (146342261711, 1), (634231472689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP6.primeP1689253
  · exact FacP14.primeP146342261711
  · exact FacP15.primeP634231472689

private theorem hprime_14132 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1873, 1), (1213402911345997637874520725743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1873
  · exact FacP28.primeP1213402911345997637874520725743

private theorem hprime_14133 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (191, 1), (661, 1), (8907081487547, 1), (87866015113039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP661
  · exact FacP16.primeP8907081487547
  · exact FacP17.primeP87866015113039

private theorem hprime_14134 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (347756353129, 1), (645931915982647709563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP347756353129
  · exact FacP23.primeP645931915982647709563

private theorem hprime_14135 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (15329, 1), (1303469551, 1), (301658363254566083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP15329
  · exact FacP11.primeP1303469551
  · exact FacP21.primeP301658363254566083

private theorem hprime_14136 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (797, 1), (2850844036779008128544256613487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP797
  · exact FacP29.primeP2850844036779008128544256613487

private theorem hprime_14137 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1979, 1), (24847, 1), (48821, 1), (2216569, 1), (426949502072647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1979
  · exact FacP1.primeP24847
  · exact FacP2.primeP48821
  · exact FacP6.primeP2216569
  · exact FacP18.primeP426949502072647

private theorem hprime_14138 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (400782701063, 1), (13151946143516809253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP15.primeP400782701063
  · exact FacP22.primeP13151946143516809253

private theorem hprime_14139 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1001792295068311, 1), (323919487450377757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP1001792295068311
  · exact FacP21.primeP323919487450377757

private theorem hprime_14140 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (243197323583, 1), (9339471104520093031723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP243197323583
  · exact FacP24.primeP9339471104520093031723

private theorem hprime_14141 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (15559, 1), (8212070729, 1), (44108856642032933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP15559
  · exact FacP13.primeP8212070729
  · exact FacP20.primeP44108856642032933

private theorem hprime_14142 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2879, 1), (5209727823479, 1), (21632291986816457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2879
  · exact FacP16.primeP5209727823479
  · exact FacP20.primeP21632291986816457

private theorem hprime_14143 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (213848111, 1), (10619116679693177745429449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP213848111
  · exact FacP26.primeP10619116679693177745429449

private theorem hprime_14144 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9323603, 1), (75199171, 1), (3238836700270293253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP9323603
  · exact FacP9.primeP75199171
  · exact FacP21.primeP3238836700270293253

private theorem hprime_14145 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (174670162632503518694022087394043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP174670162632503518694022087394043

private theorem hprime_14146 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (27353979228582859278973055785973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP29.primeP27353979228582859278973055785973

private theorem hprime_14147 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (331, 1), (4642789, 1), (307035217, 1), (117353436787343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP7.primeP4642789
  · exact FacP10.primeP307035217
  · exact FacP18.primeP117353436787343

private theorem hprime_14148 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (1519396687, 1), (94123904503, 1), (207431515633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1519396687
  · exact FacP14.primeP94123904503
  · exact FacP14.primeP207431515633

private theorem hprime_14149 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (21213855738914630988877258768037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP29.primeP21213855738914630988877258768037

private theorem hprime_14150 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6521, 1), (46091413008463, 1), (7549641377206133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6521
  · exact FacP17.primeP46091413008463
  · exact FacP19.primeP7549641377206133

private theorem hprime_14151 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (159671, 1), (59870669211803, 1), (237336662143793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP159671
  · exact FacP17.primeP59870669211803
  · exact FacP18.primeP237336662143793

private theorem hprime_14152 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1789, 1), (1268034733169880905095893128881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1789
  · exact FacP28.primeP1268034733169880905095893128881

private theorem hprime_14153 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2268348295809292138708651193141189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2268348295809292138708651193141189

private theorem hprime_14154 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (78960930199, 1), (1511889562742551367339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP14.primeP78960930199
  · exact FacP23.primeP1511889562742551367339

private theorem hprime_14155 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2268141002044775043690596984502739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2268141002044775043690596984502739

private theorem hprime_14156 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (67, 1), (197, 1), (733, 1), (2576082924342643823941397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP197
  · exact FacP0.primeP733
  · exact FacP25.primeP2576082924342643823941397

private theorem hprime_14157 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1361, 1), (23255180597861, 1), (10235634805831637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1361
  · exact FacP17.primeP23255180597861
  · exact FacP19.primeP10235634805831637

private theorem hprime_14158 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (737262013410917, 1), (106054991368253773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP18.primeP737262013410917
  · exact FacP20.primeP106054991368253773

private theorem hprime_14159 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (35139527539, 1), (64521939549536714468731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP35139527539
  · exact FacP24.primeP64521939549536714468731

private theorem hprime_14160 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (359, 1), (1919773, 1), (113424122067296648521253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP6.primeP1919773
  · exact FacP25.primeP113424122067296648521253

private theorem hprime_14161 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5408701, 1), (37576983833, 1), (11151813914783033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5408701
  · exact FacP13.primeP37576983833
  · exact FacP19.primeP11151813914783033

private theorem hprime_14162 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (6091, 1), (421469, 1), (18016168788227905577759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6091
  · exact FacP5.primeP421469
  · exact FacP24.primeP18016168788227905577759

private theorem hprime_14163 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (27301531887962850011897168988023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP29.primeP27301531887962850011897168988023

private theorem hprime_14164 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (167, 1), (599, 1), (78373343945546615899354607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP599
  · exact FacP26.primeP78373343945546615899354607

private theorem hprime_14165 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (689365043, 1), (9154822386934531240447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP11.primeP689365043
  · exact FacP24.primeP9154822386934531240447

private theorem hprime_14166 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (38867, 1), (28754876911, 1), (2027183920447535557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP38867
  · exact FacP13.primeP28754876911
  · exact FacP21.primeP2027183920447535557

private theorem hprime_14167 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (4872665333, 1), (21585279090704239421279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP12.primeP4872665333
  · exact FacP24.primeP21585279090704239421279

private theorem hprime_14168 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2265488478446987498657048142579539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2265488478446987498657048142579539

private theorem hprime_14169 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1051, 1), (173267, 1), (3929479, 1), (12336497, 1), (256564938059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1051
  · exact FacP4.primeP173267
  · exact FacP7.primeP3929479
  · exact FacP8.primeP12336497
  · exact FacP15.primeP256564938059

private theorem hprime_14170 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (2159903, 1), (2358410218663, 1), (34200296525237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2159903
  · exact FacP16.primeP2358410218663
  · exact FacP17.primeP34200296525237

private theorem hprime_14171 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1219309607204107, 1), (1857091830607453487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1219309607204107
  · exact FacP21.primeP1857091830607453487

private theorem hprime_14172 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 2), (53, 1), (277, 1), (821, 1), (15630079322156199626274091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP821
  · exact FacP26.primeP15630079322156199626274091

private theorem hprime_14173 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (56024459, 1), (7927347247, 1), (83569619711813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP9.primeP56024459
  · exact FacP12.primeP7927347247
  · exact FacP17.primeP83569619711813

private theorem hprime_14174 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1987, 1), (7390684570387, 1), (154153577074097281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1987
  · exact FacP16.primeP7390684570387
  · exact FacP20.primeP154153577074097281

private theorem hprime_14175 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (6883, 1), (397939, 1), (26660741726482497875897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP6883
  · exact FacP5.primeP397939
  · exact FacP24.primeP26660741726482497875897

private theorem hprime_14176 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2785019, 1), (39425501, 1), (2945159910618176323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2785019
  · exact FacP9.primeP39425501
  · exact FacP21.primeP2945159910618176323

private theorem hprime_14177 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7121, 1), (220737362485877644328069244959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7121
  · exact FacP28.primeP220737362485877644328069244959

private theorem hprime_14178 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1109411, 1), (2040197252615406454924108949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1109411
  · exact FacP27.primeP2040197252615406454924108949

private theorem hprime_14179 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (257, 1), (1861, 1), (1806803, 1), (201457432294129481713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP0.primeP1861
  · exact FacP6.primeP1806803
  · exact FacP23.primeP201457432294129481713

private theorem hprime_14180 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (11848184015932080648356722111429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP29.primeP11848184015932080648356722111429

private theorem hprime_14181 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1571836245690361582843795346834309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1571836245690361582843795346834309

private theorem hprime_14182 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (89, 1), (416790327670428027957650253091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP89
  · exact FacP28.primeP416790327670428027957650253091

private theorem hprime_14183 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (151, 1), (349, 1), (1480218499437150155484041309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP349
  · exact FacP27.primeP1480218499437150155484041309

private theorem hprime_14184 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2262133603297167002964716141667689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2262133603297167002964716141667689

private theorem hprime_14185 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (311, 1), (1061, 1), (167181062167390888484955949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP0.primeP1061
  · exact FacP26.primeP167181062167390888484955949

private theorem hprime_14186 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (67217, 1), (1950139, 1), (401252417841039946451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP3.primeP67217
  · exact FacP6.primeP1950139
  · exact FacP23.primeP401252417841039946451

private theorem hprime_14187 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (4057847, 1), (42871427219988307116444599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP4057847
  · exact FacP26.primeP42871427219988307116444599

private theorem hprime_14188 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1009929922999, 1), (2239153788375161944691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP1009929922999
  · exact FacP23.primeP2239153788375161944691

private theorem hprime_14189 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (4978658329, 1), (1053827844296959515911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP12.primeP4978658329
  · exact FacP23.primeP1053827844296959515911

private theorem hprime_14190 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2179, 1), (30707, 1), (47981, 1), (704167679324623933423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2179
  · exact FacP2.primeP30707
  · exact FacP2.primeP47981
  · exact FacP23.primeP704167679324623933423

private theorem hprime_14191 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (137662939, 1), (566178537817912796161919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP10.primeP137662939
  · exact FacP25.primeP566178537817912796161919

private theorem hprime_14192 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2260270857921241057521983458289639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2260270857921241057521983458289639

private theorem hprime_14193 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (406423, 1), (2023661, 1), (51849517639193709551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP406423
  · exact FacP6.primeP2023661
  · exact FacP22.primeP51849517639193709551

private theorem hprime_14194 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (106906134466661, 1), (21140251315943024719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP106906134466661
  · exact FacP22.primeP21140251315943024719

private theorem hprime_14195 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1261891, 1), (177926131554699435156830407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1261891
  · exact FacP26.primeP177926131554699435156830407

private theorem hprime_14196 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (3701, 1), (5079233, 1), (286907410452429583367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP0.primeP3701
  · exact FacP7.primeP5079233
  · exact FacP23.primeP286907410452429583367

private theorem hprime_14197 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (677, 1), (38452445211709, 1), (768115031355251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP677
  · exact FacP17.primeP38452445211709
  · exact FacP18.primeP768115031355251

private theorem hprime_14198 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1487, 1), (13327, 1), (114013969212662952788142911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1487
  · exact FacP1.primeP13327
  · exact FacP26.primeP114013969212662952788142911

private theorem hprime_14199 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (17, 1), (53, 1), (89, 1), (109, 1), (81066485885377494450834233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP109
  · exact FacP26.primeP81066485885377494450834233

private theorem hprime_14200 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (241, 1), (29894018521, 1), (3523209749465231141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP241
  · exact FacP13.primeP29894018521
  · exact FacP21.primeP3523209749465231141

private theorem hprime_14201 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (499, 1), (27105979460807809957932492533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP499
  · exact FacP28.primeP27105979460807809957932492533

private theorem hprime_14202 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3863, 1), (274707962467, 1), (2128405375533741709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3863
  · exact FacP15.primeP274707962467
  · exact FacP21.primeP2128405375533741709

private theorem hprime_14203 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (322635749821808128204721076653977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP322635749821808128204721076653977

private theorem hprime_14204 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (491, 1), (3137, 1), (63746282023820568533611699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP0.primeP3137
  · exact FacP26.primeP63746282023820568533611699

private theorem hprime_14205 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (10177, 1), (507593, 1), (8921201752642196989681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10177
  · exact FacP5.primeP507593
  · exact FacP24.primeP8921201752642196989681

private theorem hprime_14206 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (28391227, 1), (55352509054865127608960657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP28391227
  · exact FacP26.primeP55352509054865127608960657

private theorem hprime_14207 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (29, 1), (53, 1), (4006451, 1), (1068073547, 1), (199837027477973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP7.primeP4006451
  · exact FacP11.primeP1068073547
  · exact FacP18.primeP199837027477973

private theorem hprime_14208 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (331, 1), (38281, 1), (1870147, 1), (726919306830227257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP331
  · exact FacP2.primeP38281
  · exact FacP6.primeP1870147
  · exact FacP21.primeP726919306830227257

private theorem hprime_14209 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (14939916793370513139361526393339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP29.primeP14939916793370513139361526393339

private theorem hprime_14210 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (863, 1), (125737, 1), (20786796133724052572480939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP863
  · exact FacP3.primeP125737
  · exact FacP26.primeP20786796133724052572480939

private theorem hprime_14211 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (24623, 1), (301938809, 1), (1079621048374437377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP1.primeP24623
  · exact FacP10.primeP301938809
  · exact FacP21.primeP1079621048374437377

private theorem hprime_14212 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (213114439, 1), (10204464266788353041563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP10.primeP213114439
  · exact FacP24.primeP10204464266788353041563

private theorem hprime_14213 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8297, 1), (271752267103411704429378710387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8297
  · exact FacP28.primeP271752267103411704429378710387

private theorem hprime_14214 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2296229366970521, 1), (33853328854044971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP19.primeP2296229366970521
  · exact FacP20.primeP33853328854044971

private theorem hprime_14215 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (9928901355713989247809376500307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP29.primeP9928901355713989247809376500307

private theorem hprime_14216 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2253736628185679043611384004243259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2253736628185679043611384004243259

private theorem hprime_14217 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2657, 1), (1592831, 1), (532498045818468618855427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2657
  · exact FacP6.primeP1592831
  · exact FacP25.primeP532498045818468618855427

private theorem hprime_14218 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (10161649, 1), (550283061667200949981237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP8.primeP10161649
  · exact FacP25.primeP550283061667200949981237

private theorem hprime_14219 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (1666081, 1), (16293914280206760041944483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP6.primeP1666081
  · exact FacP26.primeP16293914280206760041944483

private theorem hprime_14220 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (751, 1), (247325921, 1), (713538225940589400677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP751
  · exact FacP10.primeP247325921
  · exact FacP23.primeP713538225940589400677

private theorem hprime_14221 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (1877, 1), (2417, 1), (3163145962043136646776343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP1877
  · exact FacP0.primeP2417
  · exact FacP25.primeP3163145962043136646776343

private theorem hprime_14222 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (197, 1), (263, 1), (23531, 1), (781367, 1), (3545168636504591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP263
  · exact FacP1.primeP23531
  · exact FacP5.primeP781367
  · exact FacP19.primeP3545168636504591

private theorem hprime_14223 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (118552474743264200566739010403861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP118552474743264200566739010403861

private theorem hprime_14224 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1013, 1), (6367, 1), (6107009, 1), (1201481293, 1), (47595554507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1013
  · exact FacP0.primeP6367
  · exact FacP7.primeP6107009
  · exact FacP11.primeP1201481293
  · exact FacP14.primeP47595554507

private theorem hprime_14225 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (5807, 1), (5046644821, 1), (645860612022172213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP5807
  · exact FacP12.primeP5046644821
  · exact FacP21.primeP645860612022172213

private theorem hprime_14226 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (72651865396990015121479471010519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP72651865396990015121479471010519

private theorem hprime_14227 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1571215084192151062036705260900689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1571215084192151062036705260900689

private theorem hprime_14228 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2251753418964091258905033454119259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2251753418964091258905033454119259

private theorem hprime_14229 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (321602350004228675170661415733727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP321602350004228675170661415733727

private theorem hprime_14230 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2099, 1), (485591567, 1), (34058685149, 1), (64838668327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2099
  · exact FacP11.primeP485591567
  · exact FacP13.primeP34058685149
  · exact FacP14.primeP64838668327

private theorem hprime_14231 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (263, 1), (78501080301743316376275589667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP263
  · exact FacP28.primeP78501080301743316376275589667

private theorem hprime_14232 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (364031, 1), (883107354647362928431165567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP364031
  · exact FacP27.primeP883107354647362928431165567

private theorem hprime_14233 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (899859081791, 1), (2157506545199134781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP15.primeP899859081791
  · exact FacP21.primeP2157506545199134781

private theorem hprime_14234 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (229, 1), (5021, 1), (44449, 1), (570211657, 1), (11027084559451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP5021
  · exact FacP2.primeP44449
  · exact FacP11.primeP570211657
  · exact FacP16.primeP11027084559451

private theorem hprime_14235 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (35069, 1), (64142105330642596355860612661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP35069
  · exact FacP28.primeP64142105330642596355860612661

private theorem hprime_14236 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (189653, 1), (10759024469, 1), (769937262374727127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP189653
  · exact FacP13.primeP10759024469
  · exact FacP21.primeP769937262374727127

private theorem hprime_14237 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (311, 1), (3529, 1), (292441, 1), (16409401851403382333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP311
  · exact FacP0.primeP3529
  · exact FacP4.primeP292441
  · exact FacP22.primeP16409401851403382333

private theorem hprime_14238 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (83, 2), (191, 1), (1048127, 1), (20058149, 1), (4782111810251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP191
  · exact FacP6.primeP1048127
  · exact FacP8.primeP20058149
  · exact FacP16.primeP4782111810251

private theorem hprime_14239 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2248738961638433798850700334423489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP2248738961638433798850700334423489

private theorem hprime_14240 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1571008057639458719741508222320789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1571008057639458719741508222320789

private theorem hprime_14241 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (603884857, 1), (3722352261181225490799527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP603884857
  · exact FacP25.primeP3722352261181225490799527

private theorem hprime_14242 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (150377, 1), (14946872240662225802008831157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP150377
  · exact FacP27.primeP14946872240662225802008831157

def facTablePart_35 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 2204922971501, Q := 2042198645760, lo := 946639, hi := 1893276, k := 7873199544665, N0 := 55548305196397853413887912783885690535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (503210744347, 1), (51433210557761968223, 1)], hprime := hprime_14000, heq := rfl },
  { C := 3380195, D := 1824768, P := 2204842987717, Q := 2042124564480, lo := 946787, hi := 1893571, k := 7871688016465, N0 := 55544275220575478146487346099570146735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (2166513967, 1), (6771593700999560080631, 1)], hprime := hprime_14001, heq := rfl },
  { C := 3380195, D := 1824768, P := 190954720651, Q := 176862174720, lo := 946835, hi := 1893668, k := 681708022975, N0 := 416624463134774023166914797788271425, pe := [(5, 2), (7, 1), (101, 1), (127, 1), (6779, 1), (36011, 1), (1175721193, 1), (646660690189, 1)], hprime := hprime_14002, heq := rfl },
  { C := 3380195, D := 1824768, P := 2204683020149, Q := 2041976401920, lo := 947082, hi := 1894161, k := 7868664960065, N0 := 55536215707502909657445534434544921535, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (149, 1), (315432667377089296146995132609, 1)], hprime := hprime_14003, heq := rfl },
  { C := 3380195, D := 1824768, P := 2204663024203, Q := 2041957881600, lo := 947119, hi := 1894235, k := 7868287078015, N0 := 55535208309484980663105244386129817985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2302932129773376763968701819868539, 1)], hprime := hprime_14004, heq := rfl },
  { C := 3380195, D := 1824768, P := 1822720459657, Q := 1688201249280, lo := 9473418, hi := 18946833, k := 650362040965, N0 := 37959780527307520646843203720541818235, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (353, 1), (16189, 1), (953111819674792396650253, 1)], hprime := hprime_14005, heq := rfl },
  { C := 3380195, D := 1824768, P := 2204263105283, Q := 2041587475200, lo := 947857, hi := 1895712, k := 7860729437015, N0 := 55515062267879697226496475871103394985, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (61, 1), (16189, 1), (124793399, 1), (205277193194257799, 1)], hprime := hprime_14006, heq := rfl },
  { C := 3380195, D := 1824768, P := 2204243109337, Q := 2041568954880, lo := 947894, hi := 1895786, k := 7860351554965, N0 := 55514055061737097877175889068015856235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (31189, 1), (19377850148299, 1), (3808979559495599, 1)], hprime := hprime_14007, heq := rfl },
  { C := 3380195, D := 1824768, P := 2204023153931, Q := 2041365231360, lo := 948301, hi := 1896600, k := 7856194852415, N0 := 55502976397205255347568501576510990785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4027501, 1), (18720342788731, 1), (30526678522789, 1)], hprime := hprime_14008, heq := rfl },
  { C := 3380195, D := 1824768, P := 2203763206633, Q := 2041124467200, lo := 948783, hi := 1897562, k := 7851282385765, N0 := 55489884855390851279477566441451566235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (1538248939, 1), (13980289201440890745793, 1)], hprime := hprime_14009, heq := rfl },
  { C := 3380195, D := 1824768, P := 2203663226903, Q := 2041031865600, lo := 948968, hi := 1897933, k := 7849392975515, N0 := 55484850058162116536572724717405360485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17072627445113, 1), (134768001171284267903, 1)], hprime := hprime_14010, heq := rfl },
  { C := 3380195, D := 1824768, P := 2203583243119, Q := 2040957784320, lo := 949116, hi := 1898230, k := 7847881447315, N0 := 55480822384843697009408596977020594285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1485683, 1), (1548565108505432468333747173, 1)], hprime := hprime_14011, heq := rfl },
  { C := 3380195, D := 1824768, P := 2203543251227, Q := 2040920743680, lo := 949191, hi := 1898378, k := 7847125683215, N0 := 55478808603006010001546448319778943985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2300593348662907319160126407620939, 1)], hprime := hprime_14012, heq := rfl },
  { C := 3380195, D := 1824768, P := 2203463267443, Q := 2040846662400, lo := 949339, hi := 1898675, k := 7845614155015, N0 := 55474781148973681497261981431197108985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2300426338336043188773045052091939, 1)], hprime := hprime_14013, heq := rfl },
  { C := 3380195, D := 1824768, P := 2203283303929, Q := 2040679979520, lo := 949673, hi := 1899343, k := 7842213216565, N0 := 55465719911910789230891104258157625035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (223247, 1), (1471816666399378939026441121, 1)], hprime := hprime_14014, heq := rfl },
  { C := 3380195, D := 1824768, P := 2203243312037, Q := 2040642938880, lo := 949747, hi := 1899492, k := 7841457452465, N0 := 55463706404180716001628531665669638735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2879, 1), (285916032789251, 1), (2794096800105241, 1)], hprime := hprime_14015, heq := rfl },
  { C := 3380195, D := 1824768, P := 2203163328253, Q := 2040568857600, lo := 949896, hi := 1899789, k := 7839945924265, N0 := 55459679498363615054543216906595131735, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (1657, 1), (63331, 1), (184975353113, 1), (2235432190403, 1)], hprime := hprime_14016, heq := rfl },
  { C := 3380195, D := 1824768, P := 2203123336361, Q := 2040531816960, lo := 949970, hi := 1899938, k := 7839190160165, N0 := 55457666100276587336720474740008611035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (574363, 1), (229594203077, 1), (17439215668738559, 1)], hprime := hprime_14017, heq := rfl },
  { C := 3380195, D := 1824768, P := 2203063348523, Q := 2040476256000, lo := 950082, hi := 1900161, k := 7838056514015, N0 := 55454646071672949204636255506317245985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157595055308123, 1), (14591773664085736193, 1)], hprime := hprime_14018, heq := rfl },
  { C := 3380195, D := 1824768, P := 2202883385009, Q := 2040309573120, lo := 950417, hi := 1900830, k := 7834655575565, N0 := 55445586479255739609862834721799746035, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (11287, 1), (4737320141436448400027616949, 1)], hprime := hprime_14019, heq := rfl },
  { C := 3380195, D := 1824768, P := 2202823397171, Q := 2040254012160, lo := 950528, hi := 1901054, k := 7833521929415, N0 := 55442566779581238012098106765812777785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (25742489, 1), (181896370772479728569041, 1)], hprime := hprime_14020, heq := rfl },
  { C := 3380195, D := 1824768, P := 1822600483981, Q := 1688090127360, lo := 9505934, hi := 19011865, k := 648094748665, N0 := 37954783476981433331921649247325974535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (976691119, 1), (1611469214781685927957811, 1)], hprime := hprime_14021, heq := rfl },
  { C := 3380195, D := 1824768, P := 2202623437711, Q := 2040068808960, lo := 950901, hi := 1901798, k := 7829743108915, N0 := 55432501707899395873181428386155822285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (9948941, 1), (3448462873618098441155497, 1)], hprime := hprime_14022, heq := rfl },
  { C := 3380195, D := 1824768, P := 2202563449873, Q := 2040013248000, lo := 951013, hi := 1902022, k := 7828609462765, N0 := 55429482364564792187596149314348617235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (3083, 1), (91968659289937, 1), (261504088133389, 1)], hprime := hprime_14023, heq := rfl },
  { C := 3380195, D := 1824768, P := 2202463470143, Q := 2039920646400, lo := 951199, hi := 1902395, k := 7826720052515, N0 := 55424450308412195230687068237839051485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (178672033, 1), (1344076399, 1), (10645692127883, 1)], hprime := hprime_14024, heq := rfl },
  { C := 3380195, D := 1824768, P := 2202343494467, Q := 2039809524480, lo := 951423, hi := 1902842, k := 7824452760215, N0 := 55418412142547454038855704617256602985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (389111, 1), (7946483, 1), (8839931, 1), (84075502139813, 1)], hprime := hprime_14025, heq := rfl },
  { C := 3380195, D := 1824768, P := 2201983567439, Q := 2039476158720, lo := 952095, hi := 1904187, k := 7817650883315, N0 := 55400299618528049669278561421735638285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (10141, 1), (3859952467303, 1), (69952001789147, 1)], hprime := hprime_14026, heq := rfl },
  { C := 3380195, D := 1824768, P := 2201723620141, Q := 2039235394560, lo := 952581, hi := 1905159, k := 7812738416665, N0 := 55387220192270174615288888348788162535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12689658701, 1), (180997410385817868423409, 1)], hprime := hprime_14027, heq := rfl },
  { C := 3380195, D := 1824768, P := 2201443676897, Q := 2038976110080, lo := 953105, hi := 1906208, k := 7807448067965, N0 := 55373136383178122131554261939715887235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3925611167, 1), (584930916221926041865967, 1)], hprime := hprime_14028, heq := rfl },
  { C := 3380195, D := 1824768, P := 2201323701221, Q := 2038864988160, lo := 953330, hi := 1906658, k := 7805180775665, N0 := 55367101013211041481438574179620811535, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (1153, 1), (127913411, 1), (181798691, 1), (394610507509, 1)], hprime := hprime_14029, heq := rfl },
  { C := 3380195, D := 1824768, P := 2201243717437, Q := 2038790906880, lo := 953480, hi := 1906958, k := 7803669247465, N0 := 55363077615971396900427833049393203735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (202931, 1), (11313176498552914359249897919, 1)], hprime := hprime_14030, heq := rfl },
  { C := 3380195, D := 1824768, P := 1791666755519, Q := 1659439192320, lo := 95356118, hi := 190712232, k := 63511217315, N0 := 36677353019157496659215844004757224285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5124443629, 1), (296800070006494796706571, 1)], hprime := hprime_14031, heq := rfl },
  { C := 3380195, D := 1824768, P := 2201183729599, Q := 2038735345920, lo := 953593, hi := 1907183, k := 7802535601315, N0 := 55360060163979328287179628824386280285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (327952727490176998828113082102937, 1)], hprime := hprime_14032, heq := rfl },
  { C := 3380195, D := 1824768, P := 2201063753923, Q := 2038624224000, lo := 953818, hi := 1907633, k := 7800268309015, N0 := 55354025506692043461422838832650730985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (673041397793, 1), (200618622463820539619, 1)], hprime := hprime_14033, heq := rfl },
  { C := 3380195, D := 1824768, P := 2201023762031, Q := 2038587183360, lo := 953893, hi := 1907783, k := 7799512544915, N0 := 55352014027358312193797129119339858285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2295335435511437370673735397857759, 1)], hprime := hprime_14034, heq := rfl },
  { C := 3380195, D := 1824768, P := 2200963774193, Q := 2038531622400, lo := 954006, hi := 1908009, k := 7798378898765, N0 := 55348996876884618737008458565561965235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (8930779456880111388605419163777, 1)], hprime := hprime_14035, heq := rfl },
  { C := 3380195, D := 1824768, P := 2200783810679, Q := 2038364939520, lo := 954344, hi := 1908685, k := 7794977960315, N0 := 55339945918857243168121683820784881285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (180757899403771, 1), (12695627705167946629, 1)], hprime := hprime_14036, heq := rfl },
  { C := 3380195, D := 1824768, P := 2200183932299, Q := 2037809329920, lo := 955473, hi := 1910944, k := 7783641498815, N0 := 55309781403864459954524167934224382785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13580991540691, 1), (168881935287602992249, 1)], hprime := hprime_14037, heq := rfl },
  { C := 3380195, D := 1824768, P := 1822420520467, Q := 1687923444480, lo := 9555137, hi := 19110271, k := 644693810215, N0 := 37947288518234433361388363683197952985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (44893, 1), (5007452227438296598470949289, 1)], hprime := hprime_14038, heq := rfl },
  { C := 3380195, D := 1824768, P := 2200123944461, Q := 2037753768960, lo := 955587, hi := 1911170, k := 7782507852665, N0 := 55306765404642744367853716852411878535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (32619299, 1), (356902954867252900274803, 1)], hprime := hprime_14039, heq := rfl },
  { C := 3380195, D := 1824768, P := 2199764017433, Q := 2037420403200, lo := 956266, hi := 1912529, k := 7775705975765, N0 := 55288671136190417653008339569484936235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (367, 1), (328798040248728212052467411293, 1)], hprime := hprime_14040, heq := rfl },
  { C := 3380195, D := 1824768, P := 2199744021487, Q := 2037401882880, lo := 956304, hi := 1912604, k := 7775328093715, N0 := 55287665985854921643184573252049877485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (89, 1), (26863, 1), (1265063, 1), (32957668516686567673, 1)], hprime := hprime_14041, heq := rfl },
  { C := 3380195, D := 1824768, P := 2199684033649, Q := 2037346321920, lo := 956417, hi := 1912831, k := 7774194447565, N0 := 55284650589669956369433189512695434035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (588231011, 1), (3897349796078644553100619, 1)], hprime := hprime_14042, heq := rfl },
  { C := 3380195, D := 1824768, P := 2199644041757, Q := 2037309281280, lo := 956493, hi := 1912982, k := 7773438683465, N0 := 55282640371231248483365529697251415735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (327494093014017644520988890715627, 1)], hprime := hprime_14043, heq := rfl },
  { C := 3380195, D := 1824768, P := 2199384094459, Q := 2037068517120, lo := 956984, hi := 1913966, k := 7768526216815, N0 := 55269574842229392004374363107314704785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (8963, 1), (9609704747, 1), (22958947806820541, 1)], hprime := hprime_14044, heq := rfl },
  { C := 3380195, D := 1824768, P := 2199344102567, Q := 2037031476480, lo := 957060, hi := 1914117, k := 7767770452715, N0 := 55267564897898297896906279356624350485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1052628163, 1), (2177248892287689127197853, 1)], hprime := hprime_14045, heq := rfl },
  { C := 3380195, D := 1824768, P := 2199324106621, Q := 2037012956160, lo := 957098, hi := 1914193, k := 7767392570665, N0 := 55266559939438131532102216284516856535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (719, 1), (13196093, 1), (4184408771, 1), (4440413890249, 1)], hprime := hprime_14046, heq := rfl },
  { C := 3380195, D := 1824768, P := 2199264118783, Q := 2036957395200, lo := 957212, hi := 1914420, k := 7766258924515, N0 := 55263545118879155193409942281145107485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11717, 1), (48063839, 1), (4069270769194455861053, 1)], hprime := hprime_14047, heq := rfl },
  { C := 3380195, D := 1824768, P := 2199144143107, Q := 2036846273280, lo := 957439, hi := 1914875, k := 7763991632215, N0 := 55257515724458054916765012732679906985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (863, 1), (1175467, 1), (2258826388530985264685959, 1)], hprime := hprime_14048, heq := rfl },
  { C := 3380195, D := 1824768, P := 2199084155269, Q := 2036790712320, lo := 957553, hi := 1915102, k := 7762857986065, N0 := 55254501150595930978812357187586455535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (7321, 1), (224515017589, 1), (199143691531200623, 1)], hprime := hprime_14049, heq := rfl },
  { C := 3380195, D := 1824768, P := 2198984175539, Q := 2036698110720, lo := 957742, hi := 1915481, k := 7760968575815, N0 := 55249477043564133601290981988933145785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (109, 1), (3413, 1), (2558597839733903835815861, 1)], hprime := hprime_14050, heq := rfl },
  { C := 3380195, D := 1824768, P := 2198964179593, Q := 2036679590400, lo := 957780, hi := 1915557, k := 7760590693765, N0 := 55248472249568535503646664555677850235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3089, 1), (1739201, 1), (426447254021393632880201, 1)], hprime := hprime_14051, heq := rfl },
  { C := 3380195, D := 1824768, P := 2198924187701, Q := 2036642549760, lo := 957856, hi := 1915709, k := 7759834929665, N0 := 55246462688988100686217987295642625535, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (6409433058979, 1), (6744064642529154107, 1)], hprime := hprime_14052, heq := rfl },
  { C := 3380195, D := 1824768, P := 2198864199863, Q := 2036586988800, lo := 957970, hi := 1915937, k := 7758701283515, N0 := 55243448416644351904724865421778204485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2290833440457986809235947145833639, 1)], hprime := hprime_14053, heq := rfl },
  { C := 3380195, D := 1824768, P := 2198724228241, Q := 2036457346560, lo := 958235, hi := 1916468, k := 7756056109165, N0 := 55236415434301154156273753124973830035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (1019, 1), (15086127319093773554705160839, 1)], hprime := hprime_14054, heq := rfl },
  { C := 3380195, D := 1824768, P := 2198664240403, Q := 2036401785600, lo := 958349, hi := 1916696, k := 7754922463015, N0 := 55233401436065019153380207315863072985, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (11282841441423437807423216814313, 1)], hprime := hprime_14055, heq := rfl },
  { C := 3380195, D := 1824768, P := 2198444284997, Q := 2036198062080, lo := 958767, hi := 1917532, k := 7750765760465, N0 := 55222350812742066174509451248658034735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (937, 1), (1543, 1), (5687722387, 1), (278473399588631017, 1)], hprime := hprime_14056, heq := rfl },
  { C := 3380195, D := 1824768, P := 2198364301213, Q := 2036123980800, lo := 958920, hi := 1917836, k := 7749254232265, N0 := 55218332678368606142610570561700775735, pe := [(5, 1), (7, 1), (13, 1), (23, 2), (53, 1), (35129, 1), (4161151, 1), (3054112189, 1), (9695631511, 1)], hprime := hprime_14057, heq := rfl },
  { C := 3380195, D := 1824768, P := 2198264321483, Q := 2036031379200, lo := 959110, hi := 1918217, k := 7747364822015, N0 := 55213310215982491436686651751569449985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15639848093725201, 1), (146394239691902539, 1)], hprime := hprime_14058, heq := rfl },
  { C := 3380195, D := 1824768, P := 2198064362023, Q := 2035846176000, lo := 959491, hi := 1918978, k := 7743586001515, N0 := 55203265976479296471337754293190958485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (449, 1), (4603, 1), (130261, 1), (64908935506303454507, 1)], hprime := hprime_14059, heq := rfl },
  { C := 3380195, D := 1824768, P := 2198024370131, Q := 2035809135360, lo := 959567, hi := 1919131, k := 7742830237415, N0 := 55201257238221702989707805227416725785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (241, 1), (23291, 1), (31369902769140293643735053, 1)], hprime := hprime_14060, heq := rfl },
  { C := 3380195, D := 1824768, P := 2197944386347, Q := 2035735054080, lo := 959719, hi := 1919435, k := 7741318709215, N0 := 55197239871349561537887737521769725985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1091009891789, 1), (31313138887977035053, 1)], hprime := hprime_14061, heq := rfl },
  { C := 3380195, D := 1824768, P := 2197844406617, Q := 2035642452480, lo := 959910, hi := 1919817, k := 7739429298965, N0 := 55192218368340095057062334938276224235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (88427, 1), (15832154621333, 1), (1634803918627279, 1)], hprime := hprime_14062, heq := rfl },
  { C := 3380195, D := 1824768, P := 2197784418779, Q := 2035586891520, lo := 960024, hi := 1920046, k := 7738295652815, N0 := 55189205576177460680006923814081588785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (99041, 1), (574180802387, 1), (40244190102775177, 1)], hprime := hprime_14063, heq := rfl },
  { C := 3380195, D := 1824768, P := 2197644447157, Q := 2035457249280, lo := 960291, hi := 1920580, k := 7735650478465, N0 := 55182176047590196541910469933173380735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (503, 1), (1300925183, 1), (3496964715998160469661, 1)], hprime := hprime_14064, heq := rfl },
  { C := 3380195, D := 1824768, P := 2197544467427, Q := 2035364647680, lo := 960482, hi := 1920962, k := 7733761068215, N0 := 55177155229849764507584007511564038985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (466213421, 1), (11493687711779817542717, 1)], hprime := hprime_14065, heq := rfl },
  { C := 3380195, D := 1824768, P := 1822240556953, Q := 1687756761600, lo := 9604862, hi := 19209721, k := 641292871765, N0 := 37939794299577990593073933493904824235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (9439, 1), (546912367, 1), (3671858048004988291, 1)], hprime := hprime_14066, heq := rfl },
  { C := 3380195, D := 1824768, P := 2197524471481, Q := 2035346127360, lo := 960520, hi := 1921038, k := 7733383186165, N0 := 55176151093712439478578672633717537035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2288042757359006405912447548568009, 1)], hprime := hprime_14067, heq := rfl },
  { C := 3380195, D := 1824768, P := 2197424491751, Q := 2035253525760, lo := 960711, hi := 1921420, k := 7731493775915, N0 := 55171130550079621222851786276861859285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (34501, 1), (38239, 1), (1734148991603964520065781, 1)], hprime := hprime_14068, heq := rfl },
  { C := 3380195, D := 1824768, P := 2197224532291, Q := 2035068322560, lo := 961094, hi := 1922185, k := 7727714955415, N0 := 55161090148083019157896953725034663785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (204726953, 1), (11173019365836866456294203, 1)], hprime := hprime_14069, heq := rfl },
  { C := 3380195, D := 1824768, P := 2197184540399, Q := 2035031281920, lo := 961170, hi := 1922338, k := 7726959191315, N0 := 55159082177326744256345817640570690285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2287334944114731256742517837054559, 1)], hprime := hprime_14070, heq := rfl },
  { C := 3380195, D := 1824768, P := 2197164544453, Q := 2035012761600, lo := 961209, hi := 1922414, k := 7726581309265, N0 := 55158078205653987494500228401576386735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (277, 1), (1493, 1), (8828653212683, 1), (15279317950783, 1)], hprime := hprime_14071, heq := rfl },
  { C := 3380195, D := 1824768, P := 2197124552561, Q := 2034975720960, lo := 961285, hi := 1922567, k := 7725825545165, N0 := 55156070289719235348669007530063146035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (691, 1), (1321, 1), (16607, 1), (21554401059868904369531, 1)], hprime := hprime_14072, heq := rfl },
  { C := 3380195, D := 1824768, P := 2197044568777, Q := 2034901639680, lo := 961438, hi := 1922873, k := 7724314016965, N0 := 55152054567492776568446396212938130235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (1251557103804407, 1), (1917480072648359, 1)], hprime := hprime_14073, heq := rfl },
  { C := 3380195, D := 1824768, P := 2196864605263, Q := 2034734956800, lo := 961783, hi := 1923563, k := 7720913078515, N0 := 55143019726993091181214694075676489485, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (53178345743499502076980644176573, 1)], hprime := hprime_14074, heq := rfl },
  { C := 3380195, D := 1824768, P := 2196824613371, Q := 2034697916160, lo := 961860, hi := 1923716, k := 7720157314415, N0 := 55141012085165952813983049268916912785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (503, 1), (3963119, 1), (3249433573743907942979, 1)], hprime := hprime_14075, heq := rfl },
  { C := 3380195, D := 1824768, P := 2196764625533, Q := 2034642355200, lo := 961975, hi := 1923946, k := 7719023668265, N0 := 55138000690952148707785476074965963735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2286460737754598743843478170224589, 1)], hprime := hprime_14076, heq := rfl },
  { C := 3380195, D := 1824768, P := 2196624653911, Q := 2034512712960, lo := 962243, hi := 1924483, k := 7716378493915, N0 := 55130974424245488535023977364626357285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4057, 1), (563512293015954215103487488287, 1)], hprime := hprime_14077, heq := rfl },
  { C := 3380195, D := 1824768, P := 2196444690397, Q := 2034346030080, lo := 962588, hi := 1925174, k := 7712977555465, N0 := 55121941310623769952969604435312799735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (133723, 1), (387720079, 1), (44087232171965313017, 1)], hprime := hprime_14078, heq := rfl },
  { C := 3380195, D := 1824768, P := 2196384702559, Q := 2034290469120, lo := 962704, hi := 1925404, k := 7711843909315, N0 := 55118930437214432026111225764393812285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2285669933121062907987195760497359, 1)], hprime := hprime_14079, heq := rfl },
  { C := 3380195, D := 1824768, P := 2196344710667, Q := 2034253428480, lo := 962780, hi := 1925558, k := 7711088145215, N0 := 55116923233959475704638902661240097985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (41, 1), (53, 1), (1049, 1), (141961591, 1), (679384912775386331, 1)], hprime := hprime_14080, heq := rfl },
  { C := 3380195, D := 1824768, P := 2196324714721, Q := 2034234908160, lo := 962819, hi := 1925635, k := 7710710263165, N0 := 55115919646037378232832719912900924035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (113, 1), (157, 1), (50839387, 1), (90120623, 1), (460953769109, 1)], hprime := hprime_14081, heq := rfl },
  { C := 3380195, D := 1824768, P := 2196044771477, Q := 2033975623680, lo := 963357, hi := 1926711, k := 7705419914465, N0 := 55101870374504661852644677662790312735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (52202147, 1), (3879878383, 1), (11281649337758489, 1)], hprime := hprime_14082, heq := rfl },
  { C := 3380195, D := 1824768, P := 2196024775531, Q := 2033957103360, lo := 963396, hi := 1926788, k := 7705042032415, N0 := 55100866923636371270138282946827970785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (367, 1), (15364763, 1), (142428661, 1), (31966260740651, 1)], hprime := hprime_14083, heq := rfl },
  { C := 3380195, D := 1824768, P := 2195844812017, Q := 2033790420480, lo := 963742, hi := 1927481, k := 7701641093965, N0 := 55091836276983176695480094600297389235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2437, 1), (4044751, 1), (85704907, 1), (2704250842512521, 1)], hprime := hprime_14084, heq := rfl },
  { C := 3380195, D := 1824768, P := 2195744832287, Q := 2033697818880, lo := 963935, hi := 1927866, k := 7699751683715, N0 := 55086819570856951340147273149993007485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 2), (149, 1), (4283, 1), (26591, 1), (79194649, 1), (1034565563341, 1)], hprime := hprime_14085, heq := rfl },
  { C := 3380195, D := 1824768, P := 2195684844449, Q := 2033642257920, lo := 964050, hi := 1928097, k := 7698618037565, N0 := 55083809656824261638387410705711844035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (751, 1), (305044207009, 1), (766991642097431227, 1)], hprime := hprime_14086, heq := rfl },
  { C := 3380195, D := 1824768, P := 2195624856611, Q := 2033586696960, lo := 964166, hi := 1928329, k := 7697484391415, N0 := 55080799825023856070207421080856779785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (436627, 1), (3665881, 1), (83941185680904071321, 1)], hprime := hprime_14087, heq := rfl },
  { C := 3380195, D := 1824768, P := 2195544872827, Q := 2033512615680, lo := 964320, hi := 1928637, k := 7695972863215, N0 := 55076786843873535075980570411268403985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2281133573, 1), (1001222528596505844188143, 1)], hprime := hprime_14088, heq := rfl },
  { C := 3380195, D := 1824768, P := 2195424897151, Q := 2033401493760, lo := 964552, hi := 1929100, k := 7693705570915, N0 := 55070767646255667363239870471639504285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (157, 1), (1789, 1), (625432605906282718171624691, 1)], hprime := hprime_14089, heq := rfl },
  { C := 3380195, D := 1824768, P := 2195324917421, Q := 2033308892160, lo := 964745, hi := 1929486, k := 7691816160665, N0 := 55065751899506090233005565247972946535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12553, 1), (197767, 1), (919799042217149560123459, 1)], hprime := hprime_14090, heq := rfl },
  { C := 3380195, D := 1824768, P := 2195024978231, Q := 2033031087360, lo := 965324, hi := 1930645, k := 7686147929915, N0 := 55050706029795427735300529900741593285, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (10520003712968184846860049417727, 1)], hprime := hprime_14091, heq := rfl },
  { C := 3380195, D := 1824768, P := 1822060593439, Q := 1687590078720, lo := 9655117, hi := 19310230, k := 637891933315, N0 := 37932300821012105026978358679446588285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1020893, 1), (53130474668811226168645847, 1)], hprime := hprime_14092, heq := rfl },
  { C := 3380195, D := 1824768, P := 2194885006609, Q := 2032901445120, lo := 965595, hi := 1931187, k := 7683502755565, N0 := 55043685327473327268110425304901366035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (7413331, 1), (13382407517, 1), (469544237359783, 1)], hprime := hprime_14093, heq := rfl },
  { C := 3380195, D := 1824768, P := 2194845014717, Q := 2032864404480, lo := 965672, hi := 1931342, k := 7682746991465, N0 := 55041679494756439839635982525515971735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149714209, 1), (992196523, 1), (15365393612531527, 1)], hprime := hprime_14094, heq := rfl },
  { C := 3380195, D := 1824768, P := 2194785026879, Q := 2032808843520, lo := 965788, hi := 1931574, k := 7681613345315, N0 := 55038670814208012141574212372626296285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1283, 1), (6141061, 1), (66966311897, 1), (4325678340169, 1)], hprime := hprime_14095, heq := rfl },
  { C := 3380195, D := 1824768, P := 2194725039041, Q := 2032753282560, lo := 965905, hi := 1931806, k := 7680479699165, N0 := 55035662215891868577092315039162720035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (311, 1), (3111518893163, 1), (2358436018353629413, 1)], hprime := hprime_14096, heq := rfl },
  { C := 3380195, D := 1824768, P := 2194585067419, Q := 2032623640320, lo := 966176, hi := 1932348, k := 7677834524815, N0 := 55028642472946416335000726669960316785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (12329, 1), (15661741, 1), (176383858931075855893, 1)], hprime := hprime_14097, heq := rfl },
  { C := 3380195, D := 1824768, P := 2194465091743, Q := 2032512518400, lo := 966408, hi := 1932813, k := 7675567232515, N0 := 55022625906761640896815956951966591485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (767527, 1), (287772308947, 1), (1475751873462533, 1)], hprime := hprime_14098, heq := rfl },
  { C := 3380195, D := 1824768, P := 1822020601547, Q := 1687553038080, lo := 9666357, hi := 19332712, k := 637136169215, N0 := 37930635704059144397776964388865545985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (116027, 1), (13556381804172727846387118657, 1)], hprime := hprime_14099, heq := rfl },
  { C := 3380195, D := 1824768, P := 2194225140391, Q := 2032290274560, lo := 966874, hi := 1933745, k := 7671032647915, N0 := 55010593761179499623404891349092331285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (54525547, 1), (1818993717890184291238339, 1)], hprime := hprime_14100, heq := rfl },
  { C := 3380195, D := 1824768, P := 2194185148499, Q := 2032253233920, lo := 966951, hi := 1933900, k := 7670276883815, N0 := 55008588531499362507849515912164997785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (325870611246701001201679546886437, 1)], hprime := hprime_14101, heq := rfl },
  { C := 3380195, D := 1824768, P := 2194065172823, Q := 2032142112000, lo := 967184, hi := 1934366, k := 7668009591515, N0 := 55002573061745042184063050453185928485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (113, 1), (467, 1), (6361, 1), (6264295651, 1), (57088571127901, 1)], hprime := hprime_14102, heq := rfl },
  { C := 3380195, D := 1824768, P := 2193925201201, Q := 2032012469760, lo := 967456, hi := 1934910, k := 7665364417165, N0 := 54995555429428216037188197782586738035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (67, 1), (359, 1), (2593, 1), (111792463, 1), (19240090579581251, 1)], hprime := hprime_14103, heq := rfl },
  { C := 3380195, D := 1824768, P := 2193885209309, Q := 2031975429120, lo := 967534, hi := 1935065, k := 7664608653065, N0 := 54993550473855692700232398410413068535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (41, 1), (53, 1), (61, 1), (2294861183, 1), (12817186022222585833, 1)], hprime := hprime_14104, heq := rfl },
  { C := 3380195, D := 1824768, P := 2193645257957, Q := 2031753185280, lo := 968001, hi := 1935999, k := 7660074068465, N0 := 54981521507921871258576415158681310735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (3037, 1), (122901230069, 1), (6450278809621879, 1)], hprime := hprime_14105, heq := rfl },
  { C := 3380195, D := 1824768, P := 2193625262011, Q := 2031734664960, lo := 968040, hi := 1936077, k := 7659696186415, N0 := 54980519153484035790468324701733624785, pe := [(5, 1), (7, 2), (13, 1), (53, 2), (3766703, 1), (1631497011195252588706343, 1)], hprime := hprime_14106, heq := rfl },
  { C := 3380195, D := 1824768, P := 1821960613709, Q := 1687497477120, lo := 9683268, hi := 19366534, k := 636002523065, N0 := 37928138097156606898624766969182398535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (197, 1), (677, 1), (658613, 1), (329950721, 1), (1750565189647, 1)], hprime := hprime_14107, heq := rfl },
  { C := 3380195, D := 1824768, P := 2193445298497, Q := 2031567982080, lo := 968391, hi := 1936778, k := 7656295247965, N0 := 54971498374704937245394874686334947235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (4519, 1), (17394420686344701966724511539, 1)], hprime := hprime_14108, heq := rfl },
  { C := 3380195, D := 1824768, P := 2193325322821, Q := 2031456860160, lo := 968624, hi := 1937246, k := 7654027955665, N0 := 54965484933346958883245272106532991535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10337, 1), (32939, 1), (108798941, 1), (61528057325558443, 1)], hprime := hprime_14109, heq := rfl },
  { C := 3380195, D := 1824768, P := 2193265334983, Q := 2031401299200, lo := 968741, hi := 1937480, k := 7652894309515, N0 := 54962478336016395902540280045771162485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (431, 1), (199999, 1), (25045681, 1), (34054884228836521, 1)], hprime := hprime_14110, heq := rfl },
  { C := 3380195, D := 1824768, P := 2193165355253, Q := 2031308697600, lo := 968937, hi := 1937870, k := 7651004899265, N0 := 54957467523203866787098343987670556735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (349, 1), (9907, 1), (194805661, 1), (109146192117415153, 1)], hprime := hprime_14111, heq := rfl },
  { C := 3380195, D := 1824768, P := 2193085371469, Q := 2031234616320, lo := 969093, hi := 1938182, k := 7649493371065, N0 := 54953459037418411761904540780042270535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (175292936210843591642305430006993, 1)], hprime := hprime_14112, heq := rfl },
  { C := 3380195, D := 1824768, P := 2192685452549, Q := 2030864209920, lo := 969874, hi := 1939745, k := 7641935730065, N0 := 54933418801352046864732133259930151535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9341, 1), (12161555565277, 1), (20052423195764237, 1)], hprime := hprime_14113, heq := rfl },
  { C := 3380195, D := 1824768, P := 2192665456603, Q := 2030845689600, lo := 969913, hi := 1939824, k := 7641557848015, N0 := 54932416885486393442383364506588327985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (229, 1), (641, 1), (12277, 1), (20721721778085164243983, 1)], hprime := hprime_14114, heq := rfl },
  { C := 3380195, D := 1824768, P := 2192565476873, Q := 2030753088000, lo := 970109, hi := 1940215, k := 7639668437765, N0 := 54927407443211933219939308772256042235, pe := [(5, 1), (7, 1), (13, 2), (17, 2), (43, 1), (53, 2), (659, 1), (25163, 1), (63929, 1), (250940391455491, 1)], hprime := hprime_14115, heq := rfl },
  { C := 3380195, D := 1824768, P := 2192485493089, Q := 2030679006720, lo := 970265, hi := 1940528, k := 7638156909565, N0 := 54923400053856933309143809823642412035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (366397, 1), (17210331337, 1), (361184419424093981, 1)], hprime := hprime_14116, heq := rfl },
  { C := 3380195, D := 1824768, P := 2192365517413, Q := 2030567884800, lo := 970500, hi := 1940998, k := 7635889617265, N0 := 54917389243932047221550137465475630735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1768517, 1), (162974936941, 1), (1128741560164291, 1)], hprime := hprime_14117, heq := rfl },
  { C := 3380195, D := 1824768, P := 2192325525521, Q := 2030530844160, lo := 970579, hi := 1941155, k := 7635133853165, N0 := 54915385713719115533312133630021014035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (86467, 1), (200351, 1), (780807023, 1), (424063260967, 1)], hprime := hprime_14118, heq := rfl },
  { C := 3380195, D := 1824768, P := 2192065578223, Q := 2030290080000, lo := 971089, hi := 1942174, k := 7630221386515, N0 := 54902363658184804340213730910015413485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (307, 1), (2237, 1), (54346249875003065519520061, 1)], hprime := hprime_14119, heq := rfl },
  { C := 3380195, D := 1824768, P := 2191785634979, Q := 2030030795520, lo := 971638, hi := 1943273, k := 7624931037815, N0 := 54888341632948897552823549496419003785, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (213553, 1), (1450021007, 1), (29758834563716507, 1)], hprime := hprime_14120, heq := rfl },
  { C := 3380195, D := 1824768, P := 2191725647141, Q := 2029975234560, lo := 971756, hi := 1943509, k := 7623797391665, N0 := 54885337146246960667335293134260387535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (279906117618367, 1), (8131238123124612427, 1)], hprime := hprime_14121, heq := rfl },
  { C := 3380195, D := 1824768, P := 2191425707951, Q := 2029697429760, lo := 972346, hi := 1944689, k := 7618129160915, N0 := 54870315946221538243592103614858794285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (55496595021033905871350291656199, 1)], hprime := hprime_14122, heq := rfl },
  { C := 3380195, D := 1824768, P := 2191245744437, Q := 2029530746880, lo := 972700, hi := 1945398, k := 7614728222465, N0 := 54861304212993694392304663736331028735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (135919721807, 1), (35688109428674251583, 1)], hprime := hprime_14123, heq := rfl },
  { C := 3380195, D := 1824768, P := 2190985797139, Q := 2029289982720, lo := 973213, hi := 1946423, k := 7609815755815, N0 := 54848288571577545618436340931561165785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (967349, 1), (165289248583, 1), (14224860701660977, 1)], hprime := hprime_14124, heq := rfl },
  { C := 3380195, D := 1824768, P := 2190885817409, Q := 2029197381120, lo := 973410, hi := 1946817, k := 7607926345565, N0 := 54843282966809678296386350103780176035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (521, 1), (907, 1), (779231, 1), (53032813, 1), (351845732779, 1)], hprime := hprime_14125, heq := rfl },
  { C := 3380195, D := 1824768, P := 2190745845787, Q := 2029067738880, lo := 973686, hi := 1947370, k := 7605281171215, N0 := 54836275503885323335555769435541919985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (883, 1), (198096420241928222254699431341, 1)], hprime := hprime_14126, heq := rfl },
  { C := 3380195, D := 1824768, P := 2190585878219, Q := 2028919576320, lo := 974003, hi := 1948002, k := 7602258114815, N0 := 54828267523044145223234257944205526785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (5063734372560965088242654831291, 1)], hprime := hprime_14127, heq := rfl },
  { C := 3380195, D := 1824768, P := 2190525890381, Q := 2028864015360, lo := 974121, hi := 1948239, k := 7601124468665, N0 := 54825264680987891009343457970568894535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (6582047, 1), (20318122306360212611398291, 1)], hprime := hprime_14128, heq := rfl },
  { C := 3380195, D := 1824768, P := 2190465902543, Q := 2028808454400, lo := 974240, hi := 1948477, k := 7599990822515, N0 := 54822261921163920929032530816358361485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3193601, 1), (18152017976303, 1), (39216074177713, 1)], hprime := hprime_14129, heq := rfl },
  { C := 3380195, D := 1824768, P := 2190385918759, Q := 2028734373120, lo := 974398, hi := 1948793, k := 7598479294315, N0 := 54818258369315513918631096774296027285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2273201674033403023787314815438359, 1)], hprime := hprime_14130, heq := rfl },
  { C := 3380195, D := 1824768, P := 2190265943083, Q := 2028623251200, lo := 974635, hi := 1949268, k := 7596212002015, N0 := 54812253315650517181628521775956189985, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (109, 1), (1689253, 1), (146342261711, 1), (634231472689, 1)], hprime := hprime_14131, heq := rfl },
  { C := 3380195, D := 1824768, P := 2190145967407, Q := 2028512129280, lo := 974873, hi := 1949743, k := 7593944709715, N0 := 54806248590914656978945438055320749485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1873, 1), (1213402911345997637874520725743, 1)], hprime := hprime_14132, heq := rfl },
  { C := 3380195, D := 1824768, P := 2190085979569, Q := 2028456568320, lo := 974992, hi := 1949981, k := 7592811063565, N0 := 54803246351895153077973705424142178035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (191, 1), (661, 1), (8907081487547, 1), (87866015113039, 1)], hprime := hprime_14133, heq := rfl },
  { C := 3380195, D := 1824768, P := 1821720662357, Q := 1687275233280, lo := 9751520, hi := 19503036, k := 631467938465, N0 := 37918148491869298237814705484710800735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (347756353129, 1), (645931915982647709563, 1)], hprime := hprime_14134, heq := rfl },
  { C := 3380195, D := 1824768, P := 2189966003893, Q := 2028345446400, lo := 975230, hi := 1950456, k := 7590543771265, N0 := 54797242120552997676769858620063332735, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (15329, 1), (1303469551, 1), (301658363254566083, 1)], hprime := hprime_14135, heq := rfl },
  { C := 3380195, D := 1824768, P := 2189866024163, Q := 2028252844800, lo := 975428, hi := 1950853, k := 7588654361015, N0 := 54792238845699847472816264342688486985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (797, 1), (2850844036779008128544256613487, 1)], hprime := hprime_14136, heq := rfl },
  { C := 3380195, D := 1824768, P := 2189746048487, Q := 2028141722880, lo := 975666, hi := 1951329, k := 7586387068715, N0 := 54786235217394442384531484881067702485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1979, 1), (24847, 1), (48821, 1), (2216569, 1), (426949502072647, 1)], hprime := hprime_14137, heq := rfl },
  { C := 3380195, D := 1824768, P := 2189726052541, Q := 2028123202560, lo := 975706, hi := 1951408, k := 7586009186665, N0 := 54785234644656096477320638845018832535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (400782701063, 1), (13151946143516809253, 1)], hprime := hprime_14138, heq := rfl },
  { C := 3380195, D := 1824768, P := 2189566084973, Q := 2027975040000, lo := 976023, hi := 1952044, k := 7582986130265, N0 := 54777230391678465753953361834332269735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1001792295068311, 1), (323919487450377757, 1)], hprime := hprime_14139, heq := rfl },
  { C := 3380195, D := 1824768, P := 2189486101189, Q := 2027900958720, lo := 976182, hi := 1952362, k := 7581474602065, N0 := 54773228484475741415149384180791919535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (243197323583, 1), (9339471104520093031723, 1)], hprime := hprime_14140, heq := rfl },
  { C := 3380195, D := 1824768, P := 2189446109297, Q := 2027863918080, lo := 976262, hi := 1952521, k := 7580718837965, N0 := 54771227585695902001467310566972477235, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (15559, 1), (8212070729, 1), (44108856642032933, 1)], hprime := hprime_14141, heq := rfl },
  { C := 3380195, D := 1824768, P := 2189426113351, Q := 2027845397760, lo := 976302, hi := 1952600, k := 7580340955915, N0 := 54770227150011362983556252563300439285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2879, 1), (5209727823479, 1), (21632291986816457, 1)], hprime := hprime_14142, heq := rfl },
  { C := 3380195, D := 1824768, P := 2189266145783, Q := 2027697235200, lo := 976620, hi := 1953236, k := 7577317899515, N0 := 54762223993464187374587279811628532485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (213848111, 1), (10619116679693177745429449, 1)], hprime := hprime_14143, heq := rfl },
  { C := 3380195, D := 1824768, P := 2189246149837, Q := 2027678714880, lo := 976659, hi := 1953316, k := 7576940017465, N0 := 54761223640011932490256094627382593735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9323603, 1), (75199171, 1), (3238836700270293253, 1)], hprime := hprime_14144, heq := rfl },
  { C := 3380195, D := 1824768, P := 2189186161999, Q := 2027623153920, lo := 976779, hi := 1953555, k := 7575806371315, N0 := 54758222634476690592982454287595510285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (174670162632503518694022087394043, 1)], hprime := hprime_14145, heq := rfl },
  { C := 3380195, D := 1824768, P := 2189026194431, Q := 2027474991360, lo := 977097, hi := 1954192, k := 7572783314915, N0 := 54750220355073879075532124943135328285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (27353979228582859278973055785973, 1)], hprime := hprime_14146, heq := rfl },
  { C := 3380195, D := 1824768, P := 2188966206593, Q := 2027419430400, lo := 977217, hi := 1954431, k := 7571649668765, N0 := 54747219651057012334718018274577275235, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (331, 1), (4642789, 1), (307035217, 1), (117353436787343, 1)], hprime := hprime_14147, heq := rfl },
  { C := 3380195, D := 1824768, P := 1821640678573, Q := 1687201152000, lo := 9774488, hi := 19548974, k := 629956410265, N0 := 37914818915821650048050899458957509735, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (1519396687, 1), (94123904503, 1), (207431515633, 1)], hprime := hprime_14148, heq := rfl },
  { C := 3380195, D := 1824768, P := 2188786243079, Q := 2027252747520, lo := 977576, hi := 1955148, k := 7568248730315, N0 := 54738218032400116913754935185459711285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (21213855738914630988877258768037, 1)], hprime := hprime_14149, heq := rfl },
  { C := 3380195, D := 1824768, P := 2188426316051, Q := 2026919381760, lo := 978294, hi := 1956585, k := 7561446853415, N0 := 54720217015357997678485335131729261785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6521, 1), (46091413008463, 1), (7549641377206133, 1)], hprime := hprime_14150, heq := rfl },
  { C := 3380195, D := 1824768, P := 2188286344429, Q := 2026789739520, lo := 978574, hi := 1957145, k := 7558801679065, N0 := 54713217419322158163462587521921162535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (159671, 1), (59870669211803, 1), (237336662143793, 1)], hprime := hprime_14151, heq := rfl },
  { C := 3380195, D := 1824768, P := 2188126376861, Q := 2026641576960, lo := 978894, hi := 1957785, k := 7555778622665, N0 := 54705218429210711989207170954504948535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1789, 1), (1268034733169880905095893128881, 1)], hprime := hprime_14152, heq := rfl },
  { C := 3380195, D := 1824768, P := 2188046393077, Q := 2026567495680, lo := 979054, hi := 1958105, k := 7554267094465, N0 := 54701219153441079924959123522599772735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2268348295809292138708651193141189, 1)], hprime := hprime_14153, heq := rfl },
  { C := 3380195, D := 1824768, P := 2187986405239, Q := 2026511934720, lo := 979174, hi := 1958345, k := 7553133448315, N0 := 54698219792551520699282939571334673285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (78960930199, 1), (1511889562742551367339, 1)], hprime := hprime_14154, heq := rfl },
  { C := 3380195, D := 1824768, P := 2187946413347, Q := 2026474894080, lo := 979254, hi := 1958505, k := 7552377684215, N0 := 54696220264309750178598746281283550985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2268141002044775043690596984502739, 1)], hprime := hprime_14155, heq := rfl },
  { C := 3380195, D := 1824768, P := 2187886425509, Q := 2026419333120, lo := 979374, hi := 1958746, k := 7551244038065, N0 := 54693221040473997842222350362395283535, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (67, 1), (197, 1), (733, 1), (2576082924342643823941397, 1)], hprime := hprime_14156, heq := rfl },
  { C := 3380195, D := 1824768, P := 2187746453887, Q := 2026289690880, lo := 979655, hi := 1959307, k := 7548598863715, N0 := 54686223171316125132376931960535267485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1361, 1), (23255180597861, 1), (10235634805831637, 1)], hprime := hprime_14157, heq := rfl },
  { C := 3380195, D := 1824768, P := 2187646474157, Q := 2026197089280, lo := 979855, hi := 1959708, k := 7546709453465, N0 := 54681224967453829832515494881103205735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (737262013410917, 1), (106054991368253773, 1)], hprime := hprime_14158, heq := rfl },
  { C := 3380195, D := 1824768, P := 2187526498481, Q := 2026085967360, lo := 980096, hi := 1960189, k := 7544442161165, N0 := 54675227424337450629141304057013762035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (35139527539, 1), (64521939549536714468731, 1)], hprime := hprime_14159, heq := rfl },
  { C := 3380195, D := 1824768, P := 2187386526859, Q := 2025956325120, lo := 980377, hi := 1960751, k := 7541796986815, N0 := 54668230706431555789414105127119134785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (359, 1), (1919773, 1), (113424122067296648521253, 1)], hprime := hprime_14160, heq := rfl },
  { C := 3380195, D := 1824768, P := 2187166571453, Q := 2025752601600, lo := 980819, hi := 1961635, k := 7537640284265, N0 := 54657236768563132224935679250971811735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5408701, 1), (37576983833, 1), (11151813914783033, 1)], hprime := hprime_14161, heq := rfl },
  { C := 3380195, D := 1824768, P := 2187046595777, Q := 2025641479680, lo := 981060, hi := 1962118, k := 7535372991965, N0 := 54651240541163299158839453537699955235, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (6091, 1), (421469, 1), (18016168788227905577759, 1)], hprime := hprime_14162, heq := rfl },
  { C := 3380195, D := 1824768, P := 2186926620101, Q := 2025530357760, lo := 981302, hi := 1962600, k := 7533105699665, N0 := 54645244642692602627062719102132495535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (27301531887962850011897168988023, 1)], hprime := hprime_14163, heq := rfl },
  { C := 3380195, D := 1824768, P := 2186786648479, Q := 2025400715520, lo := 981584, hi := 1963164, k := 7530460525315, N0 := 54638249843540004237532552625513516285, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (167, 1), (599, 1), (78373343945546615899354607, 1)], hprime := hprime_14164, heq := rfl },
  { C := 3380195, D := 1824768, P := 2186746656587, Q := 2025363674880, lo := 981664, hi := 1963325, k := 7529704761215, N0 := 54636251411728688831246663594477049985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (689365043, 1), (9154822386934531240447, 1)], hprime := hprime_14165, heq := rfl },
  { C := 3380195, D := 1824768, P := 2186726660641, Q := 2025345154560, lo := 981704, hi := 1963406, k := 7529326879165, N0 := 54635252209528411817033697882196500035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (38867, 1), (28754876911, 1), (2027183920447535557, 1)], hprime := hprime_14166, heq := rfl },
  { C := 3380195, D := 1824768, P := 190806600443, Q := 176724979200, lo := 981823, hi := 1963643, k := 656905224815, N0 := 415978361662839045987503745821687185, pe := [(5, 1), (7, 1), (113, 1), (4872665333, 1), (21585279090704239421279, 1)], hprime := hprime_14167, heq := rfl },
  { C := 3380195, D := 1824768, P := 2186666672803, Q := 2025289593600, lo := 981825, hi := 1963648, k := 7528193233015, N0 := 54632254657749103530114715958305582985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2265488478446987498657048142579539, 1)], hprime := hprime_14168, heq := rfl },
  { C := 3380195, D := 1824768, P := 2186366733613, Q := 2025011788800, lo := 982430, hi := 1964858, k := 7522525002265, N0 := 54617268132336824099217898630242485735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1051, 1), (173267, 1), (3929479, 1), (12336497, 1), (256564938059, 1)], hprime := hprime_14169, heq := rfl },
  { C := 3380195, D := 1824768, P := 2186326741721, Q := 2024974748160, lo := 982511, hi := 1965019, k := 7521769238165, N0 := 54615270084276167982971416089861149035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (2159903, 1), (2358410218663, 1), (34200296525237, 1)], hprime := hprime_14170, heq := rfl },
  { C := 3380195, D := 1824768, P := 2186126782261, Q := 2024789544960, lo := 982915, hi := 1965827, k := 7517990417665, N0 := 54605280392188114958938155517461793535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1219309607204107, 1), (1857091830607453487, 1)], hprime := hprime_14171, heq := rfl },
  { C := 3380195, D := 1824768, P := 2186066794423, Q := 2024733984000, lo := 983036, hi := 1966070, k := 7516856771515, N0 := 54602283662731648007817901787831868485, pe := [(5, 1), (7, 3), (13, 2), (53, 1), (277, 1), (821, 1), (15630079322156199626274091, 1)], hprime := hprime_14172, heq := rfl },
  { C := 3380195, D := 1824768, P := 2185966814693, Q := 2024641382400, lo := 983239, hi := 1966474, k := 7514967361265, N0 := 54597289296375945608350529614951102735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (56024459, 1), (7927347247, 1), (83569619711813, 1)], hprime := hprime_14173, heq := rfl },
  { C := 3380195, D := 1824768, P := 2185846839017, Q := 2024530260480, lo := 983481, hi := 1966960, k := 7512700068965, N0 := 54591296358267477885449216678723214235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1987, 1), (7390684570387, 1), (154153577074097281, 1)], hprime := hprime_14174, heq := rfl },
  { C := 3380195, D := 1824768, P := 2185826843071, Q := 2024511740160, lo := 983522, hi := 1967040, k := 7512322186915, N0 := 54590297567228621539135615063573160285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (6883, 1), (397939, 1), (26660741726482497875897, 1)], hprime := hprime_14175, heq := rfl },
  { C := 3380195, D := 1824768, P := 2185786851179, Q := 2024474699520, lo := 983603, hi := 1967202, k := 7511566422815, N0 := 54588300012561670224368369439748418785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2785019, 1), (39425501, 1), (2945159910618176323, 1)], hprime := hprime_14176, heq := rfl },
  { C := 3380195, D := 1824768, P := 1821420723167, Q := 1686997428480, lo := 9838225, hi := 19676446, k := 625799707715, N0 := 37905663335486555417349267066208535485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7121, 1), (220737362485877644328069244959, 1)], hprime := hprime_14177, heq := rfl },
  { C := 3380195, D := 1824768, P := 2185666875503, Q := 2024363577600, lo := 983846, hi := 1967688, k := 7509299130515, N0 := 54582307567846907302946293420077125485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1109411, 1), (2040197252615406454924108949, 1)], hprime := hprime_14178, heq := rfl },
  { C := 3380195, D := 1824768, P := 2185546899827, Q := 2024252455680, lo := 984089, hi := 1968175, k := 7507031838215, N0 := 54576315452061280915843708678110228985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (257, 1), (1861, 1), (1806803, 1), (201457432294129481713, 1)], hprime := hprime_14179, heq := rfl },
  { C := 3380195, D := 1824768, P := 2185466916043, Q := 2024178374400, lo := 984251, hi := 1968499, k := 7505520310015, N0 := 54572320890942605843508369559968073985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (11848184015932080648356722111429, 1)], hprime := hprime_14180, heq := rfl },
  { C := 3380195, D := 1824768, P := 1821400727221, Q := 1686978908160, lo := 9844061, hi := 19688119, k := 625421825665, N0 := 37904831064823069570278124788909361535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1571836245690361582843795346834309, 1)], hprime := hprime_14181, heq := rfl },
  { C := 3380195, D := 1824768, P := 2185346940367, Q := 2024067252480, lo := 984494, hi := 1968986, k := 7503253017715, N0 := 54566329323372207013604936947508505485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (89, 1), (416790327670428027957650253091, 1)], hprime := hprime_14182, heq := rfl },
  { C := 3380195, D := 1824768, P := 2185066997123, Q := 2023807968000, lo := 985063, hi := 1970123, k := 7497962669015, N0 := 54552350278210140710628282487286610985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (151, 1), (349, 1), (1480218499437150155484041309, 1)], hprime := hprime_14183, heq := rfl },
  { C := 3380195, D := 1824768, P := 2185047001177, Q := 2023789447680, lo := 985103, hi := 1970204, k := 7497584786965, N0 := 54551351843511182276494129756316320235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2262133603297167002964716141667689, 1)], hprime := hprime_14184, heq := rfl },
  { C := 3380195, D := 1824768, P := 2184867037663, Q := 2023622764800, lo := 985469, hi := 1970936, k := 7494183848515, N0 := 54542366342381977037186119274714199485, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (311, 1), (1061, 1), (167181062167390888484955949, 1)], hprime := hprime_14185, heq := rfl },
  { C := 3380195, D := 1824768, P := 2184827045771, Q := 2023585724160, lo := 985551, hi := 1971098, k := 7493428084415, N0 := 54540369664859389813937517058101182785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (67217, 1), (1950139, 1), (401252417841039946451, 1)], hprime := hprime_14186, heq := rfl },
  { C := 3380195, D := 1824768, P := 2184767057933, Q := 2023530163200, lo := 985673, hi := 1971342, k := 7492294438265, N0 := 54537374717102412423714507749370073735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (4057847, 1), (42871427219988307116444599, 1)], hprime := hprime_14187, heq := rfl },
  { C := 3380195, D := 1824768, P := 2184687074149, Q := 2023456081920, lo := 985835, hi := 1971668, k := 7490782910065, N0 := 54533381581343329000096964167946971535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1009929922999, 1), (2239153788375161944691, 1)], hprime := hprime_14188, heq := rfl },
  { C := 3380195, D := 1824768, P := 2184647082257, Q := 2023419041280, lo := 985917, hi := 1971831, k := 7490027145965, N0 := 54531385068285310044008107590186153235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (4978658329, 1), (1053827844296959515911, 1)], hprime := hprime_14189, heq := rfl },
  { C := 3380195, D := 1824768, P := 2184347143067, Q := 2023141236480, lo := 986528, hi := 1973053, k := 7484358915215, N0 := 54516412385307526432389881532183087985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2179, 1), (30707, 1), (47981, 1), (704167679324623933423, 1)], hprime := hprime_14190, heq := rfl },
  { C := 3380195, D := 1824768, P := 2184167179553, Q := 2022974553600, lo := 986895, hi := 1973788, k := 7480957976765, N0 := 54507429762308265868377419730494439235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (137662939, 1), (566178537817912796161919, 1)], hprime := hprime_14191, heq := rfl },
  { C := 3380195, D := 1824768, P := 2184147183607, Q := 2022956033280, lo := 986936, hi := 1973869, k := 7480580094715, N0 := 54506431738770728102142631096654644485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2260270857921241057521983458289639, 1)], hprime := hprime_14192, heq := rfl },
  { C := 3380195, D := 1824768, P := 2184087195769, Q := 2022900472320, lo := 987059, hi := 1974114, k := 7479446448565, N0 := 54503437722979637559158180408085993035, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (406423, 1), (2023661, 1), (51849517639193709551, 1)], hprime := hprime_14193, heq := rfl },
  { C := 3380195, D := 1824768, P := 2184027207931, Q := 2022844911360, lo := 987181, hi := 1974359, k := 7478312802415, N0 := 54500443789420831149753602538943440785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (106906134466661, 1), (21140251315943024719, 1)], hprime := hprime_14194, heq := rfl },
  { C := 3380195, D := 1824768, P := 1821300747491, Q := 1686886306560, lo := 9873348, hi := 19746693, k := 623532415415, N0 := 37900669848559447224222201434790323785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1261891, 1), (177926131554699435156830407, 1)], hprime := hprime_14195, heq := rfl },
  { C := 3380195, D := 1824768, P := 2183927228201, Q := 2022752309760, lo := 987385, hi := 1974768, k := 7476423392165, N0 := 54495454082894562986479023466874963035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (3701, 1), (5079233, 1), (286907410452429583367, 1)], hprime := hprime_14196, heq := rfl },
  { C := 3380195, D := 1824768, P := 2183787256579, Q := 2022622667520, lo := 987672, hi := 1975340, k := 7473778217815, N0 := 54488468877508446847934019256634223785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (677, 1), (38452445211709, 1), (768115031355251, 1)], hprime := hprime_14197, heq := rfl },
  { C := 3380195, D := 1824768, P := 2183747264687, Q := 2022585626880, lo := 987753, hi := 1975504, k := 7473022453715, N0 := 54486473186773269227643890873134397485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1487, 1), (13327, 1), (114013969212662952788142911, 1)], hprime := hprime_14198, heq := rfl },
  { C := 3380195, D := 1824768, P := 2183727268741, Q := 2022567106560, lo := 987794, hi := 1975585, k := 7472644571665, N0 := 54485475355111061106428805484622167535, pe := [(5, 1), (7, 1), (13, 3), (17, 1), (53, 1), (89, 1), (109, 1), (81066485885377494450834233, 1)], hprime := hprime_14199, heq := rfl },
  { C := 3380195, D := 1824768, P := 2183567301173, Q := 2022418944000, lo := 988122, hi := 1976240, k := 7469621515265, N0 := 54477493030742532671027613654228724735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (241, 1), (29894018521, 1), (3523209749465231141, 1)], hprime := hprime_14200, heq := rfl },
  { C := 3380195, D := 1824768, P := 2183447325497, Q := 2022307822080, lo := 988367, hi := 1976732, k := 7467354222965, N0 := 54471506671216795634516126272088772235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (499, 1), (27105979460807809957932492533, 1)], hprime := hprime_14201, heq := rfl },
  { C := 3380195, D := 1824768, P := 2183367341713, Q := 2022233740800, lo := 988531, hi := 1977059, k := 7465842694765, N0 := 54467515947604713462574852060497913235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3863, 1), (274707962467, 1), (2128405375533741709, 1)], hprime := hprime_14202, heq := rfl },
  { C := 3380195, D := 1824768, P := 2183267361983, Q := 2022141139200, lo := 988736, hi := 1977469, k := 7463953284515, N0 := 54462527748670321081597941344574587485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (322635749821808128204721076653977, 1)], hprime := hprime_14203, heq := rfl },
  { C := 3380195, D := 1824768, P := 2183187378199, Q := 2022067057920, lo := 988900, hi := 1977797, k := 7462441756315, N0 := 54458537353987375443976158410688125285, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (491, 1), (3137, 1), (63746282023820568533611699, 1)], hprime := hprime_14204, heq := rfl },
  { C := 3380195, D := 1824768, P := 2183127390361, Q := 2022011496960, lo := 989023, hi := 1978044, k := 7461308110165, N0 := 54455544653912831038269672832937061035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (10177, 1), (507593, 1), (8921201752642196989681, 1)], hprime := hprime_14205, heq := rfl },
  { C := 3380195, D := 1824768, P := 1821220763707, Q := 1686812225280, lo := 9896906, hi := 19793809, k := 622020887215, N0 := 37897341040013117614537208390347291985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (28391227, 1), (55352509054865127608960657, 1)], hprime := hprime_14206, heq := rfl },
  { C := 3380195, D := 1824768, P := 2182427532251, Q := 2021363285760, lo := 990462, hi := 1980921, k := 7448082238415, N0 := 54420635895761918397317943861214196785, pe := [(5, 1), (7, 2), (13, 2), (29, 1), (53, 1), (4006451, 1), (1068073547, 1), (199837027477973, 1)], hprime := hprime_14207, heq := rfl },
  { C := 3380195, D := 1824768, P := 2182347548467, Q := 2021289204480, lo := 990627, hi := 1981250, k := 7446570710215, N0 := 54416647036081609919853786889948252985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (331, 1), (38281, 1), (1870147, 1), (726919306830227257, 1)], hprime := hprime_14208, heq := rfl },
  { C := 3380195, D := 1824768, P := 2182047609277, Q := 2021011399680, lo := 991245, hi := 1982487, k := 7440902479465, N0 := 54401690114291618577711184555280867735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (14939916793370513139361526393339, 1)], hprime := hprime_14209, heq := rfl },
  { C := 3380195, D := 1824768, P := 2181887641709, Q := 2020863237120, lo := 991575, hi := 1983147, k := 7437879423065, N0 := 54393713929933638782940496575369498535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (863, 1), (125737, 1), (20786796133724052572480939, 1)], hprime := hprime_14210, heq := rfl },
  { C := 3380195, D := 1824768, P := 2181827653871, Q := 2020807676160, lo := 991699, hi := 1983395, k := 7436745776915, N0 := 54390723011558583938131255418517250285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (24623, 1), (301938809, 1), (1079621048374437377, 1)], hprime := hprime_14211, heq := rfl },
  { C := 3380195, D := 1824768, P := 2181687682249, Q := 2020678033920, lo := 991988, hi := 1983974, k := 7434100602565, N0 := 54383744521809005375275864794741279035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (213114439, 1), (10204464266788353041563, 1)], hprime := hprime_14212, heq := rfl },
  { C := 3380195, D := 1824768, P := 2181467726843, Q := 2020474310400, lo := 992443, hi := 1984883, k := 7429943900015, N0 := 54372779228186221674453137685351843985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8297, 1), (271752267103411704429378710387, 1)], hprime := hprime_14213, heq := rfl },
  { C := 3380195, D := 1824768, P := 2181267767383, Q := 2020289107200, lo := 992857, hi := 1985711, k := 7426165079515, N0 := 54362811738814884716985538357999272485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2296229366970521, 1), (33853328854044971, 1)], hprime := hprime_14214, heq := rfl },
  { C := 3380195, D := 1824768, P := 2181047811977, Q := 2020085383680, lo := 993313, hi := 1986623, k := 7422008376965, N0 := 54351848555820727111379546947213050235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (9928901355713989247809376500307, 1)], hprime := hprime_14215, heq := rfl },
  { C := 3380195, D := 1824768, P := 2180987824139, Q := 2020029822720, lo := 993438, hi := 1986872, k := 7420874730815, N0 := 54348858788697650136688525262326190785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2253736628185679043611384004243259, 1)], hprime := hprime_14216, heq := rfl },
  { C := 3380195, D := 1824768, P := 2180927836301, Q := 2019974261760, lo := 993562, hi := 1987121, k := 7419741084665, N0 := 54345869103806857295577376396865430535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2657, 1), (1592831, 1), (532498045818468618855427, 1)], hprime := hprime_14217, heq := rfl },
  { C := 3380195, D := 1824768, P := 2180867848463, Q := 2019918700800, lo := 993686, hi := 1987370, k := 7418607438515, N0 := 54342879501148348588046100350830769485, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (10161649, 1), (550283061667200949981237, 1)], hprime := hprime_14218, heq := rfl },
  { C := 3380195, D := 1824768, P := 2180727876841, Q := 2019789058560, lo := 993977, hi := 1987951, k := 7415962264165, N0 := 54335904081404044345505961652295835035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (1666081, 1), (16293914280206760041944483, 1)], hprime := hprime_14219, heq := rfl },
  { C := 3380195, D := 1824768, P := 2180667889003, Q := 2019733497600, lo := 994102, hi := 1988200, k := 7414828618015, N0 := 54332914752853149416574261671014837985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (751, 1), (247325921, 1), (713538225940589400677, 1)], hprime := hprime_14220, heq := rfl },
  { C := 3380195, D := 1824768, P := 2180627897111, Q := 2019696456960, lo := 994185, hi := 1988367, k := 7414072853915, N0 := 54330921912837155093719724360953117285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (1877, 1), (2417, 1), (3163145962043136646776343, 1)], hprime := hprime_14221, heq := rfl },
  { C := 3380195, D := 1824768, P := 2180427937651, Q := 2019511253760, lo := 994601, hi := 1989198, k := 7410294033415, N0 := 54320958260972411036646189940151841785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (197, 1), (263, 1), (23531, 1), (781367, 1), (3545168636504591, 1)], hprime := hprime_14222, heq := rfl },
  { C := 3380195, D := 1824768, P := 2180387945759, Q := 2019474213120, lo := 994684, hi := 1989365, k := 7409538269315, N0 := 54318965640242507736671313481893052285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (118552474743264200566739010403861, 1)], hprime := hprime_14223, heq := rfl },
  { C := 3380195, D := 1824768, P := 2180367949813, Q := 2019455692800, lo := 994725, hi := 1989448, k := 7409160387265, N0 := 54317969343582936775613854056001340735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1013, 1), (6367, 1), (6107009, 1), (1201481293, 1), (47595554507, 1)], hprime := hprime_14224, heq := rfl },
  { C := 3380195, D := 1824768, P := 2180327957921, Q := 2019418652160, lo := 994809, hi := 1989614, k := 7408404623165, N0 := 54315976777674556231358892810693284035, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (5807, 1), (5046644821, 1), (645860612022172213, 1)], hprime := hprime_14225, heq := rfl },
  { C := 3380195, D := 1824768, P := 2180247974137, Q := 2019344570880, lo := 994975, hi := 1989947, k := 7406893094965, N0 := 54311991755500840654288800745978636235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (72651865396990015121479471010519, 1)], hprime := hprime_14226, heq := rfl },
  { C := 3380195, D := 1824768, P := 1821040800193, Q := 1686645542400, lo := 9950332, hi := 19900661, k := 618619948765, N0 := 37889851755293722861015147366620115235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1571215084192151062036705260900689, 1)], hprime := hprime_14227, heq := rfl },
  { C := 3380195, D := 1824768, P := 2180028018731, Q := 2019140847360, lo := 995433, hi := 1990864, k := 7402736392415, N0 := 54301033698319060708494881746085930785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2251753418964091258905033454119259, 1)], hprime := hprime_14228, heq := rfl },
  { C := 3380195, D := 1824768, P := 2179768071433, Q := 2018900083200, lo := 995976, hi := 1991948, k := 7397823925765, N0 := 54288084692463821512183500282931786235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (321602350004228675170661415733727, 1)], hprime := hprime_14229, heq := rfl },
  { C := 3380195, D := 1824768, P := 2179588107919, Q := 2018733400320, lo := 996351, hi := 1992700, k := 7394422987315, N0 := 54279120900657627537961914129819854285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2099, 1), (485591567, 1), (34058685149, 1), (64838668327, 1)], hprime := hprime_14230, heq := rfl },
  { C := 3380195, D := 1824768, P := 2179368152513, Q := 2018529676800, lo := 996811, hi := 1993619, k := 7390266284765, N0 := 54268166160177974313222865513446483235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (263, 1), (78501080301743316376275589667, 1)], hprime := hprime_14231, heq := rfl },
  { C := 3380195, D := 1824768, P := 2179348156567, Q := 2018511156480, lo := 996853, hi := 1993703, k := 7389888402715, N0 := 54267170329501346775784685397636000485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (364031, 1), (883107354647362928431165567, 1)], hprime := hprime_14232, heq := rfl },
  { C := 3380195, D := 1824768, P := 2179248176837, Q := 2018418554880, lo := 997062, hi := 1994121, k := 7387998992465, N0 := 54262191313172015977893572850960418735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (899859081791, 1), (2157506545199134781, 1)], hprime := hprime_14233, heq := rfl },
  { C := 3380195, D := 1824768, P := 2178928241701, Q := 2018122229760, lo := 997732, hi := 1995462, k := 7381952879665, N0 := 54246259995920794584799638664219075535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (229, 1), (5021, 1), (44449, 1), (570211657, 1), (11027084559451, 1)], hprime := hprime_14234, heq := rfl },
  { C := 3380195, D := 1824768, P := 2178888249809, Q := 2018085189120, lo := 997816, hi := 1995629, k := 7381197115565, N0 := 54244268745728960177822642529728606035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (35069, 1), (64142105330642596355860612661, 1)], hprime := hprime_14235, heq := rfl },
  { C := 3380195, D := 1824768, P := 1820940820463, Q := 1686552940800, lo := 9980268, hi := 19960533, k := 616730538515, N0 := 37885691361352941850757952206762069485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (189653, 1), (10759024469, 1), (769937262374727127, 1)], hprime := hprime_14236, heq := rfl },
  { C := 3380195, D := 1824768, P := 2178648298457, Q := 2017862945280, lo := 998320, hi := 1996636, k := 7376662530965, N0 := 54232322012079272316039478704096048235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (311, 1), (3529, 1), (292441, 1), (16409401851403382333, 1)], hprime := hprime_14237, heq := rfl },
  { C := 3380195, D := 1824768, P := 2178628302511, Q := 2017844424960, lo := 998362, hi := 1996720, k := 7376284648915, N0 := 54231326510331781312920789865989962285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (83, 2), (191, 1), (1048127, 1), (20058149, 1), (4782111810251, 1)], hprime := hprime_14238, heq := rfl },
  { C := 3380195, D := 1824768, P := 2178568314673, Q := 2017788864000, lo := 998488, hi := 1996972, k := 7375151002765, N0 := 54228340059910831059284638564622437235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2248738961638433798850700334423489, 1)], hprime := hprime_14239, heq := rfl },
  { C := 3380195, D := 1824768, P := 1820920824517, Q := 1686534420480, lo := 9986277, hi := 19972551, k := 616352656465, N0 := 37884859309975547026566470781265826735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1571008057639458719741508222320789, 1)], hprime := hprime_14240, heq := rfl },
  { C := 3380195, D := 1824768, P := 2178148399807, Q := 2017399937280, lo := 999370, hi := 1998738, k := 7367215479715, N0 := 54207437209468135024068018398980539485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (603884857, 1), (3722352261181225490799527, 1)], hprime := hprime_14241, heq := rfl },
  { C := 3380195, D := 1824768, P := 2178048420077, Q := 2017307335680, lo := 999581, hi := 1999159, k := 7365326069465, N0 := 54202460934214942012172666499841597735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (150377, 1), (14946872240662225802008831157, 1)], hprime := hprime_14242, heq := rfl }]
